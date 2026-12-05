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

public import Papers.arxiv_2311_04031.Ramsey.PresburgerMainPolyTime
public import Papers.arxiv_2311_04031.Ramsey.RealMain
import Papers.arxiv_2311_04031.QE.RealQE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order

/-!
# Linear Size and Polynomial-Time Computability for Real and Rational Ramsey Elimination

This module establishes the linear size bound (`size_elimRamseyLRA_le`) and polynomial-time
computability (`computableInPolyTime_elimRamseyLRA`) of `elimRamseyLRA`, completing:

* **Theorem `thm:real-main`** (`main.tex:1332-1335`): `Papers.arxiv_2311_04031.thm_real_main`.
* **Theorem `thm:rational-main`** (`main.tex:1693-1699`):
  `Papers.arxiv_2311_04031.thm_rational_main`.
-/

public section

namespace Papers.arxiv_2311_04031

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Linear Size Bound for `elimRamseyLRA` -/

private theorem filterMap_size_sum_le_lra (terms : List (ℤ × ℕ)) (f : ℤ × ℕ → Option (ℤ × ℕ))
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

private theorem size_liaRExpr_le_lra (d' base : ℕ) (e : LinExpr) :
    (liaRExpr d' base e).size ≤ e.size + 1 := by
  simp only [liaRExpr_const, liaRExpr_terms, LinExpr.size_eq_const_add_sum]
  have h0 : (Int.natAbs 0).size = 0 := by decide
  have h := filterMap_size_sum_le_lra e.terms
    (fun p => if p.2 < d' then some (p.1, base + p.2) else none)
    (fun p q h => by split_ifs at h; cases h; rfl)
  omega

private theorem size_liaSExpr_le_lra (d' base : ℕ) (e : LinExpr) :
    (liaSExpr d' base e).size ≤ e.size + 1 := by
  simp only [liaSExpr_const, liaSExpr_terms, LinExpr.size_eq_const_add_sum]
  have h0 : (Int.natAbs 0).size = 0 := by decide
  have h := filterMap_size_sum_le_lra e.terms
    (fun p => if d' ≤ p.2 ∧ p.2 < 2 * d' then some (-p.1, base + (p.2 - d')) else none)
    (fun p q h => by split_ifs at h; cases h; simp)
  omega

private theorem size_liaTZExpr_le_lra (d' m : ℕ) (e : LinExpr) :
    (liaTZExpr d' m e).size ≤ e.size := by
  simp only [liaTZExpr_const, liaTZExpr_terms, LinExpr.size_eq_const_add_sum, Int.natAbs_neg]
  have h := filterMap_size_sum_le_lra e.terms
    (fun p => if 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m then some (-p.1, p.2 - 2 * d') else none)
    (fun p q h => by split_ifs at h; cases h; simp)
  omega

private theorem size_linExpr_add_le_lra (e₁ e₂ : LinExpr) :
    (e₁.add e₂).size ≤ e₁.size + e₂.size := by
  simp only [LinExpr.add_const, LinExpr.add_terms, LinExpr.size_eq_const_add_sum, List.map_append,
    List.sum_append]
  have hconst : (e₁.const + e₂.const).natAbs.size ≤
      e₁.const.natAbs.size + e₂.const.natAbs.size + 1 := by
    have habs : (e₁.const + e₂.const).natAbs ≤ e₁.const.natAbs + e₂.const.natAbs := by omega
    refine (Nat.size_le_size habs).trans ?_
    rw [Nat.size_le]
    have h1 : e₁.const.natAbs < 2 ^ e₁.const.natAbs.size := Nat.lt_size_self _
    have h2 : e₂.const.natAbs < 2 ^ e₂.const.natAbs.size := Nat.lt_size_self _
    have h3 : 2 ^ e₁.const.natAbs.size ≤ 2 ^ (e₁.const.natAbs.size + e₂.const.natAbs.size) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h4 : 2 ^ e₂.const.natAbs.size ≤ 2 ^ (e₁.const.natAbs.size + e₂.const.natAbs.size) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    rw [pow_succ]; omega
  omega

private theorem size_linExpr_sub_le_lra (e₁ e₂ : LinExpr) :
    (e₁.sub e₂).size ≤ e₁.size + e₂.size := by
  have hneg : e₂.neg.size = e₂.size := by
    simp [LinExpr.size_eq_const_add_sum, List.map_map, Function.comp_def, Int.natAbs_neg]
  calc (e₁.sub e₂).size = (e₁.add e₂.neg).size := rfl
    _ ≤ e₁.size + e₂.neg.size := size_linExpr_add_le_lra e₁ e₂.neg
    _ = e₁.size + e₂.size := by rw [hneg]

private theorem size_linExpr_var_lra (v : ℕ) : (LinExpr.var v).size = 4 := by
  simp only [LinExpr.var_const, LinExpr.var_terms, LinExpr.size_eq_const_add_sum, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  decide

private theorem size_mkEqInt_le (v : ℕ) (c : ℤ) (hc : c.natAbs ≤ 2) :
    (mkEqInt v c).size LinAtom.size ≤ 10 := by
  have h1 := size_linExpr_sub_le_lra (LinExpr.var v) (LinExpr.ofConst c)
  have h2 : (LinExpr.ofConst c).size ≤ 3 := by
    simp only [LinExpr.ofConst_const, LinExpr.ofConst_terms, LinExpr.size_eq_const_add_sum,
      List.map_nil, List.sum_nil]
    have : c.natAbs.size ≤ 2 := (Nat.size_le_size hc).trans (by decide : (2 : ℕ).size ≤ 2)
    omega
  simp only [mkEqInt_eq, BoolFormula.size_atom,       LinAtom.size_eq, LinAtom.mkEq_eq_eq,
    size_linExpr_var_lra] at h1 ⊢
  omega

private theorem size_mkDom5_le (v : ℕ) : (mkDom5 v).size LinAtom.size ≤ 54 := by
  simp only [mkDom5_eq,     BoolFormula.size_or]
  have h1 := size_mkEqInt_le v (-2) (by decide)
  have h2 := size_mkEqInt_le v (-1) (by decide)
  have h3 := size_mkEqInt_le v 0 (by decide)
  have h4 := size_mkEqInt_le v 1 (by decide)
  have h5 := size_mkEqInt_le v 2 (by decide)
  omega

private theorem size_mkDom4_le (v : ℕ) : (mkDom4 v).size LinAtom.size ≤ 43 := by
  simp only [mkDom4_eq,     BoolFormula.size_or]
  have h2 := size_mkEqInt_le v (-1) (by decide)
  have h3 := size_mkEqInt_le v 0 (by decide)
  have h4 := size_mkEqInt_le v 1 (by decide)
  have h5 := size_mkEqInt_le v 2 (by decide)
  omega

private theorem size_lraThetaAtom_le (m d' k : ℕ) (a : LinAtom) :
    (lraThetaAtom m d' k a).size LinAtom.size ≤ 4 * a.size + 320 := by
  cases a with
  | eq _ => simp
  | lt e =>
    have htz := size_liaTZExpr_le_lra d' m e
    have hlt := size_lraThetaLt_le m d' k e
    simp only [lraThetaAtom_lt, LinAtom.size_lt]
    omega

private theorem size_lraGammaAtom_le (m d' k : ℕ) (a : LinAtom) :
    (lraGammaAtom m d' k a).size LinAtom.size ≤ 20 * a.size + 400 := by
  cases a with
  | lt e =>
    have hra := size_liaRExpr_le_lra d' m e
    have hrdc := size_liaRExpr_le_lra d' (m + d') e
    have hrdinf := size_liaRExpr_le_lra d' (m + 2 * d') e
    have hsa := size_liaSExpr_le_lra d' m e
    have hsdc := size_liaSExpr_le_lra d' (m + d') e
    have hsdinf := size_liaSExpr_le_lra d' (m + 2 * d') e
    have hgl := size_lraGammaLt_le m d' k e
    simp only [lraGammaAtom_lt, LinAtom.size_lt]
    omega
  | eq e =>
    have hua := size_liaRExpr_le_lra d' m e
    have hudc := size_liaRExpr_le_lra d' (m + d') e
    have hudinf := size_liaRExpr_le_lra d' (m + 2 * d') e
    have hva := size_liaSExpr_le_lra d' m e
    have hvdc := size_liaSExpr_le_lra d' (m + d') e
    have hvdinf := size_liaSExpr_le_lra d' (m + 2 * d') e
    have hwz := size_liaTZExpr_le_lra d' m e
    have hge := size_lraGammaEq_le m d' k e
    simp only [lraGammaAtom_eq, LinAtom.size_eq]
    omega

/-- **Theorem `thm:real-main` / `thm:rational-main`** (linear size bound, `main.tex:1332-1335`,
`1693-1699`): `(elimRamseyLRA inp).size` is linear in `inp.size`. -/
theorem size_elimRamseyLRA_le (inp : RamseyLinInput) :
    (elimRamseyLRA inp).size ≤ 60000 * inp.size + 6000 := by
  simp only [ExLinFormula.size_eq, elimRamseyLRA_numFree, elimRamseyLRA_numBound,
    elimRamseyLRA_body]
  set m := inp.numFree
  set d' := inp.dim + 2 * inp.numBound
  set φPos := ramseyLRAPosBody inp
  set atoms := φPos.atoms
  set N := atoms.length
  have hφPos : φPos.size LinAtom.size ≤ 75 * inp.size + 6 := size_ramseyLRAPosBody_le inp
  have hN : N ≤ φPos.size LinAtom.size := BoolFormula.atoms_length_le_size LinAtom.size φPos
  have hsumAtoms : (atoms.map LinAtom.size).sum ≤ φPos.size LinAtom.size :=
    BoolFormula.sum_atoms_size_le LinAtom.size φPos
  have hd' : d' ≤ 2 * inp.size := by simp only [d', RamseyLinInput.size_eq]; omega
  have hm : m ≤ inp.size := by simp only [m, RamseyLinInput.size_eq]; omega
  have hφ' : (φPos.mapAtomsIdx fun k _ =>
      LinAtom.mkEq (.var (lraQVar m d' k)) (.ofConst 1)).size LinAtom.size ≤
      8 * φPos.size LinAtom.size := by
    refine BoolFormula.size_mapAtomsIdxAux_le _ LinAtom.size LinAtom.size 7 (fun k a => ?_) 0 φPos
    have hitem : (LinAtom.mkEq (.var (lraQVar m d' k)) (.ofConst 1)).size = 6 := by
      simp only [LinAtom.size_eq, LinAtom.mkEq_eq_eq,
        LinExpr.size_eq_const_add_sum, LinExpr.sub_const, LinExpr.sub_terms,
          LinExpr.var_const, LinExpr.var_terms, LinExpr.ofConst_const, LinExpr.ofConst_terms,
          List.map_cons, List.map_nil, List.append_nil, List.sum_cons,
        List.sum_nil]
      decide
    omega
  have hqDom : (BoolFormula.conjList ((List.range N).map fun k =>
      mkBoolDom (lraQVar m d' k))).size LinAtom.size ≤ 15 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LinAtom.size
      ((List.range N).map fun k => mkBoolDom (lraQVar m d' k))
    have h2 : (((List.range N).map fun k =>
        (mkBoolDom (lraQVar m d' k)).size LinAtom.size).sum) = 14 * N := by
      simp [size_mkBoolDom, mul_comm]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range] at h1
    omega
  have htheta : (BoolFormula.conjList (atoms.zipIdx.map fun p =>
      lraThetaAtom m d' p.2 p.1)).size LinAtom.size ≤
      4 * (atoms.map LinAtom.size).sum + 321 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LinAtom.size
      (atoms.zipIdx.map fun p => lraThetaAtom m d' p.2 p.1)
    have h2 : ∀ (l : List LinAtom) (off : ℕ),
        ((l.zipIdx off).map fun p => (lraThetaAtom m d' p.2 p.1).size LinAtom.size).sum ≤
          4 * (l.map LinAtom.size).sum + 320 * l.length := by
      intro l
      induction l with
      | nil => intro off; simp
      | cons a rest ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
        have ha := size_lraThetaAtom_le m d' off a
        have hr := ih (off + 1)
        omega
    have h3 := h2 atoms 0
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_zipIdx] at h1 h3
    omega
  have hstep : (liaStepNeZero m d').size LinAtom.size ≤ 8 * d' + 1 := by
    rw [liaStepNeZero_eq]
    have h1 := BoolFormula.size_disjList_le LinAtom.size ((List.range d').map fun l =>
      .not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero)))
    have h2 : (((List.range d').map fun l =>
        (BoolFormula.not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero))).size LinAtom.size).sum)
        = 7 * d' := by
      have hitem : ∀ l : ℕ,
          (BoolFormula.not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero))).size LinAtom.size
            = 7 := fun l => by
        simp only [BoolFormula.size_atom,           BoolFormula.size_not,
          LinAtom.size_eq, LinAtom.mkEq_eq_eq, LinExpr.size_eq_const_add_sum,
              LinExpr.sub_const, LinExpr.sub_terms,
            LinExpr.var_const, LinExpr.var_terms, LinExpr.zero_const, LinExpr.zero_terms,
              List.map_cons, List.map_nil,
          List.append_nil, List.sum_cons, List.sum_nil]
        decide
      simp [hitem, mul_comm]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range] at h1
    omega
  have hgam : (BoolFormula.conjList (atoms.zipIdx.map fun p =>
      lraGammaAtom m d' p.2 p.1)).size LinAtom.size ≤
      20 * (atoms.map LinAtom.size).sum + 401 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LinAtom.size
      (atoms.zipIdx.map fun p => lraGammaAtom m d' p.2 p.1)
    have h2 : ∀ (l : List LinAtom) (off : ℕ),
        ((l.zipIdx off).map fun p => (lraGammaAtom m d' p.2 p.1).size LinAtom.size).sum ≤
          20 * (l.map LinAtom.size).sum + 400 * l.length := by
      intro l
      induction l with
      | nil => intro off; simp
      | cons a rest ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
        have ha := size_lraGammaAtom_le m d' off a
        have hr := ih (off + 1)
        omega
    have h3 := h2 atoms 0
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_zipIdx] at h1 h3
    omega
  simp only [BoolFormula.size_and]
  omega

/-! ### Part 2: Polynomial-Time Computability of `elimRamseyLRA` -/

private theorem computableInPolyTime_lraPosAtom :
    ComputableInPolyTime lraPosAtom (encPair encBool encLinAtom) (encBoolFormula encLinAtom) := by
  have htrue : ComputableInPolyTime (fun p : Bool × LinAtom => BoolFormula.atom p.2)
      (encPair encBool encLinAtom) (encBoolFormula encLinAtom) :=
    computableInPolyTime_boolFormula_atom (ComputableInPolyTime.snd encBool encLinAtom)
  have hfalseLt : ComputableInPolyTime
      (fun p : Bool × LinExpr => BoolFormula.or (.atom (.eq p.2)) (.atom (.lt p.2.neg)))
      (encPair encBool encLinExpr) (encBoolFormula encLinAtom) := by
    have he := ComputableInPolyTime.snd encBool encLinExpr
    exact computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_eq.comp' he))
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_linAtom_lt.comp' (computableInPolyTime_linExpr_neg.comp' he)))
  have hfalseEq : ComputableInPolyTime
      (fun p : Bool × LinExpr => BoolFormula.or (.atom (.lt p.2)) (.atom (.lt p.2.neg)))
      (encPair encBool encLinExpr) (encBoolFormula encLinAtom) := by
    have he := ComputableInPolyTime.snd encBool encLinExpr
    exact computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_lt.comp' he))
      (computableInPolyTime_boolFormula_atom
        (computableInPolyTime_linAtom_lt.comp' (computableInPolyTime_linExpr_neg.comp' he)))
  have hfalseSum := ComputableInPolyTime.sumElimSnd
    (ea := encLinExpr) (eb := encLinExpr) (eg := encBool) (ed := encBoolFormula encLinAtom)
    (left := fun _ e => BoolFormula.or (.atom (.eq e)) (.atom (.lt e.neg)))
    (right := fun _ e => BoolFormula.or (.atom (.lt e)) (.atom (.lt e.neg)))
    hfalseLt hfalseEq
  have hconv : ComputableInPolyTime (fun p : Bool × LinAtom => (p.1, p.2.toSum))
      (encPair encBool encLinAtom) (encPair encBool (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.prod (ComputableInPolyTime.fst encBool encLinAtom)
      (computableInPolyTime_linAtom_toSum.comp' (ComputableInPolyTime.snd encBool encLinAtom))
  have hfalse := hfalseSum.comp' hconv
  have hite := ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool encLinAtom) htrue hfalse
  have heq : lraPosAtom = fun p : Bool × LinAtom =>
      if p.1 = true then BoolFormula.atom p.2
      else Sum.elim
        (fun e => BoolFormula.or (.atom (.eq e)) (.atom (.lt e.neg)))
        (fun e => BoolFormula.or (.atom (.lt e)) (.atom (.lt e.neg)))
        p.2.toSum := by
    funext ⟨pol, a⟩; cases pol <;> cases a <;> rfl
  rw [heq]; exact hite

private theorem computableInPolyTime_ramseyLRAPosBody :
    ComputableInPolyTime ramseyLRAPosBody encRamseyLinInput (encBoolFormula encLinAtom) := by
  have hnnf := (computableInPolyTime_boolFormula_toNNF encLinAtom).comp'
    computableInPolyTime_ramseySubstBody
  exact computableInPolyTime_boolFormula_bind (f := fun (_ : Unit) p => lraPosAtom p)
    (computableInPolyTime_lraPosAtom.comp'
      (ComputableInPolyTime.snd encUnit (encPair encBool encLinAtom)))
    (ComputableInPolyTime.const ()) hnnf

private theorem computableInPolyTime_lraBaseVar {γ : Type} {encIn : γ ↪ List Bool}
    {m d' k : γ → ℕ} (offset : ℕ)
    (hm : ComputableInPolyTime m encIn encNat)
    (hd' : ComputableInPolyTime d' encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => m x + 3 * d' x + 5 * k x + offset) encIn encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hm
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hd'))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 5) hk))
    (ComputableInPolyTime.const offset)

private theorem computableInPolyTime_mkEqInt {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} (c : ℤ) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => mkEqInt (v x) c) encIn (encBoolFormula encLinAtom) :=
  computableInPolyTime_boolFormula_atom
    (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hv)
      (ComputableInPolyTime.const (LinExpr.ofConst c)))

private theorem computableInPolyTime_mkDom5 {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => mkDom5 (v x)) encIn (encBoolFormula encLinAtom) :=
  computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt (-2) hv)
    (computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt (-1) hv)
      (computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt 0 hv)
        (computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt 1 hv)
          (computableInPolyTime_mkEqInt 2 hv))))

private theorem computableInPolyTime_mkDom4 {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => mkDom4 (v x)) encIn (encBoolFormula encLinAtom) :=
  computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt (-1) hv)
    (computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt 0 hv)
      (computableInPolyTime_boolFormula_or (computableInPolyTime_mkEqInt 1 hv)
        (computableInPolyTime_mkEqInt 2 hv)))

private abbrev LRAExprItemIn : Type := ((ℕ × ℕ) × ℕ) × LinExpr

private abbrev encLRAExprItemIn : LRAExprItemIn ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) encUnary) encLinExpr

private theorem cpt_lraItem_m :
    ComputableInPolyTime (fun q : LRAExprItemIn => q.1.1.1) encLRAExprItemIn encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinExpr))

private theorem cpt_lraItem_d :
    ComputableInPolyTime (fun q : LRAExprItemIn => q.1.1.2) encLRAExprItemIn encNat :=
  (ComputableInPolyTime.snd encNat encNat).comp'
    ((ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinExpr))

private theorem cpt_lraItem_k :
    ComputableInPolyTime (fun q : LRAExprItemIn => q.1.2) encLRAExprItemIn encNat :=
  computableInPolyTime_unaryToNat.comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinExpr))

private theorem cpt_lraItem_e :
    ComputableInPolyTime (fun q : LRAExprItemIn => q.2) encLRAExprItemIn encLinExpr :=
  ComputableInPolyTime.snd (encPair (encPair encNat encNat) encUnary) encLinExpr

private theorem computableInPolyTime_lraThetaLtItem :
    ComputableInPolyTime (fun q : LRAExprItemIn => lraThetaLt q.1.1.1 q.1.1.2 q.1.2 q.2)
      encLRAExprItemIn (encBoolFormula encLinAtom) := by
  have hm := cpt_lraItem_m
  have hd' := cpt_lraItem_d
  have hk := cpt_lraItem_k
  have he := cpt_lraItem_e
  have hρ := computableInPolyTime_lraBaseVar 1 hm hd' hk
  have hσ := computableInPolyTime_lraBaseVar 2 hm hd' hk
  have htρ := computableInPolyTime_lraBaseVar 3 hm hd' hk
  have htσ := computableInPolyTime_lraBaseVar 4 hm hd' hk
  have htz := computableInPolyTime_liaTZExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hm) he)
  have hrhs := computableInPolyTime_linExpr_add (computableInPolyTime_linExpr_var hσ) htz
  have hcStrict := computableInPolyTime_boolFormula_imp
    (computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_or
          (computableInPolyTime_mkEqInt (-1) htρ) (computableInPolyTime_mkEqInt 0 htρ))
        (computableInPolyTime_boolFormula_or
          (computableInPolyTime_mkEqInt 0 htσ) (computableInPolyTime_mkEqInt 1 htσ)))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_mkEqInt (-1) htρ) (computableInPolyTime_mkEqInt (-1) htσ)))
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkLt (computableInPolyTime_linExpr_var hρ) hrhs))
  have hcWeak := computableInPolyTime_boolFormula_imp
    (computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_mkEqInt 0 htρ) (computableInPolyTime_mkEqInt (-1) htσ))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_mkEqInt 1 htρ)
        (computableInPolyTime_boolFormula_not (computableInPolyTime_mkEqInt 2 htσ))))
    (computableInPolyTime_linAtom_mkLe (computableInPolyTime_linExpr_var hρ) hrhs)
  exact computableInPolyTime_boolFormula_and (computableInPolyTime_mkDom5 htρ)
    (computableInPolyTime_boolFormula_and (computableInPolyTime_mkDom4 htσ)
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_imp
          (computableInPolyTime_mkEqInt 2 htρ) (computableInPolyTime_mkEqInt 2 htσ))
        (computableInPolyTime_boolFormula_and hcStrict hcWeak)))

private theorem computableInPolyTime_lraThetaItem :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (LinAtom × ℕ) => lraThetaAtom q.1.1 q.1.2 q.2.2 q.2.1)
      (encPair (encPair encNat encNat) (encPair encLinAtom encUnary))
      (encBoolFormula encLinAtom) := by
  let encP := encPair (encPair encNat encNat) encUnary
  have hreord : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (LinAtom × ℕ) => ((q.1, q.2.2), q.2.1.toSum))
      (encPair (encPair encNat encNat) (encPair encLinAtom encUnary))
      (encPair encP (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encLinAtom encUnary))
        ((ComputableInPolyTime.snd encLinAtom encUnary).comp'
          (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encLinAtom encUnary))))
      (computableInPolyTime_linAtom_toSum.comp'
        ((ComputableInPolyTime.fst encLinAtom encUnary).comp'
          (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encLinAtom encUnary))))
  have hsum := ComputableInPolyTime.sumElimSnd
    (ea := encLinExpr) (eb := encLinExpr) (eg := encP) (ed := encBoolFormula encLinAtom)
    (left := fun p e => lraThetaLt p.1.1 p.1.2 p.2 e)
    (right := fun _ _ => BoolFormula.tt)
    computableInPolyTime_lraThetaLtItem (ComputableInPolyTime.const BoolFormula.tt)
  have hcomp := hsum.comp' hreord
  have heq : (fun q : (ℕ × ℕ) × (LinAtom × ℕ) => lraThetaAtom q.1.1 q.1.2 q.2.2 q.2.1) =
      fun q => Sum.elim (fun e => lraThetaLt q.1.1 q.1.2 q.2.2 e)
        (fun _ => BoolFormula.tt) q.2.1.toSum := by
    funext ⟨p, a, k⟩; cases a <;> rfl
  rw [heq]; exact hcomp

private theorem computableInPolyTime_lraGammaLtItem :
    ComputableInPolyTime (fun q : LRAExprItemIn => lraGammaLt q.1.1.1 q.1.1.2 q.1.2 q.2)
      encLRAExprItemIn (encBoolFormula encLinAtom) := by
  have hm := cpt_lraItem_m
  have hd' := cpt_lraItem_d
  have hk := cpt_lraItem_k
  have he := cpt_lraItem_e
  have hq : ComputableInPolyTime (fun q : LRAExprItemIn => lraQVar q.1.1.1 q.1.1.2 q.1.2)
      encLRAExprItemIn encNat := by
    have h0 := computableInPolyTime_lraBaseVar 0 hm hd' hk
    have heq : (fun q : LRAExprItemIn => lraQVar q.1.1.1 q.1.1.2 q.1.2) =
        fun q => q.1.1.1 + 3 * q.1.1.2 + 5 * q.1.2 + 0 := by funext q; simp [lraQVar_eq]
    rw [heq]; exact h0
  have hρ := computableInPolyTime_lraBaseVar 1 hm hd' hk
  have hσ := computableInPolyTime_lraBaseVar 2 hm hd' hk
  have htρ := computableInPolyTime_lraBaseVar 3 hm hd' hk
  have htσ := computableInPolyTime_lraBaseVar 4 hm hd' hk
  have hmd1 := ComputableInPolyTime.binary_add' hm hd'
  have hmd2 := ComputableInPolyTime.binary_add' hm
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd')
  have hra := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hm) he)
  have hrdc := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd1) he)
  have hrdinf := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd2) he)
  have hsa := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hm) he)
  have hsdc := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd1) he)
  have hsdinf := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd2) he)
  have hzero : ComputableInPolyTime (fun _ : LRAExprItemIn => LinExpr.zero)
      encLRAExprItemIn encLinExpr := ComputableInPolyTime.const LinExpr.zero
  have hlam := computableInPolyTime_boolFormula_and
    (computableInPolyTime_boolFormula_imp
      (computableInPolyTime_boolFormula_or
        (computableInPolyTime_mkEqInt (-1) htρ) (computableInPolyTime_mkEqInt 1 htρ))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_atom
          (computableInPolyTime_linAtom_mkEq hra (computableInPolyTime_linExpr_var hρ)))
        (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hrdinf hzero))))
    (computableInPolyTime_boolFormula_imp
      (computableInPolyTime_boolFormula_or
        (computableInPolyTime_mkEqInt (-1) htσ) (computableInPolyTime_mkEqInt 1 htσ))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_atom
          (computableInPolyTime_linAtom_mkEq hsa (computableInPolyTime_linExpr_var hσ)))
        (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hsdinf hzero))))
  have hchi := computableInPolyTime_boolFormula_and
    (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 0 htρ)
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_atom
          (computableInPolyTime_linAtom_mkEq hra (computableInPolyTime_linExpr_var hρ)))
        (computableInPolyTime_boolFormula_and
          (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hrdc hzero))
          (computableInPolyTime_boolFormula_atom
            (computableInPolyTime_linAtom_mkEq hrdinf hzero)))))
    (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 0 htσ)
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_atom
          (computableInPolyTime_linAtom_mkEq hsa (computableInPolyTime_linExpr_var hσ)))
        (computableInPolyTime_boolFormula_and
          (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hsdc hzero))
          (computableInPolyTime_boolFormula_atom
            (computableInPolyTime_linAtom_mkEq hsdinf hzero)))))
  have hdel := computableInPolyTime_boolFormula_and
    (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt (-1) htρ)
      (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hrdc hzero)))
    (computableInPolyTime_boolFormula_and
      (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 1 htρ)
        (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hzero hrdc)))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt (-1) htσ)
          (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hsdc hzero)))
        (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 1 htσ)
          (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hzero hsdc)))))
  have hmu := computableInPolyTime_boolFormula_and
    (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt (-2) htρ)
      (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hrdinf hzero)))
    (computableInPolyTime_boolFormula_and
      (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 2 htρ)
        (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hzero hrdinf)))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt (-2) htσ)
          (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkLt hsdinf hzero)))
        (computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 2 htσ)
          (computableInPolyTime_boolFormula_atom
            (computableInPolyTime_linAtom_mkLt hzero hsdinf)))))
  exact computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 1 hq)
    (computableInPolyTime_boolFormula_and hlam
      (computableInPolyTime_boolFormula_and hchi
        (computableInPolyTime_boolFormula_and hdel hmu)))

private theorem computableInPolyTime_lraGammaEqItem :
    ComputableInPolyTime (fun q : LRAExprItemIn => lraGammaEq q.1.1.1 q.1.1.2 q.1.2 q.2)
      encLRAExprItemIn (encBoolFormula encLinAtom) := by
  have hm := cpt_lraItem_m
  have hd' := cpt_lraItem_d
  have hk := cpt_lraItem_k
  have he := cpt_lraItem_e
  have hq : ComputableInPolyTime (fun q : LRAExprItemIn => lraQVar q.1.1.1 q.1.1.2 q.1.2)
      encLRAExprItemIn encNat := by
    have h0 := computableInPolyTime_lraBaseVar 0 hm hd' hk
    have heq : (fun q : LRAExprItemIn => lraQVar q.1.1.1 q.1.1.2 q.1.2) =
        fun q => q.1.1.1 + 3 * q.1.1.2 + 5 * q.1.2 + 0 := by funext q; simp [lraQVar_eq]
    rw [heq]; exact h0
  have hmd1 := ComputableInPolyTime.binary_add' hm hd'
  have hmd2 := ComputableInPolyTime.binary_add' hm
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hd')
  have hua := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hm) he)
  have hudc := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd1) he)
  have hudinf := computableInPolyTime_liaRExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd2) he)
  have hva := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hm) he)
  have hvdc := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd1) he)
  have hvdinf := computableInPolyTime_liaSExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hmd2) he)
  have hwz := computableInPolyTime_liaTZExpr.comp'
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hd' hm) he)
  have hzero : ComputableInPolyTime (fun _ : LRAExprItemIn => LinExpr.zero)
      encLRAExprItemIn encLinExpr := ComputableInPolyTime.const LinExpr.zero
  exact computableInPolyTime_boolFormula_imp (computableInPolyTime_mkEqInt 1 hq)
    (computableInPolyTime_boolFormula_and
      (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hudc hzero))
      (computableInPolyTime_boolFormula_and
        (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hudinf hzero))
        (computableInPolyTime_boolFormula_and
          (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hvdc hzero))
          (computableInPolyTime_boolFormula_and
            (computableInPolyTime_boolFormula_atom (computableInPolyTime_linAtom_mkEq hvdinf hzero))
            (computableInPolyTime_boolFormula_atom
              (computableInPolyTime_linAtom_mkEq
                (computableInPolyTime_linExpr_sub hua hva) hwz))))))

private theorem computableInPolyTime_lraGammaItem :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (LinAtom × ℕ) => lraGammaAtom q.1.1 q.1.2 q.2.2 q.2.1)
      (encPair (encPair encNat encNat) (encPair encLinAtom encUnary))
      (encBoolFormula encLinAtom) := by
  let encP := encPair (encPair encNat encNat) encUnary
  have hreord : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (LinAtom × ℕ) => ((q.1, q.2.2), q.2.1.toSum))
      (encPair (encPair encNat encNat) (encPair encLinAtom encUnary))
      (encPair encP (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encLinAtom encUnary))
        ((ComputableInPolyTime.snd encLinAtom encUnary).comp'
          (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encLinAtom encUnary))))
      (computableInPolyTime_linAtom_toSum.comp'
        ((ComputableInPolyTime.fst encLinAtom encUnary).comp'
          (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encLinAtom encUnary))))
  have hsum := ComputableInPolyTime.sumElimSnd
    (ea := encLinExpr) (eb := encLinExpr) (eg := encP) (ed := encBoolFormula encLinAtom)
    (left := fun p e => lraGammaLt p.1.1 p.1.2 p.2 e)
    (right := fun p e => lraGammaEq p.1.1 p.1.2 p.2 e)
    computableInPolyTime_lraGammaLtItem computableInPolyTime_lraGammaEqItem
  have hcomp := hsum.comp' hreord
  have heq : (fun q : (ℕ × ℕ) × (LinAtom × ℕ) => lraGammaAtom q.1.1 q.1.2 q.2.2 q.2.1) =
      fun q => Sum.elim (fun e => lraGammaLt q.1.1 q.1.2 q.2.2 e)
        (fun e => lraGammaEq q.1.1 q.1.2 q.2.2 e) q.2.1.toSum := by
    funext ⟨p, a, k⟩; cases a <;> rfl
  rw [heq]; exact hcomp

private theorem computableInPolyTime_lraPhiPrimeAtom :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × LinAtom =>
        LinAtom.mkEq (.var (lraQVar q.1.1.1 q.1.1.2 q.1.2)) (.ofConst 1))
      (encPair (encPair (encPair encNat encNat) encUnary) encLinAtom) encLinAtom := by
  have hmd := (ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp'
    (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinAtom)
  have hm := (ComputableInPolyTime.fst encNat encNat).comp' hmd
  have hd' := (ComputableInPolyTime.snd encNat encNat).comp' hmd
  have hk := computableInPolyTime_unaryToNat.comp'
    ((ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp'
      (ComputableInPolyTime.fst (encPair (encPair encNat encNat) encUnary) encLinAtom))
  have hq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × LinAtom => lraQVar q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair encNat encNat) encUnary) encLinAtom) encNat := by
    have h0 := computableInPolyTime_lraBaseVar 0 hm hd' hk
    have heq : (fun q : ((ℕ × ℕ) × ℕ) × LinAtom => lraQVar q.1.1.1 q.1.1.2 q.1.2) =
        fun q => q.1.1.1 + 3 * q.1.1.2 + 5 * q.1.2 + 0 := by funext q; simp [lraQVar_eq]
    rw [heq]; exact h0
  exact computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hq)
    (ComputableInPolyTime.const (LinExpr.ofConst 1))

private theorem computableInPolyTime_lraQDomItem :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => mkBoolDom (lraQVar q.1.1 q.1.2 q.2))
      (encPair (encPair encNat encNat) encUnary) (encBoolFormula encLinAtom) := by
  have hm := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hd' := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hk := computableInPolyTime_unaryToNat.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
  have hq : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => lraQVar q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by
    have h0 := computableInPolyTime_lraBaseVar 0 hm hd' hk
    have heq : (fun q : (ℕ × ℕ) × ℕ => lraQVar q.1.1 q.1.2 q.2) =
        fun q => q.1.1 + 3 * q.1.2 + 5 * q.2 + 0 := by funext q; simp [lraQVar_eq]
    rw [heq]; exact h0
  exact computableInPolyTime_mkBoolDom hq

private theorem computableInPolyTime_lraStepNeItem :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        BoolFormula.not (.atom (LinAtom.mkEq (.var (q.1.1 + q.1.2 + q.2)) .zero)))
      (encPair (encPair encNat encNat) encUnary) (encBoolFormula encLinAtom) := by
  have hm := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hd' := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary)
  have hl := computableInPolyTime_unaryToNat.comp'
    (ComputableInPolyTime.snd (encPair encNat encNat) encUnary)
  exact computableInPolyTime_boolFormula_not
    (computableInPolyTime_boolFormula_atom
      (computableInPolyTime_linAtom_mkEq
        (computableInPolyTime_linExpr_var
          (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hm hd') hl))
        (ComputableInPolyTime.const LinExpr.zero)))

private theorem computableInPolyTime_lraDPrimeU :
    ComputableInPolyTime (fun inp : RamseyLinInput => inp.dim + 2 * inp.numBound)
      encRamseyLinInput encUnary :=
  ComputableInPolyTime.unary_add' computableInPolyTime_ramseyLinInput_dim
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2)
      computableInPolyTime_ramseyLinInput_numBound)

private theorem computableInPolyTime_lraMDPrime :
    ComputableInPolyTime (fun inp : RamseyLinInput => (inp.numFree, inp.dim + 2 * inp.numBound))
      encRamseyLinInput (encPair encNat encNat) :=
  ComputableInPolyTime.prod
    (computableInPolyTime_unaryToNat.comp' computableInPolyTime_ramseyLinInput_numFree)
    (computableInPolyTime_unaryToNat.comp' computableInPolyTime_lraDPrimeU)

private theorem computableInPolyTime_lraAtoms :
    ComputableInPolyTime (fun inp : RamseyLinInput => (ramseyLRAPosBody inp).atoms)
      encRamseyLinInput (encList encLinAtom) :=
  (computableInPolyTime_boolFormula_atoms encLinAtom).comp' computableInPolyTime_ramseyLRAPosBody

private theorem computableInPolyTime_lraNU :
    ComputableInPolyTime (fun inp : RamseyLinInput => (ramseyLRAPosBody inp).atoms.length)
      encRamseyLinInput encUnary :=
  (ComputableInPolyTime.length_list encLinAtom).comp' computableInPolyTime_lraAtoms

private theorem computableInPolyTime_elimRamseyLRA_phiPrime :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        (ramseyLRAPosBody inp).mapAtomsIdx fun k _ =>
          LinAtom.mkEq (.var (lraQVar inp.numFree (inp.dim + 2 * inp.numBound) k)) (.ofConst 1))
      encRamseyLinInput (encBoolFormula encLinAtom) := by
  let f : (ℕ × ℕ) → ℕ → LinAtom → LinAtom :=
    fun p k _ => LinAtom.mkEq (.var (lraQVar p.1 p.2 k)) (.ofConst 1)
  have h := computableInPolyTime_boolFormula_mapAtomsIdx (f := f)
    computableInPolyTime_lraPhiPrimeAtom computableInPolyTime_lraMDPrime
    computableInPolyTime_ramseyLRAPosBody
  have heq : (fun inp : RamseyLinInput =>
        (ramseyLRAPosBody inp).mapAtomsIdx fun k _ =>
          LinAtom.mkEq (.var (lraQVar inp.numFree (inp.dim + 2 * inp.numBound) k)) (.ofConst 1)) =
      fun inp : RamseyLinInput =>
        (ramseyLRAPosBody inp).mapAtomsIdx (f (inp.numFree, inp.dim + 2 * inp.numBound)) := by
    funext inp
    exact congrArg (fun g => (ramseyLRAPosBody inp).mapAtomsIdx g)
      (funext fun _ => funext fun _ => rfl)
  rw [heq]; exact h

private theorem computableInPolyTime_elimRamseyLRA_qDom :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        BoolFormula.conjList ((List.range (ramseyLRAPosBody inp).atoms.length).map fun k =>
          mkBoolDom (lraQVar inp.numFree (inp.dim + 2 * inp.numBound) k)))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_conjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_lraQDomItem computableInPolyTime_lraMDPrime
      (ComputableInPolyTime.range.comp' computableInPolyTime_lraNU))

private theorem computableInPolyTime_elimRamseyLRA_theta :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        BoolFormula.conjList ((ramseyLRAPosBody inp).atoms.zipIdx.map fun p =>
          lraThetaAtom inp.numFree (inp.dim + 2 * inp.numBound) p.2 p.1))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_conjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_lraThetaItem computableInPolyTime_lraMDPrime
      ((ComputableInPolyTime.zipIdx encLinAtom).comp' computableInPolyTime_lraAtoms))

private theorem computableInPolyTime_elimRamseyLRA_stepNe :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        liaStepNeZero inp.numFree (inp.dim + 2 * inp.numBound))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_disjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_lraStepNeItem computableInPolyTime_lraMDPrime
      (ComputableInPolyTime.range.comp' computableInPolyTime_lraDPrimeU))

private theorem computableInPolyTime_elimRamseyLRA_gammas :
    ComputableInPolyTime (fun inp : RamseyLinInput =>
        BoolFormula.conjList ((ramseyLRAPosBody inp).atoms.zipIdx.map fun p =>
          lraGammaAtom inp.numFree (inp.dim + 2 * inp.numBound) p.2 p.1))
      encRamseyLinInput (encBoolFormula encLinAtom) :=
  (computableInPolyTime_boolFormula_conjList encLinAtom).comp'
    (ComputableInPolyTime.mapWith computableInPolyTime_lraGammaItem computableInPolyTime_lraMDPrime
      ((ComputableInPolyTime.zipIdx encLinAtom).comp' computableInPolyTime_lraAtoms))

private theorem computableInPolyTime_elimRamseyLRA_body :
    ComputableInPolyTime (fun inp : RamseyLinInput => (elimRamseyLRA inp).body)
      encRamseyLinInput (encBoolFormula encLinAtom) := by
  have h := computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLRA_phiPrime
    (computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLRA_qDom
      (computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLRA_theta
        (computableInPolyTime_boolFormula_and computableInPolyTime_elimRamseyLRA_stepNe
          computableInPolyTime_elimRamseyLRA_gammas)))
  have heq : (fun inp : RamseyLinInput => (elimRamseyLRA inp).body) = _ :=
    funext fun _ => rfl
  rw [heq]; exact h

/-- **Theorem `thm:real-main` / `thm:rational-main`** (polynomial-time computability,
`main.tex:1332-1335`, `1693-1699`): `elimRamseyLRA` is computable in polynomial time. -/
theorem computableInPolyTime_elimRamseyLRA :
    ComputableInPolyTime elimRamseyLRA encRamseyLinInput encExLinFormula := by
  have hmU := computableInPolyTime_ramseyLinInput_numFree
  have hnumBoundU : ComputableInPolyTime (fun inp : RamseyLinInput => (elimRamseyLRA inp).numBound)
      encRamseyLinInput encUnary :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encOut := encUnary) 3) computableInPolyTime_lraDPrimeU)
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encOut := encUnary) 5) computableInPolyTime_lraNU))
    |>.of_enc_eq fun _ => rfl
  have hpack := ComputableInPolyTime.prod hmU
    (ComputableInPolyTime.prod hnumBoundU computableInPolyTime_elimRamseyLRA_body)
  exact hpack.of_enc_eq fun _ => rfl

/-! ### Part 2.5: Rational Equivalence (**Theorem `thm:rational-main`**, `main.tex:1693-1739`) -/

private def wrapExistsFrom (base : ℕ) : ℕ → FOFormula LinAtom → FOFormula LinAtom
  | 0, φ => φ
  | k + 1, φ => .ex (base + k) (wrapExistsFrom base k φ)

private theorem eval_wrapExistsFrom {K : Type} [CommRing K] [LinearOrder K]
    (base : ℕ) (k : ℕ) (φ : FOFormula LinAtom) (val : ℕ → K) :
    (wrapExistsFrom base k φ).eval LinAtom.eval val ↔
      ∃ w : Fin k → K, φ.eval LinAtom.eval
        (fun i => if h : base ≤ i ∧ i < base + k then w ⟨i - base, by omega⟩ else val i) := by
  induction k generalizing val with
  | zero =>
    simp only [wrapExistsFrom]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have heq : (fun i => if h : base ≤ i ∧ i < base + 0 then Fin.elim0 ⟨i - base, by omega⟩
          else val i) = val := by
        funext i; split_ifs with h' <;> first | omega | rfl
      rwa [heq]
    · rintro ⟨w, h⟩
      have heq : (fun i => if h : base ≤ i ∧ i < base + 0 then w ⟨i - base, by omega⟩
          else val i) = val := by
        funext i; split_ifs with h' <;> first | omega | rfl
      rwa [heq] at h
  | succ k ih =>
    simp only [wrapExistsFrom,       FOFormula.eval_ex, ih]
    constructor
    · rintro ⟨a, w, hw⟩
      refine ⟨Fin.snoc w a, ?_⟩
      have heq : (fun i => if h : base ≤ i ∧ i < base + (k + 1) then
            Fin.snoc (α := fun _ => K) w a ⟨i - base, by omega⟩ else val i) =
          (fun i => if h : base ≤ i ∧ i < base + k then w ⟨i - base, by omega⟩
            else Function.update val (base + k) a i) := by
        funext i
        split_ifs with h1 h2
        · have hlt : i - base < k := by omega
          simp only [Fin.snoc, hlt, ↓reduceDIte, cast_eq, Fin.castLT]
        · have heq' : i = base + k := by omega
          subst heq'
          simp only [Function.update_self, Fin.snoc,
            dite_eq_right_iff.mpr fun hy => absurd hy (by omega : ¬(base + k - base < k)), cast_eq]
        · omega
        · have hne' : i ≠ base + k := by omega
          rw [Function.update_of_ne hne']
      rwa [heq]
    · rintro ⟨w, hw⟩
      refine ⟨w (Fin.last k), Fin.init w, ?_⟩
      have heq : (fun i => if h : base ≤ i ∧ i < base + k then Fin.init w ⟨i - base, by omega⟩
            else Function.update val (base + k) (w (Fin.last k)) i) =
          (fun i => if h : base ≤ i ∧ i < base + (k + 1) then w ⟨i - base, by omega⟩
            else val i) := by
        funext i
        split_ifs with h1 h2
        · rfl
        · omega
        · have heq' : i = base + k := by omega
          subst heq'
          rw [Function.update_self]
          congr 1; ext; simp
        · have hne' : i ≠ base + k := by omega
          rw [Function.update_of_ne hne']
      rwa [heq]

/-- An existential linear formula is satisfied at a rational parameter vector `z` over `ℝ` if and
only if it is satisfied at `z` over `ℚ` (from `elementary_equiv_real_rat`). -/
theorem exLinFormula_sat_real_iff_rat (ψ : ExLinFormula) (z : Fin ψ.numFree → ℚ) :
    ψ.Sat ℝ (fun i => (z i : ℝ)) ↔ ψ.Sat ℚ z := by
  let fo : FOFormula LinAtom := wrapExistsFrom ψ.numFree ψ.numBound (.qf ψ.body)
  let valQ : ℕ → ℚ := fun i => if h : i < ψ.numFree then z ⟨i, h⟩ else 0
  have hval_cast : (fun i => (valQ i : ℝ)) =
      fun i => if h : i < ψ.numFree then (z ⟨i, h⟩ : ℝ) else 0 := by
    funext i; dsimp only [valQ]; split_ifs <;> simp
  have hsat_iff : ∀ {K : Type} [CommRing K] [LinearOrder K] (zK : Fin ψ.numFree → K),
      ψ.Sat K zK ↔
        fo.eval LinAtom.eval (fun i => if h : i < ψ.numFree then zK ⟨i, h⟩ else 0) := by
    intro K _ _ zK
    simp only [ExLinFormula.sat_iff, fo, eval_wrapExistsFrom, FOFormula.eval_qf,       ]
    refine exists_congr fun w => ?_
    have heq : extend2 zK w = fun i =>
        if h : ψ.numFree ≤ i ∧ i < ψ.numFree + ψ.numBound then
          w ⟨i - ψ.numFree, by omega⟩
        else if h' : i < ψ.numFree then zK ⟨i, h'⟩ else 0 := by
      funext i
      by_cases h1 : i < ψ.numFree
      · have hn : ¬(ψ.numFree ≤ i ∧ i < ψ.numFree + ψ.numBound) := by omega
        simp [h1, hn]
      · by_cases h2 : i < ψ.numFree + ψ.numBound
        · have hy : ψ.numFree ≤ i ∧ i < ψ.numFree + ψ.numBound := by omega
          simp [extend2_of_right zK w (i := i) (by omega) (by omega), hy]
        · have hn : ¬(ψ.numFree ≤ i ∧ i < ψ.numFree + ψ.numBound) := by omega
          simp [extend2_ge zK w (i := i) (by omega), hn, h1]
    rw [heq]
  rw [hsat_iff (K := ℝ) (fun i => (z i : ℝ)), hsat_iff (K := ℚ) z, ← hval_cast]
  exact elementary_equiv_real_rat fo valQ

private theorem eval_boolFormula_rat_cast (φ : BoolFormula LinAtom) (val : ℕ → ℚ) :
    φ.eval (LinAtom.eval (fun i => (val i : ℝ))) ↔ φ.eval (LinAtom.eval val) := by
  induction φ with
  | atom a =>
    cases a with
    | lt e =>
      have hmap := LinExpr.map_eval (Rat.castHom ℝ) val e
      simp only [Rat.coe_castHom, Function.comp_def] at hmap
      simp only [BoolFormula.eval_atom,         LinAtom.eval_lt,
          ← hmap]
      exact_mod_cast Iff.rfl
    | eq e =>
      have hmap := LinExpr.map_eval (Rat.castHom ℝ) val e
      simp only [Rat.coe_castHom, Function.comp_def] at hmap
      simp only [BoolFormula.eval_atom,           LinAtom.eval_eq, ← hmap]
      exact_mod_cast Iff.rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- **Theorem `thm:rational-main`** (semantic equivalence, `main.tex:1693-1739`):
`elimRamseyLRA inp` is satisfied at `z : Fin inp.numFree → ℚ` iff `inp.Holds ℚ z`. -/
theorem elimRamseyLRA_sat_iff_rat (inp : RamseyLinInput) (z : Fin inp.numFree → ℚ) :
    (elimRamseyLRA inp).Sat ℚ z ↔ inp.Holds ℚ z := by
  constructor
  · exact elimRamseyLRA_sound inp z
  · intro hholds
    have hreal : inp.Holds ℝ (fun i => (z i : ℝ)) := by
      obtain ⟨seq, hinj, hedge⟩ := hholds
      refine ⟨fun l i => (seq l i : ℝ), ?_, fun i j hij => ?_⟩
      · intro i j heq
        apply hinj
        funext l
        exact Rat.cast_injective (congrFun heq l)
      · obtain ⟨w, hw⟩ := hedge hij
        refine ⟨fun r => (w r : ℝ), ?_⟩
        have hcast : extend4 (fun l => (seq i l : ℝ)) (fun l => (seq j l : ℝ))
            (fun l => (z l : ℝ)) (fun r => (w r : ℝ)) =
            fun idx => ((extend4 (seq i) (seq j) z w idx : ℚ) : ℝ) := by
          funext idx
          by_cases h1 : idx < inp.dim
          · simp [h1]
          · by_cases h2 : idx < 2 * inp.dim
            · rw [extend4_of_y _ _ _ _ (by omega) (by omega),
                extend4_of_y _ _ _ _ (by omega) (by omega)]
            · by_cases h3 : idx < 2 * inp.dim + inp.numFree
              · rw [extend4_of_z _ _ _ _ (by omega) (by omega),
                  extend4_of_z _ _ _ _ (by omega) (by omega)]
              · by_cases h4 : idx < 2 * inp.dim + inp.numFree + inp.numBound
                · rw [extend4_of_w _ _ _ _ (by omega) (by omega),
                    extend4_of_w _ _ _ _ (by omega) (by omega)]
                · rw [extend4_ge _ _ _ _ (by omega), extend4_ge _ _ _ _ (by omega), Rat.cast_zero]
        rw [hcast]
        exact (eval_boolFormula_rat_cast inp.body _).mpr hw
    have hsatR : (elimRamseyLRA inp).Sat ℝ (fun i => (z i : ℝ)) :=
      (elimRamseyLRA_sat_iff_real inp _).mpr hreal
    exact (exLinFormula_sat_real_iff_rat (elimRamseyLRA inp) z).mp hsatR

/-! ### Part 3: Main Theorems (**Theorem `thm:real-main`** and **Theorem `thm:rational-main`**) -/

/-- **Theorem `thm:real-main`** (`main.tex:1332-1335`):
Given an existential LRA formula `φ(x, y, z)`, `elimRamseyLRA` constructs in polynomial time an
existential LRA formula of linear size equivalent to `∃^ram x, y : φ(x, y, z)` over `ℝ`. -/
theorem thm_real_main :
    ∃ (f : RamseyLinInput → ExLinFormula) (C C₀ : ℕ),
      ComputableInPolyTime f encRamseyLinInput encExLinFormula ∧
      (∀ inp : RamseyLinInput, (f inp).numFree = inp.numFree) ∧
      (∀ inp : RamseyLinInput, (f inp).size ≤ C * inp.size + C₀) ∧
      (∀ (inp : RamseyLinInput) (z : Fin inp.numFree → ℝ)
          (hfree : (f inp).numFree = inp.numFree),
        (f inp).Sat ℝ (fun i => z ⟨i.val, hfree ▸ i.isLt⟩) ↔ inp.Holds ℝ z) :=
  ⟨elimRamseyLRA, 60000, 6000, computableInPolyTime_elimRamseyLRA,
    fun _ => rfl, size_elimRamseyLRA_le, fun inp z _ => elimRamseyLRA_sat_iff_real inp z⟩

/-- **Theorem `thm:rational-main`** (`main.tex:1693-1699`):
Given an existential formula `φ(x, y, z)` over `⟨ℚ; +, <, 1, 0⟩`, `elimRamseyLRA` constructs in
polynomial time an existential formula of linear size equivalent to `∃^ram x, y : φ(x, y, z)` over
`ℚ`. -/
theorem thm_rational_main :
    ∃ (f : RamseyLinInput → ExLinFormula) (C C₀ : ℕ),
      ComputableInPolyTime f encRamseyLinInput encExLinFormula ∧
      (∀ inp : RamseyLinInput, (f inp).numFree = inp.numFree) ∧
      (∀ inp : RamseyLinInput, (f inp).size ≤ C * inp.size + C₀) ∧
      (∀ (inp : RamseyLinInput) (z : Fin inp.numFree → ℚ)
          (hfree : (f inp).numFree = inp.numFree),
        (f inp).Sat ℚ (fun i => z ⟨i.val, hfree ▸ i.isLt⟩) ↔ inp.Holds ℚ z) :=
  ⟨elimRamseyLRA, 60000, 6000, computableInPolyTime_elimRamseyLRA,
    fun _ => rfl, size_elimRamseyLRA_le, fun inp z _ => elimRamseyLRA_sat_iff_rat inp z⟩

end Papers.arxiv_2311_04031
