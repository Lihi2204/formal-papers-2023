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

public import Papers.arxiv_2311_04031.QE.RealQE
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantifier Elimination for Presburger Arithmetic (`prop:qe-presburger`)

This module proves quantifier elimination for first-order Presburger arithmetic over
`⟨ℤ; +, <, 0, 1, (≡_e)_{e > 0}⟩` (`main.tex:734-736`, Proposition `prop:qe-presburger`) via
Cooper's algorithm: negation elimination into positive `<`/`∣` formulas, `v`-simplification to
unit coefficients (`main.tex:947-956`), and finite `-∞` / lower-bound test-point disjunctions.

## Main definitions

* `PresburgerQE.toPosMod`: converts any `BoolFormula LIAModAtom` into an equivalent positive
  Boolean combination of `.lt` and `.dvd` atoms.
* `PresburgerQE.simplifyVar`: `v`-simplification scaling all `v`-coefficients to `±1`
  (`main.tex:947-956`, reused in `QE/RamseyExistsLIA.lean`).
* `PresburgerQE.elimQuantifiers`: full Cooper quantifier elimination for `FOFormula LIAModAtom`.

## Main results

* `PresburgerQE.simplifyVar_spec`: correctness of `v`-simplification (`main.tex:955-956`).
* `qe_presburger`: Proposition `prop:qe-presburger` (`main.tex:734-736`).
-/

public section

namespace Papers.arxiv_2311_04031

namespace PresburgerQE

/-- Integer specialization of `RealQE.eval_eq_coeff_mul_add_removeVar`. -/
theorem eval_eq_coeff_mul_add_removeVar_int (val : ℕ → ℤ) (v : ℕ) (e : LinExpr) :
    e.eval val = e.coeff v * val v + (RealQE.removeVar v e).eval val := by
  simpa only [Int.cast_id] using RealQE.eval_eq_coeff_mul_add_removeVar val v e

/-- Substitute a linear expression `t` for variable `v` in `e : LinExpr`. -/
@[expose] def substVar (v : ℕ) (t : LinExpr) (e : LinExpr) : LinExpr :=
  (t.smul (e.coeff v)).add (RealQE.removeVar v e)

/-- Evaluation of `substVar`. -/
theorem eval_substVar (val : ℕ → ℤ) (v : ℕ) (t e : LinExpr) :
    (substVar v t e).eval val = e.eval (Function.update val v (t.eval val)) := by
  simp only [substVar, LinExpr.eval_add, LinExpr.eval_smul, Int.cast_id]
  rw [eval_eq_coeff_mul_add_removeVar_int _ v e, Function.update_self,
    RealQE.eval_removeVar_update]

/-- Substitute `t` for variable `v` in a `LIAModAtom`. -/
@[expose] def substAtom (v : ℕ) (t : LinExpr) : LIAModAtom → LIAModAtom
  | .lt e => .lt (substVar v t e)
  | .eq e => .eq (substVar v t e)
  | .dvd m e => .dvd m (substVar v t e)

/-- Evaluation of `substAtom`. -/
theorem eval_substAtom (val : ℕ → ℤ) (v : ℕ) (t : LinExpr) (a : LIAModAtom) :
    (substAtom v t a).eval val ↔ a.eval (Function.update val v (t.eval val)) := by
  cases a <;> simp [substAtom, eval_substVar]

/-- Convert a `BoolFormula LIAModAtom` to a positive Boolean combination of `.lt` and `.dvd`
atoms (no `.not`, no `.eq`). -/
def toPosMod : Bool → BoolFormula LIAModAtom → BoolFormula LIAModAtom
  | true, .atom (.lt e) => .atom (.lt e)
  | false, .atom (.lt e) => .atom (.lt (e.neg.sub (.ofConst 1)))
  | true, .atom (.eq e) =>
    .and (.atom (.lt (e.sub (.ofConst 1)))) (.atom (.lt (e.neg.sub (.ofConst 1))))
  | false, .atom (.eq e) => .or (.atom (.lt e)) (.atom (.lt e.neg))
  | true, .atom (.dvd m e) => .atom (.dvd m e)
  | false, .atom (.dvd m e) =>
    BoolFormula.disjList ((List.range m).map fun k =>
      .atom (.dvd m (e.sub (.ofConst (k + 1 : ℕ)))))
  | true, .tt => .tt
  | false, .tt => .ff
  | true, .ff => .ff
  | false, .ff => .tt
  | pol, .not φ => toPosMod (!pol) φ
  | true, .and φ ψ => .and (toPosMod true φ) (toPosMod true ψ)
  | false, .and φ ψ => .or (toPosMod false φ) (toPosMod false ψ)
  | true, .or φ ψ => .or (toPosMod true φ) (toPosMod true ψ)
  | false, .or φ ψ => .and (toPosMod false φ) (toPosMod false ψ)

/-- Predicate: a formula is positive and contains only `.lt` and `.dvd` atoms (no `.eq`). -/
@[expose] def IsPosLtDvd : BoolFormula LIAModAtom → Prop
  | .atom (.lt _) => True
  | .atom (.eq _) => False
  | .atom (.dvd _ _) => True
  | .tt => True
  | .ff => True
  | .not _ => False
  | .and φ ψ => IsPosLtDvd φ ∧ IsPosLtDvd ψ
  | .or φ ψ => IsPosLtDvd φ ∧ IsPosLtDvd ψ

private theorem isPosLtDvd_disjList {l : List (BoolFormula LIAModAtom)}
    (h : ∀ φ ∈ l, IsPosLtDvd φ) : IsPosLtDvd (BoolFormula.disjList l) := by
  induction l with
  | nil => trivial
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (by simp)
    | cons ψ rest' =>
      exact ⟨h φ (by simp), ih fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)⟩

/-- `toPosMod` always yields an `IsPosLtDvd` formula. -/
theorem isPosLtDvd_toPosMod (pol : Bool) (φ : BoolFormula LIAModAtom) :
    IsPosLtDvd (toPosMod pol φ) := by
  induction φ generalizing pol with
  | atom a =>
    cases pol <;> cases a with
    | lt _ => trivial
    | eq _ => exact ⟨trivial, trivial⟩
    | dvd m e =>
      first
      | trivial
      | (apply isPosLtDvd_disjList
         intro χ hχ
         obtain ⟨k, _, rfl⟩ := List.mem_map.mp hχ
         trivial)
  | tt => cases pol <;> trivial
  | ff => cases pol <;> trivial
  | not φ ih => simpa [toPosMod] using ih (!pol)
  | and φ ψ ih₁ ih₂ => cases pol <;> exact ⟨ih₁ _, ih₂ _⟩
  | or φ ψ ih₁ ih₂ => cases pol <;> exact ⟨ih₁ _, ih₂ _⟩

/-- Semantics of `toPosMod` over `ℤ`. -/
theorem eval_toPosMod (val : ℕ → ℤ) (pol : Bool) (φ : BoolFormula LIAModAtom) :
    (toPosMod pol φ).eval (LIAModAtom.eval val) ↔
      if pol then φ.eval (LIAModAtom.eval val) else ¬ φ.eval (LIAModAtom.eval val) := by
  induction φ generalizing pol with
  | atom a =>
    cases pol
    · cases a with
      | lt e =>
        simp only [toPosMod, BoolFormula.eval_atom,           LIAModAtom.eval_lt,
            LinExpr.eval_sub,
          LinExpr.eval_neg, LinExpr.eval_ofConst, Int.cast_id, Bool.false_eq_true, ↓reduceIte]
        omega
      | eq e =>
        simp only [toPosMod, BoolFormula.eval_atom,           BoolFormula.eval_or,
          LIAModAtom.eval_lt,
            LIAModAtom.eval_eq, LinExpr.eval_neg,
          Bool.false_eq_true, ↓reduceIte]
        omega
      | dvd m e =>
        simp only [toPosMod, BoolFormula.eval_disjList, List.mem_map, List.mem_range,
          BoolFormula.eval_atom,               LIAModAtom.eval_dvd, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, hdvd⟩ hdiv
          simp only [BoolFormula.eval_atom,               LIAModAtom.eval_dvd, LinExpr.eval_sub,
            LinExpr.eval_ofConst,
            Int.cast_id] at hdvd
          have hsub : ((m + 1 : ℕ) : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by
            have := dvd_sub hdiv hdvd
            simpa using this
          have hle : m + 1 ≤ k + 1 := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hsub)
          omega
        · intro hndiv
          set r : ℤ := e.eval val % ((m + 1 : ℕ) : ℤ)
          have hmpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
          have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hmpos.ne'
          have hr_lt : r < ((m + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hmpos
          have hr_ne : r ≠ 0 := fun h0 => hndiv (Int.dvd_of_emod_eq_zero h0)
          have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg hr_ne.symm
          refine ⟨_, ⟨(r - 1).toNat, by omega, rfl⟩, ?_⟩
          simp only [BoolFormula.eval_atom,               LIAModAtom.eval_dvd, LinExpr.eval_sub,
            LinExpr.eval_ofConst,
            Int.cast_id]
          have hr_eq : (((r - 1).toNat + 1 : ℕ) : ℤ) = r := by omega
          rw [hr_eq]
          exact ⟨e.eval val / ((m + 1 : ℕ) : ℤ), by
            have hdm := Int.emod_add_mul_ediv (e.eval val) ((m + 1 : ℕ) : ℤ)
            linarith⟩
    · cases a with
      | lt e => rfl
      | eq e =>
        simp only [toPosMod, BoolFormula.eval_atom,           BoolFormula.eval_and,
          LIAModAtom.eval_lt,
            LIAModAtom.eval_eq, LinExpr.eval_sub,
          LinExpr.eval_neg, LinExpr.eval_ofConst, Int.cast_id, ↓reduceIte]
        omega
      | dvd m e => rfl
  | tt => cases pol <;> simp [toPosMod]
  | ff => cases pol <;> simp [toPosMod]
  | not φ ih => cases pol <;> simp [toPosMod, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [toPosMod,       BoolFormula.eval_and, BoolFormula.eval_or, ih₁ false, ih₂ false,
        Bool.false_eq_true, ↓reduceIte]
      tauto
    · simp only [toPosMod,       BoolFormula.eval_and, ih₁ true, ih₂ true,
        ↓reduceIte]
  | or φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [toPosMod,       BoolFormula.eval_and, BoolFormula.eval_or, ih₁ false, ih₂ false,
        Bool.false_eq_true, ↓reduceIte]
      tauto
    · simp only [toPosMod,       BoolFormula.eval_or, ih₁ true, ih₂ true,
        ↓reduceIte]

/-- Coefficient of variable `v` in a `LIAModAtom`. -/
@[expose] def atomCoeff (v : ℕ) : LIAModAtom → ℤ
  | .lt e => e.coeff v
  | .eq e => e.coeff v
  | .dvd _ e => e.coeff v

/-- Least common multiple of all nonzero coefficients of variable `v` in `φ` (at least `1`). -/
def varCoeffLCM (v : ℕ) (φ : BoolFormula LIAModAtom) : ℕ :=
  φ.atoms.foldl (fun acc a =>
    let c := (atomCoeff v a).natAbs
    if c = 0 then acc else Nat.lcm acc c) 1

private theorem varCoeffLCM_foldl_pos (v : ℕ) (l : List LIAModAtom) (init : ℕ) (hinit : 0 < init) :
    0 < l.foldl (fun acc a =>
      let c := (atomCoeff v a).natAbs
      if c = 0 then acc else Nat.lcm acc c) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs with hc
    · exact hinit
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hinit.ne' hc)

/-- `varCoeffLCM v φ` is always positive. -/
theorem varCoeffLCM_pos (v : ℕ) (φ : BoolFormula LIAModAtom) : 0 < varCoeffLCM v φ :=
  varCoeffLCM_foldl_pos v φ.atoms 1 (by omega)

private theorem dvd_varCoeffLCM_foldl (v : ℕ) (l : List LIAModAtom) (init : ℕ) :
    init ∣ l.foldl (fun acc a =>
      let c := (atomCoeff v a).natAbs
      if c = 0 then acc else Nat.lcm acc c) init ∧
    ∀ a ∈ l, (atomCoeff v a).natAbs ≠ 0 →
      (atomCoeff v a).natAbs ∣ l.foldl (fun acc a =>
        let c := (atomCoeff v a).natAbs
        if c = 0 then acc else Nat.lcm acc c) init := by
  induction l generalizing init with
  | nil => exact ⟨dvd_refl _, fun _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hc : (atomCoeff v a).natAbs = 0
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih init
      refine ⟨h1, fun b hb hnz => ?_⟩
      rcases hb with rfl | hb'
      · exact absurd hc hnz
      · exact h2 b hb' hnz
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (Nat.lcm init (atomCoeff v a).natAbs)
      refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, fun b hb hnz => ?_⟩
      rcases hb with rfl | hb'
      · exact dvd_trans (Nat.dvd_lcm_right _ _) h1
      · exact h2 b hb' hnz

/-- Every atom's nonzero `v`-coefficient divides `varCoeffLCM v φ`. -/
theorem coeff_dvd_varCoeffLCM (v : ℕ) (φ : BoolFormula LIAModAtom) (a : LIAModAtom)
    (ha : a ∈ φ.atoms) (hnz : (atomCoeff v a).natAbs ≠ 0) :
    (atomCoeff v a).natAbs ∣ varCoeffLCM v φ :=
  (dvd_varCoeffLCM_foldl v φ.atoms 1).2 a ha hnz

/-- Simplify a `LinExpr` with respect to variable `v` and scaling factor `N > 0`. -/
def simplifyExpr (v : ℕ) (N : ℕ) (e : LinExpr) : LinExpr :=
  let c := e.coeff v
  let r := RealQE.removeVar v e
  if c > 0 then (LinExpr.var v).add (r.smul (N / c.natAbs : ℕ))
  else if c < 0 then (LinExpr.single (-1) v).add (r.smul (N / c.natAbs : ℕ))
  else r

/-- Scale factor `k = N / |c|` (or `1` when `c = 0`) associated with `simplifyExpr`. -/
def simplifyScale (v : ℕ) (N : ℕ) (e : LinExpr) : ℕ :=
  let c := e.coeff v
  if c = 0 then 1 else N / c.natAbs

private theorem simplifyExpr_eval (val : ℕ → ℤ) (v : ℕ) {N : ℕ} (hN : 0 < N) (e : LinExpr)
    (hdvd : (e.coeff v).natAbs ≠ 0 → (e.coeff v).natAbs ∣ N) (x : ℤ) :
    0 < simplifyScale v N e ∧
    (simplifyExpr v N e).eval (Function.update val v ((N : ℤ) * x)) =
      (simplifyScale v N e : ℤ) * e.eval (Function.update val v x) := by
  have he := eval_eq_coeff_mul_add_removeVar_int (Function.update val v x) v e
  rw [Function.update_self, RealQE.eval_removeVar_update] at he
  simp only [simplifyExpr, simplifyScale]
  by_cases hpos : e.coeff v > 0
  · have hne0 : e.coeff v ≠ 0 := by omega
    have hnz : (e.coeff v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne0
    have hd : (e.coeff v).natAbs ∣ N := hdvd hnz
    have hkpos : 0 < N / (e.coeff v).natAbs :=
      Nat.div_pos (Nat.le_of_dvd hN hd) (Nat.pos_of_ne_zero hnz)
    have hmulNat : (N / (e.coeff v).natAbs) * (e.coeff v).natAbs = N := Nat.div_mul_cancel hd
    have hcEq : ((e.coeff v).natAbs : ℤ) = e.coeff v := Int.natAbs_of_nonneg (by omega)
    have hmulZ : ((N / (e.coeff v).natAbs : ℕ) : ℤ) * e.coeff v = (N : ℤ) := by
      rw [← hcEq]; exact_mod_cast hmulNat
    simp only [hpos, ↓reduceIte, hne0, LinExpr.eval_add, LinExpr.eval_var, LinExpr.eval_smul,
      Int.cast_id, Function.update_self, RealQE.eval_removeVar_update, he]
    refine ⟨hkpos, ?_⟩
    rw [mul_add, ← mul_assoc, hmulZ]
  · by_cases hneg : e.coeff v < 0
    · have hne0 : e.coeff v ≠ 0 := by omega
      have hnz : (e.coeff v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne0
      have hd : (e.coeff v).natAbs ∣ N := hdvd hnz
      have hkpos : 0 < N / (e.coeff v).natAbs :=
        Nat.div_pos (Nat.le_of_dvd hN hd) (Nat.pos_of_ne_zero hnz)
      have hmulNat : (N / (e.coeff v).natAbs) * (e.coeff v).natAbs = N := Nat.div_mul_cancel hd
      have hcEq : ((e.coeff v).natAbs : ℤ) = -e.coeff v := Int.ofNat_natAbs_of_nonpos (by omega)
      have hmulZ : ((N / (e.coeff v).natAbs : ℕ) : ℤ) * (-e.coeff v) = (N : ℤ) := by
        rw [← hcEq]; exact_mod_cast hmulNat
      simp only [hpos, hneg, ↓reduceIte, hne0, LinExpr.eval_add, LinExpr.eval_single,
        LinExpr.eval_smul, Int.cast_id, Function.update_self, RealQE.eval_removeVar_update, he]
      refine ⟨hkpos, ?_⟩
      have hmulZ' : ((N / (e.coeff v).natAbs : ℕ) : ℤ) * e.coeff v = -(N : ℤ) := by linarith
      calc -1 * ((N : ℤ) * x) +
              ((N / (e.coeff v).natAbs : ℕ) : ℤ) * (RealQE.removeVar v e).eval val
          = (-(N : ℤ)) * x +
              ((N / (e.coeff v).natAbs : ℕ) : ℤ) * (RealQE.removeVar v e).eval val := by ring
        _ = (((N / (e.coeff v).natAbs : ℕ) : ℤ) * e.coeff v) * x +
              ((N / (e.coeff v).natAbs : ℕ) : ℤ) * (RealQE.removeVar v e).eval val := by
            rw [hmulZ']
        _ = ((N / (e.coeff v).natAbs : ℕ) : ℤ) *
              (e.coeff v * x + (RealQE.removeVar v e).eval val) := by ring
    · have hzero : e.coeff v = 0 := by omega
      simp only [hzero, lt_irrefl, ↓reduceIte, RealQE.eval_removeVar_update, he, zero_mul,
        zero_add, Nat.cast_one, one_mul]
      exact ⟨by omega, trivial⟩

/-- Simplify a single `LIAModAtom` with respect to variable `v` and scaling factor `N > 0`. -/
def simplifyAtom (v : ℕ) (N : ℕ) : LIAModAtom → LIAModAtom
  | .lt e => .lt (simplifyExpr v N e)
  | .eq e => .eq (simplifyExpr v N e)
  | .dvd m e => .dvd (simplifyScale v N e * (m + 1) - 1) (simplifyExpr v N e)

/-- `v`-simplification `(ψ, N)` of a `BoolFormula LIAModAtom` (`main.tex:947-956`):
`ψ = φ.map (simplifyAtom v N) ∧ (N ∣ x_v)` with `N = varCoeffLCM v φ > 0`. -/
def simplifyVar (v : ℕ) (φ : BoolFormula LIAModAtom) : BoolFormula LIAModAtom × ℕ :=
  let N := varCoeffLCM v φ
  (.and (φ.map (simplifyAtom v N)) (.atom (.dvd (N - 1) (.var v))), N)

/-- Every atom in `simplifyAtom v N a` has `v`-coefficient in `{-1, 0, 1}`. -/
theorem coeff_simplifyAtom (v : ℕ) (N : ℕ) (a : LIAModAtom) :
    atomCoeff v (simplifyAtom v N a) = 1 ∨
    atomCoeff v (simplifyAtom v N a) = -1 ∨
    atomCoeff v (simplifyAtom v N a) = 0 := by
  have hrm : ∀ e : LinExpr, (RealQE.removeVar v e).coeff v = 0 := fun e => by
    simp only [RealQE.removeVar_terms, LinExpr.coeff_eq_sum_filter]
    have hfilt : (e.terms.filter fun p => p.2 != v).filter (fun p => p.2 == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
      simp [hp.2]
    rw [hfilt]; rfl
  have hsmul : ∀ (k : ℤ) (e : LinExpr), (e.smul k).coeff v = k * e.coeff v := fun k e => by
    simp only [LinExpr.smul_terms, LinExpr.coeff_eq_sum_filter]
    induction e.terms with
    | nil => simp
    | cons p rest ih =>
      by_cases hp : (p.2 == v) = true
      · simp only [List.map_cons, List.filter_cons, hp, ↓reduceIte, List.sum_cons, ih, mul_add]
      · have hpf : (p.2 == v) = false := Bool.eq_false_iff.mpr hp
        simp only [List.map_cons, List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]
  have hadd : ∀ e₁ e₂ : LinExpr, (e₁.add e₂).coeff v = e₁.coeff v + e₂.coeff v := fun e₁ e₂ => by
    simp [LinExpr.coeff_eq_sum_filter, List.filter_append, List.map_append, List.sum_append]
  have hvar : (LinExpr.var v).coeff v = 1 := by simp [LinExpr.coeff_eq_sum_filter]
  have hneg : (LinExpr.single (-1) v).coeff v = -1 := by simp [LinExpr.coeff_eq_sum_filter]
  have hexpr : ∀ e : LinExpr,
      (simplifyExpr v N e).coeff v = 1 ∨
      (simplifyExpr v N e).coeff v = -1 ∨
      (simplifyExpr v N e).coeff v = 0 := fun e => by
    dsimp only [simplifyExpr]
    split_ifs <;> simp [hadd, hsmul, hrm]
  cases a with
  | lt e => exact hexpr e
  | eq e => exact hexpr e
  | dvd _ e => exact hexpr e

/-- Semantic equivalence of `simplifyAtom` at `N * x`. -/
theorem eval_simplifyAtom_mul (val : ℕ → ℤ) (v : ℕ) {N : ℕ} (hN : 0 < N) (a : LIAModAtom)
    (hdvd : (atomCoeff v a).natAbs ≠ 0 → (atomCoeff v a).natAbs ∣ N) (x : ℤ) :
    (simplifyAtom v N a).eval (Function.update val v ((N : ℤ) * x)) ↔
      a.eval (Function.update val v x) := by
  cases a with
  | lt e =>
    obtain ⟨hk, heq⟩ := simplifyExpr_eval val v hN e hdvd x
    have hkZ : (0 : ℤ) < (simplifyScale v N e : ℤ) := by exact_mod_cast hk
    simp only [simplifyAtom, LIAModAtom.eval_lt, heq]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  | eq e =>
    obtain ⟨hk, heq⟩ := simplifyExpr_eval val v hN e hdvd x
    have hkZ : (simplifyScale v N e : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [simplifyAtom, LIAModAtom.eval_eq, heq,
      mul_eq_zero, hkZ, false_or]
  | dvd m e =>
    obtain ⟨hk, heq⟩ := simplifyExpr_eval val v hN e hdvd x
    have hkZ : (simplifyScale v N e : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hmod : (simplifyScale v N e * (m + 1) - 1 + 1 : ℕ) = simplifyScale v N e * (m + 1) := by
      have : 1 ≤ simplifyScale v N e * (m + 1) := Nat.mul_pos hk (by omega)
      omega
    simp only [simplifyAtom, LIAModAtom.eval_dvd, heq, hmod,
      Nat.cast_mul]
    exact mul_dvd_mul_iff_left hkZ

/-- Correctness of `v`-simplification (`main.tex:955-956`):
`(simplifyVar v φ).1` holds at `N * x` iff `φ` holds at `x`, and any satisfying `y` is divisible
by `N`. -/
theorem simplifyVar_spec (val : ℕ → ℤ) (v : ℕ) (φ : BoolFormula LIAModAtom) :
    let (ψ, N) := simplifyVar v φ
    0 < N ∧
    (∀ x : ℤ, ψ.eval (LIAModAtom.eval (Function.update val v ((N : ℤ) * x))) ↔
      φ.eval (LIAModAtom.eval (Function.update val v x))) ∧
    (∀ y : ℤ, ψ.eval (LIAModAtom.eval (Function.update val v y)) → (N : ℤ) ∣ y) := by
  dsimp only [simplifyVar]
  set N := varCoeffLCM v φ
  have hN : 0 < N := varCoeffLCM_pos v φ
  have hN1 : (N - 1 + 1 : ℕ) = N := by omega
  refine ⟨hN, fun x => ?_, fun y hy => ?_⟩
  · simp only [BoolFormula.eval_atom,     BoolFormula.eval_and, BoolFormula.eval_map,
      LIAModAtom.eval_dvd, LinExpr.eval_var,
      Function.update_self, hN1]
    have hdiv : (N : ℤ) ∣ (N : ℤ) * x := dvd_mul_right _ _
    rw [and_iff_left hdiv]
    apply BoolFormula.eval_congr_atoms
    intro a ha
    exact eval_simplifyAtom_mul val v hN a (coeff_dvd_varCoeffLCM v φ a ha) x
  · simp only [BoolFormula.eval_atom,     BoolFormula.eval_and,       LIAModAtom.eval_dvd,
    LinExpr.eval_var, Function.update_self, hN1] at hy
    exact hy.2

private theorem isPosLtDvd_map_simplifyAtom (v N : ℕ) {φ : BoolFormula LIAModAtom}
    (h : IsPosLtDvd φ) : IsPosLtDvd (φ.map (simplifyAtom v N)) := by
  induction φ with
  | atom a =>
    cases a with
    | lt _ => trivial
    | eq _ => exact False.elim h
    | dvd _ _ => trivial
  | tt => trivial
  | ff => trivial
  | not _ => exact False.elim h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `simplifyVar` preserves `IsPosLtDvd`. -/
theorem isPosLtDvd_simplifyVar (v : ℕ) {φ : BoolFormula LIAModAtom} (h : IsPosLtDvd φ) :
    IsPosLtDvd (simplifyVar v φ).1 :=
  ⟨isPosLtDvd_map_simplifyAtom v (varCoeffLCM v φ) h, trivial⟩

private theorem coeff_neg_var (e : LinExpr) (v : ℕ) : e.neg.coeff v = -e.coeff v := by
  simp only [LinExpr.neg_terms, LinExpr.coeff_eq_sum_filter]
  induction e.terms with
  | nil => simp
  | cons p rest ih =>
    by_cases hp : (p.2 == v) = true
    · simp only [List.map_cons, List.filter_cons, hp, ↓reduceIte, List.sum_cons, ih]; ring
    · have hpf : (p.2 == v) = false := Bool.eq_false_iff.mpr hp
      simp only [List.map_cons, List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]

private theorem coeff_sub_ofConst (e : LinExpr) (c : ℤ) (v : ℕ) :
    (e.sub (.ofConst c)).coeff v = e.coeff v := by
  simp [LinExpr.coeff_eq_sum_filter]

private theorem atoms_disjList_mem {α : Type} (l : List (BoolFormula α)) {a : α}
    (ha : a ∈ (BoolFormula.disjList l).atoms) : ∃ φ ∈ l, a ∈ φ.atoms := by
  induction l with
  | nil => simp  at ha
  | cons φ rest ih =>
    cases rest with
    | nil => exact ⟨φ, by simp, ha⟩
    | cons ψ rest' =>
      simp only [        BoolFormula.disjList_cons_cons,           BoolFormula.atoms_or,
            List.mem_append] at ha
      rcases ha with h | h
      · exact ⟨φ, by simp, h⟩
      · obtain ⟨χ, hχ, ha'⟩ := ih h
        exact ⟨χ, by simp [hχ], ha'⟩

/-- `toPosMod` preserves the `v`-simplicity condition on atom coefficients. -/
theorem toPosMod_atoms_simple (v : ℕ) :
    ∀ (pol : Bool) (φ : BoolFormula LIAModAtom),
      (∀ a ∈ φ.atoms, match a with
        | .lt e => e.coeff v = 1 ∨ e.coeff v = -1 ∨ e.coeff v = 0
        | .eq e => e.coeff v = 0
        | .dvd _ _ => True) →
      ∀ a ∈ (toPosMod pol φ).atoms, match a with
        | .lt e => e.coeff v = 1 ∨ e.coeff v = -1 ∨ e.coeff v = 0
        | .eq e => e.coeff v = 0
        | .dvd _ _ => True := by
  intro pol φ
  induction φ generalizing pol with
  | atom a =>
    intro h
    have ha := h a (by simp )
    cases a with
    | lt e =>
      cases pol
      · intro b hb
        simp only [toPosMod, BoolFormula.atoms_atom,             List.mem_singleton] at hb
        subst hb
        dsimp only
        rw [coeff_sub_ofConst, coeff_neg_var]
        rcases ha with h1 | h2 | h3 <;> omega
      · intro b hb
        simp only [toPosMod, BoolFormula.atoms_atom,             List.mem_singleton] at hb
        subst hb; exact ha
    | eq e =>
      cases pol
      · intro b hb
        simp only [toPosMod, BoolFormula.atoms_atom,           BoolFormula.atoms_or,
          List.mem_append, List.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Or.inr (Or.inr ha)
        · exact Or.inr (Or.inr (by rw [coeff_neg_var, ha]; ring))
      · intro b hb
        simp only [toPosMod, BoolFormula.atoms_atom,           BoolFormula.atoms_and,
          List.mem_append, List.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Or.inr (Or.inr (by rw [coeff_sub_ofConst]; exact ha))
        · exact Or.inr (Or.inr (by rw [coeff_sub_ofConst, coeff_neg_var, ha]; ring))
    | dvd m e =>
      cases pol
      · intro b hb
        obtain ⟨ψ, hψ, hb'⟩ := atoms_disjList_mem _ hb
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hψ
        simp only [BoolFormula.atoms_atom,             List.mem_singleton] at hb'
        subst hb'; trivial
      · intro b hb
        simp only [toPosMod, BoolFormula.atoms_atom,             List.mem_singleton] at hb
        subst hb; trivial
  | tt =>
    intro _ b hb; cases pol <;> simp [toPosMod] at hb
  | ff =>
    intro _ b hb; cases pol <;> simp [toPosMod] at hb
  | not φ ih =>
    intro h; simp only [toPosMod]; exact ih (!pol) h
  | and φ ψ ih₁ ih₂ =>
    intro h b hb
    have h1 : ∀ a ∈ φ.atoms, _ := fun a ha => h a (by simp [ha])
    have h2 : ∀ a ∈ ψ.atoms, _ := fun a ha => h a (by simp [ha])
    cases pol <;>
    · simp only [toPosMod,       BoolFormula.atoms_and, BoolFormula.atoms_or,
      List.mem_append] at hb
      exact hb.elim (ih₁ _ h1 b) (ih₂ _ h2 b)
  | or φ ψ ih₁ ih₂ =>
    intro h b hb
    have h1 : ∀ a ∈ φ.atoms, _ := fun a ha => h a (by simp [ha])
    have h2 : ∀ a ∈ ψ.atoms, _ := fun a ha => h a (by simp [ha])
    cases pol <;>
    · simp only [toPosMod,       BoolFormula.atoms_and, BoolFormula.atoms_or,
      List.mem_append] at hb
      exact hb.elim (ih₁ _ h1 b) (ih₂ _ h2 b)

/-- Every atom of `(simplifyVar v φ).1` (for `IsPosLtDvd φ`) has `v`-coefficient in `{-1, 0, 1}`
and is either `.lt` or `.dvd`. -/
theorem simplifyVar_atoms_simple (v : ℕ) {φ : BoolFormula LIAModAtom} (hpos : IsPosLtDvd φ) :
    ∀ a ∈ (simplifyVar v φ).1.atoms, match a with
      | .lt e => e.coeff v = 1 ∨ e.coeff v = -1 ∨ e.coeff v = 0
      | .eq _ => False
      | .dvd _ _ => True := by
  intro a ha
  simp only [simplifyVar, BoolFormula.atoms_atom,     BoolFormula.atoms_and,       List.mem_append,
    List.mem_singleton] at ha
  rcases ha with ha | rfl
  · have hmap : ∀ {χ : BoolFormula LIAModAtom}, IsPosLtDvd χ →
        ∀ b ∈ (χ.map (simplifyAtom v (varCoeffLCM v φ))).atoms, match b with
          | .lt e => e.coeff v = 1 ∨ e.coeff v = -1 ∨ e.coeff v = 0
          | .eq _ => False
          | .dvd _ _ => True := by
      intro χ
      induction χ with
      | atom a₀ =>
        intro hp b hb
        simp only [BoolFormula.map_atom,             BoolFormula.atoms_atom,
          List.mem_singleton] at hb
        subst hb
        have hc := coeff_simplifyAtom v (varCoeffLCM v φ) a₀
        cases a₀ with
        | lt e => simpa [simplifyAtom, atomCoeff] using hc
        | eq _ => exact False.elim hp
        | dvd _ _ => trivial
      | tt => intro _ _ hb; simp  at hb
      | ff => intro _ _ hb; simp  at hb
      | not _ => intro hp; exact False.elim hp
      | and _ _ ih₁ ih₂ =>
        intro ⟨h1, h2⟩ b hb
        simp only [          BoolFormula.map_and,               BoolFormula.atoms_and,
          List.mem_append] at hb
        exact hb.elim (ih₁ h1 b) (ih₂ h2 b)
      | or _ _ ih₁ ih₂ =>
        intro ⟨h1, h2⟩ b hb
        simp only [          BoolFormula.map_or,               BoolFormula.atoms_or,
                List.mem_append] at hb
        exact hb.elim (ih₁ h1 b) (ih₂ h2 b)
    exact hmap hpos a ha
  · trivial

/-- Every atom of `(simplifyVar v φ).1` has `v`-coefficient in `{-1, 0, 1}`. -/
theorem coeff_simplifyVar (v : ℕ) (φ : BoolFormula LIAModAtom) :
    ∀ a ∈ (simplifyVar v φ).1.atoms, atomCoeff v a ∈ ({1, -1, 0} : Set ℤ) := by
  intro a ha
  dsimp only [simplifyVar, BoolFormula.atoms_atom, BoolFormula.atoms_tt, BoolFormula.atoms_ff,
    BoolFormula.atoms_not, BoolFormula.atoms_and, BoolFormula.atoms_or, BoolFormula.atoms_imp] at ha
  rcases List.mem_append.mp ha with h1 | h2
  · have hmap : ∀ ψ : BoolFormula LIAModAtom,
        (ψ.map (simplifyAtom v (varCoeffLCM v φ))).atoms =
        ψ.atoms.map (simplifyAtom v (varCoeffLCM v φ)) := by
      intro ψ; induction ψ with
      | atom _ => rfl
      | tt => rfl
      | ff => rfl
      | not _ ih => exact ih
      | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    rw [hmap, List.mem_map] at h1
    obtain ⟨b, _, rfl⟩ := h1
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using coeff_simplifyAtom v (varCoeffLCM v φ) b
  · simp only [List.mem_singleton] at h2
    subst h2
    simp [atomCoeff, LinExpr.coeff_eq_sum_filter]

/-- Least common multiple of all moduli `m + 1` appearing in `.dvd m e` atoms of `ψ` (at least `1`).
-/
def modLCM (ψ : BoolFormula LIAModAtom) : ℕ :=
  ψ.atoms.foldl (fun acc a =>
    match a with | .dvd m _ => Nat.lcm acc (m + 1) | _ => acc) 1

private theorem modLCM_foldl_pos (l : List LIAModAtom) (init : ℕ) (hinit : 0 < init) :
    0 < l.foldl (fun acc a =>
      match a with | .dvd m _ => Nat.lcm acc (m + 1) | _ => acc) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    cases a with
    | dvd m _ => exact ih _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hinit.ne' (by omega)))
    | _ => exact ih _ hinit

theorem modLCM_pos (ψ : BoolFormula LIAModAtom) : 0 < modLCM ψ :=
  modLCM_foldl_pos ψ.atoms 1 (by omega)

private theorem dvd_modLCM_foldl (l : List LIAModAtom) (init : ℕ) :
    init ∣ l.foldl (fun acc a =>
      match a with | .dvd m _ => Nat.lcm acc (m + 1) | _ => acc) init ∧
    ∀ m e, LIAModAtom.dvd m e ∈ l →
      (m + 1) ∣ l.foldl (fun acc a =>
        match a with | .dvd m _ => Nat.lcm acc (m + 1) | _ => acc) init := by
  induction l generalizing init with
  | nil => exact ⟨dvd_refl _, fun _ _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    cases a with
    | dvd m₀ e₀ =>
      obtain ⟨h1, h2⟩ := ih (Nat.lcm init (m₀ + 1))
      refine ⟨dvd_trans (Nat.dvd_lcm_left _ _) h1, fun m e hmem => ?_⟩
      rcases hmem with heq | hmem'
      · injection heq with hm _
        subst hm
        exact dvd_trans (Nat.dvd_lcm_right _ _) h1
      · exact h2 m e hmem'
    | _ =>
      obtain ⟨h1, h2⟩ := ih init
      exact ⟨h1, fun m e hmem => by
        rcases hmem with heq | hmem'
        · cases heq
        · exact h2 m e hmem'⟩

theorem dvd_modLCM {ψ : BoolFormula LIAModAtom} {m : ℕ} {e : LinExpr}
    (h : LIAModAtom.dvd m e ∈ ψ.atoms) : (m + 1) ∣ modLCM ψ :=
  (dvd_modLCM_foldl ψ.atoms 1).2 m e h

/-- Lower bounds `b` from atoms `-x_v + b < 0` (i.e. `b < x_v`) in a `v`-simple formula. -/
def lowerBounds (v : ℕ) (ψ : BoolFormula LIAModAtom) : List LinExpr :=
  ψ.atoms.filterMap fun a =>
    match a with
    | .lt e => if e.coeff v = -1 then some (RealQE.removeVar v e) else none
    | _ => none

/-- Cooper's `-∞` projection of a `v`-simple positive formula at residue `j`. -/
def minusInf (v : ℕ) (j : ℤ) : BoolFormula LIAModAtom → BoolFormula LIAModAtom
  | .atom (.lt e) =>
    if e.coeff v = 1 then .tt
    else if e.coeff v = -1 then .ff
    else .atom (.lt (RealQE.removeVar v e))
  | .atom (.eq e) => .atom (.eq (substVar v (.ofConst j) e))
  | .atom (.dvd m e) => .atom (.dvd m (substVar v (.ofConst j) e))
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (minusInf v j φ)
  | .and φ ψ => .and (minusInf v j φ) (minusInf v j ψ)
  | .or φ ψ => .or (minusInf v j φ) (minusInf v j ψ)

/-- Cooper's quantifier elimination for a single existential quantifier `∃ x_v` over a
quantifier-free `BoolFormula LIAModAtom`. -/
def elimExistsQF (v : ℕ) (φ : BoolFormula LIAModAtom) : BoolFormula LIAModAtom :=
  let φPos := toPosMod true φ
  let (ψ, _) := simplifyVar v φPos
  let M := modLCM ψ
  let B := lowerBounds v ψ
  .or
    (BoolFormula.disjList ((List.range M).map fun j => minusInf v ((j + 1 : ℕ) : ℤ) ψ))
    (BoolFormula.disjList (B.flatMap fun b =>
      (List.range M).map fun j => ψ.map (substAtom v (b.add (.ofConst ((j + 1 : ℕ) : ℤ))))))

private theorem eval_minusInf_of_small (val : ℕ → ℤ) (v : ℕ) (j : ℤ) {M : ℕ}
    {ψ : BoolFormula LIAModAtom} (hpos : IsPosLtDvd ψ)
    (hcoeff : ∀ a ∈ ψ.atoms, atomCoeff v a ∈ ({1, -1, 0} : Set ℤ))
    (hmod : ∀ m e, LIAModAtom.dvd m e ∈ ψ.atoms → (m + 1) ∣ M)
    {y : ℤ} (hy_mod : (M : ℤ) ∣ y - j)
    (hy_small : ∀ e, LIAModAtom.lt e ∈ ψ.atoms →
      y < -|(RealQE.removeVar v e).eval val|) :
    (minusInf v j ψ).eval (LIAModAtom.eval val) ↔
      ψ.eval (LIAModAtom.eval (Function.update val v y)) := by
  induction ψ with
  | atom a =>
    cases a with
    | lt e =>
      have hc := hcoeff (.lt e) (by simp )
      have hs := hy_small e (by simp )
      have he := eval_eq_coeff_mul_add_removeVar_int (Function.update val v y) v e
      rw [Function.update_self, RealQE.eval_removeVar_update] at he
      simp only [atomCoeff, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with h1 | hm1 | h0
      · simp only [minusInf, h1, ↓reduceIte, BoolFormula.eval_atom, BoolFormula.eval_tt,
          LIAModAtom.eval_lt, he, one_mul,
          true_iff]
        linarith [le_abs_self ((RealQE.removeVar v e).eval val)]
      · simp only [minusInf, hm1, reduceCtorEq, ↓reduceIte, BoolFormula.eval_atom,
        BoolFormula.eval_ff,           LIAModAtom.eval_lt,           he, neg_one_mul, false_iff,
          not_lt]
        linarith [neg_abs_le ((RealQE.removeVar v e).eval val)]
      · have h01 : (0 : ℤ) ≠ 1 := by omega
        have h0m1 : (0 : ℤ) ≠ -1 := by omega
        simp only [minusInf, h0, h01, h0m1, ↓reduceIte, BoolFormula.eval_atom,
            LIAModAtom.eval_lt,           he, zero_mul, zero_add]
    | eq _ => exact False.elim hpos
    | dvd m e =>
      have hm : ((m + 1 : ℕ) : ℤ) ∣ (M : ℤ) :=
        Int.ofNat_dvd.mpr (hmod m e (by simp ))
      have hd : ((m + 1 : ℕ) : ℤ) ∣ y - j := dvd_trans hm hy_mod
      simp only [minusInf, BoolFormula.eval_atom,           LIAModAtom.eval_dvd, eval_substVar,
        LinExpr.eval_ofConst,
        Int.cast_id]
      rw [eval_eq_coeff_mul_add_removeVar_int _ v e, Function.update_self,
        RealQE.eval_removeVar_update]
      rw [eval_eq_coeff_mul_add_removeVar_int _ v e, Function.update_self,
        RealQE.eval_removeVar_update]
      have hdiff : ((m + 1 : ℕ) : ℤ) ∣
          (e.coeff v * y + (RealQE.removeVar v e).eval val) -
          (e.coeff v * j + (RealQE.removeVar v e).eval val) := by
        have : (e.coeff v * y + (RealQE.removeVar v e).eval val) -
            (e.coeff v * j + (RealQE.removeVar v e).eval val) = e.coeff v * (y - j) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right hd _
      exact ⟨fun h => by convert dvd_add h hdiff using 1; ring,
             fun h => by convert dvd_sub h hdiff using 1; ring⟩
  | tt => rfl
  | ff => rfl
  | not _ => exact False.elim hpos
  | and φ₁ φ₂ ih₁ ih₂ =>
    exact and_congr
      (ih₁ hpos.1 (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h]))
        (fun e h => hy_small e (by simp [h])))
      (ih₂ hpos.2 (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h]))
        (fun e h => hy_small e (by simp [h])))
  | or φ₁ φ₂ ih₁ ih₂ =>
    exact or_congr
      (ih₁ hpos.1 (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h]))
        (fun e h => hy_small e (by simp [h])))
      (ih₂ hpos.2 (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h]))
        (fun e h => hy_small e (by simp [h])))

private theorem exists_lowerBound_of_step_drop (val : ℕ → ℤ) (v : ℕ) {M : ℕ}
    {ψ : BoolFormula LIAModAtom} (hpos : IsPosLtDvd ψ)
    (hcoeff : ∀ a ∈ ψ.atoms, atomCoeff v a ∈ ({1, -1, 0} : Set ℤ))
    (hmod : ∀ m e, LIAModAtom.dvd m e ∈ ψ.atoms → (m + 1) ∣ M)
    {y : ℤ}
    (hy : ψ.eval (LIAModAtom.eval (Function.update val v y)))
    (hy' : ¬ ψ.eval (LIAModAtom.eval (Function.update val v (y - M)))) :
    ∃ b ∈ lowerBounds v ψ, b.eval val < y ∧ y ≤ b.eval val + M := by
  induction ψ with
  | atom a =>
    cases a with
    | lt e =>
      have hc := hcoeff (.lt e) (by simp )
      have he1 := eval_eq_coeff_mul_add_removeVar_int (Function.update val v y) v e
      have he2 := eval_eq_coeff_mul_add_removeVar_int (Function.update val v (y - M)) v e
      rw [Function.update_self, RealQE.eval_removeVar_update] at he1 he2
      simp only [BoolFormula.eval_atom,         LIAModAtom.eval_lt,
          he1, he2] at hy hy'
      simp only [atomCoeff, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with h1 | hm1 | h0
      · exfalso; rw [h1] at hy hy'; omega
      · refine ⟨RealQE.removeVar v e, ?_, by rw [hm1] at hy; omega, by rw [hm1] at hy'; omega⟩
        simp [lowerBounds, hm1]
      · exfalso; rw [h0] at hy hy'; omega
    | eq _ => exact False.elim hpos
    | dvd m e =>
      exfalso
      have hm : ((m + 1 : ℕ) : ℤ) ∣ (M : ℤ) :=
        Int.ofNat_dvd.mpr (hmod m e (by simp ))
      have he1 := eval_eq_coeff_mul_add_removeVar_int (Function.update val v y) v e
      have he2 := eval_eq_coeff_mul_add_removeVar_int (Function.update val v (y - M)) v e
      rw [Function.update_self, RealQE.eval_removeVar_update] at he1 he2
      simp only [BoolFormula.eval_atom,           LIAModAtom.eval_dvd, he1, he2] at hy hy'
      apply hy'
      have hsub : e.coeff v * (y - M) + (RealQE.removeVar v e).eval val =
          (e.coeff v * y + (RealQE.removeVar v e).eval val) - e.coeff v * M := by ring
      rw [hsub]
      exact dvd_sub hy (dvd_mul_of_dvd_right hm _)
  | tt => exact False.elim (hy' trivial)
  | ff => exact False.elim hy
  | not _ => exact False.elim hpos
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [      BoolFormula.eval_and] at hy hy'
    by_cases h1 : φ₁.eval (LIAModAtom.eval (Function.update val v (y - M)))
    · have h2 : ¬ φ₂.eval (LIAModAtom.eval (Function.update val v (y - M))) :=
        fun h2 => hy' ⟨h1, h2⟩
      obtain ⟨b, hb, hlt, hle⟩ := ih₂ hpos.2
        (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h])) hy.2 h2
      exact ⟨b, by simp only [lowerBounds,         BoolFormula.atoms_and,
        List.filterMap_append,
        List.mem_append]; exact Or.inr hb, hlt, hle⟩
    · obtain ⟨b, hb, hlt, hle⟩ := ih₁ hpos.1
        (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h])) hy.1 h1
      exact ⟨b, by simp only [lowerBounds,         BoolFormula.atoms_and,
        List.filterMap_append,
        List.mem_append]; exact Or.inl hb, hlt, hle⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [      BoolFormula.eval_or] at hy hy'
    rcases hy with h1 | h2
    · obtain ⟨b, hb, hlt, hle⟩ := ih₁ hpos.1
        (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h])) h1 (fun h => hy' (Or.inl h))
      exact ⟨b, by simp only [lowerBounds,         BoolFormula.atoms_or,
          List.filterMap_append,
        List.mem_append]; exact Or.inl hb, hlt, hle⟩
    · obtain ⟨b, hb, hlt, hle⟩ := ih₂ hpos.2
        (fun a ha => hcoeff a (by simp [ha]))
        (fun m e h => hmod m e (by simp [h])) h2 (fun h => hy' (Or.inr h))
      exact ⟨b, by simp only [lowerBounds,         BoolFormula.atoms_or,
          List.filterMap_append,
        List.mem_append]; exact Or.inr hb, hlt, hle⟩

private theorem list_sum_nonneg (l : List ℤ) (h : ∀ z ∈ l, 0 ≤ z) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons z rest ih =>
    simp only [List.sum_cons]
    linarith [h z (by simp), ih fun w hw => h w (by simp [hw])]

private theorem mem_le_list_sum (l : List ℤ) (h : ∀ z ∈ l, 0 ≤ z) {x : ℤ} (hx : x ∈ l) :
    x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons z rest ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith [list_sum_nonneg rest fun w hw => h w (by simp [hw])]
    · linarith [h z (by simp), ih (fun w hw => h w (by simp [hw])) hx']

/-- Correctness of Cooper's single-variable existential elimination `elimExistsQF`. -/
theorem eval_elimExistsQF_iff (val : ℕ → ℤ) (v : ℕ) (φ : BoolFormula LIAModAtom) :
    (elimExistsQF v φ).eval (LIAModAtom.eval val) ↔
      ∃ x : ℤ, φ.eval (LIAModAtom.eval (Function.update val v x)) := by
  classical
  set φPos := toPosMod true φ
  set ψ := (simplifyVar v φPos).1
  set N := (simplifyVar v φPos).2
  set M := modLCM ψ
  have hM : 0 < M := modLCM_pos ψ
  have hposPos : IsPosLtDvd φPos := isPosLtDvd_toPosMod true φ
  have hposψ : IsPosLtDvd ψ := isPosLtDvd_simplifyVar v hposPos
  have hcoeffψ := coeff_simplifyVar v φPos
  have hmodψ : ∀ m e, LIAModAtom.dvd m e ∈ ψ.atoms → (m + 1) ∣ M := fun _ _ h => dvd_modLCM h
  obtain ⟨hN, hsimp_iff, hsimp_dvd⟩ := simplifyVar_spec val v φPos
  have hex_equiv : (∃ x : ℤ, φ.eval (LIAModAtom.eval (Function.update val v x))) ↔
      ∃ y : ℤ, ψ.eval (LIAModAtom.eval (Function.update val v y)) := by
    constructor
    · rintro ⟨x, hx⟩
      have hx' : φPos.eval (LIAModAtom.eval (Function.update val v x)) := by
        simpa [φPos] using (eval_toPosMod (Function.update val v x) true φ).mpr hx
      exact ⟨(N : ℤ) * x, (hsimp_iff x).mpr hx'⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsimp_dvd y hy
      have hx' := (hsimp_iff x).mp hy
      exact ⟨x, by simpa [φPos] using (eval_toPosMod (Function.update val v x) true φ).mp hx'⟩
  rw [hex_equiv]
  let vals : List ℤ := ψ.atoms.map fun a => match a with
    | .lt e => |(RealQE.removeVar v e).eval val| | _ => 0
  have hvals_nn : ∀ z ∈ vals, 0 ≤ z := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    cases a <;> simp
  set K : ℤ := vals.sum
  have hK0 : 0 ≤ K := list_sum_nonneg vals hvals_nn
  have hK : ∀ e, LIAModAtom.lt e ∈ ψ.atoms → |(RealQE.removeVar v e).eval val| ≤ K :=
    fun e he => mem_le_list_sum vals hvals_nn (List.mem_map.mpr ⟨.lt e, he, rfl⟩)
  simp only [elimExistsQF,     BoolFormula.eval_or, BoolFormula.eval_disjList,
      List.mem_map,
    List.mem_range, List.mem_flatMap]
  constructor
  · rintro (⟨_, ⟨j, hj, rfl⟩, hminf⟩ | ⟨_, ⟨b, hb, j, hj, rfl⟩, hsub⟩)
    · let q : ℤ := K + (j + 1 : ℕ) + 1
      let y : ℤ := ((j + 1 : ℕ) : ℤ) - q * (M : ℤ)
      refine ⟨y, (eval_minusInf_of_small val v ((j + 1 : ℕ) : ℤ) hposψ hcoeffψ hmodψ ?_ ?_).mp
        hminf⟩
      · exact ⟨-q, by dsimp [y]; ring⟩
      · intro e he
        have heK := hK e he
        have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
        dsimp [y, q]
        nlinarith
    · refine ⟨b.eval val + ((j + 1 : ℕ) : ℤ), ?_⟩
      rw [BoolFormula.eval_map] at hsub
      refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp hsub
      simpa [Function.comp_def, LinExpr.eval_add, LinExpr.eval_ofConst, Int.cast_id] using
        eval_substAtom val v (b.add (.ofConst ((j + 1 : ℕ) : ℤ))) a
  · rintro ⟨y₀, hy₀⟩
    by_cases hall : ∀ k : ℕ, ψ.eval (LIAModAtom.eval (Function.update val v (y₀ - k * M)))
    · left
      let k : ℕ := y₀.natAbs + K.natAbs + 1
      let y : ℤ := y₀ - k * M
      have hy : ψ.eval (LIAModAtom.eval (Function.update val v y)) := hall k
      let r : ℤ := (y - 1) % (M : ℤ)
      have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      have hr0 : 0 ≤ r := Int.emod_nonneg _ hMposZ.ne'
      have hrlt : r < (M : ℤ) := Int.emod_lt_of_pos _ hMposZ
      have hr_toNat_lt : r.toNat < M := by omega
      refine ⟨minusInf v ((r.toNat + 1 : ℕ) : ℤ) ψ, ⟨r.toNat, hr_toNat_lt, rfl⟩, ?_⟩
      refine (eval_minusInf_of_small val v ((r.toNat + 1 : ℕ) : ℤ) hposψ hcoeffψ hmodψ ?_ ?_).mpr
        hy
      · have hr_eq : ((r.toNat + 1 : ℕ) : ℤ) = r + 1 := by omega
        rw [hr_eq]
        refine ⟨(y - 1) / (M : ℤ), ?_⟩
        have hdm := Int.emod_add_mul_ediv (y - 1) (M : ℤ)
        dsimp [r] at hdm ⊢
        linarith
      · intro e he
        have heK := hK e he
        have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
        have hy0_le : y₀ ≤ (y₀.natAbs : ℤ) := Int.le_natAbs
        have hK_le : K ≤ (K.natAbs : ℤ) := Int.le_natAbs
        have hkZ : (k : ℤ) = (y₀.natAbs : ℤ) + (K.natAbs : ℤ) + 1 := by simp [k]
        have hkM : (k : ℤ) ≤ (k : ℤ) * (M : ℤ) := by nlinarith
        dsimp [y]
        linarith
    · right
      push Not at hall
      let k₀ := Nat.find hall
      have hk₀_fail : ¬ ψ.eval (LIAModAtom.eval (Function.update val v (y₀ - k₀ * M))) :=
        Nat.find_spec hall
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        rw [hk0] at hk₀_fail
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hk₀_fail
        exact hk₀_fail hy₀
      have hk₀_prev : ψ.eval (LIAModAtom.eval
          (Function.update val v (y₀ - ((k₀ - 1 : ℕ) : ℤ) * M))) :=
        by_contra fun hneg => Nat.find_min hall (by omega : k₀ - 1 < k₀) hneg
      set y := y₀ - ((k₀ - 1 : ℕ) : ℤ) * M
      have hy_step : y - M = y₀ - k₀ * M := by
        have hk1 : (((k₀ - 1 : ℕ) : ℤ) + 1) = (k₀ : ℤ) := by omega
        dsimp [y]
        nlinarith
      rw [← hy_step] at hk₀_fail
      obtain ⟨b, hb, hlt, hle⟩ :=
        exists_lowerBound_of_step_drop val v hposψ hcoeffψ hmodψ hk₀_prev hk₀_fail
      let j : ℕ := (y - b.eval val - 1).toNat
      have hj : j < M := by omega
      have hy_eq : b.eval val + ((j + 1 : ℕ) : ℤ) = y := by omega
      refine ⟨_, ⟨b, hb, j, hj, rfl⟩, ?_⟩
      rw [BoolFormula.eval_map]
      refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mpr hk₀_prev
      have hsub := eval_substAtom val v (b.add (.ofConst ((j + 1 : ℕ) : ℤ))) a
      simp only [LinExpr.eval_add, LinExpr.eval_ofConst, Int.cast_id, hy_eq] at hsub
      exact hsub

/-- Full Cooper quantifier elimination for `FOFormula LIAModAtom`. -/
def elimQuantifiers : FOFormula LIAModAtom → BoolFormula LIAModAtom
  | .qf φ => φ
  | .not φ => .not (elimQuantifiers φ)
  | .and φ ψ => .and (elimQuantifiers φ) (elimQuantifiers ψ)
  | .or φ ψ => .or (elimQuantifiers φ) (elimQuantifiers ψ)
  | .ex v φ => elimExistsQF v (elimQuantifiers φ)
  | .all v φ => .not (elimExistsQF v (.not (elimQuantifiers φ)))

/-- Correctness of full Presburger quantifier elimination. -/
theorem eval_elimQuantifiers_iff (val : ℕ → ℤ) (φ : FOFormula LIAModAtom) :
    (elimQuantifiers φ).eval (LIAModAtom.eval val) ↔ φ.eval LIAModAtom.eval val := by
  induction φ generalizing val with
  | qf _ => rfl
  | not φ ih => simp [elimQuantifiers, ih]
  | and φ ψ ih₁ ih₂ => simp [elimQuantifiers, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [elimQuantifiers, ih₁, ih₂]
  | ex v φ ih =>
    simp only [elimQuantifiers,       FOFormula.eval_ex, eval_elimExistsQF_iff, ih]
  | all v φ ih =>
    simp only [elimQuantifiers,       BoolFormula.eval_not,           FOFormula.eval_all,
      eval_elimExistsQF_iff, ih,
      not_exists, not_not]

end PresburgerQE

/-- **Proposition `prop:qe-presburger`** (`main.tex:734-736`): Linear Integer Arithmetic with the
structure `⟨ℤ; +, <, 0, 1, (≡_e)_{e > 0}⟩` admits quantifier elimination. -/
theorem qe_presburger (φ : FOFormula LIAModAtom) :
    ∃ ψ : BoolFormula LIAModAtom, ∀ val : ℕ → ℤ,
      ψ.eval (LIAModAtom.eval val) ↔ φ.eval LIAModAtom.eval val :=
  ⟨PresburgerQE.elimQuantifiers φ, fun val => PresburgerQE.eval_elimQuantifiers_iff val φ⟩

end Papers.arxiv_2311_04031
