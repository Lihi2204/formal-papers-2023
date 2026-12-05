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

public import Papers.arxiv_2311_04031.Applications.MonadicDecompBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04031.LIRA.Decomposition

/-!
# Monadic Decomposability Characterization for LIRA

This module completes the finite-index and Ramsey-clique characterization for two-sorted Linear
Integer Real Arithmetic (`main.tex:1846-1853`; Bergsträßer et al. 2023 Lemma 10), and establishes
the equivalence between syntactic monadic LIRA formulas (`BoolFormula LIRAModAtom`) and unary
first-order LIRA decompositions (`BoolFormula (FOFormula LIRAAtom)`):

* `Papers.arxiv_2311_04031.isMonadicDecomposableLIRA_iff`
* `Papers.arxiv_2311_04031.isMonadicDecomposableLIRA_iff_unaryFO`
* `Papers.arxiv_2311_04031.not_isMonadicDecomposableLIRA_iff`
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Part 1: Separated Decomposition and Term-Scaling Helpers -/

private def splitDecomp : Bool → BoolFormula DecompAtom →
    List (BoolFormula LinAtom × BoolFormula LinAtom)
  | true, .atom (.lia a) => [(.atom a, .tt)]
  | false, .atom (.lia a) => [(.not (.atom a), .tt)]
  | true, .atom (.lra a) => [(.tt, .atom a)]
  | false, .atom (.lra a) => [(.tt, .not (.atom a))]
  | true, .tt => [(.tt, .tt)]
  | false, .tt => []
  | true, .ff => []
  | false, .ff => [(.tt, .tt)]
  | pol, .not φ => splitDecomp (!pol) φ
  | true, .or φ ψ => splitDecomp true φ ++ splitDecomp true ψ
  | false, .and φ ψ => splitDecomp false φ ++ splitDecomp false ψ
  | true, .and φ ψ => (splitDecomp true φ).flatMap fun p =>
      (splitDecomp true ψ).map fun q => (.and p.1 q.1, .and p.2 q.2)
  | false, .or φ ψ => (splitDecomp false φ).flatMap fun p =>
      (splitDecomp false ψ).map fun q => (.and p.1 q.1, .and p.2 q.2)

private theorem eval_splitDecomp {valI : ℕ → ℤ} {valR : ℕ → ℝ} (pol : Bool)
    (φ : BoolFormula DecompAtom) :
    (∃ p ∈ splitDecomp pol φ, p.1.eval (LinAtom.eval valI) ∧ p.2.eval (LinAtom.eval valR)) ↔
      (if pol then φ.eval (DecompAtom.eval valI valR)
        else ¬φ.eval (DecompAtom.eval valI valR)) := by
  induction φ generalizing pol with
  | atom a =>
    cases a <;> cases pol <;> simp [splitDecomp]
  | tt => cases pol <;> simp [splitDecomp]
  | ff => cases pol <;> simp [splitDecomp]
  | not φ ih =>
    cases pol <;> simp [splitDecomp, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [splitDecomp, List.mem_append, Bool.false_eq_true, ↓reduceIte,
        BoolFormula.eval_and,         not_and_or]
      constructor
      · rintro ⟨p, hp | hp, h1, h2⟩
        · exact Or.inl ((ih₁ false).mp ⟨p, hp, h1, h2⟩)
        · exact Or.inr ((ih₂ false).mp ⟨p, hp, h1, h2⟩)
      · rintro (h | h)
        · obtain ⟨p, hp, h1, h2⟩ := (ih₁ false).mpr h
          exact ⟨p, Or.inl hp, h1, h2⟩
        · obtain ⟨p, hp, h1, h2⟩ := (ih₂ false).mpr h
          exact ⟨p, Or.inr hp, h1, h2⟩
    · simp only [splitDecomp, List.mem_flatMap, List.mem_map, ↓reduceIte,       BoolFormula.eval_and
        ]
      constructor
      · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩⟩
        exact ⟨(ih₁ true).mp ⟨p, hp, hp1, hp2⟩, (ih₂ true).mp ⟨q, hq, hq1, hq2⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨p, hp, hp1, hp2⟩ := (ih₁ true).mpr h1
        obtain ⟨q, hq, hq1, hq2⟩ := (ih₂ true).mpr h2
        exact ⟨(.and p.1 q.1, .and p.2 q.2), ⟨p, hp, q, hq, rfl⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩⟩
  | or φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [splitDecomp, List.mem_flatMap, List.mem_map, Bool.false_eq_true, ↓reduceIte,
          BoolFormula.eval_or, not_or]
      constructor
      · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩⟩
        exact ⟨(ih₁ false).mp ⟨p, hp, hp1, hp2⟩, (ih₂ false).mp ⟨q, hq, hq1, hq2⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨p, hp, hp1, hp2⟩ := (ih₁ false).mpr h1
        obtain ⟨q, hq, hq1, hq2⟩ := (ih₂ false).mpr h2
        exact ⟨(.and p.1 q.1, .and p.2 q.2), ⟨p, hp, q, hq, rfl⟩, ⟨hp1, hq1⟩, ⟨hp2, hq2⟩⟩
    · simp only [splitDecomp, List.mem_append, ↓reduceIte,         BoolFormula.eval_or]
      constructor
      · rintro ⟨p, hp | hp, h1, h2⟩
        · exact Or.inl ((ih₁ true).mp ⟨p, hp, h1, h2⟩)
        · exact Or.inr ((ih₂ true).mp ⟨p, hp, h1, h2⟩)
      · rintro (h | h)
        · obtain ⟨p, hp, h1, h2⟩ := (ih₁ true).mpr h
          exact ⟨p, Or.inl hp, h1, h2⟩
        · obtain ⟨p, hp, h1, h2⟩ := (ih₂ true).mpr h
          exact ⟨p, Or.inr hp, h1, h2⟩

private def scaleTermNat : ℕ → LIRATerm → LIRATerm
  | 0, _ => .const 0
  | n + 1, t => .add t (scaleTermNat n t)

private theorem eval_scaleTermNat (n : ℕ) (t : LIRATerm) (val : ℕ → ℝ) :
    (scaleTermNat n t).eval val = (n : ℝ) * t.eval val := by
  induction n with
  | zero => simp [scaleTermNat]
  | succ n ih => simp [scaleTermNat, ih]; ring

private theorem vars_scaleTermNat (n : ℕ) (t : LIRATerm) {u : ℕ}
    (hu : u ∈ (scaleTermNat n t).vars) : u ∈ t.vars := by
  induction n with
  | zero => simp [scaleTermNat] at hu
  | succ n ih =>
    simp only [scaleTermNat, LIRATerm.vars_add,
      List.mem_append] at hu
    rcases hu with h | h
    · exact h
    · exact ih h

private def scaleTermInt (c : ℤ) (t : LIRATerm) : LIRATerm :=
  if c < 0 then .neg (scaleTermNat c.natAbs t) else scaleTermNat c.natAbs t

private theorem eval_scaleTermInt (c : ℤ) (t : LIRATerm) (val : ℕ → ℝ) :
    (scaleTermInt c t).eval val = (c : ℝ) * t.eval val := by
  dsimp only [scaleTermInt]
  split_ifs with hc
  · rw [LIRATerm.eval_neg, eval_scaleTermNat]
    have hnat : ((c.natAbs : ℕ) : ℝ) = -(c : ℝ) := by
      have h : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (le_of_lt hc)
      rw [← Int.cast_natCast, h, Int.cast_neg]
    rw [hnat]; ring
  · rw [eval_scaleTermNat]
    have hnat : ((c.natAbs : ℕ) : ℝ) = (c : ℝ) := by
      have h : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (not_lt.mp hc)
      rw [← Int.cast_natCast, h]
    rw [hnat]

private theorem vars_scaleTermInt (c : ℤ) (t : LIRATerm) {u : ℕ}
    (hu : u ∈ (scaleTermInt c t).vars) : u ∈ t.vars := by
  dsimp only [scaleTermInt] at hu
  split_ifs at hu
  · exact vars_scaleTermNat _ _ hu
  · exact vars_scaleTermNat _ _ hu

private def floorVarTerm (v : ℕ) : LIRATerm := .floor (.var v)

private def fractVarTerm (v : ℕ) : LIRATerm := .add (.var v) (.neg (.floor (.var v)))

private def liaModToLIRAMod (vTarget : ℕ) (qI : ℤ) : LIAModAtom → LIRAModAtom
  | .lt e =>
      .lt (.add (.const (e.const + e.coeff 1 * qI))
        (scaleTermInt (e.coeff 0) (floorVarTerm vTarget))) (.const 0)
  | .eq e =>
      .eq (.add (.const (e.const + e.coeff 1 * qI))
        (scaleTermInt (e.coeff 0) (floorVarTerm vTarget))) (.const 0)
  | .dvd m e =>
      .dvd m (.add (.const (e.const + e.coeff 1 * qI))
        (scaleTermInt (e.coeff 0) (floorVarTerm vTarget)))

private theorem liaModToLIRAMod_isMonadic (vTarget : ℕ) (qI : ℤ) (a : LIAModAtom) :
    (liaModToLIRAMod vTarget qI a).IsMonadic := by
  refine ⟨vTarget, fun u hu => ?_⟩
  cases a <;>
    (simp only [liaModToLIRAMod, LIRAModAtom.vars_lt, LIRAModAtom.vars_eq, LIRAModAtom.vars_dvd,
      LIRATerm.vars_const, LIRATerm.vars_add,         List.nil_append, List.append_nil]
      at hu;
     have h := vars_scaleTermInt _ _ hu;
     simp only [floorVarTerm, LIRATerm.vars_var,        LIRATerm.vars_floor,
       List.mem_singleton] at h;
     exact h)

private theorem eval_liaModToLIRAMod (vTarget : ℕ) (qI : ℤ) (a : LIAModAtom) (val : ℕ → ℝ) :
    (liaModToLIRAMod vTarget qI a).eval val ↔ a.eval (evalTwo ⌊val vTarget⌋ qI) := by
  have heval : ∀ e : LinExpr,
      (LIRATerm.add (.const (e.const + e.coeff 1 * qI))
        (scaleTermInt (e.coeff 0) (floorVarTerm vTarget))).eval val =
        ((e.eval (evalTwo ⌊val vTarget⌋ qI) : ℤ) : ℝ) := by
    intro e
    rw [linExpr_eval_evalTwo]
    simp only [LIRATerm.eval_const, LIRATerm.eval_var, LIRATerm.eval_add,       LIRATerm.eval_floor,
      eval_scaleTermInt, floorVarTerm, Int.cast_id]
    push_cast; ring
  cases a with
  | lt e =>
    simp only [liaModToLIRAMod, LIRAModAtom.eval_lt,       LIAModAtom.eval_lt]
    rw [heval]
    simp
  | eq e =>
    simp only [liaModToLIRAMod, LIRAModAtom.eval_eq,       LIAModAtom.eval_eq]
    rw [heval]
    simp
  | dvd m e =>
    simp only [liaModToLIRAMod, LIRAModAtom.eval_dvd,
      LIAModAtom.eval_dvd]
    rw [heval]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk' : (((m + 1 : ℕ) : ℤ) * k : ℤ) = e.eval (evalTwo ⌊val vTarget⌋ qI) := by
        exact_mod_cast hk
      exact hk'.symm
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      exact_mod_cast hk.symm

private def linRatToLIRAMod (vTarget : ℕ) (qR : ℚ) : LinAtom → LIRAModAtom
  | .lt e =>
      .lt (.add (.const ((qR.den : ℤ) * e.const + e.coeff 1 * qR.num))
          (scaleTermInt ((qR.den : ℤ) * e.coeff 0) (fractVarTerm vTarget)))
        (.const 0)
  | .eq e =>
      .eq (.add (.const ((qR.den : ℤ) * e.const + e.coeff 1 * qR.num))
          (scaleTermInt ((qR.den : ℤ) * e.coeff 0) (fractVarTerm vTarget)))
        (.const 0)

private theorem linRatToLIRAMod_isMonadic (vTarget : ℕ) (qR : ℚ) (a : LinAtom) :
    (linRatToLIRAMod vTarget qR a).IsMonadic := by
  refine ⟨vTarget, fun u hu => ?_⟩
  cases a <;>
    (simp only [linRatToLIRAMod, LIRAModAtom.vars_lt, LIRAModAtom.vars_eq,
      LIRATerm.vars_const, LIRATerm.vars_add,         List.nil_append, List.append_nil]
      at hu;
     have h := vars_scaleTermInt _ _ hu;
     simp only [fractVarTerm, LIRATerm.vars_var, LIRATerm.vars_add,
       LIRATerm.vars_neg, LIRATerm.vars_floor, List.mem_append, List.mem_singleton] at h;
     rcases h with rfl | rfl <;> rfl)

private theorem eval_linRatToLIRAMod (vTarget : ℕ) (qR : ℚ) (a : LinAtom) (val : ℕ → ℝ) :
    (linRatToLIRAMod vTarget qR a).eval val ↔
      a.eval (evalTwo (val vTarget - (⌊val vTarget⌋ : ℝ)) (qR : ℝ)) := by
  have hden_pos : (0 : ℝ) < (qR.den : ℝ) := Nat.cast_pos.mpr qR.pos
  have hden : (qR.den : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hq : (qR : ℝ) = (qR.num : ℝ) / (qR.den : ℝ) := Rat.cast_def qR
  have heval : ∀ e : LinExpr,
      (LIRATerm.add (.const ((qR.den : ℤ) * e.const + e.coeff 1 * qR.num))
        (scaleTermInt ((qR.den : ℤ) * e.coeff 0) (fractVarTerm vTarget))).eval val =
        (qR.den : ℝ) * e.eval (evalTwo (val vTarget - (⌊val vTarget⌋ : ℝ)) (qR : ℝ)) := by
    intro e
    rw [linExpr_eval_evalTwo, hq]
    simp only [LIRATerm.eval_const, LIRATerm.eval_var, LIRATerm.eval_add, LIRATerm.eval_neg,
      LIRATerm.eval_floor, eval_scaleTermInt, fractVarTerm]
    push_cast
    field_simp [hden]
    ring
  cases a with
  | lt e =>
    simp only [linRatToLIRAMod, LIRAModAtom.eval_lt,       LinAtom.eval_lt]
    rw [heval]
    simp only [LIRATerm.eval_const,       Int.cast_zero]
    constructor <;> intro h <;> nlinarith
  | eq e =>
    simp only [linRatToLIRAMod, LIRAModAtom.eval_eq,       LinAtom.eval_eq]
    rw [heval]
    simp only [LIRATerm.eval_const,       Int.cast_zero, mul_eq_zero, hden, false_or]

/-! ### Part 2: Separated Equivalence Pairs and Finite-Index Characterization for LIRA -/

private theorem exists_separated_pairs_lira (φ : QFLIRAFormula) (i : Fin φ.sorts.length) :
    ∃ pairs : List (BoolFormula LIAModAtom × BoolFormula LinAtom),
      ∀ u v : SortDom φ.sorts[i.val],
        ¬equivAtLIRA φ i u v ↔
          ∃ p ∈ pairs,
            p.1.eval (LIAModAtom.eval (evalTwo ⌊u.1⌋ ⌊v.1⌋)) ∧
            p.2.eval (LinAtom.eval (evalTwo (u.1 - (⌊u.1⌋ : ℝ)) (v.1 - (⌊v.1⌋ : ℝ)))) := by
  let δ : ExLIRAFormula :=
    { freeSorts := [φ.sorts[i.val], φ.sorts[i.val]]
      boundSorts := φ.sorts
      body := .not (.iff (φ.body.map (LIRAAtom.rename (coordRen φ.sorts.length i.val 0)))
                         (φ.body.map (LIRAAtom.rename (coordRen φ.sorts.length i.val 1)))) }
  set dec := decomposeLIRA δ
  let rawPairs := splitDecomp true dec.body
  let pairs : List (BoolFormula LIAModAtom × BoolFormula LinAtom) :=
    rawPairs.map fun p =>
      (elimExistsBlockLIA 2 dec.numBoundInt (p.1.map LIAModAtom.ofLinAtom),
       elimExistsBlockLRA 2 dec.numBoundReal p.2)
  refine ⟨pairs, fun u v => ?_⟩
  let z : Fin δ.freeSorts.length → ℝ := fun j => if j.val = 0 then u.1 else v.1
  have hzSorts : RespectsSorts δ.freeSorts z := by
    intro j hj
    fin_cases j
    · simpa [z, δ] using u.2 hj
    · simpa [z, δ] using v.2 hj
  have hδ_iff : ¬equivAtLIRA φ i u v ↔ δ.Sat ℝ z := by
    have hnot : ¬equivAtLIRA φ i u v ↔
        ∃ w : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts w ∧
          ¬(φ.Eval ℝ (Function.update w i u.1) ↔ φ.Eval ℝ (Function.update w i v.1)) := by
      rw [equivAtLIRA_iff]
      push Not
      rfl
    rw [hnot]
    simp only [ExLIRAFormula.sat_iff, hzSorts, true_and]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    simp only [δ,       BoolFormula.eval_not, BoolFormula.eval_iff,
        BoolFormula.eval_map,
      QFLIRAFormula.eval_iff]
    have hfun : ∀ slot : ℕ, slot = 0 ∨ slot = 1 →
        (LIRAAtom.eval (extend2 z w) ∘ LIRAAtom.rename (coordRen φ.sorts.length i.val slot)) =
          LIRAAtom.eval (extendFin (Function.update w i (if slot = 0 then u.1 else v.1))) := by
      intro slot hslot
      have heq2 : extend2 z w =
          fun k => if h : 2 ≤ k ∧ k < 2 + φ.sorts.length then w ⟨k - 2, by omega⟩
            else evalTwo u.1 v.1 k := by
        funext k
        by_cases hk0 : k = 0
        · subst hk0; simp [z, δ]
        · by_cases hk1 : k = 1
          · subst hk1; simp [z, δ]
          · by_cases hkb : k < 2 + φ.sorts.length
            · have h3 : 2 ≤ k ∧ k < 2 + φ.sorts.length := by omega
              rw [extend2_of_right z w (i := k) (by dsimp [δ]; omega) (by dsimp [δ]; omega)]
              simp [δ, h3]
            · have h3 : ¬(2 ≤ k ∧ k < 2 + φ.sorts.length) := by omega
              rw [extend2_ge z w (i := k) (by dsimp [δ]; omega)]
              simp [h3, evalTwo_of_ge _ _ (by omega : 2 ≤ k)]
      funext at'
      simp only [Function.comp_def, LIRAAtom.eval_rename, heq2]
      change at'.eval (((fun k => if h : 2 ≤ k ∧ k < 2 + φ.sorts.length then w ⟨k - 2, by omega⟩
        else evalTwo u.1 v.1 k) ∘ coordRen φ.sorts.length i.val slot)) = _
      rw [eval_coordRen_eq i u.1 v.1 w slot hslot]
    rw [hfun 0 (Or.inl rfl), hfun 1 (Or.inr rfl)]
    simp
  rw [hδ_iff, decomposeLIRA_sat_of_val δ z]
  change (ExDecompFormula.Sat ℝ dec (fun j : Fin dec.numFree => ⌊z j⌋)
      (fun j : Fin dec.numFree => z j - (⌊z j⌋ : ℝ))) ↔ _
  have hzI_eq : ∀ wI : Fin dec.numBoundInt → ℤ,
      extend2 (fun j : Fin dec.numFree => ⌊z j⌋) wI =
        fun k => if h : 2 ≤ k ∧ k < 2 + dec.numBoundInt then wI ⟨k - 2, by omega⟩
          else evalTwo ⌊u.1⌋ ⌊v.1⌋ k := by
    intro wI; funext k
    have hnf : dec.numFree = 2 := rfl
    by_cases hk0 : k = 0
    · subst hk0; rw [extend2_left _ _ (by omega)]; rfl
    · by_cases hk1 : k = 1
      · subst hk1; rw [extend2_left _ _ (by omega)]; rfl
      · by_cases hkb : k < 2 + dec.numBoundInt
        · have h3 : 2 ≤ k ∧ k < 2 + dec.numBoundInt := by omega
          rw [extend2_of_right _ wI (i := k) (by omega) (by omega)]
          simp only [h3]
          exact congrArg wI (Fin.ext (by dsimp; omega))
        · have h3 : ¬(2 ≤ k ∧ k < 2 + dec.numBoundInt) := by omega
          rw [extend2_ge _ wI (i := k) (by omega)]
          simp [h3, evalTwo_of_ge _ _ (by omega : 2 ≤ k)]
  have hzR_eq : ∀ wR : Fin dec.numBoundReal → ℝ,
      extend2 (fun j : Fin dec.numFree => z j - (⌊z j⌋ : ℝ)) wR =
        fun k => if h : 2 ≤ k ∧ k < 2 + dec.numBoundReal then wR ⟨k - 2, by omega⟩
          else evalTwo (u.1 - (⌊u.1⌋ : ℝ)) (v.1 - (⌊v.1⌋ : ℝ)) k := by
    intro wR; funext k
    have hnf : dec.numFree = 2 := rfl
    by_cases hk0 : k = 0
    · subst hk0; rw [extend2_left _ _ (by omega)]; rfl
    · by_cases hk1 : k = 1
      · subst hk1; rw [extend2_left _ _ (by omega)]; rfl
      · by_cases hkb : k < 2 + dec.numBoundReal
        · have h3 : 2 ≤ k ∧ k < 2 + dec.numBoundReal := by omega
          rw [extend2_of_right _ wR (i := k) (by omega) (by omega)]
          simp only [h3]
          exact congrArg wR (Fin.ext (by dsimp; omega))
        · have h3 : ¬(2 ≤ k ∧ k < 2 + dec.numBoundReal) := by omega
          rw [extend2_ge _ wR (i := k) (by omega)]
          simp [h3, evalTwo_of_ge _ _ (by omega : 2 ≤ k)]
  constructor
  · rintro ⟨wI, wR, hbody⟩
    have hsp := (eval_splitDecomp true dec.body).mpr hbody
    obtain ⟨p, hp, hp1, hp2⟩ := hsp
    refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_, ?_⟩
    · rw [eval_elimExistsBlockLIA_iff]
      refine ⟨wI, ?_⟩
      rw [BoolFormula.eval_map]
      have : (LIAModAtom.eval (fun k => if h : 2 ≤ k ∧ k < 2 + dec.numBoundInt then
          wI ⟨k - 2, by omega⟩ else evalTwo ⌊u.1⌋ ⌊v.1⌋ k) ∘ LIAModAtom.ofLinAtom) =
          LinAtom.eval (extend2 (fun j : Fin dec.numFree => ⌊z j⌋) wI) := by
        funext a; simp only [Function.comp_def, LIAModAtom.eval_ofLinAtom, hzI_eq wI]
      rwa [this]
    · rw [eval_elimExistsBlockLRA_iff]
      refine ⟨wR, ?_⟩
      rwa [← hzR_eq wR]
  · rintro ⟨_, hp_mem, h1, h2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp_mem
    rw [eval_elimExistsBlockLIA_iff] at h1
    rw [eval_elimExistsBlockLRA_iff] at h2
    obtain ⟨wI, hwI⟩ := h1
    obtain ⟨wR, hwR⟩ := h2
    refine ⟨wI, wR, (eval_splitDecomp true dec.body).mp ⟨p, hp, ?_, ?_⟩⟩
    · rw [BoolFormula.eval_map] at hwI
      have : (LIAModAtom.eval (fun k => if h : 2 ≤ k ∧ k < 2 + dec.numBoundInt then
          wI ⟨k - 2, by omega⟩ else evalTwo ⌊u.1⌋ ⌊v.1⌋ k) ∘ LIAModAtom.ofLinAtom) =
          LinAtom.eval (extend2 (fun j : Fin dec.numFree => ⌊z j⌋) wI) := by
        funext a; simp only [Function.comp_def, LIAModAtom.eval_ofLinAtom, hzI_eq wI]
      rwa [← this]
    · rwa [hzR_eq wR]

private theorem exists_monadic_class_lira (φ : QFLIRAFormula) (i : Fin φ.sorts.length)
    (q : ℚ) (hq : φ.sorts[i.val] = true → (⌊(q : ℝ)⌋ : ℝ) = (q : ℝ)) :
    ∃ χ : BoolFormula LIRAModAtom,
      (∀ a ∈ χ.atoms, a.IsMonadic) ∧
      ∀ x : Fin φ.sorts.length → ℝ, (hx : RespectsSorts φ.sorts x) →
        (χ.eval (LIRAModAtom.eval (extendFin x)) ↔ equivAtLIRA φ i ⟨x i, hx i⟩ ⟨(q : ℝ), hq⟩) := by
  obtain ⟨pairs, hpairs⟩ := exists_separated_pairs_lira φ i
  let qI : ℤ := ⌊q⌋
  let qR : ℚ := q - (qI : ℚ)
  have hflq : ⌊(q : ℝ)⌋ = qI := by
    rw [Int.floor_eq_iff]
    have hq0 := Int.floor_eq_iff.mp (rfl : ⌊q⌋ = qI)
    exact ⟨by exact_mod_cast hq0.1, by exact_mod_cast hq0.2⟩
  have hfrq : (q : ℝ) - (⌊(q : ℝ)⌋ : ℝ) = (qR : ℝ) := by
    rw [hflq]; simp [qR]
  let χ : BoolFormula LIRAModAtom :=
    .not (BoolFormula.disjList (pairs.map fun p =>
      .and (p.1.map (liaModToLIRAMod i.val qI)) (p.2.map (linRatToLIRAMod i.val qR))))
  have hmap_atoms : ∀ {α β : Type} (f : α → β) (ψ : BoolFormula α),
      ∀ b ∈ (ψ.map f).atoms, ∃ a ∈ ψ.atoms, f a = b := by
    intro α β f ψ
    induction ψ with
    | atom a => intro b hb; simp only [BoolFormula.map_atom,         BoolFormula.atoms_atom,
      List.mem_singleton] at hb; exact ⟨a, by simp, hb.symm⟩
    | tt => intro b hb; simp at hb
    | ff => intro b hb; simp at hb
    | not ψ ih => exact ih
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro b hb
      simp only [        BoolFormula.map_and,           BoolFormula.atoms_and,
            List.mem_append] at hb
      rcases hb with h | h
      · obtain ⟨a, ha, rfl⟩ := ih₁ b h; exact ⟨a, by simp [ha], rfl⟩
      · obtain ⟨a, ha, rfl⟩ := ih₂ b h; exact ⟨a, by simp [ha], rfl⟩
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro b hb
      simp only [        BoolFormula.map_or,             BoolFormula.atoms_or,
        List.mem_append] at hb
      rcases hb with h | h
      · obtain ⟨a, ha, rfl⟩ := ih₁ b h; exact ⟨a, by simp [ha], rfl⟩
      · obtain ⟨a, ha, rfl⟩ := ih₂ b h; exact ⟨a, by simp [ha], rfl⟩
  refine ⟨χ, ?_, fun x hx => ?_⟩
  · intro a ha
    obtain ⟨θ, hθ, haθ⟩ := atoms_disjList_subset _ ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hθ
    simp only [      BoolFormula.atoms_and,         List.mem_append] at haθ
    rcases haθ with h1 | h2
    · obtain ⟨b, _, rfl⟩ := hmap_atoms _ _ a h1
      exact liaModToLIRAMod_isMonadic i.val qI b
    · obtain ⟨b, _, rfl⟩ := hmap_atoms _ _ a h2
      exact linRatToLIRAMod_isMonadic i.val qR b
  · have hiff := hpairs ⟨x i, hx i⟩ ⟨(q : ℝ), hq⟩
    rw [← not_iff_not, hiff]
    simp only [χ,       BoolFormula.eval_not, not_not,
        BoolFormula.eval_disjList, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩
      refine ⟨p, hp, ?_, ?_⟩
      · rw [BoolFormula.eval_map] at h1
        rw [hflq]
        refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp h1
        simp only [Function.comp_def, eval_liaModToLIRAMod, extendFin_of_lt x i.isLt]
      · rw [BoolFormula.eval_map] at h2
        rw [hfrq]
        refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp h2
        simp only [Function.comp_def, eval_linRatToLIRAMod, extendFin_of_lt x i.isLt]
    · rintro ⟨p, hp, h1, h2⟩
      refine ⟨_, ⟨p, hp, rfl⟩, ?_, ?_⟩
      · rw [BoolFormula.eval_map]
        rw [hflq] at h1
        refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mpr h1
        simp only [Function.comp_def, eval_liaModToLIRAMod, extendFin_of_lt x i.isLt]
      · rw [BoolFormula.eval_map]
        rw [hfrq] at h2
        refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mpr h2
        simp only [Function.comp_def, eval_linRatToLIRAMod, extendFin_of_lt x i.isLt]

/-- **Finite-Index Characterization for LIRA** (`main.tex:1851`; Bergsträßer et al. 2023 Lemma 10):
a quantifier-free LIRA formula `φ` is monadically decomposable iff each coordinate equivalence
`~_{φ, x_i}` has finitely many equivalence classes. -/
theorem isMonadicDecomposableLIRA_iff (φ : QFLIRAFormula) :
    IsMonadicDecomposableLIRA φ ↔
      ∀ i : Fin φ.sorts.length, Finite (Quotient (equivAtLIRASetoid φ i)) := by
  classical
  constructor
  · rintro ⟨ψ, hmon, hequiv⟩ i
    let sig : SortDom φ.sorts[i.val] → Fin ψ.atoms.length → Bool := fun a k =>
      decide ((ψ.atoms[k.val]).eval (Function.update (fun _ => (0 : ℝ)) i.val a.1))
    refine finite_quotient_of_fin_sig sig fun a b hsig x hx => ?_
    rw [hequiv _ (respectsSorts_update hx i a), hequiv _ (respectsSorts_update hx i b)]
    refine BoolFormula.eval_congr_atoms fun atom hatom => ?_
    obtain ⟨v, hv⟩ := hmon atom hatom
    by_cases hvi : v = i.val
    · subst hvi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hatom
      have hkf : sig a ⟨k, hk⟩ = sig b ⟨k, hk⟩ := congrFun hsig ⟨k, hk⟩
      simp only [sig, decide_eq_decide] at hkf
      have ha1 : ∀ u ∈ ψ.atoms[k].vars,
          extendFin (Function.update x i a.1) u =
            Function.update (fun _ => (0 : ℝ)) i.val a.1 u := by
        intro u hu
        rw [hv u hu]
        simp
      have hb1 : ∀ u ∈ ψ.atoms[k].vars,
          extendFin (Function.update x i b.1) u =
            Function.update (fun _ => (0 : ℝ)) i.val b.1 u := by
        intro u hu
        rw [hv u hu]
        simp
      exact (liraModAtom_eval_congr_vars ha1).trans
        (hkf.trans (liraModAtom_eval_congr_vars hb1).symm)
    · refine liraModAtom_eval_congr_vars fun u hu => ?_
      rw [hv u hu]
      by_cases hvn : v < φ.sorts.length
      · have hne : (⟨v, hvn⟩ : Fin φ.sorts.length) ≠ i := fun h => hvi (congrArg Fin.val h)
        simp [extendFin_of_lt _ hvn, Function.update_of_ne hne]
      · simp [extendFin_of_ge _ (not_lt.mp hvn)]
  · intro hfin
    have : ∀ i : Fin φ.sorts.length, Finite (Quotient (equivAtLIRASetoid φ i)) := hfin
    let Tuple := ∀ i : Fin φ.sorts.length, Quotient (equivAtLIRASetoid φ i)
    let _instFT : Fintype Tuple := Fintype.ofFinite Tuple
    have hrat_rep : ∀ (i : Fin φ.sorts.length) (c : Quotient (equivAtLIRASetoid φ i)),
        ∃ (q : ℚ) (hq : φ.sorts[i.val] = true → (⌊(q : ℝ)⌋ : ℝ) = (q : ℝ)),
          Quotient.mk (equivAtLIRASetoid φ i) ⟨(q : ℝ), hq⟩ = c := by
      intro i c
      by_cases hs : φ.sorts[i.val] = true
      · have hint : (⌊c.out.1⌋ : ℝ) = c.out.1 := c.out.2 hs
        let q : ℚ := (⌊c.out.1⌋ : ℚ)
        have hqr : (q : ℝ) = c.out.1 := by simp [q, hint]
        have hq : φ.sorts[i.val] = true → (⌊(q : ℝ)⌋ : ℝ) = (q : ℝ) := fun _ => by
          rw [hqr]; exact hint
        refine ⟨q, hq, ?_⟩
        have hsub : (⟨(q : ℝ), hq⟩ : SortDom φ.sorts[i.val]) = c.out := Subtype.ext hqr
        rw [hsub, Quotient.out_eq]
      · have htriv : ∀ r : ℝ, φ.sorts[i.val] = true → (⌊r⌋ : ℝ) = r := fun _ h =>
          absurd h hs
        by_cases hq : ∃ q : ℚ, (q : ℝ) = c.out.1
        · obtain ⟨q, hq⟩ := hq
          refine ⟨q, htriv _, ?_⟩
          have hsub : (⟨(q : ℝ), htriv _⟩ : SortDom φ.sorts[i.val]) = c.out := Subtype.ext hq
          rw [hsub, Quotient.out_eq]
        · push Not at hq
          let sR : Setoid ℝ :=
            { r := fun x y => equivAtLIRA φ i ⟨x, htriv x⟩ ⟨y, htriv y⟩
              iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x hx => (h x hx).symm,
                fun h1 h2 x hx => (h1 x hx).trans (h2 x hx)⟩ }
          have hfinR : Finite (Quotient sR) := by
            let f : Quotient sR → Quotient (equivAtLIRASetoid φ i) :=
              Quotient.lift (fun x => Quotient.mk (equivAtLIRASetoid φ i) ⟨x, htriv x⟩)
                fun _ _ h => Quotient.sound h
            refine Finite.of_injective f ?_
            intro q₁ q₂ h
            induction q₁ using Quotient.inductionOn with
            | h x =>
              induction q₂ using Quotient.inductionOn with
              | h y =>
                have hxy : equivAtLIRA φ i ⟨x, htriv x⟩ ⟨y, htriv y⟩ := Quotient.exact h
                exact Quotient.sound hxy
          obtain ⟨pairs, hpairs⟩ := exists_separated_pairs_lira φ i
          set a : ℝ := c.out.1
          set aI : ℤ := ⌊a⌋
          have ha_gt : (aI : ℝ) < a :=
            lt_of_le_of_ne (Int.floor_le a) (by simpa [aI] using hq (aI : ℚ))
          have ha_lt : a < (aI : ℝ) + 1 := Int.lt_floor_add_one a
          set δ₀ : ℝ := min (a - (aI : ℝ)) ((aI : ℝ) + 1 - a)
          have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
          let activePairs := pairs.filter fun p =>
            decide (p.1.eval (LIAModAtom.eval (evalTwo aI aI)))
          let ψ : BoolFormula LinAtom :=
            .not (BoolFormula.disjList (activePairs.map fun p => p.2.map (shiftBinLinAtom aI)))
          have hloc : ∀ x y : ℝ, |x - a| < δ₀ → |y - a| < δ₀ →
              (sR.r x y ↔ ψ.eval (LinAtom.eval (evalTwo x y))) := by
            intro x y hx hy
            rw [abs_lt] at hx hy
            have hflx : ⌊x⌋ = aI := Int.floor_eq_iff.mpr
              ⟨by linarith [min_le_left (a - (aI : ℝ)) ((aI : ℝ) + 1 - a)],
               by linarith [min_le_right (a - (aI : ℝ)) ((aI : ℝ) + 1 - a)]⟩
            have hfly : ⌊y⌋ = aI := Int.floor_eq_iff.mpr
              ⟨by linarith [min_le_left (a - (aI : ℝ)) ((aI : ℝ) + 1 - a)],
               by linarith [min_le_right (a - (aI : ℝ)) ((aI : ℝ) + 1 - a)]⟩
            rw [← not_iff_not]
            change ¬equivAtLIRA φ i ⟨x, htriv x⟩ ⟨y, htriv y⟩ ↔ _
            rw [hpairs]
            simp only [ψ,               BoolFormula.eval_not, not_not,
                BoolFormula.eval_disjList, List.mem_map,
              activePairs, List.mem_filter, decide_eq_true_eq, hflx, hfly]
            constructor
            · rintro ⟨p, hp, h1, h2⟩
              refine ⟨_, ⟨p, ⟨hp, h1⟩, rfl⟩, ?_⟩
              rw [BoolFormula.eval_map]
              refine (BoolFormula.eval_congr_atoms fun at' _ => ?_).mpr h2
              exact eval_shiftBinLinAtom aI at' x y
            · rintro ⟨_, ⟨p, ⟨hp, h1⟩, rfl⟩, h2⟩
              refine ⟨p, hp, h1, ?_⟩
              rw [BoolFormula.eval_map] at h2
              refine (BoolFormula.eval_congr_atoms fun at' _ => ?_).mp h2
              exact eval_shiftBinLinAtom aI at' x y
          obtain ⟨q, hrel⟩ := exists_rat_equiv_of_local_qf_lin sR hfinR a hq hδ₀ ψ hloc
          refine ⟨q, htriv _, ?_⟩
          have heq' : equivAtLIRA φ i c.out ⟨(q : ℝ), htriv (q : ℝ)⟩ := hrel
          exact (Quotient.sound heq').symm.trans (Quotient.out_eq c)
    let repQ : ∀ i : Fin φ.sorts.length, Quotient (equivAtLIRASetoid φ i) → ℚ :=
      fun i c => Classical.choose (hrat_rep i c)
    have hrepS : ∀ i c, φ.sorts[i.val] = true →
        (⌊((repQ i c : ℚ) : ℝ)⌋ : ℝ) = ((repQ i c : ℚ) : ℝ) :=
      fun i c => Classical.choose (Classical.choose_spec (hrat_rep i c))
    have hrepMk : ∀ i c,
        Quotient.mk (equivAtLIRASetoid φ i) ⟨((repQ i c : ℚ) : ℝ), hrepS i c⟩ = c :=
      fun i c => Classical.choose_spec (Classical.choose_spec (hrat_rep i c))
    let classF : ∀ i : Fin φ.sorts.length, Quotient (equivAtLIRASetoid φ i) →
        BoolFormula LIRAModAtom :=
      fun i c => Classical.choose (exists_monadic_class_lira φ i (repQ i c) (hrepS i c))
    have hclassSpec : ∀ i c, (∀ a ∈ (classF i c).atoms, a.IsMonadic) ∧
        ∀ x : Fin φ.sorts.length → ℝ, (hx : RespectsSorts φ.sorts x) →
          ((classF i c).eval (LIRAModAtom.eval (extendFin x)) ↔
            equivAtLIRA φ i ⟨x i, hx i⟩ ⟨((repQ i c : ℚ) : ℝ), hrepS i c⟩) :=
      fun i c => Classical.choose_spec (exists_monadic_class_lira φ i (repQ i c) (hrepS i c))
    let satTuples : List Tuple :=
      (Finset.univ.filter fun t : Tuple => φ.Eval ℝ (fun i => ((repQ i (t i) : ℚ) : ℝ))).toList
    let ψ : BoolFormula LIRAModAtom :=
      BoolFormula.disjList (satTuples.map fun t =>
        BoolFormula.conjList ((List.finRange φ.sorts.length).map fun i => classF i (t i)))
    refine ⟨ψ, ?_, fun x hx => ?_⟩
    · intro a ha
      obtain ⟨χ₁, hχ₁, ha₁⟩ := atoms_disjList_subset _ ha
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hχ₁
      obtain ⟨χ₂, hχ₂, ha₂⟩ := atoms_conjList_subset _ ha₁
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hχ₂
      exact (hclassSpec i (t i)).1 a ha₂
    · simp only [ψ, BoolFormula.eval_disjList, List.mem_map]
      constructor
      · intro hφx
        let t : Tuple := fun i => Quotient.mk (equivAtLIRASetoid φ i) ⟨x i, hx i⟩
        have hrel : ∀ i, equivAtLIRA φ i ⟨x i, hx i⟩ ⟨((repQ i (t i) : ℚ) : ℝ), hrepS i (t i)⟩ :=
          fun i => Quotient.exact (hrepMk i (t i)).symm
        have htsorts : RespectsSorts φ.sorts (fun i => ((repQ i (t i) : ℚ) : ℝ)) :=
          fun i => hrepS i (t i)
        have htsat : φ.Eval ℝ (fun i => ((repQ i (t i) : ℚ) : ℝ)) :=
          (equivAtLIRA_congr φ hx htsorts hrel).mp hφx
        have htmem : t ∈ satTuples := by
          simp only [satTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
          exact htsat
        refine ⟨_, ⟨t, htmem, rfl⟩, ?_⟩
        simp only [BoolFormula.eval_conjList, List.mem_map]
        rintro _ ⟨i, _, rfl⟩
        exact ((hclassSpec i (t i)).2 x hx).mpr (hrel i)
      · rintro ⟨_, ⟨t, htmem, rfl⟩, hconj⟩
        simp only [satTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at htmem
        simp only [BoolFormula.eval_conjList, List.mem_map] at hconj
        have htsorts : RespectsSorts φ.sorts (fun i => ((repQ i (t i) : ℚ) : ℝ)) :=
          fun i => hrepS i (t i)
        have hrel : ∀ i, equivAtLIRA φ i ⟨x i, hx i⟩ ⟨((repQ i (t i) : ℚ) : ℝ), hrepS i (t i)⟩ :=
          fun i => ((hclassSpec i (t i)).2 x hx).mp (hconj _ ⟨i, List.mem_finRange i, rfl⟩)
        exact (equivAtLIRA_congr φ hx htsorts hrel).mpr htmem

/-- Equivalence between syntactic monadic decomposability (`BoolFormula LIRAModAtom`) and
unary first-order decomposability (`BoolFormula (FOFormula LIRAAtom)` with `≤ 1` free variable per
unary component) in LIRA. -/
theorem isMonadicDecomposableLIRA_iff_unaryFO (φ : QFLIRAFormula) :
    IsMonadicDecomposableLIRA φ ↔ IsUnaryFODecomposableLIRA φ := by
  classical
  constructor
  · rintro ⟨ψ, hmon, hequiv⟩
    let atomToFO : LIRAModAtom → FOFormula LIRAAtom := fun a =>
      match a with
      | .lt t₁ t₂ => .qf (.atom (.lt t₁ t₂))
      | .eq t₁ t₂ => .qf (.atom (.eq t₁ t₂))
      | .dvd m t =>
          let fresh := (t.vars.foldr max 0) + 1
          .ex fresh (.and (.qf (.atom (.eq (.floor (.var fresh)) (.var fresh))))
            (.qf (.atom (.eq (scaleTermNat (m + 1) (.var fresh)) t))))
    have hfresh_not_mem : ∀ (t : LIRATerm) (u : ℕ), u ∈ t.vars → u ≠ (t.vars.foldr max 0) + 1 := by
      intro t u hu
      have hle : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
        intro l
        induction l with
        | nil => intro x hx; cases hx
        | cons a rest ih =>
          intro x hx
          simp only [List.mem_cons] at hx
          simp only [List.foldr_cons]
          rcases hx with rfl | hx
          · exact le_max_left _ _
          · exact le_trans (ih x hx) (le_max_right _ _)
      have := hle t.vars u hu
      omega
    refine ⟨ψ.map atomToFO, ?_, fun x hx => ?_⟩
    · intro θ hθ
      have hmap : ∀ (χ : BoolFormula LIRAModAtom), ∀ θ ∈ (χ.map atomToFO).atoms,
          ∃ a ∈ χ.atoms, atomToFO a = θ := by
        intro χ
        induction χ with
        | atom a => intro θ hθ; simp only [BoolFormula.map_atom,             BoolFormula.atoms_atom,
          List.mem_singleton] at hθ; exact ⟨a, by simp, hθ.symm⟩
        | tt => intro θ hθ; simp at hθ
        | ff => intro θ hθ; simp at hθ
        | not χ ih => exact ih
        | and χ₁ χ₂ ih₁ ih₂ =>
          intro θ hθ
          simp only [            BoolFormula.map_and,                 BoolFormula.atoms_and,
            List.mem_append] at hθ
          rcases hθ with h | h
          · obtain ⟨a, ha, rfl⟩ := ih₁ θ h; exact ⟨a, by simp [ha], rfl⟩
          · obtain ⟨a, ha, rfl⟩ := ih₂ θ h; exact ⟨a, by simp [ha], rfl⟩
        | or χ₁ χ₂ ih₁ ih₂ =>
          intro θ hθ
          simp only [            BoolFormula.map_or,                 BoolFormula.atoms_or,
                  List.mem_append] at hθ
          rcases hθ with h | h
          · obtain ⟨a, ha, rfl⟩ := ih₁ θ h; exact ⟨a, by simp [ha], rfl⟩
          · obtain ⟨a, ha, rfl⟩ := ih₂ θ h; exact ⟨a, by simp [ha], rfl⟩
      obtain ⟨a, ha, rfl⟩ := hmap ψ θ hθ
      obtain ⟨v, hv⟩ := hmon a ha
      refine ⟨v, fun u hu => ?_⟩
      cases a with
      | lt t₁ t₂ =>
        simp only [atomToFO, FOFormula.freeVarsLIRA_qf,             BoolFormula.atoms_atom,
                List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hu
        exact hv u hu
      | eq t₁ t₂ =>
        simp only [atomToFO, FOFormula.freeVarsLIRA_qf,             BoolFormula.atoms_atom,
          List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hu
        exact hv u hu
      | dvd m t =>
        simp only [atomToFO, FOFormula.freeVarsLIRA_qf,           FOFormula.freeVarsLIRA_and,
          FOFormula.freeVarsLIRA_ex,
            BoolFormula.atoms_atom,                 List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_filter, bne_iff_ne, ne_eq,
          List.mem_append] at hu
        obtain ⟨hmem, hne⟩ := hu
        rcases hmem with h1 | h2
        · simp only [LIRATerm.vars_var,           LIRATerm.vars_floor, List.mem_singleton] at h1
          rcases h1 with rfl | rfl <;> exact absurd rfl hne
        · rcases h2 with h2a | h2b
          · have hs := vars_scaleTermNat _ _ h2a
            simp only [LIRATerm.vars_var,               List.mem_singleton] at hs
            exact absurd hs hne
          · exact hv u h2b
    · rw [hequiv x hx, BoolFormula.eval_map]
      refine BoolFormula.eval_congr_atoms fun a _ => ?_
      cases a with
      | lt t₁ t₂ => rfl
      | eq t₁ t₂ => rfl
      | dvd m t =>
        simp only [Function.comp_def, atomToFO,           LIRAModAtom.eval_dvd, FOFormula.eval_qf,
          FOFormula.eval_and,
            FOFormula.eval_ex, BoolFormula.eval_atom,
          LIRAAtom.eval_eq, LIRATerm.eval_var,
            LIRATerm.eval_floor, eval_scaleTermNat,
              Function.update_self]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨(k : ℝ), by rw [Int.floor_intCast], ?_⟩
          have hteq : t.eval (Function.update (extendFin x) (t.vars.foldr max 0 + 1) (k : ℝ)) =
              t.eval (extendFin x) :=
            liraTerm_eval_congr_vars fun u hu =>
              Function.update_of_ne (hfresh_not_mem t u hu) _ _
          rw [hteq, ← hk]; push_cast; ring
        · rintro ⟨d, hd, heq⟩
          refine ⟨⌊d⌋, ?_⟩
          have hteq : t.eval (Function.update (extendFin x) (t.vars.foldr max 0 + 1) d) =
              t.eval (extendFin x) :=
            liraTerm_eval_congr_vars fun u hu =>
              Function.update_of_ne (hfresh_not_mem t u hu) _ _
          rw [hteq] at heq
          rw [← heq]; conv_rhs => rw [← hd]
          push_cast; ring
  · rintro ⟨ψ, hmon, hequiv⟩
    rw [isMonadicDecomposableLIRA_iff]
    intro i
    let sig : SortDom φ.sorts[i.val] → Fin ψ.atoms.length → Bool := fun a k =>
      decide ((ψ.atoms[k.val]).eval LIRAAtom.eval
        (Function.update (fun _ => (0 : ℝ)) i.val a.1))
    refine finite_quotient_of_fin_sig sig fun a b hsig x hx => ?_
    rw [hequiv _ (respectsSorts_update hx i a), hequiv _ (respectsSorts_update hx i b)]
    refine BoolFormula.eval_congr_atoms fun θ hθ => ?_
    obtain ⟨v, hv⟩ := hmon θ hθ
    by_cases hvi : v = i.val
    · subst hvi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hθ
      have hkf : sig a ⟨k, hk⟩ = sig b ⟨k, hk⟩ := congrFun hsig ⟨k, hk⟩
      simp only [sig, decide_eq_decide] at hkf
      have ha1 : ∀ u ∈ ψ.atoms[k].freeVarsLIRA,
          extendFin (Function.update x i a.1) u =
            Function.update (fun _ => (0 : ℝ)) i.val a.1 u := by
        intro u hu
        rw [hv u hu]
        simp
      have hb1 : ∀ u ∈ ψ.atoms[k].freeVarsLIRA,
          extendFin (Function.update x i b.1) u =
            Function.update (fun _ => (0 : ℝ)) i.val b.1 u := by
        intro u hu
        rw [hv u hu]
        simp
      exact (foLIRA_eval_congr_freeVars ha1).trans
        (hkf.trans (foLIRA_eval_congr_freeVars hb1).symm)
    · refine foLIRA_eval_congr_freeVars fun u hu => ?_
      rw [hv u hu]
      by_cases hvn : v < φ.sorts.length
      · have hne : (⟨v, hvn⟩ : Fin φ.sorts.length) ≠ i := fun h => hvi (congrArg Fin.val h)
        simp [extendFin_of_lt _ hvn, Function.update_of_ne hne]
      · simp [extendFin_of_ge _ (not_lt.mp hvn)]

/-- **Ramsey Characterization of LIRA Monadic Non-Decomposability** (`main.tex:1851-1852`). -/
theorem not_isMonadicDecomposableLIRA_iff (φ : QFLIRAFormula) :
    ¬IsMonadicDecomposableLIRA φ ↔
      ∃ i : Fin φ.sorts.length,
        HasInfiniteClique (fun a b : SortDom φ.sorts[i.val] => ¬equivAtLIRA φ i a b) := by
  rw [isMonadicDecomposableLIRA_iff, not_forall]
  refine exists_congr fun i => not_finite_quotient_iff_hasInfiniteClique (equivAtLIRASetoid φ i)

end Papers.arxiv_2311_04031
