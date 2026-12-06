module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import Mathlib.Computability.Halting
public import Papers.arxiv_2311_06582.CombinatoryArray
public import Papers.arxiv_2311_06582.DiophantineMPCP
public import Papers.arxiv_2311_06582.UndecidabilityEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_06582.HilbertTenth

/-!
# Undecidability of Generalised Powers with Sums and Shared Free Variables (`main.tex:195-204`)

This module formalizes the Corollary in Section 4 (`main.tex:195-204`, Eq. 2) of Rodrigo Raya,
*Combinatory Array Logic with Sums* (`arXiv:2311.06582`): allowing free variables `\overline{f}`
to be shared across the Boolean algebra constraint `F`, the set interpretations `φ_i`, and the
multiset summation filter `φ_0` makes satisfiability undecidable, via reduction from Hilbert's
tenth problem (`hilbert_tenth_undecidable`).

## Main definitions

* `diophToGenPowerSumsFree`: primitive-recursive reduction from elementary Diophantine systems
  (`DiophSystem`) to `GenPowerSumsFreeInstance`, encoding `z = x * y` via indicator and value
  arrays (`main.tex:203`).

## Main results

* `diophToGenPowerSumsFree_sat_iff`: satisfiability preservation `DiophSat D ↔
  diophToGenPowerSumsFree D ∈ GenPowerSumsFreeSat`.
* `genPowerSumsFree_undecidable`: **Corollary (`main.tex:195-204`)** —
  `¬ ComputablePred (· ∈ GenPowerSumsFreeSat)`.
* `genPowerSumsFree_not_isDecidable`: **Corollary (`main.tex:195-204`, Turing-machine form)** —
  `¬ Turing.MultiTapeTM.IsDecidable GenPowerSumsFreeSat encGenPowerSumsFree`.
* `genPowerSumsFreeSat_nondegenerate_witness`: unconditional non-degenerate satisfiable witness.
-/

open Finset Turing.MultiTapeTM
open scoped Papers.arxiv_2311_06582

namespace Papers.arxiv_2311_06582

public section

/-! ### 3. Reduction from elementary Diophantine systems (`main.tex:203`) -/

/-- Decidable well-formedness check for a `DiophAtom`. -/
@[expose] def diophAtomWF (numVars : ℕ) : DiophAtom → Bool
  | .const v _ => decide (v < numVars)
  | .add v₁ v₂ v₃ => decide (v₁ < numVars) && decide (v₂ < numVars) && decide (v₃ < numVars)
  | .mul v₁ v₂ v₃ => decide (v₁ < numVars) && decide (v₂ < numVars) && decide (v₃ < numVars)

private lemma diophAtomWF_iff (numVars : ℕ) (a : DiophAtom) :
    diophAtomWF numVars a = true ↔ a.WellFormed numVars := by
  cases a <;> simp [diophAtomWF, DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
    DiophAtom.wellFormed_mul, Bool.and_eq_true, and_assoc]

/-- Coefficient vector placing `ci`, `cj`, `ck` at indices `i`, `j`, `k` (summing if aliased). -/
@[expose] def threeVarCoeffs (i j k : ℕ) (ci cj ck : ℤ) : List ℤ :=
  (List.range (max (max i j) k + 1)).map fun idx =>
    (if idx == i then ci else 0) + (if idx == j then cj else 0) + (if idx == k then ck else 0)

/-- Quantifier-free LIA formula expressing `x_i + x_j = x_k`. -/
@[expose] def addVarsEqQFLIA (i j k : ℕ) : QFLIAFormula :=
  .and (.atom ⟨threeVarCoeffs i j k 1 1 (-1), 0⟩)
       (.atom ⟨threeVarCoeffs i j k (-1) (-1) 1, 0⟩)

private lemma addVarsEqQFLIA_holds {d : ℕ} (i j k : ℕ) (hi : i < d) (hj : j < d) (hk : k < d)
    (x : Fin d → ℕ) :
    (addVarsEqQFLIA i j k).Holds x ↔ x ⟨i, hi⟩ + x ⟨j, hj⟩ = x ⟨k, hk⟩ := by
  have hsum : ∀ ci cj ck : ℤ,
      (∑ t : Fin d, (threeVarCoeffs i j k ci cj ck).getD t.1 0 * (x t : ℤ)) =
        ci * (x ⟨i, hi⟩ : ℤ) + cj * (x ⟨j, hj⟩ : ℤ) + ck * (x ⟨k, hk⟩ : ℤ) := by
    intro ci cj ck
    have hterm : ∀ t : Fin d,
        (threeVarCoeffs i j k ci cj ck).getD t.1 0 * (x t : ℤ) =
          (if t.1 = i then ci * (x ⟨i, hi⟩ : ℤ) else 0) +
          (if t.1 = j then cj * (x ⟨j, hj⟩ : ℤ) else 0) +
          (if t.1 = k then ck * (x ⟨k, hk⟩ : ℤ) else 0) := by
      intro t
      by_cases ht : t.1 < (threeVarCoeffs i j k ci cj ck).length
      · rw [List.getD_eq_getElem _ _ ht]
        simp only [threeVarCoeffs, List.getElem_map, List.getElem_range, beq_iff_eq]
        have hi' : (if t.1 = i then ci else 0) * (x t : ℤ) =
            if t.1 = i then ci * (x ⟨i, hi⟩ : ℤ) else 0 := by
          split_ifs with h
          · rw [show t = ⟨i, hi⟩ from Fin.ext h]
          · simp
        have hj' : (if t.1 = j then cj else 0) * (x t : ℤ) =
            if t.1 = j then cj * (x ⟨j, hj⟩ : ℤ) else 0 := by
          split_ifs with h
          · rw [show t = ⟨j, hj⟩ from Fin.ext h]
          · simp
        have hk' : (if t.1 = k then ck else 0) * (x t : ℤ) =
            if t.1 = k then ck * (x ⟨k, hk⟩ : ℤ) else 0 := by
          split_ifs with h
          · rw [show t = ⟨k, hk⟩ from Fin.ext h]
          · simp
        rw [add_mul, add_mul, hi', hj', hk']
      · have hlen : (threeVarCoeffs i j k ci cj ck).length = max (max i j) k + 1 := by
          simp [threeVarCoeffs]
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ht)]
        have hni : t.1 ≠ i := by omega
        have hnj : t.1 ≠ j := by omega
        have hnk : t.1 ≠ k := by omega
        simp [hni, hnj, hnk]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsi : ∑ t : Fin d, (if t.1 = i then ci * (x ⟨i, hi⟩ : ℤ) else 0) =
        ci * (x ⟨i, hi⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ i from fun h => hb (Fin.ext h)]
      · simp
    have hsj : ∑ t : Fin d, (if t.1 = j then cj * (x ⟨j, hj⟩ : ℤ) else 0) =
        cj * (x ⟨j, hj⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ j from fun h => hb (Fin.ext h)]
      · simp
    have hsk : ∑ t : Fin d, (if t.1 = k then ck * (x ⟨k, hk⟩ : ℤ) else 0) =
        ck * (x ⟨k, hk⟩ : ℤ) := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ k from fun h => hb (Fin.ext h)]
      · simp
    rw [hsi, hsj, hsk]
  simp only [addVarsEqQFLIA, QFLIAFormula.holds_and, QFLIAFormula.holds_atom,
    LinearIneq.holds_iff_sum_le, hsum]
  omega

private lemma addVarsEqQFLIA_eval_iff (i j k : ℕ) (v : List ℕ)
    (hi : i < v.length) (hj : j < v.length) (hk : k < v.length) :
    (addVarsEqQFLIA i j k).eval v = true ↔ v[i] + v[j] = v[k] := by
  have hof : v = List.ofFn (fun t : Fin v.length => v[t.1]) := by
    apply List.ext_getElem (by simp)
    intro idx h1 _; simp
  conv_lhs => rw [hof]
  rw [QFLIAFormula.eval_ofFn_iff, addVarsEqQFLIA_holds i j k hi hj hk]

private lemma varEqConstQFLIA_eval_iff (i : ℕ) (c : ℤ) (v : List ℕ) (hi : i < v.length) :
    (varEqConstQFLIA i c).eval v = true ↔ (v[i] : ℤ) = c := by
  have hof : v = List.ofFn (fun j : Fin v.length => v[j.1]) := by
    apply List.ext_getElem (by simp)
    intro idx h1 _; simp
  conv_lhs => rw [hof]
  rw [QFLIAFormula.eval_ofFn_iff, varEqConstQFLIA_holds i hi c]

private lemma eqVarsQFLIA_eval_iff (i j : ℕ) (v : List ℕ) (hi : i < v.length) (hj : j < v.length) :
    (eqVarsQFLIA i j).eval v = true ↔ v[i] = v[j] := by
  have hof : v = List.ofFn (fun k : Fin v.length => v[k.1]) := by
    apply List.ext_getElem (by simp)
    intro idx h1 _; simp
  conv_lhs => rw [hof]
  rw [QFLIAFormula.eval_ofFn_iff, eqVarsQFLIA_holds i j hi hj]

/-- Conjunction of a list of `QFLIAFormula`s. -/
@[expose] def conjQFLIA : List QFLIAFormula → QFLIAFormula
  | [] => .tt
  | φ :: rest => .and φ (conjQFLIA rest)

private lemma conjQFLIA_eval_iff (fs : List QFLIAFormula) (v : List ℕ) :
    (conjQFLIA fs).eval v = true ↔ ∀ φ ∈ fs, φ.eval v = true := by
  induction fs with
  | nil => simp [conjQFLIA]
  | cons φ rest ih =>
    simp only [conjQFLIA, QFLIAFormula.eval_and, Bool.and_eq_true, ih, List.mem_cons,
      forall_eq_or_imp]

/-- Fixed unsatisfiable `GenPowerSumsFreeInstance` used for malformed Diophantine inputs. -/
@[expose] def unsatGenPowerSumsFree : GenPowerSumsFreeInstance where
  numArrays := 0
  numFree := 0
  extraVars := 0
  setInterps := []
  sumFilter := .ff
  cardExprs := []
  inclusions := []
  baFormula := .ff

private lemma unsatGenPowerSumsFree_not_mem : unsatGenPowerSumsFree ∉ GenPowerSumsFreeSat := by
  rintro ⟨_, _, _, _, _, _, h⟩
  simp [unsatGenPowerSumsFree] at h

/-- Extract the list of multiplication triples `(x, y, z)` from a list of `DiophAtom`s. -/
@[expose] def extractMuls (atoms : List DiophAtom) : List (ℕ × ℕ × ℕ) :=
  atoms.foldr (fun a acc => match a with | .mul x y z => (x, y, z) :: acc | _ => acc) []

/-- Exact reduction from `DiophSystem` to `GenPowerSumsFreeInstance` following `main.tex:203`:
* each multiplication `x_r * y_r = z_r` allocates an indicator array `b_r` (index `2r`) and value
  array `c_r` (index `2r + 1`), with `S_{2r} = {i | b_r(i) = 1}`, `|S_{2r}| = f_{y_r}`,
  `∀ i, (b_r(i) = 1 ∧ c_r(i) = f_{x_r}) ∨ (b_r(i) = 0 ∧ c_r(i) = 0)`, and `∑ c_r = f_{z_r}`;
* `const` and `add` constraints are encoded directly in `baFormula` on the shared variables `f`. -/
@[expose] def diophToGenPowerSumsFree (D : DiophSystem) : GenPowerSumsFreeInstance :=
  if D.atoms.all (diophAtomWF D.numVars) then
    let muls := extractMuls D.atoms
    let M := muls.length
    let setInterps : List QFLIAFormula :=
      (muls.zipIdx 0).flatMap fun p =>
        let r := p.2
        let x := p.1.1
        [varEqConstQFLIA (2 * r) 1,
          .or (.and (varEqConstQFLIA (2 * r) 1) (eqVarsQFLIA (2 * r + 1) (2 * M + x)))
              (.and (varEqConstQFLIA (2 * r) 0) (varEqConstQFLIA (2 * r + 1) 0))]
    let cardExprs : List SetExpr := (List.range M).map fun r => .var (2 * r)
    let inclusions : List (SetExpr × SetExpr) :=
      (List.range M).map fun r => (.univ, .var (2 * r + 1))
    let mulConstrs : List QFLIAFormula :=
      (muls.zipIdx 0).flatMap fun p =>
        let r := p.2
        let y := p.1.2.1
        let z := p.1.2.2
        [varEqConstQFLIA (M + r) 1,
          eqVarsQFLIA r (4 * M + y),
          eqVarsQFLIA (2 * M + 2 * r + 1) (4 * M + z)]
    let atomConstrs : List QFLIAFormula :=
      D.atoms.map fun a =>
        match a with
        | .const v k => varEqConstQFLIA (4 * M + v) k
        | .add v₁ v₂ v₃ => addVarsEqQFLIA (4 * M + v₁) (4 * M + v₂) (4 * M + v₃)
        | .mul _ _ _ => .tt
    { numArrays := 2 * M
      numFree := D.numVars
      extraVars := 0
      setInterps := setInterps
      sumFilter := .tt
      cardExprs := cardExprs
      inclusions := inclusions
      baFormula := conjQFLIA (mulConstrs ++ atomConstrs) }
  else
    unsatGenPowerSumsFree

private lemma extractMuls_mem_iff (atoms : List DiophAtom) (x y z : ℕ) :
    (x, y, z) ∈ extractMuls atoms ↔ DiophAtom.mul x y z ∈ atoms := by
  induction atoms with
  | nil => simp [extractMuls]
  | cons a rest ih =>
    cases a with
    | const v c =>
      simp only [extractMuls, List.foldr_cons]
      rw [← extractMuls, ih]
      simp
    | add v₁ v₂ v₃ =>
      simp only [extractMuls, List.foldr_cons]
      rw [← extractMuls, ih]
      simp
    | mul x' y' z' =>
      simp only [extractMuls, List.foldr_cons, List.mem_cons, Prod.mk.injEq, DiophAtom.mul.injEq]
      rw [← extractMuls, ih]

private lemma flatMap_pair_length {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun x => [f x, g x]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

private lemma flatMap_pair_getElem {α β : Type*} (l : List α) (f g : α → β) :
    (l.flatMap fun x => [f x, g x]).length = 2 * l.length ∧
    ∀ r (hr : r < l.length),
      (l.flatMap fun x => [f x, g x])[2 * r]'(by rw [flatMap_pair_length]; omega) = f l[r] ∧
      (l.flatMap fun x => [f x, g x])[2 * r + 1]'(by rw [flatMap_pair_length]; omega) = g l[r] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    refine ⟨flatMap_pair_length (a :: rest) f g, fun r hr => ?_⟩
    cases r with
    | zero => simp
    | succ r' =>
      have hr' : r' < rest.length := by simpa using hr
      have h1 := (ih.2 r' hr').1
      have h2 := (ih.2 r' hr').2
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega,
        List.getElem_cons_succ]
      exact ⟨h1, h2⟩

private lemma getElem_append5_1 {α : Type*} (a b c d e : List α) {i : ℕ} (hi : i < a.length) :
    (a ++ b ++ c ++ d ++ e)[i]'(by simp; omega) = a[i] := by
  simp only [List.append_assoc, List.getElem_append_left hi]

private lemma getElem_append5_2 {α : Type*} (a b c d e : List α) {i : ℕ}
    (hle : a.length ≤ i) (hi : i - a.length < b.length) :
    (a ++ b ++ c ++ d ++ e)[i]'(by simp; omega) = b[i - a.length] := by
  simp only [List.append_assoc, List.getElem_append_right hle, List.getElem_append_left hi]

private lemma getElem_append5_3 {α : Type*} (a b c d e : List α) {i : ℕ}
    (h1 : a.length ≤ i) (h2 : b.length ≤ i - a.length)
    (hi : i - a.length - b.length < c.length) :
    (a ++ b ++ c ++ d ++ e)[i]'(by simp; omega) = c[i - a.length - b.length] := by
  simp only [List.append_assoc, List.getElem_append_right h1, List.getElem_append_right h2,
    List.getElem_append_left hi]

private lemma getElem_append5_4 {α : Type*} (a b c d e : List α) {i : ℕ}
    (h1 : a.length ≤ i) (h2 : b.length ≤ i - a.length)
    (h3 : c.length ≤ i - a.length - b.length)
    (hi : i - a.length - b.length - c.length < d.length) :
    (a ++ b ++ c ++ d ++ e)[i]'(by simp; omega) = d[i - a.length - b.length - c.length] := by
  simp only [List.append_assoc, List.getElem_append_right h1, List.getElem_append_right h2,
    List.getElem_append_right h3, List.getElem_append_left hi]

/-- **Satisfiability preservation** of the Hilbert's-tenth-problem reduction (`main.tex:203`). -/
theorem diophToGenPowerSumsFree_sat_iff (D : DiophSystem) :
    DiophSat D ↔ diophToGenPowerSumsFree D ∈ GenPowerSumsFreeSat := by
  by_cases hwfB : D.atoms.all (diophAtomWF D.numVars) = true
  · have hwf : ∀ a ∈ D.atoms, a.WellFormed D.numVars := fun a ha =>
      (diophAtomWF_iff D.numVars a).mp (List.all_eq_true.mp hwfB a ha)
    simp only [diophToGenPowerSumsFree, hwfB, ↓reduceIte]
    set muls := extractMuls D.atoms
    set M := muls.length
    set setInterps : List QFLIAFormula :=
      (muls.zipIdx 0).flatMap fun p =>
        [varEqConstQFLIA (2 * p.2) 1,
          .or (.and (varEqConstQFLIA (2 * p.2) 1) (eqVarsQFLIA (2 * p.2 + 1) (2 * M + p.1.1)))
              (.and (varEqConstQFLIA (2 * p.2) 0) (varEqConstQFLIA (2 * p.2 + 1) 0))]
    have hmuls_wf : ∀ r (hr : r < M),
        (muls[r]).1 < D.numVars ∧ (muls[r]).2.1 < D.numVars ∧ (muls[r]).2.2 < D.numVars := by
      intro r hr
      have hmem : DiophAtom.mul (muls[r]).1 (muls[r]).2.1 (muls[r]).2.2 ∈ D.atoms :=
        (extractMuls_mem_iff D.atoms _ _ _).mp (List.getElem_mem hr)
      exact hwf _ hmem
    have hSI_info := flatMap_pair_getElem (muls.zipIdx 0)
      (fun p => varEqConstQFLIA (2 * p.2) 1)
      (fun p => QFLIAFormula.or
        (.and (varEqConstQFLIA (2 * p.2) 1) (eqVarsQFLIA (2 * p.2 + 1) (2 * M + p.1.1)))
        (.and (varEqConstQFLIA (2 * p.2) 0) (varEqConstQFLIA (2 * p.2 + 1) 0)))
    have hSI_len : setInterps.length = 2 * M := by
      simpa [setInterps, M] using hSI_info.1
    constructor
    · -- Forward: `DiophSat D → GenPowerSumsFreeSat`
      rintro ⟨_, τ, hτ⟩
      let f : Fin D.numVars → ℕ := fun v => τ v.1
      let c : ℕ → Fin (2 * M) → ℕ := fun i j =>
        let r := j.1 / 2
        if hr : r < M then
          let x := (muls[r]).1
          let y := (muls[r]).2.1
          if j.1 % 2 = 0 then (if i < τ y then 1 else 0)
          else (if i < τ y then τ x else 0)
        else 0
      let σ : Fin (2 * M) → ℕ := fun j =>
        let r := j.1 / 2
        if hr : r < M then
          if j.1 % 2 = 0 then τ (muls[r]).2.1
          else τ (muls[r]).2.1 * τ (muls[r]).1
        else 0
      set S : ℕ → Set ℕ := fun idx =>
        if h : idx < setInterps.length then
          {i : ℕ | (setInterps[idx]'h).Holds (appendFin (c i) f)}
        else ∅
      have hS2r : ∀ r (hr : r < M), S (2 * r) = {i : ℕ | i < τ (muls[r]).2.1} := by
        intro r hr
        ext i
        have hlt : 2 * r < setInterps.length := by rw [hSI_len]; omega
        simp only [S, hlt, ↓reduceDIte, Set.mem_ofPred_eq]
        have hget : setInterps[2 * r]'hlt = varEqConstQFLIA (2 * r) 1 := by
          have h := (hSI_info.2 r (by simpa [M] using hr)).1
          simp only [List.getElem_zipIdx, Nat.zero_add] at h
          exact h
        rw [hget, varEqConstQFLIA_holds (2 * r) (by omega) 1]
        simp only [appendFin_apply, show 2 * r < 2 * M by omega, c,
          show (2 * r) / 2 = r by omega, hr, show (2 * r) % 2 = 0 by omega, ↓reduceDIte,
          ↓reduceIte]
        by_cases hi : i < τ (muls[r]).2.1 <;> simp [hi]
      have hS2r1 : ∀ r (hr : r < M), S (2 * r + 1) = Set.univ := by
        intro r hr
        ext i
        have hlt : 2 * r + 1 < setInterps.length := by rw [hSI_len]; omega
        simp only [Set.mem_univ, iff_true, S, hlt, ↓reduceDIte, Set.mem_ofPred_eq]
        have hget : setInterps[2 * r + 1]'hlt =
            .or (.and (varEqConstQFLIA (2 * r) 1) (eqVarsQFLIA (2 * r + 1) (2 * M + (muls[r]).1)))
                (.and (varEqConstQFLIA (2 * r) 0) (varEqConstQFLIA (2 * r + 1) 0)) := by
          have h := (hSI_info.2 r (by simpa [M] using hr)).2
          simp only [List.getElem_zipIdx, Nat.zero_add] at h
          exact h
        have hx : (muls[r]).1 < D.numVars := (hmuls_wf r hr).1
        rw [hget]
        simp only [QFLIAFormula.holds_or, QFLIAFormula.holds_and,
          varEqConstQFLIA_holds (d := 2 * M + D.numVars) (2 * r) (by omega) 1,
          varEqConstQFLIA_holds (d := 2 * M + D.numVars) (2 * r) (by omega) 0,
          varEqConstQFLIA_holds (d := 2 * M + D.numVars) (2 * r + 1) (by omega) 0,
          eqVarsQFLIA_holds (d := 2 * M + D.numVars) (2 * r + 1) (2 * M + (muls[r]).1)
            (by omega) (by omega),
          appendFin_apply, show 2 * r < 2 * M by omega,
          show 2 * r + 1 < 2 * M by omega, show ¬ (2 * M + (muls[r]).1 < 2 * M) by omega,
          Nat.add_sub_cancel_left, c, f,
          show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega, hr,
          show (2 * r) % 2 = 0 by omega, show (2 * r + 1) % 2 = 1 by omega, ↓reduceDIte,
          ↓reduceIte]
        by_cases hi : i < τ (muls[r]).2.1
        · left; simp [hi]
        · right; simp [hi]
      refine ⟨c, f, σ, Fin.elim0, ?_, ?_, ?_⟩
      · -- Finiteness of `cardExprs`
        intro T hT
        simp only [List.mem_map, List.mem_range] at hT
        obtain ⟨r, hr, rfl⟩ := hT
        change (S (2 * r)).Finite
        rw [hS2r r hr]
        exact (Finset.range (τ (muls[r]).2.1)).finite_toSet.subset fun i hi => by
          simpa using hi
      · -- `FinArraySum c (fun _ => True) σ`
        let B := (muls.map fun t => τ t.2.1).sum
        refine ⟨Finset.range B, ?_, ?_⟩
        · intro i _ hne
          rw [Finset.mem_range]
          by_contra hge
          apply hne
          funext j
          simp only [Pi.zero_apply, c]
          have hj2 : j.1 < 2 * M := j.2
          have hr : j.1 / 2 < M := by omega
          have hleB : τ (muls[j.1 / 2]).2.1 ≤ B := by
            have hmem : τ (muls[j.1 / 2]).2.1 ∈ muls.map (fun t => τ t.2.1) :=
              List.mem_map.mpr ⟨muls[j.1 / 2], List.getElem_mem hr, rfl⟩
            exact List.le_sum_of_mem hmem
          have hnotlt : ¬ i < τ (muls[j.1 / 2]).2.1 := by omega
          simp [hr, hnotlt]
        · intro j
          have hj2 : j.1 < 2 * M := j.2
          have hr : j.1 / 2 < M := by omega
          have hleB : τ (muls[j.1 / 2]).2.1 ≤ B :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨muls[j.1 / 2], List.getElem_mem hr, rfl⟩)
          have hsum_ite : ∀ (val : ℕ),
              (∑ i ∈ Finset.range B, if i < τ (muls[j.1 / 2]).2.1 then val else 0) =
                τ (muls[j.1 / 2]).2.1 * val := by
            intro val
            rw [← Finset.sum_filter,
              show (Finset.range B).filter (fun i => i < τ (muls[j.1 / 2]).2.1) =
                Finset.range (τ (muls[j.1 / 2]).2.1) by
                ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
              Finset.sum_const, Finset.card_range, smul_eq_mul]
          by_cases hmod : j.1 % 2 = 0
          · simp only [QFLIAFormula.holds_tt, ↓reduceIte, ↓reduceDIte, c, σ, hr, hmod]
            rw [hsum_ite 1, mul_one]
          · simp only [QFLIAFormula.holds_tt, ↓reduceIte, ↓reduceDIte, c, σ, hr, hmod]
            rw [hsum_ite (τ (muls[j.1 / 2]).1)]
      · -- `baFormula` evaluation
        set cardVals : List ℕ :=
          ((List.range M).map fun r => SetExpr.var (2 * r)).map fun T => (T.evalSet S).ncard
        set incVals : List ℕ :=
          ((List.range M).map fun r => (SetExpr.univ, SetExpr.var (2 * r + 1))).map fun ef =>
            by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
        set allVals : List ℕ :=
          cardVals ++ incVals ++ List.ofFn σ ++ List.ofFn f ++ List.ofFn (Fin.elim0 : Fin 0 → ℕ)
        have hlenC : cardVals.length = M := by simp [cardVals]
        have hlenI : incVals.length = M := by simp [incVals]
        have hlenS : (List.ofFn σ).length = 2 * M := by simp
        have hlenF : (List.ofFn f).length = D.numVars := by simp
        have hallLen : allVals.length = 4 * M + D.numVars := by
          simp only [allVals, List.length_append, hlenC, hlenI, hlenS, hlenF, List.length_ofFn]
          omega
        have hcard_get : ∀ r (hr : r < M), allVals[r]'(by omega) = τ (muls[r]).2.1 := by
          intro r hr
          rw [show allVals[r]'(by omega) = cardVals[r]'(by omega) from
            getElem_append5_1 _ _ _ _ _ (by omega)]
          simp only [cardVals, List.getElem_map, List.getElem_range, SetExpr.evalSet_var, hS2r r hr]
          have hset : ({i : ℕ | i < τ (muls[r]).2.1} : Set ℕ) =
              (Finset.range (τ (muls[r]).2.1) : Set ℕ) := by
            ext i; simp
          rw [hset, Set.ncard_coe_finset, Finset.card_range]
        have hinc_get : ∀ r (hr : r < M), allVals[M + r]'(by omega) = 1 := by
          intro r hr
          rw [show allVals[M + r]'(by omega) = incVals[M + r - cardVals.length]'(by omega) from
            getElem_append5_2 _ _ _ _ _ (by omega) (by omega)]
          have hidx : M + r - cardVals.length = r := by omega
          simp only [hidx, incVals, List.map_map, List.getElem_map, List.getElem_range,
            Function.comp_apply, SetExpr.evalSet_univ, SetExpr.evalSet_var, hS2r1 r hr,
            Set.Subset.rfl, ↓reduceIte]
        have hσ_get : ∀ r (hr : r < M),
            allVals[2 * M + 2 * r + 1]'(by omega) = τ (muls[r]).2.1 * τ (muls[r]).1 := by
          intro r hr
          rw [show allVals[2 * M + 2 * r + 1]'(by omega) =
              (List.ofFn σ)[2 * M + 2 * r + 1 - cardVals.length - incVals.length]'(by omega) from
            getElem_append5_3 _ _ _ _ _ (by omega) (by omega) (by omega)]
          have hidx : 2 * M + 2 * r + 1 - cardVals.length - incVals.length = 2 * r + 1 := by omega
          simp only [hidx, List.getElem_ofFn, σ,
            show (2 * r + 1) / 2 = r by omega, hr, show (2 * r + 1) % 2 = 1 by omega, ↓reduceDIte]
          simp
        have hf_get : ∀ v (hv : v < D.numVars), allVals[4 * M + v]'(by omega) = τ v := by
          intro v hv
          rw [show allVals[4 * M + v]'(by omega) =
              (List.ofFn f)[4 * M + v - cardVals.length - incVals.length -
                (List.ofFn σ).length]'(by omega) from
            getElem_append5_4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
          have hidx : 4 * M + v - cardVals.length - incVals.length - (List.ofFn σ).length = v := by
            omega
          simp only [hidx, List.getElem_ofFn, f]
        change (conjQFLIA _).eval allVals = true
        rw [conjQFLIA_eval_iff]
        intro φ hφ
        simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hφ
        rcases hφ with ⟨⟨t, r⟩, htr, hφ'⟩ | ⟨a, ha, rfl⟩
        · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp htr
          simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add,
            Prod.mk.injEq] at hk hget
          obtain ⟨rfl, rfl⟩ := hget
          have hr : k < M := hk
          have hmul_mem : DiophAtom.mul (muls[k]).1 (muls[k]).2.1 (muls[k]).2.2 ∈ D.atoms :=
            (extractMuls_mem_iff D.atoms _ _ _).mp (List.getElem_mem hr)
          have hmul_holds : τ (muls[k]).1 * τ (muls[k]).2.1 = τ (muls[k]).2.2 := hτ _ hmul_mem
          have hwf_r := hmuls_wf k hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ'
          rcases hφ' with rfl | rfl | rfl
          · rw [varEqConstQFLIA_eval_iff (M + k) 1 allVals (by omega), hinc_get k hr]; rfl
          · rw [eqVarsQFLIA_eval_iff k (4 * M + (muls[k]).2.1) allVals (by omega) (by omega),
              hcard_get k hr, hf_get _ hwf_r.2.1]
          · rw [eqVarsQFLIA_eval_iff (2 * M + 2 * k + 1) (4 * M + (muls[k]).2.2) allVals
              (by omega) (by omega), hσ_get k hr, hf_get _ hwf_r.2.2, mul_comm, hmul_holds]
        · have hwa := hwf a ha
          have hha := hτ a ha
          cases a with
          | const v k =>
            rw [varEqConstQFLIA_eval_iff (4 * M + v) k allVals
              (by simp [DiophAtom.wellFormed_const] at hwa; omega), hf_get v hwa]
            exact_mod_cast hha
          | add v₁ v₂ v₃ =>
            simp only [DiophAtom.wellFormed_add] at hwa
            rw [addVarsEqQFLIA_eval_iff _ _ _ _ (by omega) (by omega) (by omega),
              hf_get v₁ hwa.1, hf_get v₂ hwa.2.1, hf_get v₃ hwa.2.2]
            exact hha
          | mul _ _ _ => rfl
    · -- Backward: `GenPowerSumsFreeSat → DiophSat D`
      rintro ⟨c, f, σ, extra, hfin, ⟨F_sum, hF_supp, hF_sum⟩, hba⟩
      dsimp only at c f σ extra hfin hF_supp hF_sum hba
      set S : ℕ → Set ℕ := fun idx =>
        if h : idx < setInterps.length then
          {i : ℕ | (setInterps[idx]'h).Holds (appendFin (c i) f)}
        else ∅
      set cardVals : List ℕ :=
        ((List.range M).map fun r => SetExpr.var (2 * r)).map fun T => (T.evalSet S).ncard
      set incVals : List ℕ :=
        ((List.range M).map fun r => (SetExpr.univ, SetExpr.var (2 * r + 1))).map fun ef =>
          by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
      set allVals : List ℕ :=
        cardVals ++ incVals ++ List.ofFn σ ++ List.ofFn f ++ List.ofFn extra
      have hlenC : cardVals.length = M := by simp [cardVals]
      have hlenI : incVals.length = M := by simp [incVals]
      have hlenS : (List.ofFn σ).length = 2 * M := by simp
      have hlenF : (List.ofFn f).length = D.numVars := by simp
      have hallLen : allVals.length = 4 * M + D.numVars := by
        simp only [allVals, List.length_append, hlenC, hlenI, hlenS, hlenF, List.length_ofFn]
        omega
      have hcard_get : ∀ r (hr : r < M), allVals[r]'(by omega) = (S (2 * r)).ncard := by
        intro r hr
        rw [show allVals[r]'(by omega) = cardVals[r]'(by omega) from
          getElem_append5_1 _ _ _ _ _ (by omega)]
        simp only [cardVals, List.getElem_map, List.getElem_range, SetExpr.evalSet_var]
      have hinc_get : ∀ r (hr : r < M),
          allVals[M + r]'(by omega) = 1 → Set.univ ⊆ S (2 * r + 1) := by
        intro r hr h1
        rw [show allVals[M + r]'(by omega) = incVals[M + r - cardVals.length]'(by omega) from
          getElem_append5_2 _ _ _ _ _ (by omega) (by omega)] at h1
        have hidx : M + r - cardVals.length = r := by omega
        simp only [hidx, incVals, List.map_map, List.getElem_map, List.getElem_range,
          Function.comp_apply, SetExpr.evalSet_univ, SetExpr.evalSet_var] at h1
        by_contra hnot
        simp [hnot] at h1
      have hσ_get : ∀ r (hr : r < M),
          allVals[2 * M + 2 * r + 1]'(by omega) =
            σ ⟨2 * r + 1, show 2 * r + 1 < 2 * M by omega⟩ := by
        intro r hr
        rw [show allVals[2 * M + 2 * r + 1]'(by omega) =
            (List.ofFn σ)[2 * M + 2 * r + 1 - cardVals.length - incVals.length]'(by omega) from
          getElem_append5_3 _ _ _ _ _ (by omega) (by omega) (by omega)]
        have hidx : 2 * M + 2 * r + 1 - cardVals.length - incVals.length = 2 * r + 1 := by omega
        simp only [hidx, List.getElem_ofFn]
      have hf_get : ∀ v (hv : v < D.numVars), allVals[4 * M + v]'(by omega) = f ⟨v, hv⟩ := by
        intro v hv
        rw [show allVals[4 * M + v]'(by omega) =
            (List.ofFn f)[4 * M + v - cardVals.length - incVals.length -
              (List.ofFn σ).length]'(by omega) from
          getElem_append5_4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
        have hidx : 4 * M + v - cardVals.length - incVals.length - (List.ofFn σ).length = v := by
          omega
        simp only [hidx, List.getElem_ofFn]
      have hba_all := (conjQFLIA_eval_iff _ allVals).mp hba
      let τ : ℕ → ℕ := fun v => if hv : v < D.numVars then f ⟨v, hv⟩ else 0
      refine ⟨hwf, τ, fun a ha => ?_⟩
      have hwa := hwf a ha
      cases a with
      | const v k =>
        simp only [DiophAtom.wellFormed_const] at hwa
        have hev := hba_all _
          (List.mem_append_right _ (List.mem_map.mpr ⟨DiophAtom.const v k, ha, rfl⟩))
        rw [varEqConstQFLIA_eval_iff (4 * M + v) k allVals (by omega), hf_get v hwa] at hev
        simp [DiophAtom.holds_const, τ, hwa, Int.ofNat.inj hev]
      | add v₁ v₂ v₃ =>
        simp only [DiophAtom.wellFormed_add] at hwa
        have hev := hba_all _
          (List.mem_append_right _ (List.mem_map.mpr ⟨DiophAtom.add v₁ v₂ v₃, ha, rfl⟩))
        rw [addVarsEqQFLIA_eval_iff _ _ _ _ (by omega) (by omega) (by omega),
          hf_get v₁ hwa.1, hf_get v₂ hwa.2.1, hf_get v₃ hwa.2.2] at hev
        simp [DiophAtom.holds_add, τ, hwa.1, hwa.2.1, hwa.2.2, hev]
      | mul x y z =>
        simp only [DiophAtom.wellFormed_mul] at hwa
        have hm : (x, y, z) ∈ muls := (extractMuls_mem_iff D.atoms x y z).mpr ha
        obtain ⟨r, hr, hget_r⟩ := List.mem_iff_getElem.mp hm
        have hzip_mem : ((x, y, z), r) ∈ muls.zipIdx 0 := by
          rw [List.mem_iff_getElem]
          exact ⟨r, by simp [hr], by simp [hget_r]⟩
        have hinc1 : (varEqConstQFLIA (M + r) 1).eval allVals = true :=
          hba_all _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨((x, y, z), r), hzip_mem,
            List.mem_cons_self ..⟩))
        have hcard1 : (eqVarsQFLIA r (4 * M + y)).eval allVals = true :=
          hba_all _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨((x, y, z), r), hzip_mem,
            List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
        have hsum1 : (eqVarsQFLIA (2 * M + 2 * r + 1) (4 * M + z)).eval allVals = true :=
          hba_all _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨((x, y, z), r), hzip_mem,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩))
        rw [varEqConstQFLIA_eval_iff (M + r) 1 allVals (by omega)] at hinc1
        have huniv : Set.univ ⊆ S (2 * r + 1) := hinc_get r hr (by omega)
        rw [eqVarsQFLIA_eval_iff r (4 * M + y) allVals (by omega) (by omega),
          hcard_get r hr, hf_get y hwa.2.1] at hcard1
        rw [eqVarsQFLIA_eval_iff (2 * M + 2 * r + 1) (4 * M + z) allVals (by omega) (by omega),
          hσ_get r hr, hf_get z hwa.2.2] at hsum1
        have hfin_r : (S (2 * r)).Finite :=
          hfin (.var (2 * r)) (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
        have hmem_S2r : ∀ i : ℕ, i ∈ S (2 * r) ↔ c i ⟨2 * r, by omega⟩ = 1 := by
          intro i
          have hlt : 2 * r < setInterps.length := by rw [hSI_len]; omega
          simp only [S, hlt, ↓reduceDIte, Set.mem_ofPred_eq]
          have hget : setInterps[2 * r]'hlt = varEqConstQFLIA (2 * r) 1 := by
            have h := (hSI_info.2 r (by simpa [M] using hr)).1
            simp only [List.getElem_zipIdx, Nat.zero_add] at h
            exact h
          rw [hget, varEqConstQFLIA_holds (2 * r) (by omega) 1]
          simp [show 2 * r < 2 * M by omega]
        have hrel_i : ∀ i : ℕ,
            (c i ⟨2 * r, by omega⟩ = 1 ∧ c i ⟨2 * r + 1, by omega⟩ = f ⟨x, hwa.1⟩) ∨
            (c i ⟨2 * r, by omega⟩ = 0 ∧ c i ⟨2 * r + 1, by omega⟩ = 0) := by
          intro i
          have hi : i ∈ S (2 * r + 1) := huniv (Set.mem_univ i)
          have hlt : 2 * r + 1 < setInterps.length := by rw [hSI_len]; omega
          simp only [S, hlt, ↓reduceDIte, Set.mem_ofPred_eq] at hi
          have hget : setInterps[2 * r + 1]'hlt =
              .or (.and (varEqConstQFLIA (2 * r) 1) (eqVarsQFLIA (2 * r + 1) (2 * M + x)))
                  (.and (varEqConstQFLIA (2 * r) 0) (varEqConstQFLIA (2 * r + 1) 0)) := by
            have h := (hSI_info.2 r (by simpa [M] using hr)).2
            simp only [List.getElem_zipIdx, Nat.zero_add, hget_r] at h
            exact h
          rw [hget] at hi
          simpa only [QFLIAFormula.holds_or, QFLIAFormula.holds_and,
            varEqConstQFLIA_holds (d := 2 * M + D.numVars) (2 * r) (by omega) 1,
            varEqConstQFLIA_holds (d := 2 * M + D.numVars) (2 * r) (by omega) 0,
            varEqConstQFLIA_holds (d := 2 * M + D.numVars) (2 * r + 1) (by omega) 0,
            eqVarsQFLIA_holds (d := 2 * M + D.numVars) (2 * r + 1) (2 * M + x)
              (by omega) (by omega),
            appendFin_apply, show 2 * r < 2 * M by omega,
            show 2 * r + 1 < 2 * M by omega, show ¬ (2 * M + x < 2 * M) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left, Nat.cast_eq_one, Nat.cast_eq_zero] using hi
        let E : Finset ℕ := hfin_r.toFinset
        have hEF : E ⊆ F_sum := by
          intro i hi
          have h1 : c i ⟨2 * r, by omega⟩ = 1 := (hmem_S2r i).mp (hfin_r.mem_toFinset.mp hi)
          refine hF_supp i trivial ?_
          intro hzero
          have := congrFun hzero ⟨2 * r, by omega⟩
          simp [h1] at this
        have hσ_eval : σ ⟨2 * r + 1, by omega⟩ = E.card * f ⟨x, hwa.1⟩ := by
          have hsumF := hF_sum ⟨2 * r + 1, by omega⟩
          simp only [QFLIAFormula.holds_tt, ↓reduceIte] at hsumF
          rw [hsumF, ← Finset.sum_subset hEF]
          · calc ∑ i ∈ E, c i ⟨2 * r + 1, by omega⟩
                = ∑ i ∈ E, f ⟨x, hwa.1⟩ := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have h1 : c i ⟨2 * r, by omega⟩ = 1 :=
                    (hmem_S2r i).mp (hfin_r.mem_toFinset.mp hi)
                  rcases hrel_i i with ⟨_, hc⟩ | ⟨h0, _⟩
                  · exact hc
                  · omega
              _ = E.card * f ⟨x, hwa.1⟩ := by rw [Finset.sum_const, smul_eq_mul]
          · intro i _ hiE
            have hnot1 : c i ⟨2 * r, by omega⟩ ≠ 1 := fun h1 =>
              hiE (hfin_r.mem_toFinset.mpr ((hmem_S2r i).mpr h1))
            rcases hrel_i i with ⟨h1, _⟩ | ⟨_, h0⟩
            · exact absurd h1 hnot1
            · exact h0
        have hEcard : E.card = f ⟨y, hwa.2.1⟩ := by
          rw [← hcard1, Set.ncard_eq_toFinset_card _ hfin_r]
        simp only [DiophAtom.holds_mul, τ, hwa.1, hwa.2.1, hwa.2.2, ↓reduceDIte]
        rw [← hsum1, hσ_eval, hEcard, mul_comm]
  · simp only [diophToGenPowerSumsFree, hwfB]
    constructor
    · rintro ⟨hwf, _⟩
      exact absurd (List.all_eq_true.mpr fun a ha => (diophAtomWF_iff D.numVars a).mpr (hwf a ha))
        hwfB
    · intro h
      exact absurd h unsatGenPowerSumsFree_not_mem

/-! ### 4. Primitive recursiveness of `diophToGenPowerSumsFree` and Undecidability Corollary -/

private theorem primrec_extractMuls : Primrec extractMuls := by
  have hstep : Primrec₂ (fun (acc : List (ℕ × ℕ × ℕ)) (a : DiophAtom) =>
      match a with | .mul x y z => (x, y, z) :: acc | _ => acc) := by
    have hinr : Primrec (fun p : List (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) =>
        match p.2 with | .inl _ => p.1 | .inr t => t :: p.1) :=
      (Primrec.sumCasesOn Primrec.snd
        (Primrec.fst.comp Primrec.fst).to₂
        (Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).of_eq
        fun ⟨_, s⟩ => by cases s <;> rfl
    exact (Primrec.sumCasesOn ((Primrec.of_equiv (e := DiophAtom.equivSum)).comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst).to₂
      (hinr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun ⟨acc, a⟩ => by cases a <;> rfl
  have hrev : Primrec (fun atoms : List DiophAtom =>
      atoms.reverse.foldl (fun acc a =>
        match a with | .mul x y z => (x, y, z) :: acc | _ => acc) []) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const [])
      (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hrev.of_eq fun atoms => by
    have hfold : ∀ (l : List DiophAtom) (acc : List (ℕ × ℕ × ℕ)),
        l.reverse.foldl (fun s a => match a with | .mul x y z => (x, y, z) :: s | _ => s) acc =
          l.foldr (fun a s => match a with | .mul x y z => (x, y, z) :: s | _ => s) acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons a rest ih =>
        intro acc
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldr_cons]
        rw [ih acc]
    exact hfold atoms []

private theorem primrec_list_zipIdx {α : Type} [Primcodable α] :
    Primrec (fun l : List α => l.zipIdx 0) := by
  have hfold : Primrec (fun l : List α =>
      (l.foldl (fun (p : List (α × ℕ) × ℕ) a => ((a, p.2) :: p.1, p.2 + 1)) ([], 0)).1.reverse) :=
    Primrec.list_reverse.comp (Primrec.fst.comp
      (Primrec.list_foldl Primrec.id (Primrec.const ([], 0))
        (Primrec.pair
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.snd.comp Primrec.snd)
              (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).to₂))
  exact hfold.of_eq fun l => by
    have hinv : ∀ (l : List α) (acc : List (α × ℕ)) (k : ℕ),
        (l.foldl (fun (p : List (α × ℕ) × ℕ) a => ((a, p.2) :: p.1, p.2 + 1)) (acc, k)).1.reverse =
          acc.reverse ++ l.zipIdx k := by
      intro l
      induction l with
      | nil => intro acc k; simp
      | cons a rest ih =>
        intro acc k
        simp only [List.foldl_cons, List.zipIdx_cons, ih, List.reverse_cons, List.append_assoc,
          List.singleton_append]
    simpa using hinv l [] 0

private theorem primrec_list_flatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → List γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).flatMap (g a)) :=
  Primrec.list_flatMap hf hg

private theorem primrec_varEqConstQFLIA :
    Primrec₂ (fun (i c : ℕ) => varEqConstQFLIA i (c : ℤ)) := by
  apply primrec_qflia_of_toRPN
  have hrep : Primrec (fun n : ℕ => List.replicate n (Sum.inl 0 : ℕ ⊕ ℕ)) :=
    (Primrec.list_map Primrec.list_range (Primrec.const (Sum.inl 0)).to₂).of_eq fun n => by
      simp
  have hnegInt : Primrec (fun c : ℕ => intEquivSum (-(c : ℤ))) :=
    (Primrec.cond ((Primrec.eq.comp Primrec.id (Primrec.const 0)).decide)
      (Primrec.const (Sum.inl 0))
      (Primrec.sumInr.comp Primrec.pred)).of_eq fun c => by
        cases c <;> rfl
  have hposInt : Primrec (fun c : ℕ => intEquivSum (c : ℤ)) :=
    Primrec.sumInl.of_eq fun _ => rfl
  have h1 : Primrec (fun p : ℕ × ℕ => LinearIneq.mk (unitCoeffs p.1 (-1)) (-(p.2 : ℤ))) :=
    (primrec_linearIneq_mk_sum.comp
      (Primrec.list_append.comp (hrep.comp Primrec.fst) (Primrec.const [Sum.inr 0]))
      (hnegInt.comp Primrec.snd)).of_eq fun ⟨i, c⟩ => by
        apply LinearIneq.ext
        · simp [unitCoeffs_eq]
        · simp
  have h2 : Primrec (fun p : ℕ × ℕ => LinearIneq.mk (unitCoeffs p.1 1) (p.2 : ℤ)) :=
    (primrec_linearIneq_mk_sum.comp
      (Primrec.list_append.comp (hrep.comp Primrec.fst) (Primrec.const [Sum.inl 1]))
      (hposInt.comp Primrec.snd)).of_eq fun ⟨i, c⟩ => by
        apply LinearIneq.ext
        · simp [unitCoeffs_eq]
        · simp
  exact (Primrec.list_cons.comp (primrec_qfliaToken_atom.comp h1)
    (Primrec.list_cons.comp (primrec_qfliaToken_atom.comp h2) (Primrec.const [.and]))).of_eq
    fun ⟨i, c⟩ => (varEqConstQFLIA_toRPN i (c : ℤ)).symm

private theorem primrec_eqVarsQFLIA : Primrec₂ eqVarsQFLIA := by
  apply primrec_qflia_of_toRPN
  have hmax : Primrec (fun p : ℕ × ℕ => max p.1 p.2 + 1) :=
    (Primrec.succ.comp (Primrec.cond ((Primrec.nat_le.comp Primrec.fst Primrec.snd).decide)
      Primrec.snd Primrec.fst)).of_eq fun p => by
        by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_le]
  have h2c : ∀ (ci cj : ℤ),
      Primrec (fun p : ℕ × ℕ => (twoVarCoeffs p.1 p.2 ci cj).map intEquivSum) := fun ci cj => by
    have hbody : Primrec₂ (fun (p : ℕ × ℕ) (idx : ℕ) =>
        intEquivSum ((if idx == p.1 then ci else 0) + (if idx == p.2 then cj else 0))) := by
      refine Primrec₂.mk ?_
      have hi : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2 == q.1.1) :=
        (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide
      have hj : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2 == q.1.2) :=
        (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide
      exact (Primrec.cond hi
        (Primrec.cond hj (Primrec.const (intEquivSum (ci + cj))) (Primrec.const (intEquivSum ci)))
        (Primrec.cond hj (Primrec.const (intEquivSum cj)) (Primrec.const (intEquivSum 0)))).of_eq
        fun q => by
          by_cases h1 : q.2 == q.1.1 <;> by_cases h2 : q.2 == q.1.2 <;> simp [h1, h2]
    exact (Primrec.list_map (Primrec.list_range.comp hmax) hbody).of_eq fun p => by
      simp [twoVarCoeffs_eq, List.map_map, Function.comp_def]
  have h1 : Primrec (fun p : ℕ × ℕ => LinearIneq.mk (twoVarCoeffs p.1 p.2 (-1) 1) 0) :=
    (primrec_linearIneq_mk_sum.comp (h2c (-1) 1) (Primrec.const (Sum.inl 0))).of_eq fun p => by
      apply LinearIneq.ext <;> simp [List.map_map]
  have h2 : Primrec (fun p : ℕ × ℕ => LinearIneq.mk (twoVarCoeffs p.1 p.2 1 (-1)) 0) :=
    (primrec_linearIneq_mk_sum.comp (h2c 1 (-1)) (Primrec.const (Sum.inl 0))).of_eq fun p => by
      apply LinearIneq.ext <;> simp [List.map_map]
  exact (Primrec.list_cons.comp (primrec_qfliaToken_atom.comp h1)
    (Primrec.list_cons.comp (primrec_qfliaToken_atom.comp h2) (Primrec.const [.and]))).of_eq
    fun p => (eqVarsQFLIA_toRPN p.1 p.2).symm

private theorem primrec_addVarsEqQFLIA :
    Primrec (fun t : ℕ × ℕ × ℕ => addVarsEqQFLIA t.1 t.2.1 t.2.2) := by
  apply primrec_qflia_of_toRPN
  have hmax2 : Primrec₂ (fun a b : ℕ => max a b) :=
    (Primrec.cond ((Primrec.nat_le.comp Primrec.fst Primrec.snd).decide)
      Primrec.snd Primrec.fst).of_eq fun p => by
        by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_le]
  have hmax3 : Primrec (fun t : ℕ × ℕ × ℕ => max (max t.1 t.2.1) t.2.2 + 1) :=
    Primrec.succ.comp (hmax2.comp
      (hmax2.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  have h3c : ∀ (ci cj ck : ℤ),
      Primrec (fun t : ℕ × ℕ × ℕ => (threeVarCoeffs t.1 t.2.1 t.2.2 ci cj ck).map intEquivSum) :=
    fun ci cj ck => by
    have hbody : Primrec₂ (fun (t : ℕ × ℕ × ℕ) (idx : ℕ) =>
        intEquivSum ((if idx == t.1 then ci else 0) + (if idx == t.2.1 then cj else 0) +
          (if idx == t.2.2 then ck else 0))) := by
      refine Primrec₂.mk ?_
      have hi : Primrec (fun q : (ℕ × ℕ × ℕ) × ℕ => q.2 == q.1.1) :=
        (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide
      have hj : Primrec (fun q : (ℕ × ℕ × ℕ) × ℕ => q.2 == q.1.2.1) :=
        (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).decide
      have hk : Primrec (fun q : (ℕ × ℕ × ℕ) × ℕ => q.2 == q.1.2.2) :=
        (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).decide
      exact (Primrec.cond hi
        (Primrec.cond hj
          (Primrec.cond hk (Primrec.const (intEquivSum (ci + cj + ck)))
            (Primrec.const (intEquivSum (ci + cj))))
          (Primrec.cond hk (Primrec.const (intEquivSum (ci + ck)))
            (Primrec.const (intEquivSum ci))))
        (Primrec.cond hj
          (Primrec.cond hk (Primrec.const (intEquivSum (cj + ck)))
            (Primrec.const (intEquivSum cj)))
          (Primrec.cond hk (Primrec.const (intEquivSum ck))
            (Primrec.const (intEquivSum 0))))).of_eq fun q => by
          by_cases h1 : q.2 == q.1.1 <;> by_cases h2 : q.2 == q.1.2.1 <;>
            by_cases h3 : q.2 == q.1.2.2 <;> simp [h1, h2, h3]
    exact (Primrec.list_map (Primrec.list_range.comp hmax3) hbody).of_eq fun t => by
      simp [threeVarCoeffs, List.map_map, Function.comp_def]
  have h1 : Primrec (fun t : ℕ × ℕ × ℕ =>
      LinearIneq.mk (threeVarCoeffs t.1 t.2.1 t.2.2 1 1 (-1)) 0) :=
    (primrec_linearIneq_mk_sum.comp (h3c 1 1 (-1)) (Primrec.const (Sum.inl 0))).of_eq fun t => by
      apply LinearIneq.ext <;> simp [List.map_map]
  have h2 : Primrec (fun t : ℕ × ℕ × ℕ =>
      LinearIneq.mk (threeVarCoeffs t.1 t.2.1 t.2.2 (-1) (-1) 1) 0) :=
    (primrec_linearIneq_mk_sum.comp (h3c (-1) (-1) 1) (Primrec.const (Sum.inl 0))).of_eq fun t => by
      apply LinearIneq.ext <;> simp [List.map_map]
  exact (Primrec.list_cons.comp (primrec_qfliaToken_atom.comp h2)
    (Primrec.list_cons.comp (primrec_qfliaToken_atom.comp h1) (Primrec.const [.and]))).of_eq
    fun t => by simp [addVarsEqQFLIA]

private theorem primrec_qflia_and : Primrec₂ QFLIAFormula.and := by
  apply primrec_qflia_of_toRPN
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_qflia_toRPN.comp Primrec.snd)
      (primrec_qflia_toRPN.comp Primrec.fst))
    (Primrec.const [.and])).of_eq fun ⟨φ₁, φ₂⟩ => by simp

private theorem primrec_qflia_or : Primrec₂ QFLIAFormula.or := by
  apply primrec_qflia_of_toRPN
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_qflia_toRPN.comp Primrec.snd)
      (primrec_qflia_toRPN.comp Primrec.fst))
    (Primrec.const [.or])).of_eq fun ⟨φ₁, φ₂⟩ => by simp

private theorem primrec_conjQFLIA : Primrec conjQFLIA := by
  have hfold : Primrec (fun fs : List QFLIAFormula =>
      fs.reverse.foldl (fun acc φ => QFLIAFormula.and φ acc) .tt) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const QFLIAFormula.tt)
      (primrec_qflia_and.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  exact hfold.of_eq fun fs => by
    have hgen : ∀ (l : List QFLIAFormula) (acc : QFLIAFormula),
        l.reverse.foldl (fun s φ => QFLIAFormula.and φ s) acc =
          l.foldr QFLIAFormula.and acc := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons φ rest ih =>
        intro acc
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldr_cons, ih]
    have hconj : ∀ l : List QFLIAFormula, l.foldr QFLIAFormula.and .tt = conjQFLIA l := by
      intro l; induction l with | nil => rfl | cons φ rest ih => simp [conjQFLIA, ih]
    rw [hgen fs .tt, hconj]

private theorem primrec_setExpr_var : Primrec SetExpr.var := by
  apply primrec_setExpr_of_toRPN
  have htok : Primrec SetExprToken.var :=
    ((Primrec.of_equiv_symm (e := SetExprToken.equivSum)).comp Primrec.sumInr).of_eq fun _ => rfl
  exact (Primrec.list_cons.comp htok (Primrec.const [])).of_eq fun j => by simp

private theorem primrec_diophAtomsAllWF :
    Primrec (fun D : DiophSystem => D.atoms.all (diophAtomWF D.numVars)) := by
  have hnv : Primrec DiophSystem.numVars :=
    Primrec.fst.comp (Primrec.of_equiv (e := DiophSystem.equivProd))
  have hatoms : Primrec DiophSystem.atoms :=
    Primrec.snd.comp (Primrec.of_equiv (e := DiophSystem.equivProd))
  have hwfAtom : Primrec₂ diophAtomWF := by
    have hinl : Primrec₂ (fun (nv : ℕ) (p : ℕ × ℕ) => decide (p.1 < nv)) :=
      Primrec₂.mk (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).decide
    have htriple : Primrec₂ (fun (nv : ℕ) (t : ℕ × ℕ × ℕ) =>
        decide (t.1 < nv) && decide (t.2.1 < nv) && decide (t.2.2 < nv)) :=
      Primrec₂.mk <| Primrec.and.comp
        (Primrec.and.comp
          ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).decide)
          ((Primrec.nat_lt.comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst).decide))
        ((Primrec.nat_lt.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst).decide)
    have hinr : Primrec (fun p : ℕ × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) =>
        match p.2 with
        | .inl t => decide (t.1 < p.1) && decide (t.2.1 < p.1) && decide (t.2.2 < p.1)
        | .inr t => decide (t.1 < p.1) && decide (t.2.1 < p.1) && decide (t.2.2 < p.1)) :=
      (Primrec.sumCasesOn Primrec.snd
        (htriple.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (htriple.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
        fun ⟨_, s⟩ => by cases s <;> rfl
    exact (Primrec.sumCasesOn ((Primrec.of_equiv (e := DiophAtom.equivSum)).comp Primrec.snd)
      (hinl.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hinr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun ⟨nv, a⟩ => by cases a <;> rfl
  exact Primrec.list_all hatoms (hwfAtom.comp (hnv.comp Primrec.fst) Primrec.snd)

/-- The Hilbert's-tenth-problem reduction `diophToGenPowerSumsFree` is primitive recursive. -/
theorem primrec_diophToGenPowerSumsFree : Primrec diophToGenPowerSumsFree := by
  have hnv : Primrec DiophSystem.numVars :=
    Primrec.fst.comp (Primrec.of_equiv (e := DiophSystem.equivProd))
  have hatoms : Primrec DiophSystem.atoms :=
    Primrec.snd.comp (Primrec.of_equiv (e := DiophSystem.equivProd))
  have hwfAll : Primrec (fun D : DiophSystem => D.atoms.all (diophAtomWF D.numVars)) :=
    primrec_diophAtomsAllWF
  have hmuls : Primrec (fun D : DiophSystem => extractMuls D.atoms) :=
    primrec_extractMuls.comp hatoms
  have hM : Primrec (fun D : DiophSystem => (extractMuls D.atoms).length) :=
    Primrec.list_length.comp hmuls
  have hzip : Primrec (fun D : DiophSystem => (extractMuls D.atoms).zipIdx 0) :=
    primrec_list_zipIdx.comp hmuls
  have hSI : Primrec (fun D : DiophSystem =>
      ((extractMuls D.atoms).zipIdx 0).flatMap fun p =>
        let M := (extractMuls D.atoms).length
        [varEqConstQFLIA (2 * p.2) 1,
          .or (.and (varEqConstQFLIA (2 * p.2) 1) (eqVarsQFLIA (2 * p.2 + 1) (2 * M + p.1.1)))
              (.and (varEqConstQFLIA (2 * p.2) 0) (varEqConstQFLIA (2 * p.2 + 1) 0))]) := by
    apply primrec_list_flatMap hzip
    refine Primrec₂.mk ?_
    have hr : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => q.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hx : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have h2r : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => 2 * q.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) hr
    have h2r1 : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => 2 * q.2.2 + 1) :=
      Primrec.succ.comp h2r
    have h2Mx : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) =>
        2 * (extractMuls q.1.atoms).length + q.2.1.1) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hM.comp Primrec.fst)) hx
    have hf1 := primrec_varEqConstQFLIA.comp h2r (Primrec.const 1)
    have hf2 := primrec_qflia_or.comp
      (primrec_qflia_and.comp hf1 (primrec_eqVarsQFLIA.comp h2r1 h2Mx))
      (primrec_qflia_and.comp (primrec_varEqConstQFLIA.comp h2r (Primrec.const 0))
        (primrec_varEqConstQFLIA.comp h2r1 (Primrec.const 0)))
    exact Primrec.list_cons.comp hf1 (Primrec.list_cons.comp hf2 (Primrec.const []))
  have hCE : Primrec (fun D : DiophSystem =>
      (List.range (extractMuls D.atoms).length).map fun r => SetExpr.var (2 * r)) :=
    Primrec.list_map (Primrec.list_range.comp hM)
      (Primrec₂.mk (primrec_setExpr_var.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
  have hInc : Primrec (fun D : DiophSystem =>
      (List.range (extractMuls D.atoms).length).map fun r => (SetExpr.univ, SetExpr.var (2 * r +
        1))) :=
    Primrec.list_map (Primrec.list_range.comp hM)
      (Primrec₂.mk (Primrec.pair (Primrec.const SetExpr.univ)
        (primrec_setExpr_var.comp (Primrec.succ.comp
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))))
  have hMulC : Primrec (fun D : DiophSystem =>
      ((extractMuls D.atoms).zipIdx 0).flatMap fun p =>
        let M := (extractMuls D.atoms).length
        [varEqConstQFLIA (M + p.2) 1,
          eqVarsQFLIA p.2 (4 * M + p.1.2.1),
          eqVarsQFLIA (2 * M + 2 * p.2 + 1) (4 * M + p.1.2.2)]) := by
    apply primrec_list_flatMap hzip
    refine Primrec₂.mk ?_
    have hMd : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) =>
        (extractMuls q.1.atoms).length) :=
      hM.comp Primrec.fst
    have hr : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => q.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hy : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hz : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have h4M : Primrec (fun q : DiophSystem × ((ℕ × ℕ × ℕ) × ℕ) =>
        4 * (extractMuls q.1.atoms).length) :=
      Primrec.nat_mul.comp (Primrec.const 4) hMd
    have hc1 := primrec_varEqConstQFLIA.comp (Primrec.nat_add.comp hMd hr) (Primrec.const 1)
    have hc2 := primrec_eqVarsQFLIA.comp hr (Primrec.nat_add.comp h4M hy)
    have hc3 := primrec_eqVarsQFLIA.comp
      (Primrec.succ.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hMd)
        (Primrec.nat_mul.comp (Primrec.const 2) hr)))
      (Primrec.nat_add.comp h4M hz)
    exact Primrec.list_cons.comp hc1
      (Primrec.list_cons.comp hc2 (Primrec.list_cons.comp hc3 (Primrec.const [])))
  have hAtomC : Primrec (fun D : DiophSystem =>
      let M := (extractMuls D.atoms).length
      D.atoms.map fun a =>
        match a with
        | .const v k => varEqConstQFLIA (4 * M + v) k
        | .add v₁ v₂ v₃ => addVarsEqQFLIA (4 * M + v₁) (4 * M + v₂) (4 * M + v₃)
        | .mul _ _ _ => .tt) := by
    apply Primrec.list_map hatoms
    refine Primrec₂.mk ?_
    have h4M : Primrec (fun q : DiophSystem × DiophAtom => 4 * (extractMuls q.1.atoms).length) :=
      Primrec.nat_mul.comp (Primrec.const 4) (hM.comp Primrec.fst)
    have hinl : Primrec₂ (fun (m4 : ℕ) (p : ℕ × ℕ) => varEqConstQFLIA (m4 + p.1) p.2) :=
      Primrec₂.mk (primrec_varEqConstQFLIA.comp
        (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
    have hadd : Primrec₂ (fun (m4 : ℕ) (t : ℕ × ℕ × ℕ) =>
        addVarsEqQFLIA (m4 + t.1) (m4 + t.2.1) (m4 + t.2.2)) :=
      Primrec₂.mk (primrec_addVarsEqQFLIA.comp
        (Primrec.pair
          (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
          (Primrec.pair
            (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
    have hinr : Primrec (fun p : ℕ × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) =>
        match p.2 with
        | .inl t => addVarsEqQFLIA (p.1 + t.1) (p.1 + t.2.1) (p.1 + t.2.2)
        | .inr _ => QFLIAFormula.tt) :=
      (Primrec.sumCasesOn Primrec.snd
        (hadd.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
        (Primrec.const QFLIAFormula.tt).to₂).of_eq fun ⟨_, s⟩ => by cases s <;> rfl
    exact (Primrec.sumCasesOn ((Primrec.of_equiv (e := DiophAtom.equivSum)).comp Primrec.snd)
      (hinl.comp (h4M.comp Primrec.fst) Primrec.snd).to₂
      (hinr.comp (Primrec.pair (h4M.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun ⟨D, a⟩ => by cases a <;> rfl
  have hBA : Primrec (fun D : DiophSystem =>
      conjQFLIA (((extractMuls D.atoms).zipIdx 0).flatMap (fun p =>
          let M := (extractMuls D.atoms).length
          [varEqConstQFLIA (M + p.2) 1,
            eqVarsQFLIA p.2 (4 * M + p.1.2.1),
            eqVarsQFLIA (2 * M + 2 * p.2 + 1) (4 * M + p.1.2.2)]) ++
        D.atoms.map (fun a =>
          let M := (extractMuls D.atoms).length
          match a with
          | .const v k => varEqConstQFLIA (4 * M + v) k
          | .add v₁ v₂ v₃ => addVarsEqQFLIA (4 * M + v₁) (4 * M + v₂) (4 * M + v₃)
          | .mul _ _ _ => .tt))) :=
    primrec_conjQFLIA.comp (Primrec.list_append.comp hMulC hAtomC)
  have hgood : Primrec (fun D : DiophSystem =>
      GenPowerSumsFreeInstance.equivTuple.symm
        ((((2 * (extractMuls D.atoms).length, D.numVars, 0),
          (((extractMuls D.atoms).zipIdx 0).flatMap (fun p =>
              let M := (extractMuls D.atoms).length
              [varEqConstQFLIA (2 * p.2) 1,
                .or (.and (varEqConstQFLIA (2 * p.2) 1)
                      (eqVarsQFLIA (2 * p.2 + 1) (2 * M + p.1.1)))
                    (.and (varEqConstQFLIA (2 * p.2) 0) (varEqConstQFLIA (2 * p.2 + 1) 0))]),
            .tt)),
          (((List.range (extractMuls D.atoms).length).map fun r => SetExpr.var (2 * r),
            (List.range (extractMuls D.atoms).length).map fun r =>
              (SetExpr.univ, SetExpr.var (2 * r + 1))),
            conjQFLIA (((extractMuls D.atoms).zipIdx 0).flatMap (fun p =>
                let M := (extractMuls D.atoms).length
                [varEqConstQFLIA (M + p.2) 1,
                  eqVarsQFLIA p.2 (4 * M + p.1.2.1),
                  eqVarsQFLIA (2 * M + 2 * p.2 + 1) (4 * M + p.1.2.2)]) ++
              D.atoms.map (fun a =>
                let M := (extractMuls D.atoms).length
                match a with
                | .const v k => varEqConstQFLIA (4 * M + v) k
                | .add v₁ v₂ v₃ => addVarsEqQFLIA (4 * M + v₁) (4 * M + v₂) (4 * M + v₃)
                | .mul _ _ _ => .tt)))))) :=
    (Primrec.of_equiv_symm (e := GenPowerSumsFreeInstance.equivTuple)).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) hM)
            (Primrec.pair hnv (Primrec.const 0)))
          (Primrec.pair hSI (Primrec.const QFLIAFormula.tt)))
        (Primrec.pair (Primrec.pair hCE hInc) hBA))
  exact (Primrec.cond hwfAll hgood (Primrec.const unsatGenPowerSumsFree)).of_eq fun D => by
    simp only [diophToGenPowerSumsFree]
    cases h : D.atoms.all (diophAtomWF D.numVars) <;> rfl

/-- **Corollary (`main.tex:195-204`, Eq. 2)**: satisfiability of generalised powers with sums and
shared free variables is undecidable (unconditional under standard Lean axioms). -/
theorem genPowerSumsFree_undecidable :
    ¬ ComputablePred (· ∈ GenPowerSumsFreeSat) := by
  intro hdec
  exact hilbert_tenth_undecidable
    (ComputablePred.computable_of_manyOneReducible
      ⟨diophToGenPowerSumsFree, primrec_diophToGenPowerSumsFree.to_comp,
        diophToGenPowerSumsFree_sat_iff⟩ hdec)

/-- **Corollary (`main.tex:195-204`, Eq. 2, Turing-machine form)**: no multi-tape Turing machine
decides `GenPowerSumsFreeSat` under its canonical binary encoding `encGenPowerSumsFree`. -/
theorem genPowerSumsFree_not_isDecidable :
    ¬ Turing.MultiTapeTM.IsDecidable GenPowerSumsFreeSat encGenPowerSumsFree :=
  fun h => genPowerSumsFree_undecidable (h.computablePred computable_encGenPowerSumsFree)

/-- Unconditional non-degenerate intended-domain witness for `GenPowerSumsFreeSat`, encoding
`3 * 4 = 12` and `3 + 4 = 7` via `diophToGenPowerSumsFree`. -/
theorem genPowerSumsFreeSat_nondegenerate_witness :
    ∃ P ∈ GenPowerSumsFreeSat,
      0 < P.numArrays ∧ 0 < P.numFree ∧ 0 < P.setInterps.length ∧
      0 < P.cardExprs.length ∧ 0 < P.inclusions.length := by
  let D : DiophSystem :=
    ⟨4, [.const 0 3, .const 1 4, .mul 0 1 2, .add 0 1 3]⟩
  have hD : DiophSat D := by
    refine ⟨?_, fun v => match v with | 0 => 3 | 1 => 4 | 2 => 12 | 3 => 7 | _ => 0, ?_⟩
    · intro a ha
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add, DiophAtom.wellFormed_mul, D]
    · intro a ha
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp [DiophAtom.holds_const, DiophAtom.holds_add, DiophAtom.holds_mul]
  refine ⟨diophToGenPowerSumsFree D, (diophToGenPowerSumsFree_sat_iff D).mp hD, ?_⟩
  decide

/-! ### 4. Undecidability of `P((ℕ, +, *), ℕ)` (`main.tex:173`) -/

/-- Generalised power with cardinalities over `(ℕ, +, *)` and index set `ℕ`: extends
`GenPowerCardInstance` with element multiplication constraints `f_{x} * f_{y} = f_{z}` on the
element parameters `f`. -/
@[ext]
structure GenPowerCardMulInstance where
  /-- Underlying `P((ℕ, QFLIA), ℕ)` instance. -/
  base : GenPowerCardInstance
  /-- Element multiplication triples `(x, y, z)` requiring `f_x * f_y = f_z`. -/
  mulAtoms : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Satisfiability of a `GenPowerCardMulInstance` in `P((ℕ, +, *), ℕ)`. -/
@[expose] def GenPowerCardMulSat : Set GenPowerCardMulInstance :=
  {P | ∃ (a : Fin P.base.numArrays → ℕ → ℕ) (f : Fin P.base.numParams → ℕ)
      (extra : Fin P.base.extraVars → ℕ),
    let S : ℕ → Set ℕ := fun r =>
      if hr : r < P.base.setInterps.length then
        {i : ℕ | (P.base.setInterps[r]).Holds (appendFin (fun j => a j i) f)}
      else ∅
    (∀ T ∈ P.base.cardExprs, (T.evalSet S).Finite) ∧
    (∀ t ∈ P.mulAtoms, ∃ (hx : t.1 < P.base.numParams) (hy : t.2.1 < P.base.numParams)
      (hz : t.2.2 < P.base.numParams), f ⟨t.1, hx⟩ * f ⟨t.2.1, hy⟩ = f ⟨t.2.2, hz⟩) ∧
    let cardVals : List ℕ := P.base.cardExprs.map fun T => (T.evalSet S).ncard
    let incVals : List ℕ := P.base.inclusions.map fun ef =>
      by classical exact if ef.1.evalSet S ⊆ ef.2.evalSet S then 1 else 0
    P.base.baFormula.eval (cardVals ++ incVals ++ List.ofFn f ++ List.ofFn extra) = true}

/-- Tuple equivalence for `GenPowerCardInstance`. -/
@[expose] def GenPowerCardInstance.equivTuple :
    GenPowerCardInstance ≃
      ((ℕ × ℕ × ℕ) × List QFLIAFormula) ×
      ((List SetExpr × List (SetExpr × SetExpr)) × QFLIAFormula) where
  toFun P :=
    (((P.numArrays, P.numParams, P.extraVars), P.setInterps),
      ((P.cardExprs, P.inclusions), P.baFormula))
  invFun p := ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.1.2, p.2.1.1, p.2.1.2, p.2.2⟩
  left_inv P := by cases P; rfl
  right_inv _ := rfl

/-- Local `Primcodable` instance for `GenPowerCardInstance` via
`GenPowerCardInstance.equivTuple`. -/
local instance instPrimcodableGenPowerCardInstance : Primcodable GenPowerCardInstance :=
  Primcodable.ofEquiv _ GenPowerCardInstance.equivTuple

/-- Tuple equivalence for `GenPowerCardMulInstance`. -/
@[expose] def GenPowerCardMulInstance.equivTuple :
    GenPowerCardMulInstance ≃ GenPowerCardInstance × List (ℕ × ℕ × ℕ) where
  toFun P := (P.base, P.mulAtoms)
  invFun p := ⟨p.1, p.2⟩
  left_inv P := by cases P; rfl
  right_inv _ := rfl

/-- Scoped `Primcodable` instance for `GenPowerCardMulInstance` via
`GenPowerCardMulInstance.equivTuple`. -/
scoped instance instPrimcodableGenPowerCardMulInstance : Primcodable GenPowerCardMulInstance :=
  Primcodable.ofEquiv _ GenPowerCardMulInstance.equivTuple

/-- Reduction from `DiophSystem` to `GenPowerCardMulInstance` (`P((ℕ, +, *), ℕ)`). -/
@[expose] def diophToGenPowerCardMul (D : DiophSystem) : GenPowerCardMulInstance :=
  if D.atoms.all (diophAtomWF D.numVars) then
    let atomConstrs : List QFLIAFormula :=
      D.atoms.map fun a =>
        match a with
        | .const v k => varEqConstQFLIA v k
        | .add v₁ v₂ v₃ => addVarsEqQFLIA v₁ v₂ v₃
        | .mul _ _ _ => .tt
    { base :=
        { numArrays := 0
          numParams := D.numVars
          extraVars := 0
          setInterps := []
          cardExprs := []
          inclusions := []
          baFormula := conjQFLIA atomConstrs }
      mulAtoms := extractMuls D.atoms }
  else
    ⟨unsatGenPowerCard, []⟩

private lemma conjQFLIA_holds_iff (l : List QFLIAFormula) {d : ℕ} (v : Fin d → ℕ) :
    (conjQFLIA l).Holds v ↔ ∀ φ ∈ l, φ.Holds v := by
  induction l with
  | nil => simp [conjQFLIA]
  | cons φ rest ih => simp [conjQFLIA, QFLIAFormula.holds_and, ih]

theorem diophToGenPowerCardMul_sat_iff (D : DiophSystem) :
    DiophSat D ↔ diophToGenPowerCardMul D ∈ GenPowerCardMulSat := by
  by_cases hwf : D.atoms.all (diophAtomWF D.numVars) = true
  · have hwfAll : ∀ a ∈ D.atoms, a.WellFormed D.numVars := fun a ha =>
      (diophAtomWF_iff D.numVars a).mp (List.all_eq_true.mp hwf a ha)
    simp only [diophToGenPowerCardMul, hwf, ↓reduceIte, GenPowerCardMulSat, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, x, hx⟩
      refine ⟨Fin.elim0, fun j => x j.1, Fin.elim0, fun _ h => by simp at h, ?_, ?_⟩
      · intro t ht
        obtain ⟨hx', hy', hz'⟩ := hwfAll _ ((extractMuls_mem_iff D.atoms t.1 t.2.1 t.2.2).mp ht)
        have hm := hx (.mul t.1 t.2.1 t.2.2) ((extractMuls_mem_iff D.atoms t.1 t.2.1 t.2.2).mp ht)
        rw [DiophAtom.holds_mul] at hm
        exact ⟨hx', hy', hz', hm⟩
      · simp only [List.map_nil, List.nil_append, List.ofFn_zero, List.append_nil]
        rw [QFLIAFormula.eval_ofFn_iff, conjQFLIA_holds_iff]
        intro φ hφ
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
        cases a with
        | const v k =>
          have hv := hwfAll _ ha; rw [DiophAtom.wellFormed_const] at hv
          have hc := hx _ ha; rw [DiophAtom.holds_const] at hc
          rw [varEqConstQFLIA_holds v hv k]; exact congrArg Int.ofNat hc
        | add v₁ v₂ v₃ =>
          obtain ⟨h1, h2, h3⟩ := (DiophAtom.wellFormed_add D.numVars v₁ v₂ v₃).mp (hwfAll _ ha)
          have ha' := hx _ ha; rw [DiophAtom.holds_add] at ha'
          rw [addVarsEqQFLIA_holds v₁ v₂ v₃ h1 h2 h3]; exact ha'
        | mul _ _ _ => simp
    · rintro ⟨_, f, _, _, hmul, hba⟩
      refine ⟨hwfAll, fun v => if hv : v < D.numVars then f ⟨v, hv⟩ else 0, fun a ha => ?_⟩
      simp only [List.map_nil, List.nil_append, List.ofFn_zero, List.append_nil] at hba
      rw [QFLIAFormula.eval_ofFn_iff, conjQFLIA_holds_iff] at hba
      cases a with
      | const v k =>
        have hv := hwfAll _ ha; rw [DiophAtom.wellFormed_const] at hv
        have hf := hba _ (List.mem_map.mpr ⟨.const v k, ha, rfl⟩)
        rw [varEqConstQFLIA_holds v hv k] at hf
        rw [DiophAtom.holds_const]; simp only [hv, ↓reduceDIte]
        exact Int.ofNat_inj.mp hf
      | add v₁ v₂ v₃ =>
        obtain ⟨h1, h2, h3⟩ := (DiophAtom.wellFormed_add D.numVars v₁ v₂ v₃).mp (hwfAll _ ha)
        have hf := hba _ (List.mem_map.mpr ⟨.add v₁ v₂ v₃, ha, rfl⟩)
        rw [addVarsEqQFLIA_holds v₁ v₂ v₃ h1 h2 h3] at hf
        rw [DiophAtom.holds_add]; simp only [h1, h2, h3, ↓reduceDIte]
        exact hf
      | mul x y z =>
        obtain ⟨hx, hy, hz, hxyz⟩ := hmul (x, y, z) ((extractMuls_mem_iff D.atoms x y z).mpr ha)
        rw [DiophAtom.holds_mul]; simp only [hx, hy, hz, ↓reduceDIte]
        exact hxyz
  · have hfalse : D.atoms.all (diophAtomWF D.numVars) = false := Bool.eq_false_iff.mpr hwf
    simp only [diophToGenPowerCardMul, hfalse, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨hwf', _⟩
      exact absurd (List.all_eq_true.mpr fun a ha => (diophAtomWF_iff D.numVars a).mpr (hwf' a ha))
        hwf
    · rintro ⟨_, _, _, _, _, hba⟩
      exact False.elim (Bool.false_ne_true hba)

theorem primrec_diophToGenPowerCardMul : Primrec diophToGenPowerCardMul := by
  have hnv : Primrec DiophSystem.numVars :=
    Primrec.fst.comp (Primrec.of_equiv (e := DiophSystem.equivProd))
  have hatoms : Primrec DiophSystem.atoms :=
    Primrec.snd.comp (Primrec.of_equiv (e := DiophSystem.equivProd))
  have hwfAll : Primrec (fun D : DiophSystem => D.atoms.all (diophAtomWF D.numVars)) :=
    primrec_diophAtomsAllWF
  have hmuls : Primrec (fun D : DiophSystem => extractMuls D.atoms) :=
    primrec_extractMuls.comp hatoms
  have hAtomC : Primrec (fun D : DiophSystem =>
      D.atoms.map fun a =>
        match a with
        | .const v k => varEqConstQFLIA v k
        | .add v₁ v₂ v₃ => addVarsEqQFLIA v₁ v₂ v₃
        | .mul _ _ _ => .tt) := by
    apply Primrec.list_map hatoms
    refine Primrec₂.mk ?_
    have hconst : Primrec (fun p : ℕ × ℕ => varEqConstQFLIA p.1 p.2) :=
      primrec_varEqConstQFLIA.comp Primrec.fst Primrec.snd
    have hinr : Primrec (fun s : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) =>
        match s with
        | .inl t => addVarsEqQFLIA t.1 t.2.1 t.2.2
        | .inr _ => QFLIAFormula.tt) :=
      (Primrec.sumCasesOn Primrec.id
        (primrec_addVarsEqQFLIA.comp Primrec.snd).to₂
        (Primrec.const QFLIAFormula.tt).to₂).of_eq fun s => by cases s <;> rfl
    exact (Primrec.sumCasesOn ((Primrec.of_equiv (e := DiophAtom.equivSum)).comp Primrec.snd)
      (hconst.comp Primrec.snd).to₂
      (hinr.comp Primrec.snd).to₂).of_eq fun ⟨D, a⟩ => by cases a <;> rfl
  have hba : Primrec (fun D : DiophSystem =>
      conjQFLIA (D.atoms.map fun a =>
        match a with
        | .const v k => varEqConstQFLIA v k
        | .add v₁ v₂ v₃ => addVarsEqQFLIA v₁ v₂ v₃
        | .mul _ _ _ => .tt)) :=
    primrec_conjQFLIA.comp hAtomC
  have hbase : Primrec (fun D : DiophSystem =>
      ({ numArrays := 0, numParams := D.numVars, extraVars := 0, setInterps := [],
         cardExprs := [], inclusions := [],
         baFormula := conjQFLIA (D.atoms.map fun a =>
           match a with
           | .const v k => varEqConstQFLIA v k
           | .add v₁ v₂ v₃ => addVarsEqQFLIA v₁ v₂ v₃
           | .mul _ _ _ => .tt) } : GenPowerCardInstance)) :=
    (Primrec.of_equiv_symm (e := GenPowerCardInstance.equivTuple)).comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (Primrec.const 0) (Primrec.pair hnv (Primrec.const 0)))
          (Primrec.const []))
        (Primrec.pair (Primrec.const ([], [])) hba))
  have hgood : Primrec (fun D : DiophSystem =>
      GenPowerCardMulInstance.equivTuple.symm
        ({ numArrays := 0, numParams := D.numVars, extraVars := 0, setInterps := [],
           cardExprs := [], inclusions := [],
           baFormula := conjQFLIA (D.atoms.map fun a =>
             match a with
             | .const v k => varEqConstQFLIA v k
             | .add v₁ v₂ v₃ => addVarsEqQFLIA v₁ v₂ v₃
             | .mul _ _ _ => .tt) },
         extractMuls D.atoms)) :=
    (Primrec.of_equiv_symm (e := GenPowerCardMulInstance.equivTuple)).comp
      (Primrec.pair hbase hmuls)
  exact (Primrec.cond hwfAll hgood (Primrec.const ⟨unsatGenPowerCard, []⟩)).of_eq fun D => by
    simp only [diophToGenPowerCardMul]
    cases h : D.atoms.all (diophAtomWF D.numVars) <;> rfl

/-- **Section 3 undecidability of `P((ℕ, +, ·), ℕ)` (`main.tex:173`)**: when the element
structure includes multiplication `(ℕ, +, *)`, `Th_{∃*}(P(A, ℕ))` is undecidable (hence not in
`NP`), explaining why `genPowerCard_mem_NP` instantiates `A = (ℕ, QFLIA)`. -/
theorem genPowerCard_with_mul_undecidable :
    ¬ ComputablePred (· ∈ GenPowerCardMulSat) := by
  intro hdec
  exact hilbert_tenth_undecidable
    (ComputablePred.computable_of_manyOneReducible
      ⟨diophToGenPowerCardMul, primrec_diophToGenPowerCardMul.to_comp,
        diophToGenPowerCardMul_sat_iff⟩ hdec)

/-- Non-degenerate witness for `GenPowerCardMulSat` (`3 * 4 = 12` and `3 + 4 = 7`). -/
theorem genPowerCardMulSat_nondegenerate_witness :
    ∃ P ∈ GenPowerCardMulSat, 0 < P.base.numParams ∧ 0 < P.mulAtoms.length := by
  let D : DiophSystem :=
    ⟨4, [.const 0 3, .const 1 4, .mul 0 1 2, .add 0 1 3]⟩
  have hD : DiophSat D := by
    refine ⟨?_, fun v => match v with | 0 => 3 | 1 => 4 | 2 => 12 | 3 => 7 | _ => 0, ?_⟩
    · intro a ha
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add, DiophAtom.wellFormed_mul, D]
    · intro a ha
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        simp [DiophAtom.holds_const, DiophAtom.holds_add, DiophAtom.holds_mul]
  refine ⟨diophToGenPowerCardMul D, (diophToGenPowerCardMul_sat_iff D).mp hD, ?_⟩
  decide

end

end Papers.arxiv_2311_06582
