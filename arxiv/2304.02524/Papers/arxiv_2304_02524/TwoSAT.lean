module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.TwoSATSpec

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi

/-!
# Section 2.2 (Part 2): Lemma 4, Theorem 2, Corollary 1, and Corollary 2

This module completes Section 2.2 (`qpl_paper.tex:317–362`) of Laakkonen, Meichanetzidis, and van
de Wetering (`arXiv:2304.02524`):

- **Lemma 4 (, `qpl_paper.tex:317–328`)**: polynomial-time reduction
  `toTwoSATFixM` for `M > 2` (`satto2satfixk`).
- **Theorem 2 (, `qpl_paper.tex:330–345`)**: `#_M 2SAT` is `#_M P`-complete for
  all `M ≥ 2`, and `#2SAT` is `#P`-complete (`satto2sat_part1`, `satto2sat_part2`).
- **Corollary 1 (`qpl_paper.tex:347–353`)**: `#_M PL-2SAT` is `#_M P`-complete for all `M ≥ 2`, and
  `#PL-2SAT` is `#P`-complete (`planarTwoSAT_complete`).
- **Corollary 2 (`qpl_paper.tex:355–361`)**: `#_M BI-2SAT` is `#_M P`-complete for all `M ≥ 2`, and
  `#BI-2SAT` is `#P`-complete (`bipartiteTwoSAT_complete`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Lemma 4: `M > 2` Reduction to `2SAT` -/

/-- Compiler `toTwoSATFixM M φ` for **Lemma 4** (`M > 2`): sets `K = max 2 (M - 1)` and replaces
each normalized clause `c_j` by `K` chain variables `y_{j, 0..K-1}` with hub `2`-clauses
`(¬l ∨ ¬y_{j, 0})` (`l ∈ c_j`) and chain `2`-clauses `(y_{j, s} ∨ ¬y_{j, s + 1})` (`0 ≤ s < K - 1`).
-/
def toTwoSATFixM (M : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  let K := max 2 (M - 1)
  if φ.wellFormed then
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    let hubClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * K, false)]
    let chainClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (List.range (K - 1)).map fun s ↦
          [(n + j * K + s, true), (n + j * K + s + 1, false)]
    ⟨n + m * K, hubClauses ++ chainClauses⟩
  else
    unsatTwoSATCNF

private lemma computableInPolyTime_max2_pred :
    ComputableInPolyTime (fun n : ℕ ↦ max 2 (n - 1)) encUnary encUnary := by
  have hcond : ComputableInPolyTime (fun n : ℕ ↦ decide (n < 4)) encUnary encBool :=
    ComputableInPolyTime.binary_lt' ComputableInPolyTime.unary_to_binary
      (ComputableInPolyTime.const 4)
  have hbr := hcond.ite (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.unary_sub' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  exact hbr.of_enc_eq fun n ↦ by rcases n with _ | _ | _ | _ | k <;> rfl

private lemma computableInPolyTime_twoClausePair :
    ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ ↦ ([p.1, p.2] : Clause ℕ))
      (encPair (encPair encNat encBool) (encPair encNat encBool)) (encClause encNat) := by
  fun_prop

private lemma computableInPolyTime_toTwoSATFixM_aux
    (KOf : DeclaredCNF × ℕ → ℕ)
    (hK : ComputableInPolyTime KOf (encPair encUnaryDeclaredCNF encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : DeclaredCNF × ℕ ↦
        if p.1.wellFormed then
          let Cs := normCNF p.1.numVars p.1.formula
          let n := p.1.numVars
          let m := Cs.length
          let hubClauses : CNF ℕ :=
            (List.range m).flatMap fun j ↦
              (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * KOf p, false)]
          let chainClauses : CNF ℕ :=
            (List.range m).flatMap fun j ↦
              (List.range (KOf p - 1)).map fun s ↦
                [(n + j * KOf p + s, true), (n + j * KOf p + s + 1, false)]
          DeclaredCNF.mk (n + m * KOf p) (hubClauses ++ chainClauses)
        else unsatTwoSATCNF)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF := by
  let CsOf (p : DeclaredCNF × ℕ) : CNF ℕ := normCNF p.1.numVars p.1.formula
  let nOf (p : DeclaredCNF × ℕ) : ℕ := p.1.numVars
  let mOf (p : DeclaredCNF × ℕ) : ℕ := (CsOf p).length
  have hphi := ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary
  have hCs : ComputableInPolyTime CsOf (encPair encUnaryDeclaredCNF encUnary) encCNF :=
    computableInPolyTime_normCNF.comp hphi
  have hn : ComputableInPolyTime nOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    computableInPolyTime_declaredNumVars.comp hphi
  have hm : ComputableInPolyTime mOf (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    CNF.computableInPolyTime_length hCs
  have hmK := computableInPolyTime_unary_mul hm hK
  have hN' : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ nOf p + mOf p * KOf p)
      (encPair encUnaryDeclaredCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hn hmK
  have hrngM : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ List.range (mOf p))
      (encPair encUnaryDeclaredCNF encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp hm
  have hq1 := ComputableInPolyTime.fst (encPair encUnaryDeclaredCNF encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encUnaryDeclaredCNF encUnary) encUnary
  have hjK := computableInPolyTime_unary_mul hj (hK.comp hq1)
  have hnq1 := hn.comp hq1
  have hy0U : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ nOf q.1 + q.2 * KOf q.1)
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hnq1 hjK
  have hy0B := ComputableInPolyTime.unary_to_binary.comp hy0U
  have hc_get : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ (CsOf q.1).getD q.2 [])
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encClause encNat) :=
    ComputableInPolyTime.listGetDWithInput (hCs.comp hq1) hj []
  have hpart1 : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦
        ((CsOf q.1).getD q.2 []).map fun l ↦
          ([(l.1, !l.2), (nOf q.1 + q.2 * KOf q.1, false)] : Clause ℕ))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encCNF := by
    refine ComputableInPolyTime.mapWithInput hc_get ?_
    have hy0B' := hy0B.comp (ComputableInPolyTime.fst
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
    have hl1 : ComputableInPolyTime
        (fun r : ((DeclaredCNF × ℕ) × ℕ) × Literal ℕ ↦ (r.2.1, !r.2.2))
        (encPair (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encPair encNat encBool))
        (encPair encNat encBool) := by fun_prop
    have hl2 := hy0B'.prod (ComputableInPolyTime.const (encOut := encBool) false)
    exact (computableInPolyTime_twoClausePair.comp (hl1.prod hl2)).of_enc_eq fun _ ↦ rfl
  have hrngK : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦ List.range (KOf q.1 - 1))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' (hK.comp hq1) (ComputableInPolyTime.const 1))
  have hpart2 : ComputableInPolyTime
      (fun q : (DeclaredCNF × ℕ) × ℕ ↦
        (List.range (KOf q.1 - 1)).map fun s ↦
          ([(nOf q.1 + q.2 * KOf q.1 + s, true),
            (nOf q.1 + q.2 * KOf q.1 + s + 1, false)] : Clause ℕ))
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encCNF := by
    refine ComputableInPolyTime.mapWithInput hrngK ?_
    have hy0U' := hy0U.comp (ComputableInPolyTime.fst
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary)
    have hs := ComputableInPolyTime.snd
      (encPair (encPair encUnaryDeclaredCNF encUnary) encUnary) encUnary
    have hu1 := ComputableInPolyTime.unary_add' hy0U' hs
    have hu2 := ComputableInPolyTime.unary_add' hu1 (ComputableInPolyTime.const 1)
    have hb1 := (ComputableInPolyTime.unary_to_binary.comp hu1).prod
      (ComputableInPolyTime.const (encOut := encBool) true)
    have hb2 := (ComputableInPolyTime.unary_to_binary.comp hu2).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact (computableInPolyTime_twoClausePair.comp (hb1.prod hb2)).of_enc_eq fun _ ↦ rfl
  have hhub := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : DeclaredCNF × ℕ) (j : ℕ) ↦
      ((CsOf p).getD j []).map fun l ↦
        ([(l.1, !l.2), (nOf p + j * KOf p, false)] : Clause ℕ)) hrngM hpart1
  have hchain := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : DeclaredCNF × ℕ) (j : ℕ) ↦
      (List.range (KOf p - 1)).map fun s ↦
        ([(nOf p + j * KOf p + s, true), (nOf p + j * KOf p + s + 1, false)] : Clause ℕ))
    hrngM hpart2
  have hclauses := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hhub.prod hchain)
  have hbranch := computableInPolyTime_declaredCNFMk hN' hclauses
  have hwf := computableInPolyTime_declaredWellFormed.comp hphi
  exact (hwf.ite hbranch (ComputableInPolyTime.const unsatTwoSATCNF)).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_toTwoSATFixM :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ toTwoSATFixM p.2 p.1)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF :=
  (computableInPolyTime_toTwoSATFixM_aux (fun p ↦ max 2 (p.2 - 1))
    (computableInPolyTime_max2_pred.comp
      (ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary))).of_enc_eq fun _ ↦ rfl

private lemma twoSATFixM_clause_shape {M : ℕ} {φ : DeclaredCNF} (hwf : φ.WellFormed)
    {c : Clause ℕ} (hc : c ∈ (toTwoSATFixM M φ).formula) :
    let K := max 2 (M - 1)
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    (∃ (j : ℕ) (hj : j < m), ∃ l ∈ Cs[j]'hj,
      c = [(l.1, !l.2), (n + j * K, false)]) ∨
    (∃ j < m, ∃ s < K - 1,
      c = [(n + j * K + s, true), (n + j * K + s + 1, false)]) := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  simp only [toTwoSATFixM, hwft, ↓reduceIte, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map] at hc
  rcases hc with ⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, s, hs, rfl⟩
  · rw [List.getD_eq_getElem _ _ hj] at hl
    exact Or.inl ⟨j, hj, l, hl, rfl⟩
  · exact Or.inr ⟨j, hj, s, hs, rfl⟩

theorem toTwoSATFixM_wellFormed (M : ℕ) (φ : DeclaredCNF) :
    (toTwoSATFixM M φ).WellFormed := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    set K := max 2 (M - 1)
    have hK2 : 2 ≤ K := le_max_left 2 _
    rcases twoSATFixM_clause_shape hwf hc with ⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, s, hs, rfl⟩
    · simp only [toTwoSATFixM, hwft, ↓reduceIte]
      have hlv : l.1 < φ.numVars :=
        Finset.mem_range.mp (vars_normCNF_subset φ.numVars φ.formula
          (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
      have hmul : (j + 1) * max 2 (M - 1) ≤
          (normCNF φ.numVars φ.formula).length * max 2 (M - 1) :=
        Nat.mul_le_mul_right _ hj
      have hK2' : 2 ≤ max 2 (M - 1) := le_max_left 2 _
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nlinarith
    · simp only [toTwoSATFixM, hwft, ↓reduceIte]
      have hmul : j * max 2 (M - 1) + max 2 (M - 1) ≤
          (normCNF φ.numVars φ.formula).length * max 2 (M - 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (max 2 (M - 1)) hj
      have hs' : s + 1 < max 2 (M - 1) := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simpa [toTwoSATFixM, hwff] using unsatTwoSATCNF_wellFormed

theorem toTwoSATFixM_isKSAT {k : ℕ} (hk : 2 ≤ k) (M : ℕ) (φ : DeclaredCNF) :
    IsKSAT k (toTwoSATFixM M φ) := by
  by_cases hwf : φ.WellFormed
  · refine ⟨toTwoSATFixM_wellFormed M φ, fun c hc ↦ ?_⟩
    rcases twoSATFixM_clause_shape hwf hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      (simp; omega)
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simpa [toTwoSATFixM, hwff] using unsatTwoSATCNF_isKSAT hk

theorem toTwoSATFixM_isBipartite (M : ℕ) (φ : DeclaredCNF) :
    IsBipartiteCNF (toTwoSATFixM M φ) := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    let K := max 2 (M - 1)
    have hK2 : 2 ≤ K := le_max_left 2 _
    let φ' := toTwoSATFixM M φ
    have hwf' := toTwoSATFixM_wellFormed M φ
    let n := φ.numVars
    let m := (normCNF n φ.formula).length
    have hN : φ'.numVars = n + m * K := by simp [φ', toTwoSATFixM, hwft, n, m, K]
    let part (w : Fin φ'.numVars) : Bool :=
      decide (n ≤ w.1 ∧ ((w.1 - n) % K) % 2 = 0)
    refine isBipartiteCNF_of_twoClause_part hwf' part fun c hc ↦ ?_
    rcases twoSATFixM_clause_shape hwf hc with ⟨j, hj, l, hl, rfl⟩ | ⟨j, hj, s, hs, rfl⟩
    · have hl_lt : l.1 < n :=
        Finset.mem_range.mp (vars_normCNF_subset n φ.formula
          (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
      have hy_lt : n + j * K < φ'.numVars := by
        rw [hN]; have := Nat.mul_le_mul_right K hj; nlinarith
      refine ⟨⟨l.1, by rw [hN]; omega⟩, ⟨n + j * K, hy_lt⟩, !l.2, false, rfl, ?_⟩
      have h1 : part ⟨l.1, by rw [hN]; omega⟩ = false := by simp [part, Nat.not_le.mpr hl_lt]
      have h2 : part ⟨n + j * K, hy_lt⟩ = true := by simp [part, K]
      rw [h1, h2]; decide
    · have hmul : j * max 2 (M - 1) + max 2 (M - 1) ≤
          (normCNF φ.numVars φ.formula).length * max 2 (M - 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (max 2 (M - 1)) hj
      have hs' : s + 1 < max 2 (M - 1) := by omega
      have hs1 : n + j * K + s < φ'.numVars := by
        rw [hN]; dsimp only [n, m, K] at *; omega
      have hs2 : n + j * K + s + 1 < φ'.numVars := by
        rw [hN]; dsimp only [n, m, K] at *; omega
      refine ⟨⟨n + j * K + s, hs1⟩, ⟨n + j * K + s + 1, hs2⟩, true, false, rfl, ?_⟩
      have hm1 : (n + j * K + s - n) % K = s := by
        have hsub : n + j * K + s - n = s + j * K := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (n + j * K + s + 1 - n) % K = s + 1 := by
        have hsub : n + j * K + s + 1 - n = (s + 1) + j * K := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [part, Nat.le_add_right_of_le (Nat.le_add_right n _), true_and, hm1, hm2]
      intro heq
      have hiff := decide_eq_decide.mp heq
      omega
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simpa [toTwoSATFixM, hwff] using unsatTwoSATCNF_isBipartite

private lemma card_fin_filter_lt {K c : ℕ} (hc : c ≤ K) :
    (Finset.univ.filter fun j : Fin K ↦ j.1 < c).card = c := by
  have heq : (Finset.univ.filter fun j : Fin K ↦ j.1 < c).image Fin.val = Finset.range c := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj,
      fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hc⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private lemma card_monotone_down_bitstrings (K : ℕ) (hK : 1 ≤ K) :
    Fintype.card {g : Fin K → Bool //
      ∀ s : Fin (K - 1), (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true} = K + 1 := by
  have hmono : ∀ {g : Fin K → Bool},
      (∀ s : Fin (K - 1), (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true) →
      ∀ a b : Fin K, a.1 ≤ b.1 → g b = true → g a = true := by
    intro g hg a b hab hgb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have hab_eq : b = a := Fin.ext (by omega)
      rwa [← hab_eq]
    | succ d ih =>
      have hb_lt : b.1 < K := b.2
      have hprev : a.1 + d < K - 1 := by omega
      have hstep := hg ⟨a.1 + d, hprev⟩
      have hb_eq : (⟨a.1 + d + 1, by omega⟩ : Fin K) = b := Fin.ext (by dsimp only; omega)
      dsimp only at hstep
      rw [hb_eq, hgb] at hstep
      simp only [Bool.not_true, Bool.or_false] at hstep
      exact ih ⟨a.1 + d, by omega⟩ (by dsimp only; omega) hstep rfl
  let toThreshold (x : {g : Fin K → Bool //
      ∀ s : Fin (K - 1), (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true}) :
      Fin (K + 1) :=
    ⟨(Finset.univ.filter fun i : Fin K ↦ x.1 i = true).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let fromThreshold (t : Fin (K + 1)) :
      {g : Fin K → Bool //
        ∀ s : Fin (K - 1), (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true} :=
    ⟨fun i ↦ decide (i.1 < t.1), fun s ↦ by
      by_cases h : s.1 + 1 < t.1
      · have h0 : s.1 < t.1 := by omega
        simp [h, h0]
      · simp [h]⟩
  refine (Fintype.card_congr
    { toFun := toThreshold
      invFun := fromThreshold
      left_inv := fun ⟨g, hg⟩ ↦ by
        ext i
        dsimp only [fromThreshold, toThreshold]
        have hhm := hmono hg
        by_cases hgi : g i = true
        · rw [hgi, decide_eq_true_eq]
          have hsub : (Finset.univ.filter fun j : Fin K ↦ j.1 < i.1 + 1) ⊆
              (Finset.univ.filter fun j : Fin K ↦ g j = true) := fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hhm j i (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2) hgi⟩
          have hcard_eq := card_fin_filter_lt (K := K) (Nat.succ_le_of_lt i.2)
          exact lt_of_lt_of_le (Nat.lt_succ_self _)
            (hcard_eq ▸ Finset.card_le_card hsub)
        · have hgf : g i = false := Bool.eq_false_iff.mpr hgi
          rw [hgf, decide_eq_false_iff_not, not_lt]
          have hsub : (Finset.univ.filter fun j : Fin K ↦ g j = true) ⊆
              (Finset.univ.filter fun j : Fin K ↦ j.1 < i.1) := by
            intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge
            exact hgi (hhm i j (Nat.not_lt.mp hge) (Finset.mem_filter.mp hj).2)
          exact (Finset.card_le_card hsub).trans
            (le_of_eq (card_fin_filter_lt (Nat.le_of_lt i.2)))
      right_inv := fun t ↦ by
        ext; dsimp only [toThreshold, fromThreshold]
        simpa [decide_eq_true_eq] using card_fin_filter_lt (Nat.le_of_lt_succ t.2) }).trans
    (Fintype.card_fin _)

private lemma card_local_fixM_gadget (K : ℕ) (hK : 2 ≤ K) (satJ : Bool) :
    Fintype.card {g : Fin K → Bool //
      (satJ = false ∨ g ⟨0, by omega⟩ = false) ∧
        ∀ s : Fin (K - 1), (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true} =
      if satJ then 1 else K + 1 := by
  by_cases hsat : satJ = true
  · rw [ite_eq_left hsat]
    have huniq : ∀ g : Fin K → Bool,
        ((satJ = false ∨ g ⟨0, by omega⟩ = false) ∧
          ∀ s : Fin (K - 1), (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true) ↔
        g = fun _ ↦ false := by
      intro g
      simp only [hsat, Bool.true_eq_false, false_or]
      constructor
      · rintro ⟨hg0, hgs⟩
        ext ⟨i, hi⟩
        induction i with
        | zero => exact hg0
        | succ i ih =>
          have hi_prev : i < K - 1 := by omega
          have hstep := hgs ⟨i, hi_prev⟩
          rw [ih (by omega)] at hstep
          simpa using hstep
      · rintro rfl; simp
    simp_rw [huniq]
    exact Fintype.card_unique
  · have hsf : satJ = false := Bool.eq_false_iff.mpr hsat
    rw [ite_eq_right hsat]
    simp only [hsf, true_or, true_and]
    exact card_monotone_down_bitstrings K (by omega)

theorem SharpModDeclaredSAT_toTwoSATFixM {M : ℕ} (hM : 2 < M) (φ : DeclaredCNF) :
    SharpModDeclaredSAT M (toTwoSATFixM M φ) = SharpModDeclaredSAT M φ := by
  rw [SharpModDeclaredSAT_eq_mod, SharpModDeclaredSAT_eq_mod]
  rw [SharpDeclaredSAT_of_wellFormed (toTwoSATFixM_wellFormed M φ)]
  let K := max 2 (M - 1)
  have hK_eq : K = M - 1 := max_eq_right (by omega)
  have hK2 : 2 ≤ K := le_max_left 2 _
  have hK_pos : 0 < K := by omega
  have hK1 : K + 1 = M := by omega
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed hwf]
    let Cs := normCNF φ.numVars φ.formula
    let n := φ.numVars
    let m := Cs.length
    let hubClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * K, false)]
    let chainClauses : CNF ℕ :=
      (List.range m).flatMap fun j ↦
        (List.range (K - 1)).map fun s ↦
          [(n + j * K + s, true), (n + j * K + s + 1, false)]
    have hφ'_def : toTwoSATFixM M φ = ⟨n + m * K, hubClauses ++ chainClauses⟩ := by
      simp [toTwoSATFixM, hwft, Cs, n, m, K, hubClauses, chainClauses]
    rw [hφ'_def, modelCount_eq_card_satisfying]
    let splitAssign : (Fin (n + m * K) → Bool) ≃
        (Fin n → Bool) × (Fin m → Fin K → Bool) :=
      { toFun := fun τ ↦
          (fun i ↦ τ ⟨i.1, by omega⟩,
           fun j s ↦ τ ⟨n + j.1 * K + s.1, by
             have := Nat.mul_le_mul_right K j.2; nlinarith [s.2]⟩)
        invFun := fun ⟨σ, g⟩ w ↦
          if hw : w.1 < n then σ ⟨w.1, hw⟩
          else
            let q := (w.1 - n) / K
            let s := (w.1 - n) % K
            have hq : q < m := Nat.div_lt_of_lt_mul (by
              have hw2 : (w : ℕ) < n + m * K := w.2
              have hmc := mul_comm K m
              omega)
            g ⟨q, hq⟩ ⟨s, Nat.mod_lt _ hK_pos⟩
        left_inv := fun τ ↦ by
          ext ⟨w, hw⟩
          by_cases hwn : w < n
          · simp [hwn]
          · simp only [hwn, ↓reduceDIte]
            congr 1; ext; dsimp only
            have hdiv := Nat.div_add_mod (w - n) K
            have hmc := mul_comm K ((w - n) / K)
            omega
        right_inv := fun ⟨σ, g⟩ ↦ by
          refine Prod.ext (by ext i; simp [i.2]) ?_
          ext j s
          have hnot : ¬ (n + j.1 * K + s.1 < n) := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : n + j.1 * K + s.1 - n = s.1 + j.1 * K := by omega
          have hdiv : (s.1 + j.1 * K) / K = j.1 := by
            rw [Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt s.2, zero_add]
          have hmod : (s.1 + j.1 * K) % K = s.1 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.2]
          congr 1 <;> ext <;> simp [hsub, hdiv, hmod] }
    let σNat (σ : Fin n → Bool) (v : ℕ) : Bool :=
      if h : v < n then σ ⟨v, h⟩ else false
    have heval_iff : ∀ p : (Fin n → Bool) × (Fin m → Fin K → Bool),
        evalDeclaredCNF ⟨n + m * K, hubClauses ++ chainClauses⟩ (splitAssign.symm p) = true ↔
        ∀ j : Fin m,
          ((Cs[j.1].eval (σNat p.1) = false ∨ p.2 j ⟨0, hK_pos⟩ = false) ∧
            ∀ s : Fin (K - 1),
              (p.2 j ⟨s.1, by omega⟩ || !(p.2 j ⟨s.1 + 1, by omega⟩)) = true) := by
      rintro ⟨σ, g⟩
      let τNat (v : ℕ) : Bool :=
        if h : v < n + m * K then splitAssign.symm (σ, g) ⟨v, h⟩ else false
      have hτ_var : ∀ v < n, τNat v = σNat σ v := fun v hv ↦ by
        have hv' : v < n + m * K := by omega
        simp [τNat, σNat, splitAssign, hv, hv']
      have hτ_ext : ∀ (j : Fin m) (s : Fin K),
          τNat (n + j.1 * K + s.1) = g j s := fun j s ↦ by
        have hw : n + j.1 * K + s.1 < n + m * K := by
          have := Nat.mul_le_mul_right K j.2; nlinarith [s.2]
        have heq := congrFun (congrFun (congrArg Prod.snd (splitAssign.right_inv (σ, g))) j) s
        dsimp only [τNat]
        rw [dite_eq_left hw]
        exact heq
      rw [evalDeclaredCNF_eq_eval]
      change (CNF.eval τNat (hubClauses ++ chainClauses) = true) ↔ _
      rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
        CNF.eval_flatMap_eq_true_iff]
      constructor
      · rintro ⟨hhub, hchain⟩ j
        have hj1 := hhub j.1 (List.mem_range.mpr j.2)
        have hj2 := hchain j.1 (List.mem_range.mpr j.2)
        rw [List.getD_eq_getElem _ _ j.2] at hj1
        refine ⟨?_, fun s ↦ ?_⟩
        · by_cases hsat : Cs[j.1].eval (σNat σ) = true
          · right
            change (Cs[j.1].any fun l ↦ σNat σ l.1 == l.2) = true at hsat
            obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp hsat
            have hlv : l.1 < n :=
              Finset.mem_range.mp (vars_normCNF_subset n φ.formula
                (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem j.2, l.2, hl⟩)))
            have hc1 := ((CNF.eval_eq_true_iff _ _).mp hj1) _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
            have hy0 := hτ_ext j ⟨0, hK_pos⟩
            simp only [add_zero] at hy0
            simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, hτ_var l.1 hlv, hy0] at hc1
            have hsl : σNat σ l.1 = l.2 := beq_iff_eq.mp hev
            rw [hsl] at hc1
            cases l.2 <;> cases g j ⟨0, hK_pos⟩ <;> simp_all
          · exact Or.inl (Bool.eq_false_iff.mpr hsat)
        · have hc2 := ((CNF.eval_eq_true_iff _ _).mp hj2) _
            (List.mem_map.mpr ⟨s.1, List.mem_range.mpr s.2, rfl⟩)
          have hys := hτ_ext j ⟨s.1, by omega⟩
          have hys1 := hτ_ext j ⟨s.1 + 1, by omega⟩
          simp only [show n + j.1 * K + (s.1 + 1) = n + j.1 * K + s.1 + 1 by omega] at hys1
          simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, hys, hys1] at hc2
          cases g j ⟨s.1, by omega⟩ <;> cases g j ⟨s.1 + 1, by omega⟩ <;> simp_all
      · intro hall
        refine ⟨fun jNat hjR ↦ ?_, fun jNat hjR ↦ ?_⟩
        · have hj : jNat < m := List.mem_range.mp hjR
          obtain ⟨h1, _⟩ := hall ⟨jNat, hj⟩
          rw [List.getD_eq_getElem _ _ hj]
          refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
          have hlv : l.1 < n :=
            Finset.mem_range.mp (vars_normCNF_subset n φ.formula
              (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hl⟩)))
          have hy0 := hτ_ext ⟨jNat, hj⟩ ⟨0, hK_pos⟩
          simp only [add_zero] at hy0
          rcases h1 with hfalse | hg0
          · dsimp only at hfalse
            have hnl : (σNat σ l.1 == l.2) = false := by
              change (Cs[jNat].any fun l' ↦ σNat σ l'.1 == l'.2) = false at hfalse
              exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hfalse l hl)
            have hne : σNat σ l.1 = !l.2 := by
              cases h1' : σNat σ l.1 <;> cases h2' : l.2 <;> simp_all
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval, hτ_var l.1 hlv, hne]
          · dsimp only at hg0
            simp [Clause.eval_cons, Clause.eval_nil, Literal.eval, hy0, hg0]
        · have hj : jNat < m := List.mem_range.mp hjR
          obtain ⟨_, h2⟩ := hall ⟨jNat, hj⟩
          dsimp only at h2
          refine (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_
          obtain ⟨s, hsR, rfl⟩ := List.mem_map.mp hc
          have hs : s < K - 1 := List.mem_range.mp hsR
          have hys := hτ_ext ⟨jNat, hj⟩ ⟨s, by omega⟩
          have hys1 := hτ_ext ⟨jNat, hj⟩ ⟨s + 1, by omega⟩
          have hs_idx : n + jNat * K + (s + 1) = n + jNat * K + s + 1 := by omega
          rw [hs_idx] at hys1
          have hs_ev := h2 ⟨s, hs⟩
          dsimp only at hs_ev
          simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, hys, hys1]
          cases hgs : g ⟨jNat, hj⟩ ⟨s, by omega⟩ <;>
            cases hgs1 : g ⟨jNat, hj⟩ ⟨s + 1, by omega⟩ <;>
            simp_all
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeEquiv splitAssign.symm
        (p := fun p : (Fin n → Bool) × (Fin m → Fin K → Bool) ↦
          ∀ j : Fin m, (Cs[j.1].eval (σNat p.1) = false ∨ p.2 j ⟨0, hK_pos⟩ = false) ∧
            ∀ s : Fin (K - 1),
              (p.2 j ⟨s.1, by omega⟩ || !(p.2 j ⟨s.1 + 1, by omega⟩)) = true)
        (q := fun τ : Fin (n + m * K) → Bool ↦
          evalDeclaredCNF ⟨n + m * K, hubClauses ++ chainClauses⟩ τ = true)
        (fun p ↦ (heval_iff p).symm)).symm]
    let sigmaEquiv : {p : (Fin n → Bool) × (Fin m → Fin K → Bool) //
        ∀ j : Fin m, (Cs[j.1].eval (σNat p.1) = false ∨ p.2 j ⟨0, hK_pos⟩ = false) ∧
          ∀ s : Fin (K - 1),
            (p.2 j ⟨s.1, by omega⟩ || !(p.2 j ⟨s.1 + 1, by omega⟩)) = true} ≃
        Σ σ : Fin n → Bool, ∀ j : Fin m,
          {g : Fin K → Bool //
            (Cs[j.1].eval (σNat σ) = false ∨ g ⟨0, hK_pos⟩ = false) ∧
              ∀ s : Fin (K - 1),
                (g ⟨s.1, by omega⟩ || !(g ⟨s.1 + 1, by omega⟩)) = true} :=
      { toFun := fun ⟨⟨σ, g⟩, h⟩ ↦ ⟨σ, fun j ↦ ⟨g j, h j⟩⟩
        invFun := fun ⟨σ, G⟩ ↦ ⟨(σ, fun j ↦ (G j).1), fun j ↦ (G j).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr sigmaEquiv, Fintype.card_sigma]
    simp_rw [Fintype.card_pi, card_local_fixM_gadget K hK2, hK1]
    have hmod_term : ∀ σ : Fin n → Bool,
        (∏ j : Fin m, if Cs[j.1].eval (σNat σ) = true then 1 else M) % M =
          (if evalDeclaredCNF φ σ = true then 1 else 0) % M := by
      intro σ
      have hev_eq : Cs.eval (σNat σ) = evalDeclaredCNF φ σ := by
        rw [evalDeclaredCNF_eq_eval]
        dsimp only [Cs, σNat, n]
        exact eval_normCNF_eq hwf _
      by_cases hsat : evalDeclaredCNF φ σ = true
      · have hCs_sat : Cs.eval (σNat σ) = true := hev_eq.trans hsat
        have hall : ∀ j : Fin m, Cs[j.1].eval (σNat σ) = true :=
          fun j ↦ (CNF.eval_eq_true_iff _ _).mp hCs_sat _ (List.getElem_mem j.2)
        have hprod : (∏ j : Fin m, if Cs[j.1].eval (σNat σ) = true then 1 else M) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [hall j]
        rw [hprod, ite_eq_left hsat]
      · have hCs_f : ¬ (Cs.eval (σNat σ) = true) := fun h ↦ hsat (hev_eq.symm.trans h)
        rw [CNF.eval_eq_true_iff] at hCs_f
        push Not at hCs_f
        obtain ⟨c, hc, hcf⟩ := hCs_f
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hdvd : M ∣ ∏ j' : Fin m, if Cs[j'.1].eval (σNat σ) = true then 1 else M := by
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨j, hj⟩ : Fin m)))
          simp [hcf]
        rw [Nat.mod_eq_zero_of_dvd hdvd, ite_eq_right hsat, Nat.zero_mod]
    rw [Finset.sum_nat_mod]
    simp_rw [hmod_term]
    rw [← Finset.sum_nat_mod, modelCount_eq_card_satisfying φ, Finset.card_filter]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp [toTwoSATFixM, hwff, unsatTwoSATCNF_modelCount,
      SharpDeclaredSAT_of_wellFormed_false hwff]

theorem toTwoSATFixM_preserves_straightLinePlanar (M : ℕ) {φ : DeclaredCNF}
    (hpl : IsStraightLinePlanarCNF φ) :
    IsStraightLinePlanarCNF (toTwoSATFixM M φ) := by
  have hwf := hpl.1
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  refine ⟨toTwoSATFixM_wellFormed M φ, ?_⟩
  let K := max 2 (M - 1)
  have hK2 : 2 ≤ K := le_max_left 2 _
  have hK_pos : 0 < K := by omega
  have hclean := cleanDeclaredCNF_isStraightLinePlanar hpl
  let Cs := normCNF φ.numVars φ.formula
  let n := φ.numVars
  let m := Cs.length
  have hψ_eq : cleanDeclaredCNF φ = ⟨n, Cs⟩ := cleanDeclaredCNF_of_wellFormed hwft
  let G₀ := incidenceSimpleGraph ⟨n, Cs⟩
  have hG₀ : HasStraightLineDrawing G₀ := by have h2 := hclean.2; rwa [hψ_eq] at h2
  have hCs_vars : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
    Finset.mem_range.mp (vars_normCNF_subset n φ.formula
      (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
  let incPairs : List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m)) :=
    (List.finRange m).flatMap fun j ↦
      Cs[j.1].attach.map fun ⟨l, hl⟩ ↦
        (Sum.inl ⟨l.1, hCs_vars _ (List.getElem_mem j.2) l hl⟩, Sum.inr j)
  have hinc_adj : ∀ p ∈ incPairs, G₀.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨j, _, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨l, hl⟩, _, rfl⟩ := List.mem_map.mp hp'
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  let G₁ := addParallelTwoPathsOnListGraph G₀ incPairs
  have hG₁ : HasStraightLineDrawing G₁ :=
    isStraightLinePlanar_addParallelTwoPathsOnList hG₀ incPairs hinc_adj
  let hubs : List ((Fin n ⊕ Fin m) ⊕ Fin incPairs.length) :=
    (List.finRange m).map fun j ↦ Sum.inl (Sum.inr j)
  have hhubs_len : hubs.length = m := by simp [hubs]
  let G₂ := attachPendantPathsGraph G₁ (2 * (K - 1)) hubs
  have hG₂ : HasStraightLineDrawing G₂ :=
    isStraightLinePlanar_attachPendantPaths hG₁ (2 * (K - 1)) hubs
  let φ' := toTwoSATFixM M φ
  let hubClauses : CNF ℕ :=
    (List.range m).flatMap fun j ↦
      (Cs.getD j []).map fun l ↦ [(l.1, !l.2), (n + j * K, false)]
  let chainClauses : CNF ℕ :=
    (List.range m).flatMap fun j ↦
      (List.range (K - 1)).map fun s ↦
        [(n + j * K + s, true), (n + j * K + s + 1, false)]
  have hφ'_N : φ'.numVars = n + m * K := by simp [φ', toTwoSATFixM, hwft, n, m, Cs, K]
  have hφ'_F : φ'.formula = hubClauses ++ chainClauses := by
    simp [φ', toTwoSATFixM, hwft, n, m, Cs, K, hubClauses, chainClauses]
  have hhub_eq_map : hubClauses =
      incPairs.map fun p ↦
        match p.1, p.2 with
        | Sum.inl x, Sum.inr j =>
          let b := hasLit Cs[j.1] x.1 true
          [(x.1, !b), (n + j.1 * K, false)]
        | _, _ => [] := by
    dsimp only [hubClauses, incPairs]
    rw [flatMap_range_map_eq_incPairs Cs hCs_vars, List.map_flatMap]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    rcases x with ⟨l, hl⟩
    dsimp only [Function.comp_def]
    have hb : hasLit Cs[j.1] l.1 true = l.2 := by
      have hc_mem : Cs[j.1] ∈ Cs := List.getElem_mem j.2
      obtain ⟨c₀, hc₀, ht, heq⟩ := mem_normCNF_iff.mp hc_mem
      rw [← heq] at hl ⊢
      have hcv : ∀ l' ∈ c₀, l'.1 < n := fun l' hl' ↦
        hwf l'.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l'.2, hl'⟩)
      cases hl2 : l.2
      · rw [Bool.eq_false_iff]; intro htrue
        have h1 : (l.1, true) ∈ c₀ := (mem_normClause_iff hcv ht _).mp
          ((hasLit_eq_true_iff _ _ _).mp htrue)
        have h2 : (l.1, false) ∈ c₀ := (mem_normClause_iff hcv ht _).mp (hl2 ▸ hl)
        have hboth : isTautClause n c₀ = true := by
          rw [isTautClause_eq_true_iff]
          exact ⟨l.1, hcv (l.1, true) h1, h1, h2⟩
        rw [ht] at hboth; cases hboth
      · exact (hasLit_eq_true_iff _ _ _).mpr (hl2 ▸ hl)
    rw [hb]
  have hhub_len : hubClauses.length = incPairs.length := by rw [hhub_eq_map, List.length_map]
  have hchain_len : chainClauses.length = m * (K - 1) := by
    simp [chainClauses, List.length_flatMap, List.map_const']
  have hφ'_F_len : φ'.formula.length = incPairs.length + m * (K - 1) := by
    rw [hφ'_F, List.length_append, hhub_len, hchain_len]
  let emb : (Fin φ'.numVars ⊕ Fin φ'.formula.length) →
      (((Fin n ⊕ Fin m) ⊕ Fin incPairs.length) ⊕ (Fin hubs.length × Fin (2 * (K - 1))))
    | Sum.inl w =>
      if hwn : w.1 < n then Sum.inl (Sum.inl (Sum.inl ⟨w.1, hwn⟩))
      else
        let j := (w.1 - n) / K
        let s := (w.1 - n) % K
        have hj : j < m := Nat.div_lt_of_lt_mul (by
          have hw_lt : (w : ℕ) < n + m * K := hφ'_N ▸ w.2
          have hmc := mul_comm K m
          omega)
        if hs0 : s = 0 then Sum.inl (Sum.inl (Sum.inr ⟨j, hj⟩))
        else
          have hodd : 2 * (s - 1) + 1 < 2 * (K - 1) := by
            have := Nat.mod_lt (w.1 - n) hK_pos; omega
          Sum.inr (⟨j, hhubs_len.symm ▸ hj⟩, ⟨2 * (s - 1) + 1, hodd⟩)
    | Sum.inr c =>
      if hc1 : c.1 < incPairs.length then Sum.inl (Sum.inr ⟨c.1, hc1⟩)
      else
        let idx := c.1 - incPairs.length
        have hidx : idx < m * (K - 1) := by
          have hc_lt : (c : ℕ) < incPairs.length + m * (K - 1) := hφ'_F_len ▸ c.2
          omega
        have hK1_pos : 0 < K - 1 := by omega
        have hj : idx / (K - 1) < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
        have heven : 2 * (idx % (K - 1)) < 2 * (K - 1) := by
          have := Nat.mod_lt idx hK1_pos; omega
        Sum.inr (⟨idx / (K - 1), hhubs_len.symm ▸ hj⟩, ⟨2 * (idx % (K - 1)), heven⟩)
  have hemb_inj : Function.Injective emb := by
    rintro (w₁ | c₁) (w₂ | c₂) heq
    · dsimp only [emb] at heq
      by_cases h1 : w₁.1 < n <;> by_cases h2 : w₂.1 < n
      · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
        exact congrArg Sum.inl (Fin.ext heq)
      · simp only [h1, h2, ↓reduceDIte] at heq; split_ifs at heq; cases heq
      · simp only [h1, h2, ↓reduceDIte] at heq; split_ifs at heq; cases heq
      · simp only [h1, h2, ↓reduceDIte] at heq
        by_cases hs1 : (w₁.1 - n) % K = 0 <;> by_cases hs2 : (w₂.1 - n) % K = 0
        · simp only [hs1, hs2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq
          have hd1 := Nat.div_add_mod (w₁.1 - n) K
          have hd2 := Nat.div_add_mod (w₂.1 - n) K
          rw [heq, hs1] at hd1; rw [hs2] at hd2
          exact congrArg Sum.inl (Fin.ext (by omega))
        · simp [hs1, hs2] at heq
        · simp [hs1, hs2] at heq
        · simp only [hs1, hs2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
          have hd1 := Nat.div_add_mod (w₁.1 - n) K
          have hd2 := Nat.div_add_mod (w₂.1 - n) K
          have hm1 : (w₁.1 - n) % K < K := Nat.mod_lt _ hK_pos
          have hm2 : (w₂.1 - n) % K < K := Nat.mod_lt _ hK_pos
          have hs_eq : (w₁.1 - n) % K = (w₂.1 - n) % K := by omega
          rw [heq.1, hs_eq] at hd1
          exact congrArg Sum.inl (Fin.ext (by omega))
    · dsimp only [emb] at heq
      by_cases hw : w₁.1 < n
      · simp only [hw, ↓reduceDIte] at heq; split_ifs at heq; cases heq
      · simp only [hw, ↓reduceDIte] at heq
        by_cases hs : (w₁.1 - n) % K = 0 <;> by_cases hc : c₂.1 < incPairs.length <;>
          simp only [hs, hc, ↓reduceDIte] at heq
        · cases heq
        · cases heq
        · cases heq
        · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq; omega
    · dsimp only [emb] at heq
      by_cases hw : w₂.1 < n
      · simp only [hw, ↓reduceDIte] at heq; split_ifs at heq; cases heq
      · simp only [hw, ↓reduceDIte] at heq
        by_cases hc : c₁.1 < incPairs.length <;> by_cases hs : (w₂.1 - n) % K = 0 <;>
          simp only [hc, hs, ↓reduceDIte] at heq
        · cases heq
        · cases heq
        · cases heq
        · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq; omega
    · dsimp only [emb] at heq
      by_cases hc1 : c₁.1 < incPairs.length <;> by_cases hc2 : c₂.1 < incPairs.length
      · simp only [hc1, hc2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq
        exact congrArg Sum.inr (Fin.ext heq)
      · simp [hc1, hc2] at heq
      · simp [hc1, hc2] at heq
      · simp only [hc1, hc2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
        have hd1 := Nat.div_add_mod (c₁.1 - incPairs.length) (K - 1)
        have hd2 := Nat.div_add_mod (c₂.1 - incPairs.length) (K - 1)
        have hs_eq : (c₁.1 - incPairs.length) % (K - 1) =
            (c₂.1 - incPairs.length) % (K - 1) := by omega
        rw [heq.1, hs_eq] at hd1
        exact congrArg Sum.inr (Fin.ext (by omega))
  refine (isStraightLinePlanar_comap_injective hG₂ hemb_inj).mono fun a b hab ↦ ?_
  have hcheck : ∀ (w : Fin φ'.numVars) (c : Fin φ'.formula.length),
      w.1 ∈ clauseVars (φ'.formula[c.1]) → (G₂.comap emb).Adj (Sum.inl w) (Sum.inr c) := by
    intro w c hmem
    by_cases hc1 : c.1 < incPairs.length
    · have hcl_eq : φ'.formula[c.1] = hubClauses[c.1]'(hhub_len ▸ hc1) := by
        simp only [hφ'_F]
        exact List.getElem_append_left (hhub_len ▸ hc1)
      have hp_mem : incPairs[c.1] ∈ incPairs := List.getElem_mem hc1
      obtain ⟨j, _, hp'⟩ := List.mem_flatMap.mp hp_mem
      obtain ⟨⟨l, hl⟩, _, hp_eq⟩ := List.mem_map.mp hp'
      have hget_hub : hubClauses[c.1]'(hhub_len ▸ hc1) =
          [(l.1, !(hasLit Cs[j.1] l.1 true)), (n + j.1 * K, false)] := by
        have h1 := congrArg (fun L : CNF ℕ ↦ L[c.1]?) hhub_eq_map
        rw [List.getElem?_eq_getElem (hhub_len ▸ hc1), List.getElem?_map,
          List.getElem?_eq_getElem hc1, ← hp_eq] at h1
        exact Option.some.inj h1
      rw [hcl_eq, hget_hub] at hmem
      simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      change G₂.Adj (emb (Sum.inl w)) (emb (Sum.inr c))
      have hemb_c : emb (Sum.inr c) = Sum.inl (Sum.inr ⟨c.1, hc1⟩) := by
        dsimp only [emb]; rw [dite_eq_left hc1]
      rw [hemb_c]
      rcases hmem with hw_x | hw_y
      · have hlv : l.1 < n := hCs_vars _ (List.getElem_mem j.2) l hl
        have hwn : w.1 < n := hw_x ▸ hlv
        have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl (Sum.inl ⟨w.1, hwn⟩)) := by
          dsimp only [emb]; rw [dite_eq_left hwn]
        rw [hemb_w]
        change Sum.inl ⟨w.1, hwn⟩ = (incPairs[c.1]).1 ∨ Sum.inl ⟨w.1, hwn⟩ = (incPairs[c.1]).2
        rw [← hp_eq]
        exact Or.inl (congrArg Sum.inl (Fin.ext hw_x))
      · have hnot : ¬ (w.1 < n) := by omega
        have hsub : w.1 - n = j.1 * K := by omega
        have hdiv : (w.1 - n) / K = j.1 := by rw [hsub, Nat.mul_div_cancel _ hK_pos]
        have hmod : (w.1 - n) % K = 0 := by simp [hsub]
        have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl (Sum.inr ⟨j.1, j.2⟩)) := by
          dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_left hmod]
          congr 3; exact Fin.ext hdiv
        rw [hemb_w]
        change Sum.inr j = (incPairs[c.1]).1 ∨ Sum.inr j = (incPairs[c.1]).2
        rw [← hp_eq]
        exact Or.inr rfl
    · set idx := c.1 - incPairs.length
      have hidx : idx < m * (K - 1) := by
        have hc_lt : (c : ℕ) < incPairs.length + m * (K - 1) := hφ'_F_len ▸ c.2
        omega
      have hK1_pos : 0 < K - 1 := by omega
      have hj0 : idx / (K - 1) < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
      have hcl_eq : φ'.formula[c.1] = chainClauses[idx]'(hchain_len ▸ hidx) := by
        simp only [hφ'_F]
        rw [List.getElem_append_right (by rw [hhub_len]; omega)]
        congr 1; rw [hhub_len]
      have hget_chain : chainClauses[idx]'(hchain_len ▸ hidx) =
          [(n + (idx / (K - 1)) * K + (idx % (K - 1)), true),
           (n + (idx / (K - 1)) * K + (idx % (K - 1)) + 1, false)] :=
        getElem_flatMap_range_range m (K - 1) _ idx hidx
      rw [hcl_eq, hget_chain] at hmem
      simp only [clauseVars_cons, clauseVars_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      set j0 := idx / (K - 1)
      set s0 := idx % (K - 1)
      have hs0_lt : s0 < K - 1 := Nat.mod_lt idx hK1_pos
      change G₂.Adj (emb (Sum.inl w)) (emb (Sum.inr c))
      have hemb_c : emb (Sum.inr c) =
          Sum.inr (⟨j0, hhubs_len.symm ▸ hj0⟩, ⟨2 * s0, by omega⟩) := by
        dsimp only [emb]; rw [dite_eq_right hc1]
      rw [hemb_c]
      rcases hmem with hw_s | hw_s1
      · have hnot : ¬ (w.1 < n) := by omega
        have hsub : w.1 - n = s0 + j0 * K := by omega
        have hdiv : (w.1 - n) / K = j0 := by
          rw [hsub, Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (w.1 - n) % K = s0 := by
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hs0_z : s0 = 0
        · have hm0 : (w.1 - n) % K = 0 := hmod.trans hs0_z
          have hemb_w : emb (Sum.inl w) = Sum.inl (Sum.inl (Sum.inr ⟨j0, hj0⟩)) := by
            dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_left hm0]
            congr 3; exact Fin.ext hdiv
          rw [hemb_w]
          change Sum.inl (Sum.inr ⟨j0, hj0⟩) = hubs[j0]'_ ∧ 2 * s0 = 0
          simp [hubs, hs0_z]
        · have hm_ne : (w.1 - n) % K ≠ 0 := by omega
          have hemb_w : emb (Sum.inl w) =
              Sum.inr (⟨j0, hhubs_len.symm ▸ hj0⟩, ⟨2 * (s0 - 1) + 1, by omega⟩) := by
            dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_right hm_ne]
            congr 1; refine Prod.ext (Fin.ext hdiv) (Fin.ext (by dsimp only; rw [hmod]))
          rw [hemb_w]
          exact ⟨rfl, Or.inl (by dsimp only; omega)⟩
      · have hnot : ¬ (w.1 < n) := by omega
        have hsub : w.1 - n = (s0 + 1) + j0 * K := by omega
        have hdiv : (w.1 - n) / K = j0 := by
          rw [hsub, Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (w.1 - n) % K = s0 + 1 := by
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hmod_ne : (w.1 - n) % K ≠ 0 := by omega
        have hemb_w : emb (Sum.inl w) =
            Sum.inr (⟨j0, hhubs_len.symm ▸ hj0⟩, ⟨2 * s0 + 1, by omega⟩) := by
          dsimp only [emb]; rw [dite_eq_right hnot, dite_eq_right hmod_ne]
          congr 1; refine Prod.ext (Fin.ext hdiv) (Fin.ext (by dsimp only; rw [hmod]; omega))
        rw [hemb_w]
        exact ⟨rfl, Or.inr rfl⟩
  rcases a with w | c <;> rcases b with w' | c'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · exact hcheck w c' hab
  · exact (hcheck w' c hab).symm
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

/-- **Lemma 4 (, `qpl_paper.tex:317–328`)**: for any `M > 2` and
`φ : DeclaredCNF` with `n` variables and `m` clauses, `φ' = toTwoSATFixM M φ` belongs to `2SAT`,
is bipartite, preserves straight-line planarity, has `O(n + mM)` variables, is computable in
`O(poly(n, m, M))` time, and satisfies `#_M(φ') = #_M(φ)`. -/
theorem satto2satfixk :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ toTwoSATFixM p.2 p.1)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF ∧
    ∀ (M : ℕ), 2 < M → ∀ φ : DeclaredCNF,
      let φ' := toTwoSATFixM M φ
      IsKSAT 2 φ' ∧ IsBipartiteCNF φ' ∧
        (IsStraightLinePlanarCNF φ → IsStraightLinePlanarCNF φ') ∧
        SharpModDeclaredSAT M φ' = SharpModDeclaredSAT M φ ∧
        φ'.numVars ≤ φ.numVars + φ.formula.length * M + 2 := by
  refine ⟨computableInPolyTime_toTwoSATFixM, fun M hM φ ↦ ?_⟩
  dsimp only
  refine ⟨toTwoSATFixM_isKSAT le_rfl M φ, toTwoSATFixM_isBipartite M φ,
    toTwoSATFixM_preserves_straightLinePlanar M, SharpModDeclaredSAT_toTwoSATFixM hM φ, ?_⟩
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    simp only [toTwoSATFixM, hwft, ↓reduceIte]
    have hK : max 2 (M - 1) ≤ M := by omega
    have hm := length_normCNF_le φ.numVars φ.formula
    have hmul := Nat.mul_le_mul hm hK
    omega
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp [toTwoSATFixM, hwff, unsatTwoSATCNF_numVars]

/-! ### 2. Theorem 2, Corollary 1 (`PL-2SAT`), and Corollary 2 (`BI-2SAT`) -/

/-- Domain of `k-SAT` instances (`kSATSet k`). -/
@[expose]
def kSATSet (k : ℕ) : Set DeclaredCNF :=
  {φ | IsKSAT k φ}

/-- Domain of bipartite `2-SAT` instances (`BI-2SAT`). -/
@[expose]
def bipartiteTwoSATSet : Set DeclaredCNF :=
  {φ | IsBipartiteCNF φ ∧ IsKSAT 2 φ}

/-- Unified polynomial-time compiler for fixed modulus `M ≥ 2`: uses `toTwoSATPowSucc 0` when
`M = 2` and `toTwoSATFixM M` when `M > 2`. -/
def toTwoSATMod (M : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  if M = 2 then toTwoSATPowSucc 0 φ else toTwoSATFixM M φ

theorem computableInPolyTime_toTwoSATMod (M : ℕ) :
    ComputableInPolyTime (toTwoSATMod M) encUnaryDeclaredCNF encUnaryDeclaredCNF := by
  by_cases h2 : M = 2
  · subst h2
    exact (computableInPolyTime_toTwoSATPowSucc.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))).of_enc_eq
      fun φ ↦ by simp [toTwoSATMod]
  · exact (computableInPolyTime_toTwoSATFixM.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const M))).of_enc_eq
      fun φ ↦ by simp [toTwoSATMod, h2]

theorem toTwoSATMod_spec {M : ℕ} (hM : 2 ≤ M) (φ : DeclaredCNF) :
    IsKSAT 2 (toTwoSATMod M φ) ∧
      IsBipartiteCNF (toTwoSATMod M φ) ∧
      (IsStraightLinePlanarCNF φ → IsStraightLinePlanarCNF (toTwoSATMod M φ)) ∧
      SharpModDeclaredSAT M (toTwoSATMod M φ) = SharpModDeclaredSAT M φ := by
  rcases eq_or_lt_of_le hM with rfl | hgt
  · simp only [toTwoSATMod, ↓reduceIte]
    exact ⟨toTwoSATPowSucc_isKSAT le_rfl 0 φ, toTwoSATPowSucc_isBipartite 0 φ,
      toTwoSATPowSucc_preserves_straightLinePlanar 0, SharpModDeclaredSAT_toTwoSATPowSucc 0 φ⟩
  · have hne : M ≠ 2 := by omega
    simp only [toTwoSATMod, hne, ↓reduceIte]
    exact ⟨toTwoSATFixM_isKSAT le_rfl M φ, toTwoSATFixM_isBipartite M φ,
      toTwoSATFixM_preserves_straightLinePlanar M, SharpModDeclaredSAT_toTwoSATFixM hgt φ⟩

/-- **Theorem 2, Part 1 (, `qpl_paper.tex:334`)**: `#_M 2SAT` is `#_M P`-complete
for every `M ≥ 2`. -/
theorem satto2sat_part1 {M : ℕ} (hM : 2 ≤ M) :
    SharpModPComplete M (encRestricted (kSATSet 2)) (sharpModRestricted M (kSATSet 2)) := by
  have hpt := computableInPolyTime_toTwoSATMod M
  have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toTwoSATMod M φ).numVars + 1)
      encUnaryDeclaredCNF encUnary := by
    have hn := computableInPolyTime_declaredNumVars.comp hpt
    fun_prop
  have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (kSATSet 2))
      (SharpModDeclaredSAT M) (sharpModRestricted M (kSATSet 2)) :=
    countingTuringReducible_to_modRestricted (toTwoSATMod M)
      (fun φ ↦ (toTwoSATMod M φ).numVars + 1) (fun p ↦ p.2)
      (fun φ ↦ (toTwoSATMod_spec hM φ).1)
      hpt hbound (ComputableInPolyTime.snd _ _)
      (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
      (fun φ ↦ (toTwoSATMod_spec hM φ).2.2.2)
  exact ⟨sharpModRestricted_mem_SharpModP M _,
    SharpModPHard.trans unaryDeclaredCNFDecoder (SharpModDeclaredSAT_sharpModPComplete M).2 hred⟩

/-- Exact `#P` compiler `φ ↦ toTwoSATPowSucc φ.numVars φ` (`Theorem 2, Part 2`). -/
@[expose]
def toTwoSATExact (φ : DeclaredCNF) : DeclaredCNF :=
  toTwoSATPowSucc φ.numVars φ

@[fun_prop]
theorem computableInPolyTime_toTwoSATExact :
    ComputableInPolyTime toTwoSATExact encUnaryDeclaredCNF encUnaryDeclaredCNF :=
  computableInPolyTime_toTwoSATPowSucc.comp
    (ComputableInPolyTime.id'.prod computableInPolyTime_declaredNumVars)

theorem SharpDeclaredSAT_eq_mod_toTwoSATExact (φ : DeclaredCNF) :
    SharpDeclaredSAT (toTwoSATExact φ) % (2 ^ φ.numVars + 1) = SharpDeclaredSAT φ := by
  have hmod := SharpModDeclaredSAT_toTwoSATPowSucc φ.numVars φ
  rw [SharpModDeclaredSAT_eq_mod, SharpModDeclaredSAT_eq_mod] at hmod
  rw [toTwoSATExact, hmod]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SharpDeclaredSAT_le_two_pow φ))

theorem computableInPolyTime_postModTwoPowSucc :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ p.2 % (2 ^ p.1.numVars + 1))
      (encPair encUnaryDeclaredCNF encNat) encNat := by
  have hmod_rhs : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ 2 ^ p.1.numVars + 1)
      (encPair encUnaryDeclaredCNF encNat) encNat := by
    have hn : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ p.1.numVars)
        (encPair encUnaryDeclaredCNF encNat) encUnary :=
      computableInPolyTime_declaredNumVars.comp (ComputableInPolyTime.fst _ _)
    have hpow := ComputableInPolyTime.binary_two_pow.comp hn
    fun_prop
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _) hmod_rhs

/-- **Theorem 2, Part 2 (, `qpl_paper.tex:335`)**: `#2SAT` is `#P`-complete. -/
theorem satto2sat_part2 :
    CountingTuringComplete (encRestricted (kSATSet 2)) (sharpRestricted (kSATSet 2)) := by
  have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toTwoSATExact φ).numVars + 1)
      encUnaryDeclaredCNF encUnary := by
    have hn := computableInPolyTime_declaredNumVars.comp computableInPolyTime_toTwoSATExact
    fun_prop
  have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (kSATSet 2))
      SharpDeclaredSAT (sharpRestricted (kSATSet 2)) :=
    countingTuringReducible_to_restricted toTwoSATExact
      (fun φ ↦ (toTwoSATExact φ).numVars + 1)
      (fun p ↦ p.2 % (2 ^ p.1.numVars + 1))
      (fun φ ↦ toTwoSATPowSucc_isKSAT le_rfl φ.numVars φ)
      computableInPolyTime_toTwoSATExact hbound computableInPolyTime_postModTwoPowSucc
      (fun _ ↦ SharpDeclaredSAT_size_le _)
      (fun φ ↦ SharpDeclaredSAT_eq_mod_toTwoSATExact φ)
  rw [← SharpModPComplete_zero_iff]
  exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
    SharpModPHard.trans unaryDeclaredCNFDecoder
      ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred⟩

/-- **Corollary 1 (`qpl_paper.tex:347–353`)**: `#_M PL-2SAT` is `#_M P`-complete for every `M ≥ 2`,
and `#PL-2SAT` is `#P`-complete. -/
theorem planarTwoSAT_complete :
    (∀ M : ℕ, 2 ≤ M →
      SharpModPComplete M (encRestricted (planarKSATSet 2))
        (sharpModRestricted M (planarKSATSet 2))) ∧
    CountingTuringComplete (encRestricted (planarKSATSet 2))
      (sharpRestricted (planarKSATSet 2)) := by
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · let rFn (φ : DeclaredCNF) : DeclaredCNF := toTwoSATMod M (toPlanarDeclaredCNF φ)
    have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF :=
      (computableInPolyTime_toTwoSATMod M).comp computableInPolyTime_toPlanarDeclaredCNF
    have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
        encUnaryDeclaredCNF encUnary := by
      have hn := computableInPolyTime_declaredNumVars.comp hr_pt
      fun_prop
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (planarKSATSet 2))
        (SharpModDeclaredSAT M) (sharpModRestricted M (planarKSATSet 2)) :=
      countingTuringReducible_to_modRestricted rFn
        (fun φ ↦ (rFn φ).numVars + 1) (fun p ↦ p.2)
        (fun φ ↦
          let hsl := (toTwoSATMod_spec hM _).2.2.1 (isStraightLinePlanarCNF_toPlanarDeclaredCNF φ)
          ⟨⟨hsl.1, hsl.2.isTopologicallyPlanar⟩, (toTwoSATMod_spec hM _).1⟩)
        hr_pt hbound (ComputableInPolyTime.snd _ _)
        (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
        (fun φ ↦ by
          dsimp only [rFn]
          rw [(toTwoSATMod_spec hM _).2.2.2]
          simp [SharpModDeclaredSAT_eq_mod, SharpDeclaredSAT_toPlanarDeclaredCNF])
    exact ⟨sharpModRestricted_mem_SharpModP M _,
      SharpModPHard.trans unaryDeclaredCNFDecoder (SharpModDeclaredSAT_sharpModPComplete M).2 hred⟩
  · let rFn (φ : DeclaredCNF) : DeclaredCNF := toTwoSATExact (toPlanarDeclaredCNF φ)
    have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF :=
      computableInPolyTime_toTwoSATExact.comp computableInPolyTime_toPlanarDeclaredCNF
    have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
        encUnaryDeclaredCNF encUnary := by
      have hn := computableInPolyTime_declaredNumVars.comp hr_pt
      fun_prop
    have hpost : ComputableInPolyTime
        (fun p : DeclaredCNF × ℕ ↦ p.2 % (2 ^ (toPlanarDeclaredCNF p.1).numVars + 1))
        (encPair encUnaryDeclaredCNF encNat) encNat :=
      computableInPolyTime_postModTwoPowSucc.comp
        ((computableInPolyTime_toPlanarDeclaredCNF.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (planarKSATSet 2))
        SharpDeclaredSAT (sharpRestricted (planarKSATSet 2)) :=
      countingTuringReducible_to_restricted rFn
        (fun φ ↦ (rFn φ).numVars + 1)
        (fun p ↦ p.2 % (2 ^ (toPlanarDeclaredCNF p.1).numVars + 1))
        (fun φ ↦
          let hsl := toTwoSATPowSucc_preserves_straightLinePlanar _
            (isStraightLinePlanarCNF_toPlanarDeclaredCNF φ)
          ⟨⟨hsl.1, hsl.2.isTopologicallyPlanar⟩, toTwoSATPowSucc_isKSAT le_rfl _ _⟩)
        hr_pt hbound hpost
        (fun _ ↦ SharpDeclaredSAT_size_le _)
        (fun φ ↦ by
          dsimp only [rFn]
          rw [SharpDeclaredSAT_eq_mod_toTwoSATExact, SharpDeclaredSAT_toPlanarDeclaredCNF])
    rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred⟩

/-- **Corollary 2 (`qpl_paper.tex:355–361`)**: `#_M BI-2SAT` is `#_M P`-complete for every `M ≥ 2`,
and `#BI-2SAT` is `#P`-complete. -/
theorem bipartiteTwoSAT_complete :
    (∀ M : ℕ, 2 ≤ M →
      SharpModPComplete M (encRestricted bipartiteTwoSATSet)
        (sharpModRestricted M bipartiteTwoSATSet)) ∧
    CountingTuringComplete (encRestricted bipartiteTwoSATSet)
      (sharpRestricted bipartiteTwoSATSet) := by
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · have hpt := computableInPolyTime_toTwoSATMod M
    have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toTwoSATMod M φ).numVars + 1)
        encUnaryDeclaredCNF encUnary := by
      have hn := computableInPolyTime_declaredNumVars.comp hpt
      fun_prop
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted bipartiteTwoSATSet)
        (SharpModDeclaredSAT M) (sharpModRestricted M bipartiteTwoSATSet) :=
      countingTuringReducible_to_modRestricted (toTwoSATMod M)
        (fun φ ↦ (toTwoSATMod M φ).numVars + 1) (fun p ↦ p.2)
        (fun φ ↦ ⟨(toTwoSATMod_spec hM φ).2.1, (toTwoSATMod_spec hM φ).1⟩)
        hpt hbound (ComputableInPolyTime.snd _ _)
        (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
        (fun φ ↦ (toTwoSATMod_spec hM φ).2.2.2)
    exact ⟨sharpModRestricted_mem_SharpModP M _,
      SharpModPHard.trans unaryDeclaredCNFDecoder (SharpModDeclaredSAT_sharpModPComplete M).2 hred⟩
  · have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toTwoSATExact φ).numVars + 1)
        encUnaryDeclaredCNF encUnary := by
      have hn := computableInPolyTime_declaredNumVars.comp computableInPolyTime_toTwoSATExact
      fun_prop
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted bipartiteTwoSATSet)
        SharpDeclaredSAT (sharpRestricted bipartiteTwoSATSet) :=
      countingTuringReducible_to_restricted toTwoSATExact
        (fun φ ↦ (toTwoSATExact φ).numVars + 1)
        (fun p ↦ p.2 % (2 ^ p.1.numVars + 1))
        (fun φ ↦ ⟨toTwoSATPowSucc_isBipartite φ.numVars φ,
          toTwoSATPowSucc_isKSAT le_rfl φ.numVars φ⟩)
        computableInPolyTime_toTwoSATExact hbound computableInPolyTime_postModTwoPowSucc
        (fun _ ↦ SharpDeclaredSAT_size_le _)
        (fun φ ↦ SharpDeclaredSAT_eq_mod_toTwoSATExact φ)
    rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred⟩

/-- Non-degenerate joint witness in `PL-BI-2SAT`: applying `toTwoSATExact` to the planar `3-SAT`
witness `planarThreeSATWitness` yields a planar, bipartite `2-SAT` instance recovering exact model
count `5`. -/
@[expose]
def planarBipartiteTwoSATWitness : DeclaredCNF :=
  toTwoSATExact planarThreeSATWitness

theorem planarBipartiteTwoSATWitness_spec :
    IsPlanarCNF planarBipartiteTwoSATWitness ∧
    IsBipartiteCNF planarBipartiteTwoSATWitness ∧
    IsKSAT 2 planarBipartiteTwoSATWitness ∧
    SharpDeclaredSAT planarBipartiteTwoSATWitness %
      (2 ^ planarThreeSATWitness.numVars + 1) = 5 := by
  have hsl := toTwoSATPowSucc_preserves_straightLinePlanar planarThreeSATWitness.numVars
    planarThreeSATWitness_spec.2.1
  refine ⟨⟨hsl.1, hsl.2.isTopologicallyPlanar⟩,
    toTwoSATPowSucc_isBipartite _ _, toTwoSATPowSucc_isKSAT le_rfl _ _, ?_⟩
  rw [planarBipartiteTwoSATWitness, SharpDeclaredSAT_eq_mod_toTwoSATExact,
    planarThreeSATWitness_spec.2.2]

end Papers.arxiv_2304_02524

end
