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

public import Papers.arxiv_2304_02524.CubicSAT

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import PaperLib.Topology.JordanCurve.PlanarGraph.ParallelPaths
import PaperLib.Topology.Path.Arc

/-!
# Appendix B.2 (Part 1): Counting Reductions from `#2SAT` to `#BI-2SAT` (`Lemma 13b`)

Formalizes the ZH-calculus bipartite `2-SAT` gadget (`\tikzfig{reductions/2sat-to-bi2sat}`,
`qpl_paper.tex:691`) and **Lemma 13b** (, `qpl_paper.tex:679–696`):
for every `M = 2 ^ r + 1`, `toBiTwoSAT r` maps `2-SAT` to `BI-2SAT` in polynomial time with
`O(n + m log M)` variables and clauses, preserving `#_{2^r + 1}`, monotonicity (`IsMonotoneCNF`,
`IsPositiveCNF`), straight-line planarity (`IsStraightLinePlanarCNF`), and topological planarity
(`IsPlanarCNF`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. ZH-Calculus Bipartite `2-SAT` Gadget (`\tikzfig{reductions/2sat-to-bi2sat}`) -/

/-- Spine satisfaction predicate `(b₁ ∨ u_a) ∧ (u_a ∨ u_y) ∧ (u_y ∨ u_b) ∧ (u_b ∨ b₂)` for the
bipartite `2-SAT` gadget (`qpl_paper.tex:691`). -/
@[expose]
def biGadgetSpineOK (b₁ b₂ ua uy ub : Bool) : Bool :=
  (b₁ || ua) && (ua || uy) && (uy || ub) && (ub || b₂)

theorem biGadgetSpineOK_eq_and (b₁ b₂ ua uy ub : Bool) :
    biGadgetSpineOK b₁ b₂ ua uy ub = ((b₁ || ua) && (ua || uy) && (uy || ub) && (ub || b₂)) := rfl

/-- Pendant leaf satisfaction predicate `∀ t : Fin r, (u ∨ w t)` realizing a `Z(1, 2^r)` weight on
`u`. -/
@[expose]
def biLeafOK {r : ℕ} (u : Bool) (w : Fin r → Bool) : Prop :=
  ∀ t : Fin r, (u || w t) = true

instance instDecidableBiLeafOK {r : ℕ} (u : Bool) (w : Fin r → Bool) :
    Decidable (biLeafOK u w) :=
  inferInstanceAs (Decidable (∀ t : Fin r, (u || w t) = true))

private lemma card_biLeafOK (r : ℕ) (u : Bool) :
    Fintype.card {w : Fin r → Bool // biLeafOK u w} = if u then 2 ^ r else 1 := by
  let e : {w : Fin r → Bool // biLeafOK u w} ≃ (Fin r → {b : Bool // (u || b) = true}) :=
    { toFun := fun ⟨w, hw⟩ t ↦ ⟨w t, hw t⟩
      invFun := fun f ↦ ⟨fun t ↦ (f t).1, fun t ↦ (f t).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  cases u
  · simp
  · simp

/-- Full local satisfaction predicate for the `(3 + 3 r)`-variable bipartite `2-SAT` gadget. -/
@[expose]
def biGadgetFullOK (r : ℕ) (b₁ b₂ : Bool)
    (g : (Bool × Bool × Bool) × ((Fin r → Bool) × (Fin r → Bool) × (Fin r → Bool))) : Prop :=
  biGadgetSpineOK b₁ b₂ g.1.1 g.1.2.1 g.1.2.2 = true ∧
    biLeafOK g.1.1 g.2.1 ∧ biLeafOK g.1.2.1 g.2.2.1 ∧ biLeafOK g.1.2.2 g.2.2.2

instance instDecidableBiGadgetFullOK (r : ℕ) (b₁ b₂ : Bool)
    (g : (Bool × Bool × Bool) × ((Fin r → Bool) × (Fin r → Bool) × (Fin r → Bool))) :
    Decidable (biGadgetFullOK r b₁ b₂ g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **ZH Bipartite `2-SAT` Gadget Identity (`\tikzfig{reductions/2sat-to-bi2sat}`,
`qpl_paper.tex:691`)**: modulo `2 ^ r + 1`, the `(3 + 3 r)`-variable bipartite gadget evaluates to
`1` iff `b₁ ∨ b₂ = true`, and `0` when `b₁ = false ∧ b₂ = false`. -/
theorem card_biGadgetFullOK_mod (r : ℕ) (b₁ b₂ : Bool) :
    Fintype.card {g // biGadgetFullOK r b₁ b₂ g} ≡
      (if b₁ || b₂ then 1 else 0) [MOD 2 ^ r + 1] := by
  let sigEquiv :
      {g : (Bool × Bool × Bool) × ((Fin r → Bool) × (Fin r → Bool) × (Fin r → Bool)) //
        biGadgetFullOK r b₁ b₂ g} ≃
      Σ u : {u : Bool × Bool × Bool // biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true},
        {wa : Fin r → Bool // biLeafOK u.1.1 wa} ×
          {wy : Fin r → Bool // biLeafOK u.1.2.1 wy} ×
          {wb : Fin r → Bool // biLeafOK u.1.2.2 wb} :=
    { toFun := fun ⟨⟨u, wa, wy, wb⟩, hs, ha, hy, hb⟩ ↦ ⟨⟨u, hs⟩, ⟨wa, ha⟩, ⟨wy, hy⟩, ⟨wb, hb⟩⟩
      invFun := fun ⟨⟨u, hs⟩, ⟨wa, ha⟩, ⟨wy, hy⟩, ⟨wb, hb⟩⟩ ↦ ⟨(u, wa, wy, wb), hs, ha, hy, hb⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr sigEquiv, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_biLeafOK]
  have hsum :
      (∑ u : {u : Bool × Bool × Bool // biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true},
        (if u.1.1 then 2 ^ r else 1) *
          ((if u.1.2.1 then 2 ^ r else 1) * (if u.1.2.2 then 2 ^ r else 1))) =
      ∑ ua : Bool, ∑ uy : Bool, ∑ ub : Bool,
        if biGadgetSpineOK b₁ b₂ ua uy ub = true then
          (if ua then 2 ^ r else 1) * ((if uy then 2 ^ r else 1) * (if ub then 2 ^ r else 1))
        else 0 := by
    calc (∑ u : {u : Bool × Bool × Bool // biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true},
            (if u.1.1 then 2 ^ r else 1) *
              ((if u.1.2.1 then 2 ^ r else 1) * (if u.1.2.2 then 2 ^ r else 1)))
        = ∑ u ∈ Finset.univ.filter
            (fun u : Bool × Bool × Bool ↦ biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true),
            (if u.1 then 2 ^ r else 1) *
              ((if u.2.1 then 2 ^ r else 1) * (if u.2.2 then 2 ^ r else 1)) :=
          (Finset.sum_subtype
            (p := fun u : Bool × Bool × Bool ↦ biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true)
            (Finset.univ.filter fun u : Bool × Bool × Bool ↦
              biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true)
            (fun _ ↦ by simp)
            (fun u : Bool × Bool × Bool ↦
              (if u.1 then 2 ^ r else 1) *
                ((if u.2.1 then 2 ^ r else 1) * (if u.2.2 then 2 ^ r else 1)))).symm
      _ = ∑ u : Bool × Bool × Bool,
            if biGadgetSpineOK b₁ b₂ u.1 u.2.1 u.2.2 = true then
              (if u.1 then 2 ^ r else 1) *
                ((if u.2.1 then 2 ^ r else 1) * (if u.2.2 then 2 ^ r else 1))
            else 0 := Finset.sum_filter _ _
      _ = _ := by
          simp_rw [Fintype.sum_prod_type]
  rw [hsum]
  have hX : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  generalize 2 ^ r = X at hX ⊢
  change _ % (X + 1) = (if b₁ || b₂ then 1 else 0) % (X + 1)
  cases b₁ <;> cases b₂
  · have heq : (∑ ua : Bool, ∑ uy : Bool, ∑ ub : Bool,
        if biGadgetSpineOK false false ua uy ub = true then
          (if ua then X else 1) * ((if uy then X else 1) * (if ub then X else 1))
        else 0) = (X + 1) * (X * X) := by
      simp [biGadgetSpineOK]; ring
    rw [heq, Nat.mul_mod_right]; simp
  · have hsub : 1 ≤ X * X + X := by nlinarith
    have heq : (∑ ua : Bool, ∑ uy : Bool, ∑ ub : Bool,
        if biGadgetSpineOK false true ua uy ub = true then
          (if ua then X else 1) * ((if uy then X else 1) * (if ub then X else 1))
        else 0) = (X + 1) * (X * X + X - 1) + 1 := by
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_sub hsub]
      simp [biGadgetSpineOK]; ring
    rw [heq, Nat.mul_add_mod_self_left]; simp
  · have hsub : 1 ≤ X * X + X := by nlinarith
    have heq : (∑ ua : Bool, ∑ uy : Bool, ∑ ub : Bool,
        if biGadgetSpineOK true false ua uy ub = true then
          (if ua then X else 1) * ((if uy then X else 1) * (if ub then X else 1))
        else 0) = (X + 1) * (X * X + X - 1) + 1 := by
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_sub hsub]
      simp [biGadgetSpineOK]; ring
    rw [heq, Nat.mul_add_mod_self_left]; simp
  · have hsub : 1 ≤ X * X + 2 * X := by nlinarith
    have heq : (∑ ua : Bool, ∑ uy : Bool, ∑ ub : Bool,
        if biGadgetSpineOK true true ua uy ub = true then
          (if ua then X else 1) * ((if uy then X else 1) * (if ub then X else 1))
        else 0) = (X + 1) * (X * X + 2 * X - 1) + 1 := by
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_sub hsub]
      simp [biGadgetSpineOK]; ring
    rw [heq, Nat.mul_add_mod_self_left]; simp

/-! ### 3. Polynomial-Time Bipartite `2-SAT` Compiler `toBiTwoSAT` -/

/-- Input validity guard for `toBiTwoSAT`: `φ` is well-formed, has clause width `≤ 2`, and its
normalized CNF has no empty clause. -/
@[expose]
def biTwoSATValid (φ : DeclaredCNF) : Bool :=
  φ.wellFormed && (φ.formula.all fun c ↦ decide (c.length ≤ 2)) &&
    !(normCNF φ.numVars φ.formula).any List.isEmpty

/-- Indices of length-`2` clauses in a normalized CNF `Cs`. -/
@[expose]
def twoIdx (Cs : CNF ℕ) : List ℕ :=
  (List.range Cs.length).filter fun j ↦ decide ((Cs.getD j []).length = 2)

theorem twoIdx_eq_filter (Cs : CNF ℕ) :
    twoIdx Cs = (List.range Cs.length).filter fun j ↦ decide ((Cs.getD j []).length = 2) := rfl

/-- Polarity chosen for fresh bipartite-gadget literals: `false` iff all literals in `Cs` are
negative, and `true` otherwise (preserving both positive and negative monotonicity). -/
@[expose]
def biGadgetPol (Cs : CNF ℕ) : Bool :=
  !(Cs.all fun c ↦ c.all fun l ↦ !l.2)

/-- Block offset `n + q * (3 + 3 * r)` of the `q`-th binary clause's fresh variables. -/
@[expose]
def biBaseVar (n r q : ℕ) : ℕ :=
  n + q * (3 + 3 * r)

theorem biBaseVar_eq_add (n r q : ℕ) : biBaseVar n r q = n + q * (3 + 3 * r) := rfl

/-- Single binary-clause extra gadget clauses (3 spine clauses + `3 * r` pendant leaf clauses). -/
@[expose]
def biExtraClausesFor (n r : ℕ) (pol : Bool) (l₁ : Literal ℕ) (q : ℕ) : CNF ℕ :=
  let va := biBaseVar n r q
  let vy := va + 1
  let vb := va + 2
  [[l₁, (va, pol)], [(va, pol), (vy, pol)], [(vy, pol), (vb, pol)]] ++
    ((List.range r).map fun t ↦ [(va, pol), (va + 3 + t, pol)]) ++
    ((List.range r).map fun t ↦ [(vy, pol), (va + 3 + r + t, pol)]) ++
    ((List.range r).map fun t ↦ [(vb, pol), (va + 3 + 2 * r + t, pol)])

theorem biExtraClausesFor_eq_append (n r : ℕ) (pol : Bool) (l₁ : Literal ℕ) (q : ℕ) :
    biExtraClausesFor n r pol l₁ q =
      let va := biBaseVar n r q
      [[l₁, (va, pol)], [(va, pol), (va + 1, pol)], [(va + 1, pol), (va + 2, pol)]] ++
        ((List.range r).map fun t ↦ [(va, pol), (va + 3 + t, pol)]) ++
        ((List.range r).map fun t ↦ [(va + 1, pol), (va + 3 + r + t, pol)]) ++
        ((List.range r).map fun t ↦ [(va + 2, pol), (va + 3 + 2 * r + t, pol)]) := rfl

/-- Compiler `toBiTwoSAT r φ` (`Lemma 13b`, `qpl_paper.tex:679–696`): replaces every binary clause
`[l₁, l₂]` in `normCNF φ.numVars φ.formula` by the `(3 + 3 r)`-variable bipartite `2-SAT` gadget
while keeping unit clauses unchanged. -/
@[expose]
def toBiTwoSAT (r : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  if biTwoSATValid φ then
    let n := φ.numVars
    let Cs := normCNF n φ.formula
    let m := Cs.length
    let twos := twoIdx Cs
    let Q := twos.length
    let pol := biGadgetPol Cs
    let mainClauses : CNF ℕ :=
      (List.range m).map fun j ↦
        let c := Cs.getD j []
        if decide (c.length = 2) then
          [(biBaseVar n r (twos.idxOf j) + 2, pol), c.getD 1 (0, true)]
        else
          c
    let extraClauses : CNF ℕ :=
      (List.range Q).flatMap fun q ↦
        let j := twos.getD q 0
        let l₁ := (Cs.getD j []).getD 0 (0, true)
        biExtraClausesFor n r pol l₁ q
    ⟨n + Q * (3 + 3 * r), mainClauses ++ extraClauses⟩
  else
    ⟨0, [[]]⟩

theorem toBiTwoSAT_of_valid (r : ℕ) {φ : DeclaredCNF} (hv : biTwoSATValid φ = true) :
    toBiTwoSAT r φ =
      let n := φ.numVars; let Cs := normCNF n φ.formula; let twos := twoIdx Cs
      let pol := biGadgetPol Cs
      ⟨n + twos.length * (3 + 3 * r),
       ((List.range Cs.length).map fun j ↦ let c := Cs.getD j []
         if decide (c.length = 2) then [(biBaseVar n r (twos.idxOf j) + 2, pol), c.getD 1 (0, true)]
         else c) ++
       ((List.range twos.length).flatMap fun q ↦
         biExtraClausesFor n r pol ((Cs.getD (twos.getD q 0) []).getD 0 (0, true)) q)⟩ := by
  simp [toBiTwoSAT, hv]

theorem toBiTwoSAT_of_not_valid (r : ℕ) {φ : DeclaredCNF} (hv : biTwoSATValid φ = false) :
    toBiTwoSAT r φ = ⟨0, [[]]⟩ := by
  simp [toBiTwoSAT, hv]

private lemma computableInPolyTime_biTwoSATValid :
    ComputableInPolyTime biTwoSATValid encUnaryDeclaredCNF encBool := by
  have hnot := ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not
  have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun q : Bool × Bool ↦ q.1 && q.2)
  have hle2 : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.formula.all fun c ↦ decide (c.length ≤ 2))
      encUnaryDeclaredCNF encBool := by
    have hcl : ComputableInPolyTime
        (fun q : DeclaredCNF × Clause ℕ ↦ decide (q.2.length ≤ 2))
        (encPair encUnaryDeclaredCNF (encClause encNat)) encBool := by
      have hl := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encUnaryDeclaredCNF (encClause encNat))
      exact (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hl)
        (ComputableInPolyTime.const 3)).of_enc_eq fun q ↦ by
        dsimp only [Function.comp_apply]
        exact congrArg encBool (decide_eq_decide.mpr (by omega))
    exact ComputableInPolyTime.allWith hcl ComputableInPolyTime.id'
      computableInPolyTime_declaredFormula
  have hemp : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ !(normCNF φ.numVars φ.formula).any List.isEmpty)
      encUnaryDeclaredCNF encBool := by
    have hise : ComputableInPolyTime (fun q : DeclaredCNF × Clause ℕ ↦ q.2.isEmpty)
        (encPair encUnaryDeclaredCNF (encClause encNat)) encBool := by
      have hl := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encUnaryDeclaredCNF (encClause encNat))
      exact (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hl)
        (ComputableInPolyTime.const 1)).of_enc_eq fun q ↦ by
        rcases q with ⟨_, c⟩
        dsimp only [Function.comp_apply]
        cases c <;> rfl
    exact hnot.comp (ComputableInPolyTime.anyWith hise ComputableInPolyTime.id'
      computableInPolyTime_normCNF)
  exact (hand.comp ((hand.comp (computableInPolyTime_declaredWellFormed.prod hle2)).prod
    hemp)).of_enc_eq fun _ ↦ congrArg encBool rfl

private lemma computableInPolyTime_biGadgetPol :
    ComputableInPolyTime (fun φ : DeclaredCNF ↦ biGadgetPol (normCNF φ.numVars φ.formula))
      encUnaryDeclaredCNF encBool := by
  have hnot := ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not
  have hlit : ComputableInPolyTime (fun q : DeclaredCNF × Literal ℕ ↦ !q.2.2)
      (encPair encUnaryDeclaredCNF (encPair encNat encBool)) encBool :=
    hnot.comp ((ComputableInPolyTime.snd encNat encBool).comp
      (ComputableInPolyTime.snd encUnaryDeclaredCNF (encPair encNat encBool)))
  have hclAll : ComputableInPolyTime
      (fun q : DeclaredCNF × Clause ℕ ↦ q.2.all fun l ↦ !l.2)
      (encPair encUnaryDeclaredCNF (encClause encNat)) encBool :=
    ComputableInPolyTime.allWith hlit
      (ComputableInPolyTime.fst encUnaryDeclaredCNF (encClause encNat))
      (ComputableInPolyTime.snd encUnaryDeclaredCNF (encClause encNat))
  have hall := ComputableInPolyTime.allWith hclAll ComputableInPolyTime.id'
    computableInPolyTime_normCNF
  exact hnot.comp hall

private lemma computableInPolyTime_twoIdx :
    ComputableInPolyTime (fun φ : DeclaredCNF ↦ twoIdx (normCNF φ.numVars φ.formula))
      encUnaryDeclaredCNF (encList encUnary) := by
  have hrng := ComputableInPolyTime.range.comp (CNF.computableInPolyTime_length
    computableInPolyTime_normCNF)
  have hpred : ComputableInPolyTime
      (fun q : DeclaredCNF × ℕ ↦
        decide (((normCNF q.1.numVars q.1.formula).getD q.2 []).length = 2))
      (encPair encUnaryDeclaredCNF encUnary) encBool := by
    have hget := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_normCNF.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) []
    have hl := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hget
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_to_binary.comp hl)
      (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.filterWithInput
    (test := fun φ j ↦ decide (((normCNF φ.numVars φ.formula).getD j []).length = 2))
    hrng hpred

private lemma computableInPolyTime_biExtraClauses :
    ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦
        (List.range (twoIdx (normCNF p.2.numVars p.2.formula)).length).flatMap fun q ↦
          biExtraClausesFor p.2.numVars p.1 (biGadgetPol (normCNF p.2.numVars p.2.formula))
            (((normCNF p.2.numVars p.2.formula).getD
              ((twoIdx (normCNF p.2.numVars p.2.formula)).getD q 0) []).getD 0 (0, true)) q)
      (encPair encUnary encUnaryDeclaredCNF) encCNF := by
  have hr := ComputableInPolyTime.fst encUnary encUnaryDeclaredCNF
  have hphi := ComputableInPolyTime.snd encUnary encUnaryDeclaredCNF
  have hn := computableInPolyTime_declaredNumVars.comp hphi
  have hCs := computableInPolyTime_normCNF.comp hphi
  have hpol := computableInPolyTime_biGadgetPol.comp hphi
  have htwos := computableInPolyTime_twoIdx.comp hphi
  have hQ := (ComputableInPolyTime.length_list encUnary).comp htwos
  have hB : ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ 3 + 3 * p.1)
      (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) hr)
  have htwoCl : ComputableInPolyTime
      (fun q : Literal ℕ × Literal ℕ ↦ ([q.1, q.2] : Clause ℕ))
      (encPair (encPair encNat encBool) (encPair encNat encBool)) (encClause encNat) := by fun_prop
  have hthreeCl : ComputableInPolyTime
      (fun q : Clause ℕ × (Clause ℕ × Clause ℕ) ↦ ([q.1, q.2.1, q.2.2] : CNF ℕ))
      (encPair (encClause encNat) (encPair (encClause encNat) (encClause encNat))) encCNF := by
    fun_prop
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hQ) ?_
  have hp0 := ComputableInPolyTime.fst (encPair encUnary encUnaryDeclaredCNF) encUnary
  have hq := ComputableInPolyTime.snd (encPair encUnary encUnaryDeclaredCNF) encUnary
  have hj := ComputableInPolyTime.listGetDWithInput (htwos.comp hp0) hq 0
  have hc := ComputableInPolyTime.listGetDWithInput (hCs.comp hp0) hj []
  have hl1 := ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 0) (0, true)
  have hvaU : ComputableInPolyTime
      (fun s : (ℕ × DeclaredCNF) × ℕ ↦ biBaseVar s.1.2.numVars s.1.1 s.2)
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary :=
    (ComputableInPolyTime.unary_add' (hn.comp hp0)
      (computableInPolyTime_unary_mul hq (hB.comp hp0))).of_enc_eq fun _ ↦ congrArg encUnary rfl
  have hvyU := ComputableInPolyTime.unary_add' hvaU (ComputableInPolyTime.const 1)
  have hvbU := ComputableInPolyTime.unary_add' hvaU (ComputableInPolyTime.const 2)
  have hvaB := ComputableInPolyTime.unary_to_binary.comp hvaU
  have hvyB := ComputableInPolyTime.unary_to_binary.comp hvyU
  have hvbB := ComputableInPolyTime.unary_to_binary.comp hvbU
  have hpol0 := hpol.comp hp0
  have hr0 := hr.comp hp0
  have hspine := (hthreeCl.comp
    ((htwoCl.comp (hl1.prod (hvaB.prod hpol0))).prod
     ((htwoCl.comp ((hvaB.prod hpol0).prod (hvyB.prod hpol0))).prod
      (htwoCl.comp ((hvyB.prod hpol0).prod (hvbB.prod hpol0)))))).of_enc_eq fun _ ↦
    congrArg encCNF rfl
  have hrngR := ComputableInPolyTime.range.comp hr0
  have hleafList (hubOff leafOff : (ℕ × DeclaredCNF) × ℕ → ℕ)
      (hhub : ComputableInPolyTime hubOff
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary)
      (hloff : ComputableInPolyTime leafOff
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary) :
      ComputableInPolyTime
        (fun s : (ℕ × DeclaredCNF) × ℕ ↦
          (List.range s.1.1).map fun t ↦
            ([(hubOff s, biGadgetPol (normCNF s.1.2.numVars s.1.2.formula)),
              (leafOff s + t, biGadgetPol (normCNF s.1.2.numVars s.1.2.formula))] : Clause ℕ))
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encCNF := by
    refine ComputableInPolyTime.mapWithInput hrngR ?_
    have hs0 := ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
    have hhubB := ComputableInPolyTime.unary_to_binary.comp (hhub.comp hs0)
    have hleafB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hloff.comp hs0) ht)
    have hp' := hpol0.comp hs0
    exact (htwoCl.comp ((hhubB.prod hp').prod (hleafB.prod hp'))).of_enc_eq fun _ ↦
      congrArg (encClause encNat) rfl
  have hva3 := ComputableInPolyTime.unary_add' hvaU (ComputableInPolyTime.const 3)
  have hlA := hleafList _ _ hvaU hva3
  have hlY := hleafList _ _ hvyU (ComputableInPolyTime.unary_add' hva3 hr0)
  have hlB := hleafList _ _ hvbU
    (ComputableInPolyTime.unary_add' hva3
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 2) hr0))
  have happ1 := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hspine.prod hlA)
  have happ2 := (ComputableInPolyTime.listAppend (encClause encNat)).comp (happ1.prod hlY)
  exact ((ComputableInPolyTime.listAppend (encClause encNat)).comp (happ2.prod hlB)).of_enc_eq
    fun _ ↦ congrArg encCNF (by dsimp only [biExtraClausesFor]; rfl)

private lemma computableInPolyTime_biMainClauses :
    ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦
        (List.range (normCNF p.2.numVars p.2.formula).length).map fun j ↦
          let c := (normCNF p.2.numVars p.2.formula).getD j []
          if decide (c.length = 2) then
            [(biBaseVar p.2.numVars p.1 ((twoIdx (normCNF p.2.numVars p.2.formula)).idxOf j) + 2,
              biGadgetPol (normCNF p.2.numVars p.2.formula)), c.getD 1 (0, true)]
          else c)
      (encPair encUnary encUnaryDeclaredCNF) encCNF := by
  have hr := ComputableInPolyTime.fst encUnary encUnaryDeclaredCNF
  have hphi := ComputableInPolyTime.snd encUnary encUnaryDeclaredCNF
  have hn := computableInPolyTime_declaredNumVars.comp hphi
  have hCs := computableInPolyTime_normCNF.comp hphi
  have hm := CNF.computableInPolyTime_length hCs
  have hpol := computableInPolyTime_biGadgetPol.comp hphi
  have htwos := computableInPolyTime_twoIdx.comp hphi
  have hB : ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ 3 + 3 * p.1)
      (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) hr)
  have htwoCl : ComputableInPolyTime
      (fun q : Literal ℕ × Literal ℕ ↦ ([q.1, q.2] : Clause ℕ))
      (encPair (encPair encNat encBool) (encPair encNat encBool)) (encClause encNat) := by fun_prop
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm) ?_
  have hp0 := ComputableInPolyTime.fst (encPair encUnary encUnaryDeclaredCNF) encUnary
  have hj := ComputableInPolyTime.snd (encPair encUnary encUnaryDeclaredCNF) encUnary
  have hc := ComputableInPolyTime.listGetDWithInput (hCs.comp hp0) hj []
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × DeclaredCNF) × ℕ ↦
        decide (((normCNF q.1.2.numVars q.1.2.formula).getD q.2 []).length = 2))
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc))
      (ComputableInPolyTime.const 2)
  have hqIdx := ComputableInPolyTime.idxOfWithInput (htwos.comp hp0) hj
  have hvbB := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hn.comp hp0)
        (computableInPolyTime_unary_mul hqIdx (hB.comp hp0)))
      (ComputableInPolyTime.const 2))
  have hl2 := ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 1) (0, true)
  have hthen := (htwoCl.comp ((hvbB.prod (hpol.comp hp0)).prod hl2)).of_enc_eq fun _ ↦
    congrArg (encClause encNat) rfl
  exact hcond.ite hthen hc

/-- Two-argument `toBiTwoSAT` is computable in polynomial time when `r` is given in unary. -/
theorem computableInPolyTime_toBiTwoSAT_pair :
    ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ toBiTwoSAT p.1 p.2)
      (encPair encUnary encUnaryDeclaredCNF) encUnaryDeclaredCNF := by
  have hr := ComputableInPolyTime.fst encUnary encUnaryDeclaredCNF
  have hphi := ComputableInPolyTime.snd encUnary encUnaryDeclaredCNF
  have hn := computableInPolyTime_declaredNumVars.comp hphi
  have hvalid := computableInPolyTime_biTwoSATValid.comp hphi
  have htwos := computableInPolyTime_twoIdx.comp hphi
  have hQ := (ComputableInPolyTime.length_list encUnary).comp htwos
  have hB : ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ 3 + 3 * p.1)
      (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
      (computableInPolyTime_unary_mul (ComputableInPolyTime.const 3) hr)
  have hN' := ComputableInPolyTime.unary_add' hn (computableInPolyTime_unary_mul hQ hB)
  have hbr := computableInPolyTime_declaredCNFMk hN'
    ((ComputableInPolyTime.listAppend (encClause encNat)).comp
      (computableInPolyTime_biMainClauses.prod computableInPolyTime_biExtraClauses))
  exact (hvalid.ite hbr (ComputableInPolyTime.const ⟨0, [[]]⟩)).of_enc_eq fun _ ↦
    congrArg encUnaryDeclaredCNF (by dsimp only [toBiTwoSAT, Function.comp_apply])

theorem computableInPolyTime_toBiTwoSAT (r : ℕ) :
    ComputableInPolyTime (toBiTwoSAT r) encUnaryDeclaredCNF encUnaryDeclaredCNF :=
  (computableInPolyTime_toBiTwoSAT_pair.comp
    ((ComputableInPolyTime.const r).prod ComputableInPolyTime.id')).of_enc_eq fun _ ↦
    congrArg encUnaryDeclaredCNF rfl

/-! ### 4. Structural Preservation (`WellFormed`, `2-SAT`, `MON`, `BI`, Size Bounds) -/

private lemma mem_twoIdx_iff (Cs : CNF ℕ) (j : ℕ) :
    j ∈ twoIdx Cs ↔ ∃ hj : j < Cs.length, Cs[j].length = 2 := by
  simp only [twoIdx, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, hlen⟩
    rw [List.getD_eq_getElem _ _ hj] at hlen
    exact ⟨hj, hlen⟩
  · rintro ⟨hj, hlen⟩
    refine ⟨hj, ?_⟩
    rwa [List.getD_eq_getElem _ _ hj]

private lemma nodup_twoIdx (Cs : CNF ℕ) : (twoIdx Cs).Nodup :=
  List.nodup_range.filter _

private lemma length_twoIdx_le (Cs : CNF ℕ) : (twoIdx Cs).length ≤ Cs.length :=
  (List.length_filter_le _ _).trans (by simp)

private lemma biTwoSATValid_spec {φ : DeclaredCNF} (hv : biTwoSATValid φ = true) :
    φ.WellFormed ∧ (∀ c ∈ φ.formula, c.length ≤ 2) ∧
      ∀ c ∈ normCNF φ.numVars φ.formula, 1 ≤ c.length ∧ c.length ≤ 2 := by
  simp only [biTwoSATValid, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, List.any_eq_false] at hv
  obtain ⟨⟨hwf_b, hle2⟩, hno_emp⟩ := hv
  have hwf : φ.WellFormed := φ.wellFormed_eq_true_iff.mp hwf_b
  refine ⟨hwf, hle2, fun c hc ↦ ?_⟩
  have hne : c.isEmpty = false := Bool.eq_false_iff.mpr (hno_emp c hc)
  have h1 : 1 ≤ c.length := by cases c <;> simp at hne ⊢
  have hk2 := (cleanDeclaredCNF_isKSAT ⟨hwf, hle2⟩).2 c (by
    simpa [cleanDeclaredCNF_of_wellFormed hwf_b] using hc)
  exact ⟨h1, hk2⟩

theorem toBiTwoSAT_wellFormed (r : ℕ) (φ : DeclaredCNF) :
    (toBiTwoSAT r φ).WellFormed := by
  by_cases hv : biTwoSATValid φ = true
  · obtain ⟨hwf, _, hCs_len⟩ := biTwoSATValid_spec hv
    dsimp only [toBiTwoSAT]
    rw [ite_eq_left hv]
    set n := φ.numVars
    set Cs := normCNF n φ.formula
    set twos := twoIdx Cs
    set Q := twos.length
    set N' := n + Q * (3 + 3 * r)
    have hCs_v : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
      Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
    intro w hw
    change w < N'
    obtain ⟨c, hc, b, hwb⟩ := CNF.mem_vars.mp hw
    rw [List.mem_append] at hc
    rcases hc with hmain | hextra
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
      have hj : j < Cs.length := List.mem_range.mp hjR
      rw [List.getD_eq_getElem _ _ hj] at hwb
      by_cases h2 : Cs[j].length = 2
      · rw [ite_eq_left (decide_eq_true h2)] at hwb
        have hj_mem : j ∈ twos := (mem_twoIdx_iff Cs j).mpr ⟨hj, h2⟩
        have hq_lt : twos.idxOf j < Q := List.idxOf_lt_length_of_mem hj_mem
        have hbase_lt : biBaseVar n r (twos.idxOf j) + 2 < N' := by
          have : twos.idxOf j * (3 + 3 * r) + 2 < Q * (3 + 3 * r) := by
            calc twos.idxOf j * (3 + 3 * r) + 2
                < twos.idxOf j * (3 + 3 * r) + (3 + 3 * r) := by omega
              _ = (twos.idxOf j + 1) * (3 + 3 * r) := by ring
              _ ≤ Q * (3 + 3 * r) := Nat.mul_le_mul_right _ hq_lt
          dsimp only [biBaseVar, N']; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwb
        rcases hwb with h1 | h1
        · have := (Prod.mk.inj h1).1; omega
        · rw [List.getD_eq_getElem _ _ (by omega : 1 < Cs[j].length)] at h1
          have hlt := hCs_v Cs[j] (List.getElem_mem hj) Cs[j][1]
            (List.getElem_mem (by omega))
          have hw1 : w = Cs[j][1].1 := (Prod.mk.inj h1).1
          dsimp only [N']; omega
      · rw [ite_eq_right (by simpa using h2)] at hwb
        have hlt := hCs_v Cs[j] (List.getElem_mem hj) (w, b) hwb
        dsimp only [N']; omega
    · obtain ⟨q, hqR, hce⟩ := List.mem_flatMap.mp hextra
      have hq : q < Q := List.mem_range.mp hqR
      have hj_mem : twos[q] ∈ twos := List.getElem_mem hq
      obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs twos[q]).mp hj_mem
      rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj_lt,
        List.getD_eq_getElem _ _ (by omega : 0 < Cs[twos[q]].length)] at hce
      have hl1_lt : Cs[twos[q]][0].1 < n :=
        hCs_v _ (List.getElem_mem hj_lt) _ (List.getElem_mem (by omega))
      have hblk : ∀ off < 3 + 3 * r, biBaseVar n r q + off < N' := fun off hoff ↦ by
        have : q * (3 + 3 * r) + off < Q * (3 + 3 * r) := by
          calc q * (3 + 3 * r) + off < q * (3 + 3 * r) + (3 + 3 * r) := by omega
            _ = (q + 1) * (3 + 3 * r) := by ring
            _ ≤ Q * (3 + 3 * r) := Nat.mul_le_mul_right _ hq
        dsimp only [biBaseVar, N']; omega
      dsimp only [biExtraClausesFor] at hce
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hce
      rcases hce with (((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwb
      · rcases hwb with h1 | h1
        · have hw1 : w = Cs[twos[q]][0].1 := (Prod.mk.inj h1).1; dsimp only [N']; omega
        · have := (Prod.mk.inj h1).1; have := hblk 0 (by omega); omega
      · rcases hwb with h1 | h1
        · have := (Prod.mk.inj h1).1; have := hblk 0 (by omega); omega
        · have := (Prod.mk.inj h1).1; have := hblk 1 (by omega); omega
      · rcases hwb with h1 | h1
        · have := (Prod.mk.inj h1).1; have := hblk 1 (by omega); omega
        · have := (Prod.mk.inj h1).1; have := hblk 2 (by omega); omega
      · rcases hwb with h1 | h1
        · have := (Prod.mk.inj h1).1; have := hblk 0 (by omega); omega
        · have := (Prod.mk.inj h1).1; have := hblk (3 + t) (by omega); omega
      · rcases hwb with h1 | h1
        · have := (Prod.mk.inj h1).1; have := hblk 1 (by omega); omega
        · have := (Prod.mk.inj h1).1; have := hblk (3 + r + t) (by omega); omega
      · rcases hwb with h1 | h1
        · have := (Prod.mk.inj h1).1; have := hblk 2 (by omega); omega
        · have := (Prod.mk.inj h1).1; have := hblk (3 + 2 * r + t) (by omega); omega
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    simp only [toBiTwoSAT, hvf, Bool.false_eq_true, ↓reduceIte]
    intro _ hw; simp [CNF.vars] at hw

theorem toBiTwoSAT_isKSAT (r : ℕ) (φ : DeclaredCNF) :
    IsKSAT 2 (toBiTwoSAT r φ) := by
  refine ⟨toBiTwoSAT_wellFormed r φ, fun c hc ↦ ?_⟩
  by_cases hv : biTwoSATValid φ = true
  · obtain ⟨_, _, hCs_len⟩ := biTwoSATValid_spec hv
    dsimp only [toBiTwoSAT] at hc
    rw [ite_eq_left hv, List.mem_append] at hc
    rcases hc with hmain | hextra
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
      have hj : j < (normCNF φ.numVars φ.formula).length := List.mem_range.mp hjR
      rw [List.getD_eq_getElem _ _ hj]
      split_ifs
      · simp
      · exact (hCs_len _ (List.getElem_mem hj)).2
    · obtain ⟨q, _, hce⟩ := List.mem_flatMap.mp hextra
      dsimp only [biExtraClausesFor] at hce
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hce
      rcases hce with (((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    simp only [toBiTwoSAT, hvf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
    subst hc; simp

theorem toBiTwoSAT_isPositive (r : ℕ) {φ : DeclaredCNF} (hp : IsPositiveCNF φ) :
    IsPositiveCNF (toBiTwoSAT r φ) := by
  refine ⟨toBiTwoSAT_wellFormed r φ, fun c hc l hl ↦ ?_⟩
  by_cases hv : biTwoSATValid φ = true
  · obtain ⟨_, _, hCs_len⟩ := biTwoSATValid_spec hv
    have hpCs := (cleanDeclaredCNF_isPositive hp).2
    have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hp.1
    rw [cleanDeclaredCNF_of_wellFormed hwft] at hpCs
    set Cs := normCNF φ.numVars φ.formula
    dsimp only [toBiTwoSAT] at hc
    rw [ite_eq_left hv, List.mem_append] at hc
    by_cases hCs_nil : Cs = []
    · simp [Cs, hCs_nil, twoIdx] at hc
    · obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil Cs hCs_nil
      have h1_len := (hCs_len c₀ hc₀).1
      obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil c₀ (by cases c₀ <;> simp at h1_len ⊢)
      have hl₀_pos : l₀.2 = true := hpCs c₀ hc₀ l₀ hl₀
      have hpol_true : biGadgetPol (normCNF φ.numVars φ.formula) = true := by
        change biGadgetPol Cs = true
        dsimp only [biGadgetPol]
        rw [Bool.not_eq_true']
        refine List.all_eq_false.mpr ⟨c₀, hc₀, fun hall ↦ ?_⟩
        have := List.all_eq_true.mp hall l₀ hl₀
        simp [hl₀_pos] at this
      rcases hc with hmain | hextra
      · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
        have hj : j < Cs.length := List.mem_range.mp hjR
        rw [List.getD_eq_getElem _ _ hj] at hl
        split_ifs at hl with h2
        · have hd2 : Cs[j].length = 2 := of_decide_eq_true h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hpol_true
          · rw [List.getD_eq_getElem _ _ (by omega : 1 < Cs[j].length)]
            exact hpCs Cs[j] (List.getElem_mem hj) _ (List.getElem_mem (by omega))
        · exact hpCs Cs[j] (List.getElem_mem hj) l hl
      · obtain ⟨q, hqR, hce⟩ := List.mem_flatMap.mp hextra
        have hq : q < (twoIdx Cs).length := List.mem_range.mp hqR
        obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs (twoIdx Cs)[q]).mp (List.getElem_mem hq)
        rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj_lt,
          List.getD_eq_getElem _ _ (by omega : 0 < Cs[(twoIdx Cs)[q]].length)] at hce
        have hl1_pos : Cs[(twoIdx Cs)[q]][0].2 = true :=
          hpCs _ (List.getElem_mem hj_lt) _ (List.getElem_mem (by omega))
        dsimp only [biExtraClausesFor] at hce
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_range] at hce
        rcases hce with (((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl <;> first | exact hpol_true | exact hl1_pos)
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    simp only [toBiTwoSAT, hvf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
    subst hc; cases hl

theorem toBiTwoSAT_isMonotone (r : ℕ) {φ : DeclaredCNF} (hm : IsMonotoneCNF φ) :
    IsMonotoneCNF (toBiTwoSAT r φ) := by
  rcases hm.2 with hpos | hneg
  · exact (toBiTwoSAT_isPositive r ⟨hm.1, hpos⟩).isMonotoneCNF
  · refine ⟨toBiTwoSAT_wellFormed r φ, Or.inr fun c hc l hl ↦ ?_⟩
    by_cases hv : biTwoSATValid φ = true
    · have hCs_neg : ∀ c' ∈ normCNF φ.numVars φ.formula, ∀ l' ∈ c', l'.2 = false := by
        intro c' hc' l' hl'
        obtain ⟨c₀, hc₀, ht, rfl⟩ := mem_normCNF_iff.mp hc'
        have hcv : ∀ l'' ∈ c₀, l''.1 < φ.numVars :=
          fun l'' hl'' ↦ hm.1 l''.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l''.2, hl''⟩)
        exact hneg c₀ hc₀ l' ((mem_normClause_iff hcv ht l').mp hl')
      set Cs := normCNF φ.numVars φ.formula
      have hpol_false : biGadgetPol (normCNF φ.numVars φ.formula) = false := by
        change biGadgetPol Cs = false
        dsimp only [biGadgetPol]
        have hall : (Cs.all fun c' ↦ c'.all fun l' ↦ !l'.2) = true :=
          List.all_eq_true.mpr fun c' hc' ↦ List.all_eq_true.mpr fun l' hl' ↦ by
            simp [hCs_neg c' hc' l' hl']
        simp [hall]
      dsimp only [toBiTwoSAT] at hc
      rw [ite_eq_left hv, List.mem_append] at hc
      rcases hc with hmain | hextra
      · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
        have hj : j < Cs.length := List.mem_range.mp hjR
        rw [List.getD_eq_getElem _ _ hj] at hl
        split_ifs at hl with h2
        · have hd2 : Cs[j].length = 2 := of_decide_eq_true h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact hpol_false
          · rw [List.getD_eq_getElem _ _ (by omega : 1 < Cs[j].length)]
            exact hCs_neg Cs[j] (List.getElem_mem hj) _ (List.getElem_mem (by omega))
        · exact hCs_neg Cs[j] (List.getElem_mem hj) l hl
      · obtain ⟨q, hqR, hce⟩ := List.mem_flatMap.mp hextra
        have hq : q < (twoIdx Cs).length := List.mem_range.mp hqR
        obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs (twoIdx Cs)[q]).mp (List.getElem_mem hq)
        rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj_lt,
          List.getD_eq_getElem _ _ (by omega : 0 < Cs[(twoIdx Cs)[q]].length)] at hce
        have hl1_neg : Cs[(twoIdx Cs)[q]][0].2 = false :=
          hCs_neg _ (List.getElem_mem hj_lt) _ (List.getElem_mem (by omega))
        dsimp only [biExtraClausesFor] at hce
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_range] at hce
        rcases hce with (((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl <;> first | exact hpol_false | exact hl1_neg)
    · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
      simp only [toBiTwoSAT, hvf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
      subst hc; cases hl

theorem toBiTwoSAT_isBipartite (r : ℕ) (φ : DeclaredCNF) :
    IsBipartiteCNF (toBiTwoSAT r φ) := by
  have hwf' := toBiTwoSAT_wellFormed r φ
  by_cases hv : biTwoSATValid φ = true
  · obtain ⟨_, _, hCs_len⟩ := biTwoSATValid_spec hv
    dsimp only [toBiTwoSAT] at hwf' ⊢
    rw [ite_eq_left hv] at hwf' ⊢
    set n := φ.numVars
    set Cs := normCNF n φ.formula
    set twos := twoIdx Cs
    set Q := twos.length
    set N' := n + Q * (3 + 3 * r)
    have hCs_v : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
      Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
    let part' (u : Fin N') : Bool :=
      if u.1 < n then false
      else
        let off := (u.1 - n) % (3 + 3 * r)
        if off = 0 then true
        else if off = 1 then false
        else if off = 2 then true
        else if off < 3 + r then false
        else if off < 3 + 2 * r then true
        else false
    have hpart_orig : ∀ w (hw : w < n), part' ⟨w, by dsimp only [N']; omega⟩ = false :=
      fun w hw ↦ by simp [part', hw]
    have hpart_blk : ∀ (q : ℕ) (hq : q < Q) (off : ℕ) (hoff : off < 3 + 3 * r),
        part' ⟨biBaseVar n r q + off, by
          have : q * (3 + 3 * r) + off < Q * (3 + 3 * r) := by
            calc q * (3 + 3 * r) + off < q * (3 + 3 * r) + (3 + 3 * r) := by omega
              _ = (q + 1) * (3 + 3 * r) := by ring
              _ ≤ Q * (3 + 3 * r) := Nat.mul_le_mul_right _ hq
          dsimp only [biBaseVar, N']; omega⟩ =
        (if off = 0 then true
         else if off = 1 then false
         else if off = 2 then true
         else if off < 3 + r then false
         else if off < 3 + 2 * r then true
         else false) := by
      intro q hq off hoff
      have hnot : ¬ (biBaseVar n r q + off < n) := by dsimp only [biBaseVar]; omega
      have hsub : biBaseVar n r q + off - n = off + (3 + 3 * r) * q := by
        dsimp only [biBaseVar]
        rw [Nat.add_assoc, Nat.add_sub_cancel_left]
        ring
      have hmod : (biBaseVar n r q + off - n) % (3 + 3 * r) = off := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
      dsimp only [part']
      rw [ite_eq_right hnot]
      simp only [hmod]
    have hpair_ok : ∀ (l₁ l₂ : Literal ℕ) (h1 : l₁.1 < N') (h2 : l₂.1 < N'),
        part' ⟨l₁.1, h1⟩ ≠ part' ⟨l₂.1, h2⟩ →
        ((clauseVars [l₁, l₂]).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = false).Nodup ∧
        ((clauseVars [l₁, l₂]).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = false).length ≤ 1 ∧
        ((clauseVars [l₁, l₂]).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = true).Nodup ∧
        ((clauseVars [l₁, l₂]).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = true).length ≤ 1 := by
      intro l₁ l₂ h1 h2 hne_p
      have hp_iff : ∀ (w : Fin N') (b : Bool),
          decide (∃ hw : w.1 < N', part' ⟨w.1, hw⟩ = b) = decide (part' w = b) :=
        fun w b ↦ decide_eq_decide.mpr ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩
      simp only [clauseVars_cons, clauseVars_nil, List.filter_cons, List.filter_nil,
        hp_iff ⟨l₁.1, h1⟩, hp_iff ⟨l₂.1, h2⟩]
      cases hc1 : part' ⟨l₁.1, h1⟩ <;> cases hc2 : part' ⟨l₂.1, h2⟩
      · exact (hne_p (hc1.trans hc2.symm)).elim
      · simp
      · simp
      · exact (hne_p (hc1.trans hc2.symm)).elim
    have hclauses : ∀ c ∈ (toBiTwoSAT r φ).formula,
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = false).Nodup ∧
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = false).length ≤ 1 ∧
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = true).Nodup ∧
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = true).length ≤ 1 := by
      intro c hc
      dsimp only [toBiTwoSAT] at hc
      rw [ite_eq_left hv, List.mem_append] at hc
      rcases hc with hmain | hextra
      · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
        have hj : j < Cs.length := List.mem_range.mp hjR
        rw [List.getD_eq_getElem _ _ hj]
        by_cases h2 : Cs[j].length = 2
        · rw [ite_eq_left (decide_eq_true h2)]
          have hj_mem : j ∈ twos := (mem_twoIdx_iff Cs j).mpr ⟨hj, h2⟩
          have hq : twos.idxOf j < Q := List.idxOf_lt_length_of_mem hj_mem
          rw [List.getD_eq_getElem _ _ (by omega : 1 < Cs[j].length)]
          have hl2_n : Cs[j][1].1 < n :=
            hCs_v Cs[j] (List.getElem_mem hj) _ (List.getElem_mem (by omega))
          have hbase_lt : biBaseVar n r (twos.idxOf j) + 2 < N' := by
            have : twos.idxOf j * (3 + 3 * r) + 2 < Q * (3 + 3 * r) := by
              calc twos.idxOf j * (3 + 3 * r) + 2
                  < twos.idxOf j * (3 + 3 * r) + (3 + 3 * r) := by omega
                _ = (twos.idxOf j + 1) * (3 + 3 * r) := by ring
                _ ≤ Q * (3 + 3 * r) := Nat.mul_le_mul_right _ hq
            dsimp only [biBaseVar, N']; omega
          have h1 := hpart_blk (twos.idxOf j) hq 2 (by omega)
          have h2p := hpart_orig Cs[j][1].1 hl2_n
          refine hpair_ok _ _ hbase_lt (by dsimp only [N']; omega) ?_
          rw [h1, h2p]; simp
        · rw [ite_eq_right (by simpa using h2)]
          have hlen1 : Cs[j].length = 1 := by
            have := hCs_len Cs[j] (List.getElem_mem hj); omega
          rcases hcj : Cs[j] with _ | ⟨l₀, _ | _⟩
          · simp [hcj] at hlen1
          · simp only [clauseVars_cons, clauseVars_nil]
            refine ⟨(List.nodup_singleton _).filter _, (List.length_filter_le _ _).trans (by simp),
              (List.nodup_singleton _).filter _, (List.length_filter_le _ _).trans (by simp)⟩
          · simp [hcj] at hlen1
      · obtain ⟨q, hqR, hce⟩ := List.mem_flatMap.mp hextra
        have hq : q < Q := List.mem_range.mp hqR
        obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs twos[q]).mp (List.getElem_mem hq)
        rw [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ hj_lt,
          List.getD_eq_getElem _ _ (by omega : 0 < Cs[twos[q]].length)] at hce
        have hl1_n : Cs[twos[q]][0].1 < n :=
          hCs_v _ (List.getElem_mem hj_lt) _ (List.getElem_mem (by omega))
        dsimp only [biExtraClausesFor] at hce
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_range] at hce
        have hblk : ∀ off < 3 + 3 * r, biBaseVar n r q + off < N' := fun off hoff ↦ by
          have : q * (3 + 3 * r) + off < Q * (3 + 3 * r) := by
            calc q * (3 + 3 * r) + off < q * (3 + 3 * r) + (3 + 3 * r) := by omega
              _ = (q + 1) * (3 + 3 * r) := by ring
              _ ≤ Q * (3 + 3 * r) := Nat.mul_le_mul_right _ hq
          dsimp only [biBaseVar, N']; omega
        have h0 : part' ⟨biBaseVar n r q, by simpa using hblk 0 (by omega)⟩ = true := by
          simpa using hpart_blk q hq 0 (by omega)
        have h1p : part' ⟨biBaseVar n r q + 1, hblk 1 (by omega)⟩ = false := by
          simpa using hpart_blk q hq 1 (by omega)
        have h2p : part' ⟨biBaseVar n r q + 2, hblk 2 (by omega)⟩ = true := by
          simpa using hpart_blk q hq 2 (by omega)
        rcases hce with (((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · refine hpair_ok _ _ (by dsimp only [N']; omega) (by simpa using hblk 0 (by omega)) ?_
          dsimp only; rw [hpart_orig _ hl1_n, h0]; simp
        · refine hpair_ok _ _ (by simpa using hblk 0 (by omega)) (hblk 1 (by omega)) ?_
          dsimp only; rw [h0, h1p]; simp
        · refine hpair_ok _ _ (hblk 1 (by omega)) (hblk 2 (by omega)) ?_
          dsimp only; rw [h1p, h2p]; simp
        · have ht_lt : biBaseVar n r q + 3 + t < N' := by
            simpa [Nat.add_assoc] using hblk (3 + t) (by omega)
          refine hpair_ok _ _ (by simpa using hblk 0 (by omega)) ht_lt ?_
          have h1 : 3 + t ≠ 0 ∧ 3 + t ≠ 1 ∧ 3 + t ≠ 2 ∧ 3 + t < 3 + r := by omega
          have htp : part' ⟨biBaseVar n r q + 3 + t, ht_lt⟩ = false := by
            simpa [Nat.add_assoc, h1] using hpart_blk q hq (3 + t) (by omega)
          dsimp only; rw [h0, htp]; simp
        · have ht_lt : biBaseVar n r q + 3 + r + t < N' := by
            simpa [Nat.add_assoc] using hblk (3 + r + t) (by omega)
          refine hpair_ok _ _ (hblk 1 (by omega)) ht_lt ?_
          have h1 : 3 + r + t ≠ 0 ∧ 3 + r + t ≠ 1 ∧ 3 + r + t ≠ 2 ∧ ¬ (3 + r + t < 3 + r) ∧
              3 + r + t < 3 + 2 * r := by omega
          have htp0 := hpart_blk q hq (3 + r + t) (by omega)
          simp only [h1, ↓reduceIte] at htp0
          have htp : part' ⟨biBaseVar n r q + 3 + r + t, ht_lt⟩ = true := by
            simpa [Nat.add_assoc] using htp0
          dsimp only; rw [h1p, htp]; simp
        · have ht_lt : biBaseVar n r q + 3 + 2 * r + t < N' := by
            simpa [Nat.add_assoc] using hblk (3 + 2 * r + t) (by omega)
          refine hpair_ok _ _ (hblk 2 (by omega)) ht_lt ?_
          have h1 : 3 + 2 * r + t ≠ 0 ∧ 3 + 2 * r + t ≠ 1 ∧ 3 + 2 * r + t ≠ 2 ∧
              ¬ (3 + 2 * r + t < 3 + r) ∧ ¬ (3 + 2 * r + t < 3 + 2 * r) := by omega
          have htp0 := hpart_blk q hq (3 + 2 * r + t) (by omega)
          simp only [h1, ↓reduceIte] at htp0
          have htp : part' ⟨biBaseVar n r q + 3 + 2 * r + t, ht_lt⟩ = false := by
            simpa [Nat.add_assoc] using htp0
          dsimp only; rw [h2p, htp]; simp
    have hcol2 : (primalSimpleGraph (toBiTwoSAT r φ)).Colorable 2 := by
      dsimp only [toBiTwoSAT]; rw [ite_eq_left hv]
      refine ⟨⟨fun u : Fin N' ↦ if part' u then (1 : Fin 2) else 0, ?_⟩⟩
      intro u₁ u₂ hadj
      obtain ⟨hne, c, hc, hm₁, hm₂⟩ := hadj
      have hcl := hclauses c (by dsimp only [toBiTwoSAT]; rw [ite_eq_left hv]; exact hc)
      by_contra hsame
      have hp_eq : part' u₁ = part' u₂ := by
        cases h1 : part' u₁ <;> cases h2 : part' u₂ <;> simp_all
      let b := part' u₁
      have hu1_f : u₁.1 ∈ (clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b) :=
        List.mem_filter.mpr ⟨hm₁, decide_eq_true ⟨u₁.2, rfl⟩⟩
      have hu2_f : u₂.1 ∈ (clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b) :=
        List.mem_filter.mpr ⟨hm₂, decide_eq_true ⟨u₂.2, hp_eq.symm⟩⟩
      have hlen_le : ((clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ =
        b)).length ≤ 1 :=
        by cases b; exacts [hcl.2.1, hcl.2.2.2]
      rcases hfl : (clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b) with
          _ | ⟨x, _ | _⟩
      · rw [hfl] at hu1_f; exact List.not_mem_nil hu1_f
      · rw [hfl, List.mem_singleton] at hu1_f hu2_f
        exact hne (Fin.ext (hu1_f.trans hu2_f.symm))
      · rw [hfl] at hlen_le; simp at hlen_le
    refine ⟨hwf', ?_, part',
      fun c hc ↦ hclauses c (by dsimp only [toBiTwoSAT]; rwa [ite_eq_left hv])⟩
    dsimp only [toBiTwoSAT] at hcol2; rwa [ite_eq_left hv] at hcol2
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    dsimp only [toBiTwoSAT] at hwf' ⊢
    rw [ite_eq_right (by simp [hvf])] at hwf' ⊢
    refine ⟨hwf', (SimpleGraph.Coloring.mk (fun i : Fin 0 ↦ (Fin.elim0 i : Fin 2))
      (fun {i _} _ ↦ Fin.elim0 i)).colorable, fun i ↦ Fin.elim0 i, fun c hc ↦ ?_⟩
    rw [List.mem_singleton.mp hc]; simp

theorem toBiTwoSAT_size_bounds (r : ℕ) (φ : DeclaredCNF) :
    (toBiTwoSAT r φ).numVars ≤ φ.numVars + 3 * (r + 1) * φ.formula.length ∧
      (toBiTwoSAT r φ).formula.length ≤ 4 * (r + 1) * φ.formula.length + 1 := by
  by_cases hv : biTwoSATValid φ = true
  · dsimp only [toBiTwoSAT]
    rw [ite_eq_left hv]
    set Cs := normCNF φ.numVars φ.formula
    have hm_le : Cs.length ≤ φ.formula.length := length_normCNF_le _ _
    have hQ_le : (twoIdx Cs).length ≤ Cs.length := length_twoIdx_le Cs
    have hex_len : ∀ q,
        (biExtraClausesFor φ.numVars r (biGadgetPol Cs)
          ((Cs.getD ((twoIdx Cs).getD q 0) []).getD 0 (0, true)) q).length = 3 + 3 * r := by
      intro q; simp [biExtraClausesFor]; omega
    have hflat_len :
        ((List.range (twoIdx Cs).length).flatMap fun q ↦
          biExtraClausesFor φ.numVars r (biGadgetPol Cs)
            ((Cs.getD ((twoIdx Cs).getD q 0) []).getD 0 (0, true)) q).length =
        (twoIdx Cs).length * (3 + 3 * r) := by
      rw [List.length_flatMap]
      have hmap : ((List.range (twoIdx Cs).length).map fun q ↦
          (biExtraClausesFor φ.numVars r (biGadgetPol Cs)
            ((Cs.getD ((twoIdx Cs).getD q 0) []).getD 0 (0, true)) q).length) =
          List.replicate (twoIdx Cs).length (3 + 3 * r) := by
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hex_len i
      rw [hmap, List.sum_replicate, smul_eq_mul]
    simp only [List.length_append, List.length_map, List.length_range, hflat_len]
    have h1 : (twoIdx Cs).length * (3 + 3 * r) ≤ 3 * (r + 1) * φ.formula.length := by
      calc (twoIdx Cs).length * (3 + 3 * r)
          ≤ φ.formula.length * (3 * (r + 1)) :=
            Nat.mul_le_mul (hQ_le.trans hm_le) (by omega)
        _ = 3 * (r + 1) * φ.formula.length := by ring
    constructor
    · omega
    · nlinarith
  · have hvf : biTwoSATValid φ = false := Bool.eq_false_iff.mpr hv
    simp [toBiTwoSAT, hvf]

/-! ### 5. Modular Model-Count Preservation (`SharpDeclaredSAT_toBiTwoSAT_mod`) -/

private abbrev BiGadgetU (r : ℕ) : Type :=
  (Bool × Bool × Bool) × ((Fin r → Bool) × (Fin r → Bool) × (Fin r → Bool))

private def biPolEquiv (pol : Bool) : Bool ≃ Bool where
  toFun b := b == pol
  invFun u := if pol then u else !u
  left_inv b := by cases pol <;> cases b <;> rfl
  right_inv u := by cases pol <;> cases u <;> rfl

private def biBlockEquiv (r : ℕ) (pol : Bool) : (Fin (3 + 3 * r) → Bool) ≃ BiGadgetU r where
  toFun f :=
    ((biPolEquiv pol (f ⟨0, by omega⟩),
      biPolEquiv pol (f ⟨1, by omega⟩),
      biPolEquiv pol (f ⟨2, by omega⟩)),
     (fun t ↦ biPolEquiv pol (f ⟨3 + t.1, by omega⟩),
      fun t ↦ biPolEquiv pol (f ⟨3 + r + t.1, by omega⟩),
      fun t ↦ biPolEquiv pol (f ⟨3 + 2 * r + t.1, by omega⟩)))
  invFun := fun ⟨(ua, uy, ub), (wa, wy, wb)⟩ k ↦
    if hk0 : k.1 = 0 then (biPolEquiv pol).symm ua
    else if hk1 : k.1 = 1 then (biPolEquiv pol).symm uy
    else if hk2 : k.1 = 2 then (biPolEquiv pol).symm ub
    else if hka : k.1 < 3 + r then (biPolEquiv pol).symm (wa ⟨k.1 - 3, by omega⟩)
    else if hky : k.1 < 3 + 2 * r then (biPolEquiv pol).symm (wy ⟨k.1 - (3 + r), by omega⟩)
    else (biPolEquiv pol).symm (wb ⟨k.1 - (3 + 2 * r), by omega⟩)
  left_inv f := by
    ext ⟨k, hk⟩; dsimp only
    by_cases h0 : k = 0
    · subst h0; simp
    · rw [dite_eq_right h0]
      by_cases h1 : k = 1
      · subst h1; simp
      · rw [dite_eq_right h1]
        by_cases h2' : k = 2
        · subst h2'; simp
        · rw [dite_eq_right h2']
          by_cases ha : k < 3 + r
          · rw [dite_eq_left ha, Equiv.symm_apply_apply]; congr 1; ext; dsimp only; omega
          · rw [dite_eq_right ha]
            by_cases hy : k < 3 + 2 * r
            · rw [dite_eq_left hy, Equiv.symm_apply_apply]; congr 1; ext; dsimp only; omega
            · rw [dite_eq_right hy, Equiv.symm_apply_apply]; congr 1; ext; dsimp only; omega
  right_inv := fun ⟨(ua, uy, ub), (wa, wy, wb)⟩ ↦ by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp
    · simp
    · simp
    · ext t; dsimp only
      have h1 : 3 + t.1 ≠ 0 ∧ 3 + t.1 ≠ 1 ∧ 3 + t.1 ≠ 2 ∧ 3 + t.1 < 3 + r := by omega
      simp [h1]
    · ext t; dsimp only
      have h1 : 3 + r + t.1 ≠ 0 ∧ 3 + r + t.1 ≠ 1 ∧ 3 + r + t.1 ≠ 2 ∧
          ¬ (3 + r + t.1 < 3 + r) ∧ 3 + r + t.1 < 3 + 2 * r := by omega
      simp [h1, show 3 + r + t.1 - (3 + r) = t.1 by omega]
    · ext t; dsimp only
      have h1 : 3 + 2 * r + t.1 ≠ 0 ∧ 3 + 2 * r + t.1 ≠ 1 ∧ 3 + 2 * r + t.1 ≠ 2 ∧
          ¬ (3 + 2 * r + t.1 < 3 + r) ∧ ¬ (3 + 2 * r + t.1 < 3 + 2 * r) := by omega
      simp [h1, show 3 + 2 * r + t.1 - (3 + 2 * r) = t.1 by omega]

private def biSplitAll (n r Q : ℕ) (pol : Bool) :
    (Fin (n + Q * (3 + 3 * r)) → Bool) ≃ (Fin n → Bool) × (Fin Q → BiGadgetU r) where
  toFun τ :=
    (fun v ↦ τ ⟨v.1, by omega⟩,
     fun q ↦ biBlockEquiv r pol fun k ↦ τ ⟨biBaseVar n r q.1 + k.1, by
       have : q.1 * (3 + 3 * r) + k.1 < Q * (3 + 3 * r) := by
         calc q.1 * (3 + 3 * r) + k.1 < q.1 * (3 + 3 * r) + (3 + 3 * r) := by omega
           _ = (q.1 + 1) * (3 + 3 * r) := by ring
           _ ≤ Q * (3 + 3 * r) := Nat.mul_le_mul_right _ q.2
       dsimp [biBaseVar]; omega⟩)
  invFun := fun ⟨x, g⟩ u ↦
    if hu : u.1 < n then x ⟨u.1, hu⟩
    else
      let rem := u.1 - n
      have hrem : rem < Q * (3 + 3 * r) := by omega
      ((biBlockEquiv r pol).symm
        (g ⟨rem / (3 + 3 * r), (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem⟩))
        ⟨rem % (3 + 3 * r), Nat.mod_lt _ (by omega)⟩
  left_inv τ := by
    ext ⟨u, hu⟩; dsimp only
    by_cases hun : u < n
    · rw [dite_eq_left hun]
    · rw [dite_eq_right hun, Equiv.symm_apply_apply]
      congr 1; ext; dsimp only [biBaseVar]
      have hdiv := Nat.div_add_mod (u - n) (3 + 3 * r)
      have hmul : (3 + 3 * r) * ((u - n) / (3 + 3 * r)) =
          ((u - n) / (3 + 3 * r)) * (3 + 3 * r) := mul_comm _ _
      omega
  right_inv := fun ⟨x, g⟩ ↦ by
    refine Prod.ext ?_ ?_
    · ext v; dsimp only; rw [dite_eq_left v.2]
    · funext q
      apply (biBlockEquiv r pol).symm.injective
      rw [Equiv.symm_apply_apply]
      ext k; dsimp only
      have hnot : ¬ (biBaseVar n r q.1 + k.1 < n) := by dsimp [biBaseVar]; omega
      rw [dite_eq_right hnot]
      have hrem : biBaseVar n r q.1 + k.1 - n = k.1 + (3 + 3 * r) * q.1 := by
        dsimp [biBaseVar]
        rw [Nat.add_assoc, Nat.add_sub_cancel_left]
        ring
      have hdiv : (biBaseVar n r q.1 + k.1 - n) / (3 + 3 * r) = q.1 := by
        rw [hrem, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr k.2), zero_add]
      have hmod : (biBaseVar n r q.1 + k.1 - n) % (3 + 3 * r) = k.1 := by
        rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
      exact congr (congrArg (fun q' ↦ (biBlockEquiv r pol).symm (g q')) (Fin.ext hdiv))
        (Fin.ext hmod)

theorem SharpDeclaredSAT_toBiTwoSAT_mod (r : ℕ) {φ : DeclaredCNF} (h2 : IsKSAT 2 φ) :
    SharpDeclaredSAT (toBiTwoSAT r φ) ≡ SharpDeclaredSAT φ [MOD 2 ^ r + 1] := by
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr h2.1
  have hle2_b : (φ.formula.all fun c ↦ decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun c hc ↦ decide_eq_true (h2.2 c hc)
  rw [SharpDeclaredSAT_of_wellFormed (toBiTwoSAT_wellFormed r φ),
    SharpDeclaredSAT_of_wellFormed h2.1]
  by_cases hemp : (normCNF φ.numVars φ.formula).any List.isEmpty = true
  · have hvf : biTwoSATValid φ = false := by simp [biTwoSATValid, hwft, hle2_b, hemp]
    dsimp only [toBiTwoSAT]
    rw [ite_eq_right (by simp [hvf])]
    obtain ⟨c₀, hc₀, hc₀_emp⟩ := List.any_eq_true.mp hemp
    have hc₀_nil : c₀ = [] := List.isEmpty_iff.mp hc₀_emp
    subst hc₀_nil
    have hmc0 : φ.modelCount = 0 := by
      rw [modelCount_eq_card_satisfying, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have h1 : (normCNF φ.numVars φ.formula).eval
          (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false) = true :=
        (eval_normCNF_eq h2.1 _).trans hx
      have h2' := (CNF.eval_eq_true_iff _ _).mp h1 [] hc₀
      simp at h2'
    have hmc0' : (⟨0, [[]]⟩ : DeclaredCNF).modelCount = 0 :=
      CNF.modelCountOn_eq_zero_of_nil_mem (List.mem_singleton_self _) _
    rw [hmc0, hmc0']
  · have hemp_f : (normCNF φ.numVars φ.formula).any List.isEmpty = false :=
      Bool.eq_false_iff.mpr hemp
    have hv : biTwoSATValid φ = true := by simp [biTwoSATValid, hwft, hle2_b, hemp_f]
    obtain ⟨_, _, hCs_len⟩ := biTwoSATValid_spec hv
    dsimp only [toBiTwoSAT]
    rw [ite_eq_left hv]
    set n := φ.numVars
    set Cs := normCNF n φ.formula
    set m := Cs.length
    set twos := twoIdx Cs
    set Q := twos.length
    set pol := biGadgetPol Cs
    set B := 3 + 3 * r
    set N' := n + Q * B
    have htwos_nd : twos.Nodup := nodup_twoIdx Cs
    have hCs_v : ∀ c ∈ Cs, ∀ l ∈ c, l.1 < n := fun c hc l hl ↦
      Finset.mem_range.mp (vars_normCNF_subset n φ.formula
        (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)))
    let polEquiv := biPolEquiv pol
    let GadgetU := BiGadgetU r
    let blockEquiv := biBlockEquiv r pol
    let splitAll := biSplitAll n r Q pol
    let mainClauses : CNF ℕ :=
      (List.range m).map fun j ↦
        let c := Cs.getD j []
        if decide (c.length = 2) then [(biBaseVar n r (twos.idxOf j) + 2, pol), c.getD 1 (0, true)]
        else c
    let extraClauses : CNF ℕ :=
      (List.range Q).flatMap fun q ↦
        biExtraClausesFor n r pol ((Cs.getD (twos.getD q 0) []).getD 0 (0, true)) q
    let φ' : DeclaredCNF := ⟨N', mainClauses ++ extraClauses⟩
    change φ'.modelCount ≡ φ.modelCount [MOD 2 ^ r + 1]
    let σOrig (x : Fin n → Bool) (v : ℕ) : Bool := if hv : v < n then x ⟨v, hv⟩ else false
    let τFull (x : Fin n → Bool) (g : Fin Q → GadgetU) (v : ℕ) : Bool :=
      if hv : v < N' then splitAll.symm (x, g) ⟨v, hv⟩ else false
    have hτ_orig : ∀ x g (v : ℕ), v < n → τFull x g v = σOrig x v := fun x g v hvn ↦ by
      have hvN : v < N' := by dsimp [N']; omega
      dsimp only [τFull, σOrig, splitAll, biSplitAll]
      rw [dite_eq_left hvN, dite_eq_left hvn, Equiv.coe_fn_symm_mk]
      dsimp only; rw [dite_eq_left hvn]
    have hτ_blk : ∀ x g (q : Fin Q) (k : Fin B),
        (τFull x g (biBaseVar n r q.1 + k.1) == pol) =
          polEquiv (blockEquiv.symm (g q) k) := by
      intro x g q k
      have hlt : biBaseVar n r q.1 + k.1 < N' := by
        have : q.1 * B + k.1 < Q * B := by
          calc q.1 * B + k.1 < q.1 * B + B := by omega
            _ = (q.1 + 1) * B := by ring
            _ ≤ Q * B := Nat.mul_le_mul_right B q.2
        dsimp [biBaseVar, N', B] at this ⊢; omega
      have hnot : ¬ (biBaseVar n r q.1 + k.1 < n) := by dsimp [biBaseVar]; omega
      have hrem : biBaseVar n r q.1 + k.1 - n = k.1 + B * q.1 := by
        dsimp [biBaseVar, B]
        rw [Nat.add_assoc, Nat.add_sub_cancel_left]
        ring
      have hdiv : (biBaseVar n r q.1 + k.1 - n) / B = q.1 := by
        rw [hrem, Nat.add_mul_div_left _ _ (by dsimp [B]; omega),
          Nat.div_eq_zero_iff.mpr (Or.inr k.2), zero_add]
      have hmod : (biBaseVar n r q.1 + k.1 - n) % B = k.1 := by
        rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
      dsimp only [τFull, splitAll, biSplitAll, polEquiv, biPolEquiv, blockEquiv]
      rw [dite_eq_left hlt, Equiv.coe_fn_symm_mk]
      dsimp only
      rw [dite_eq_right hnot]
      refine congrArg (· == pol) ?_
      exact congr (congrArg (fun q' ↦ (biBlockEquiv r pol).symm (g q')) (Fin.ext hdiv))
        (Fin.ext hmod)
    have hpe_va : ∀ u : GadgetU,
        polEquiv (blockEquiv.symm u ⟨0, by omega⟩) = u.1.1 := fun u ↦ by
      have := congrArg (fun z : GadgetU ↦ z.1.1) (blockEquiv.apply_symm_apply u); exact this
    have hpe_vy : ∀ u : GadgetU,
        polEquiv (blockEquiv.symm u ⟨1, by omega⟩) = u.1.2.1 := fun u ↦ by
      have := congrArg (fun z : GadgetU ↦ z.1.2.1) (blockEquiv.apply_symm_apply u); exact this
    have hpe_vb : ∀ u : GadgetU,
        polEquiv (blockEquiv.symm u ⟨2, by omega⟩) = u.1.2.2 := fun u ↦ by
      have := congrArg (fun z : GadgetU ↦ z.1.2.2) (blockEquiv.apply_symm_apply u); exact this
    have hpe_la : ∀ (u : GadgetU) (t : Fin r),
        polEquiv (blockEquiv.symm u ⟨3 + t.1, by omega⟩) = u.2.1 t := fun u t ↦ by
      have := congrFun (congrArg (fun z : GadgetU ↦ z.2.1) (blockEquiv.apply_symm_apply u)) t
      exact this
    have hpe_ly : ∀ (u : GadgetU) (t : Fin r),
        polEquiv (blockEquiv.symm u ⟨3 + r + t.1, by omega⟩) = u.2.2.1 t := fun u t ↦ by
      have := congrFun (congrArg (fun z : GadgetU ↦ z.2.2.1) (blockEquiv.apply_symm_apply u)) t
      exact this
    have hpe_lb : ∀ (u : GadgetU) (t : Fin r),
        polEquiv (blockEquiv.symm u ⟨3 + 2 * r + t.1, by omega⟩) = u.2.2.2 t :=
      fun u t ↦ by
        have := congrFun (congrArg (fun z : GadgetU ↦ z.2.2.2) (blockEquiv.apply_symm_apply u)) t
        exact this
    let unitOK (x : Fin n → Bool) : Prop :=
      ∀ j : Fin m, Cs[j.1].length ≠ 2 → Cs[j.1].eval (σOrig x) = true
    let lit1Eval (x : Fin n → Bool) (q : Fin Q) : Bool :=
      let hj := ((mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)).1
      let h2len := ((mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)).2
      Literal.eval (σOrig x) ((Cs[twos[q.1]]'hj)[0]'(by omega))
    let lit2Eval (x : Fin n → Bool) (q : Fin Q) : Bool :=
      let hj := ((mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)).1
      let h2len := ((mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)).2
      Literal.eval (σOrig x) ((Cs[twos[q.1]]'hj)[1]'(by omega))
    have heval_iff : ∀ x g,
        evalDeclaredCNF φ' (splitAll.symm (x, g)) = true ↔
          unitOK x ∧ ∀ q : Fin Q, biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) (g q) := by
      intro x g
      change (mainClauses ++ extraClauses).eval (τFull x g) = true ↔ _
      rw [CNF.eval_append, Bool.and_eq_true]
      have hmain_iff : mainClauses.eval (τFull x g) = true ↔
          unitOK x ∧ ∀ q : Fin Q, ((g q).1.2.2 || lit2Eval x q) = true := by
        simp only [CNF.eval, mainClauses, List.all_map, List.all_eq_true, List.mem_range]
        constructor
        · intro hall
          refine ⟨fun j hne2 ↦ ?_, fun q ↦ ?_⟩
          · have hj := hall j.1 j.2
            dsimp only [Function.comp_apply] at hj
            rw [List.getD_eq_getElem _ _ j.2, ite_eq_right (by simpa using hne2)] at hj
            rw [← hj]
            exact Clause.eval_congr fun l hl ↦
              (hτ_orig x g l.1 (hCs_v _ (List.getElem_mem j.2) l hl)).symm
          · obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)
            have hj := hall twos[q.1] hj_lt
            dsimp only [Function.comp_apply] at hj
            have hidx_eq : twos.idxOf twos[q.1] = q.1 := htwos_nd.idxOf_getElem q.1 q.2
            rw [List.getD_eq_getElem _ _ hj_lt, ite_eq_left (decide_eq_true hj_len2), hidx_eq,
              List.getD_eq_getElem _ _ (by omega : 1 < Cs[twos[q.1]].length)] at hj
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval] at hj
            have hvb_eq : (τFull x g (biBaseVar n r q.1 + 2) == pol) = (g q).1.2.2 :=
              (hτ_blk x g q ⟨2, by dsimp [B]; omega⟩).trans (hpe_vb (g q))
            have hl2_n : Cs[twos[q.1]][1].1 < n :=
              hCs_v _ (List.getElem_mem hj_lt) _ (List.getElem_mem (by omega))
            have hl2_eq : (τFull x g Cs[twos[q.1]][1].1 == Cs[twos[q.1]][1].2) = lit2Eval x q := by
              dsimp only [lit2Eval, Literal.eval]
              rw [hτ_orig x g _ hl2_n]
            rwa [hvb_eq, hl2_eq] at hj
        · rintro ⟨hu, hbin⟩ j hj
          dsimp only [Function.comp_apply]
          rw [List.getD_eq_getElem _ _ hj]
          by_cases h2' : Cs[j].length = 2
          · rw [ite_eq_left (decide_eq_true h2'),
              List.getD_eq_getElem _ _ (by omega : 1 < Cs[j].length)]
            have hj_mem : j ∈ twos := (mem_twoIdx_iff Cs j).mpr ⟨hj, h2'⟩
            let q : Fin Q := ⟨twos.idxOf j, List.idxOf_lt_length_of_mem hj_mem⟩
            have htwos_q : twos[q.1] = j := List.getElem_idxOf q.2
            have hvb_eq : (τFull x g (biBaseVar n r q.1 + 2) == pol) = (g q).1.2.2 :=
              (hτ_blk x g q ⟨2, by dsimp [B]; omega⟩).trans (hpe_vb (g q))
            have hl2_n : Cs[j][1].1 < n :=
              hCs_v _ (List.getElem_mem hj) _ (List.getElem_mem (by omega))
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
            change (τFull x g (biBaseVar n r q.1 + 2) == pol ||
              (τFull x g Cs[j][1].1 == Cs[j][1].2)) = true
            rw [hvb_eq, hτ_orig x g _ hl2_n]
            have hb_q := hbin q
            dsimp only [lit2Eval, Literal.eval] at hb_q
            simpa [htwos_q] using hb_q
          · rw [ite_eq_right (by simpa using h2')]
            exact (Clause.eval_congr fun l hl ↦
              hτ_orig x g l.1 (hCs_v _ (List.getElem_mem hj) l hl)).trans (hu ⟨j, hj⟩ h2')
      have hextra_iff : extraClauses.eval (τFull x g) = true ↔
          ∀ q : Fin Q,
            (lit1Eval x q || (g q).1.1) = true ∧
            ((g q).1.1 || (g q).1.2.1) = true ∧
            ((g q).1.2.1 || (g q).1.2.2) = true ∧
            biLeafOK (g q).1.1 (g q).2.1 ∧
            biLeafOK (g q).1.2.1 (g q).2.2.1 ∧
            biLeafOK (g q).1.2.2 (g q).2.2.2 := by
        simp only [CNF.eval, extraClauses, List.all_flatMap, List.all_eq_true, List.mem_range]
        have hq_iff : ∀ q : Fin Q,
            (∀ c ∈ biExtraClausesFor n r pol
              ((Cs.getD (twos.getD q.1 0) []).getD 0 (0, true)) q.1, c.eval (τFull x g) = true) ↔
            (lit1Eval x q || (g q).1.1) = true ∧
            ((g q).1.1 || (g q).1.2.1) = true ∧
            ((g q).1.2.1 || (g q).1.2.2) = true ∧
            biLeafOK (g q).1.1 (g q).2.1 ∧
            biLeafOK (g q).1.2.1 (g q).2.2.1 ∧
            biLeafOK (g q).1.2.2 (g q).2.2.2 := by
          intro q
          obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)
          rw [List.getD_eq_getElem _ _ q.2, List.getD_eq_getElem _ _ hj_lt,
            List.getD_eq_getElem _ _ (by omega : 0 < Cs[twos[q.1]].length)]
          have hl1_n : Cs[twos[q.1]][0].1 < n :=
            hCs_v _ (List.getElem_mem hj_lt) _ (List.getElem_mem (by omega))
          have hl1_eq : (τFull x g Cs[twos[q.1]][0].1 == Cs[twos[q.1]][0].2) = lit1Eval x q := by
            dsimp only [lit1Eval, Literal.eval]
            rw [hτ_orig x g _ hl1_n]
          have hva_eq : (τFull x g (biBaseVar n r q.1) == pol) = (g q).1.1 := by
            have := (hτ_blk x g q ⟨0, by dsimp [B]; omega⟩).trans (hpe_va (g q))
            simpa using this
          have hvy_eq : (τFull x g (biBaseVar n r q.1 + 1) == pol) = (g q).1.2.1 :=
            (hτ_blk x g q ⟨1, by dsimp [B]; omega⟩).trans (hpe_vy (g q))
          have hvb_eq : (τFull x g (biBaseVar n r q.1 + 2) == pol) = (g q).1.2.2 :=
            (hτ_blk x g q ⟨2, by dsimp [B]; omega⟩).trans (hpe_vb (g q))
          have hla_eq : ∀ t : Fin r,
              (τFull x g (biBaseVar n r q.1 + 3 + t.1) == pol) = (g q).2.1 t := fun t ↦ by
            have := (hτ_blk x g q ⟨3 + t.1, by dsimp [B]; omega⟩).trans (hpe_la (g q) t)
            simpa [Nat.add_assoc] using this
          have hly_eq : ∀ t : Fin r,
              (τFull x g (biBaseVar n r q.1 + 3 + r + t.1) == pol) = (g q).2.2.1 t := fun t ↦ by
            have := (hτ_blk x g q ⟨3 + r + t.1, by dsimp [B]; omega⟩).trans (hpe_ly (g q) t)
            simpa [Nat.add_assoc] using this
          have hlb_eq : ∀ t : Fin r,
              (τFull x g (biBaseVar n r q.1 + 3 + 2 * r + t.1) == pol) = (g q).2.2.2 t := fun t ↦ by
            have := (hτ_blk x g q ⟨3 + 2 * r + t.1, by dsimp [B]; omega⟩).trans (hpe_lb (g q) t)
            simpa [Nat.add_assoc] using this
          dsimp only [biExtraClausesFor, biLeafOK]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range]
          constructor
          · intro hall
            have hc0 := hall _ (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
            have hc1 := hall _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
            have hc2 := hall _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hc0 hc1 hc2
            dsimp only [Literal.eval] at hc0 hc1 hc2
            rw [hl1_eq, hva_eq] at hc0
            rw [hva_eq, hvy_eq] at hc1
            rw [hvy_eq, hvb_eq] at hc2
            refine ⟨hc0, hc1, hc2, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
            · have ht := hall _ (Or.inl (Or.inl (Or.inr ⟨t.1, t.2, rfl⟩)))
              simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval] at ht
              rwa [hva_eq, hla_eq t] at ht
            · have ht := hall _ (Or.inl (Or.inr ⟨t.1, t.2, rfl⟩))
              simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval] at ht
              rwa [hvy_eq, hly_eq t] at ht
            · have ht := hall _ (Or.inr ⟨t.1, t.2, rfl⟩)
              simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval] at ht
              rwa [hvb_eq, hlb_eq t] at ht
          · rintro ⟨hc0, hc1, hc2, hla, hly, hlb⟩ c hc_mem
            rcases hc_mem with (((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
            all_goals simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
            · rw [hl1_eq, hva_eq]; exact hc0
            · rw [hva_eq, hvy_eq]; exact hc1
            · rw [hvy_eq, hvb_eq]; exact hc2
            · rw [hva_eq, hla_eq ⟨t, ht⟩]; exact hla ⟨t, ht⟩
            · rw [hvy_eq, hly_eq ⟨t, ht⟩]; exact hly ⟨t, ht⟩
            · rw [hvb_eq, hlb_eq ⟨t, ht⟩]; exact hlb ⟨t, ht⟩
        exact ⟨fun h q ↦ (hq_iff q).mp (h q.1 q.2),
          fun h q hq c hc ↦ (hq_iff ⟨q, hq⟩).mpr (h ⟨q, hq⟩) c hc⟩
      rw [hmain_iff, hextra_iff]
      constructor
      · rintro ⟨⟨hu, hbin⟩, hex⟩
        refine ⟨hu, fun q ↦ ?_⟩
        obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hex q
        refine ⟨?_, h4, h5, h6⟩
        simp [biGadgetSpineOK, h1, h2', h3, hbin q]
      · rintro ⟨hu, hfull⟩
        refine ⟨⟨hu, fun q ↦ ?_⟩, fun q ↦ ?_⟩
        · have hs := (hfull q).1
          simp only [biGadgetSpineOK, Bool.and_eq_true] at hs
          exact hs.2
        · obtain ⟨hs, h4, h5, h6⟩ := hfull q
          simp only [biGadgetSpineOK, Bool.and_eq_true] at hs
          exact ⟨hs.1.1.1, hs.1.1.2, hs.1.2, h4, h5, h6⟩
    rw [modelCount_eq_card_satisfying φ', ← Fintype.card_subtype]
    let eSub : {τ : Fin N' → Bool // evalDeclaredCNF φ' τ = true} ≃
        Σ x : {x : Fin n → Bool // unitOK x},
          ∀ q : Fin Q, {gq : GadgetU // biGadgetFullOK r (lit1Eval x.1 q) (lit2Eval x.1 q) gq} :=
      (Equiv.subtypeEquiv splitAll
        (q := fun p : (Fin n → Bool) × (Fin Q → GadgetU) ↦
          unitOK p.1 ∧ ∀ q : Fin Q,
            biGadgetFullOK r (lit1Eval p.1 q) (lit2Eval p.1 q) (p.2 q))
        fun τ ↦ by
        rcases hs : splitAll τ with ⟨x, g⟩
        have hτ : τ = splitAll.symm (x, g) := by
          have := congrArg splitAll.symm hs; simpa using this
        subst hτ; exact heval_iff x g).trans
        { toFun := fun ⟨⟨x, g⟩, hu, hg⟩ ↦ ⟨⟨x, hu⟩, fun q ↦ ⟨g q, hg q⟩⟩
          invFun := fun ⟨⟨x, hu⟩, G⟩ ↦ ⟨(x, fun q ↦ (G q).1), hu, fun q ↦ (G q).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eSub, Fintype.card_sigma]
    simp_rw [Fintype.card_pi]
    have hsum_eq :
        (∑ x : {x : Fin n → Bool // unitOK x},
          ∏ q : Fin Q,
            Fintype.card {gq : GadgetU //
              biGadgetFullOK r (lit1Eval x.1 q) (lit2Eval x.1 q) gq}) =
        ∑ x : Fin n → Bool,
          if unitOK x then
            ∏ q : Fin Q,
              Fintype.card {gq : GadgetU //
                biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq}
          else 0 := by
      calc _ = ∑ x ∈ Finset.univ.filter unitOK,
              ∏ q : Fin Q,
                Fintype.card {gq : GadgetU //
                  biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq} :=
            (Finset.sum_subtype (Finset.univ.filter unitOK) (fun _ ↦ by simp) _).symm
        _ = _ := Finset.sum_filter _ _
    rw [hsum_eq]
    have hterm_mod : ∀ x : Fin n → Bool,
        (if unitOK x then
          ∏ q : Fin Q,
            Fintype.card {gq : GadgetU // biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq}
         else 0) ≡
        (if evalDeclaredCNF φ x = true then 1 else 0) [MOD 2 ^ r + 1] := by
      intro x
      have hev_phi : evalDeclaredCNF φ x = Cs.eval (σOrig x) :=
        (eval_normCNF_eq h2.1 (σOrig x)).symm
      rw [hev_phi]
      by_cases hu : unitOK x
      · rw [ite_eq_left hu]
        have hprod_mod :
            (∏ q : Fin Q,
              Fintype.card {gq : GadgetU // biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq}) ≡
            (∏ q : Fin Q, if (lit1Eval x q || lit2Eval x q) then 1 else 0) [MOD 2 ^ r + 1] := by
          have : ∀ s : Finset (Fin Q),
              (∏ q ∈ s, Fintype.card {gq : GadgetU //
                biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq}) ≡
              (∏ q ∈ s, if (lit1Eval x q || lit2Eval x q) then 1 else 0) [MOD 2 ^ r + 1] := by
            intro s
            induction s using Finset.induction with
            | empty => rfl
            | @insert q t hqt ih =>
              rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
              exact (card_biGadgetFullOK_mod r _ _).mul ih
          exact this Finset.univ
        refine hprod_mod.trans ?_
        have hCs_iff : Cs.eval (σOrig x) = true ↔
            ∀ q : Fin Q, (lit1Eval x q || lit2Eval x q) = true := by
          rw [CNF.eval_eq_true_iff]
          constructor
          · intro hall q
            obtain ⟨hj_lt, hj_len2⟩ := (mem_twoIdx_iff Cs twos[q.1]).mp (List.getElem_mem q.2)
            have hcj := hall Cs[twos[q.1]] (List.getElem_mem hj_lt)
            rcases hcl : Cs[twos[q.1]] with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hcl] at hj_len2
            dsimp only [lit1Eval, lit2Eval]
            simpa [hcl, Clause.eval] using hcj
          · intro hbin c hc
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hc
            by_cases h2' : Cs[j].length = 2
            · have hj_mem : j ∈ twos := (mem_twoIdx_iff Cs j).mpr ⟨hj_lt, h2'⟩
              let q : Fin Q := ⟨twos.idxOf j, List.idxOf_lt_length_of_mem hj_mem⟩
              have htwos_q : twos[q.1] = j := List.getElem_idxOf q.2
              have hbq := hbin q
              dsimp only [lit1Eval, lit2Eval] at hbq
              rcases hcl : Cs[j] with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hcl] at h2'
              simpa [htwos_q, hcl, Clause.eval] using hbq
            · exact hu ⟨j, hj_lt⟩ h2'
        by_cases hsat : Cs.eval (σOrig x) = true
        · rw [ite_eq_left hsat, Finset.prod_eq_one fun q _ ↦ ite_eq_left (hCs_iff.mp hsat q)]
        · rw [ite_eq_right hsat]
          have hex : ∃ q : Fin Q, (lit1Eval x q || lit2Eval x q) = false := by
            by_contra hall; push Not at hall
            exact hsat (hCs_iff.mpr fun q ↦ Bool.eq_true_of_not_eq_false (hall q))
          obtain ⟨q₀, hq₀⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])]
      · rw [ite_eq_right hu]
        have hnot : Cs.eval (σOrig x) ≠ true := fun hsat ↦
          hu fun j _ ↦ (CNF.eval_eq_true_iff _ _).mp hsat _ (List.getElem_mem j.2)
        rw [ite_eq_right hnot]
    have hsum_mod :
        (∑ x : Fin n → Bool,
          if unitOK x then
            ∏ q : Fin Q,
              Fintype.card {gq : GadgetU // biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq}
          else 0) ≡
        (∑ x : Fin n → Bool, if evalDeclaredCNF φ x = true then 1 else 0) [MOD 2 ^ r + 1] := by
      have hsub : ∀ s : Finset (Fin n → Bool),
          (∑ x ∈ s, if unitOK x then
            ∏ q : Fin Q,
              Fintype.card {gq : GadgetU // biGadgetFullOK r (lit1Eval x q) (lit2Eval x q) gq}
          else 0) ≡
          (∑ x ∈ s, if evalDeclaredCNF φ x = true then 1 else 0) [MOD 2 ^ r + 1] := fun s ↦ by
        induction s using Finset.induction with
        | empty => rfl
        | @insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt]; exact (hterm_mod x).add ih
      exact hsub Finset.univ
    rwa [modelCount_eq_card_satisfying φ, Finset.card_filter]

end Papers.arxiv_2304_02524

end
