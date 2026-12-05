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

public import Papers.arxiv_2304_02524.PlanarSATSpec

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Section 2.1: Parsimonious Planarization (`#SAT → #PL-SAT`)

This module formalizes Section 2.1 (`qpl_paper.tex:249–290`) of Laakkonen, Meichanetzidis, and van
de Wetering (`arXiv:2304.02524`):

- **ZH-calculus crossing gadgets (`qpl_paper.tex:258–269`)**:
  `zh_swap_eq_three_cnots` (SWAP as three CNOTs), `planar_nand_tseytin_cnf` (planar 3-CNF Tseytin
  encoding of a NAND gate), and `planar_xor_nand_decomp` (planar 4-NAND decomposition of a 3-legged
  phase-free X-spider / XOR gate).
- **Lemma 1 (, `qpl_paper.tex:252–271`)**: polynomial-time parsimonious
  compiler `toPlanarDeclaredCNF` mapping any `φ ∈ kSAT` (`k ≥ 3`) with `n` variables and `m` clauses
  to a straight-line planar `φ' ∈ kSAT` with `SharpDeclaredSAT φ' = SharpDeclaredSAT φ` and
  `O(n^2 m^2)` variables and clauses (`sattoplsat`).
- **Theorem 1 (, `qpl_paper.tex:273–290`)**:
  1. `#PL-kSAT` and `#PL-SAT` are `#P`-complete for any `k ≥ 3`.
  2. `#_M PL-kSAT` and `#_M PL-SAT` are `#_M P`-complete for any `M ≥ 2` and `k ≥ 3`.
  3. `PL-kSAT` and `PL-SAT` are `NP`-complete for any `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 2.1.1: ZH-Calculus Crossing Gadgets -/

private lemma zh_cnot_eval (c t c' t' : Bool) :
    (∑ tap : Bool, zSpiderTensor 3 0 ![c, tap, c'] * xSpiderTensor 3 0 ![t, tap, t']) =
      if c' = c ∧ t' = (c != t) then 1 else 0 := by
  cases c <;> cases t <;> cases c' <;> cases t' <;> (rw [Fintype.sum_bool]; simp)

private lemma zh_swap_step3 (A : ℂ) (w₂ u₂ y₁ y₂ : Bool) :
    (∑ t₃ : Bool, A * zSpiderTensor 3 0 ![w₂, t₃, y₁] * xSpiderTensor 3 0 ![u₂, t₃, y₂]) =
      A * (if y₁ = w₂ ∧ y₂ = (w₂ != u₂) then 1 else 0) := by
  simp_rw [mul_assoc A, ← Finset.mul_sum, zh_cnot_eval]

private lemma zh_swap_step2 (B : ℂ) (w₁ u₁ y₁ y₂ : Bool) :
    (∑ t₂ : Bool, ∑ u₂ : Bool, ∑ w₂ : Bool,
      (B * zSpiderTensor 3 0 ![u₁, t₂, u₂] * xSpiderTensor 3 0 ![w₁, t₂, w₂]) *
        (if y₁ = w₂ ∧ y₂ = (w₂ != u₂) then (1 : ℂ) else 0)) =
    B * (if y₁ = (u₁ != w₁) ∧ y₂ = ((u₁ != w₁) != u₁) then 1 else 0) := by
  have hpull : ∀ t₂ u₂ w₂ : Bool,
      (B * zSpiderTensor 3 0 ![u₁, t₂, u₂] * xSpiderTensor 3 0 ![w₁, t₂, w₂]) *
        (if y₁ = w₂ ∧ y₂ = (w₂ != u₂) then (1 : ℂ) else 0) =
      B * (zSpiderTensor 3 0 ![u₁, t₂, u₂] * xSpiderTensor 3 0 ![w₁, t₂, w₂] *
        (if y₁ = w₂ ∧ y₂ = (w₂ != u₂) then 1 else 0)) := fun _ _ _ ↦ by ring
  simp_rw [hpull, ← Finset.mul_sum]
  congr 1
  cases w₁ <;> cases u₁ <;> cases y₁ <;> cases y₂ <;> (simp only [Fintype.sum_bool]; simp)

/-- **Three-CNOT SWAP Identity (`\tikzfig{reductions/sat-to-planarsat-cnots}`,
`qpl_paper.tex:258–261`)**: contracting three alternating CNOT diagrams (`3`-legged phase-free
Z-spiders and `3`-legged phase-free X-spiders) implements the two-wire SWAP tensor
`(x₁, x₂) ↦ (x₂, x₁)`. -/
theorem zh_swap_eq_three_cnots (x₁ x₂ y₁ y₂ : Bool) :
    (∑ t₁ : Bool, ∑ w₁ : Bool, ∑ u₁ : Bool, ∑ t₂ : Bool, ∑ u₂ : Bool, ∑ w₂ : Bool, ∑ t₃ : Bool,
      zSpiderTensor 3 0 ![x₁, t₁, w₁] * xSpiderTensor 3 0 ![x₂, t₁, u₁] *
        zSpiderTensor 3 0 ![u₁, t₂, u₂] * xSpiderTensor 3 0 ![w₁, t₂, w₂] *
        zSpiderTensor 3 0 ![w₂, t₃, y₁] * xSpiderTensor 3 0 ![u₂, t₃, y₂]) =
      if y₁ = x₂ ∧ y₂ = x₁ then 1 else 0 := by
  simp_rw [zh_swap_step3, zh_swap_step2]
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> (simp only [Fintype.sum_bool]; simp)

/-- Planar 3-CNF H-box tensor of a single Tseytin NAND gate `g ↔ ¬(u ∧ v)`:
`(¬u ∨ ¬v ∨ ¬g) ∧ (u ∨ g) ∧ (v ∨ g)` (`\tikzfig{reductions/sat-to-planarsat-nandcnf}`,
`qpl_paper.tex:266–269`). -/
@[expose]
def planarNandTseytin (u v g : Bool) : ℂ :=
  hBoxTensor 3 0 ![u, v, g] * hBoxTensor 2 0 ![!u, !g] * hBoxTensor 2 0 ![!v, !g]

/-- **Planar NAND Tseytin Identity (`\tikzfig{reductions/sat-to-planarsat-nandcnf}`,
`qpl_paper.tex:266–269`)**: the three `0`-labeled H-boxes evaluate to `1` iff `g = !(u && v)`, and
`0` otherwise. -/
theorem planar_nand_tseytin_cnf (u v g : Bool) :
    planarNandTseytin u v g = if g = !(u && v) then 1 else 0 := by
  cases u <;> cases v <;> cases g <;> simp [planarNandTseytin]

/-- **Planar 4-NAND XOR Decomposition (`\tikzfig{reductions/sat-to-planarsat-xornand}`,
`qpl_paper.tex:262–265`)**: contracting four planar NAND Tseytin gadgets over three internal gate
wires `g₁, g₂, g₃` implements the `3`-legged phase-free X-spider (`out = (a != b)`). -/
theorem planar_xor_nand_decomp (a b out : Bool) :
    (∑ g₁ : Bool, ∑ g₂ : Bool, ∑ g₃ : Bool,
      planarNandTseytin a b g₁ * planarNandTseytin a g₁ g₂ *
        planarNandTseytin b g₁ g₃ * planarNandTseytin g₂ g₃ out) =
      xSpiderTensor 3 0 ![a, b, out] := by
  simp_rw [planar_nand_tseytin_cnf]
  cases a <;> cases b <;> cases out <;> (simp only [Fintype.sum_bool]; simp)

/-! ### Section 2.1.2: Compiler `toPlanarDeclaredCNF` and Polynomial-Time Certificate -/

/-- Total polynomial-time parsimonious planarization compiler (`Lemma 1`, `toPlanarDeclaredCNF`). -/
def toPlanarDeclaredCNF (φ : DeclaredCNF) : DeclaredCNF :=
  if φ.wellFormed then
    let ψ₀ := normCNF φ.numVars φ.formula
    let U := φ.numVars - ψ₀.numVars
    let ψ₃ := toSharpThreeSAT ψ₀
    let out := toDrawnPlanarThreeSAT ψ₃
    routeSubdivideCNF U out.formula out.drawing.2
  else
    ⟨0, [[]]⟩

private theorem computableInPolyTime_routeSubdivideCNF_comp {α : Type} {encA : α ↪ List Bool}
    {UOf : α → ℕ} {FOf : α → CNF ℕ} {routesOf : α → List Cslib.Orthogonal.Route}
    (hU : ComputableInPolyTime UOf encA encUnary)
    (hF : ComputableInPolyTime FOf encA encCNF)
    (hroutes : ComputableInPolyTime routesOf encA (encList Cslib.Orthogonal.encRoute)) :
    ComputableInPolyTime (fun a ↦ routeSubdivideCNF (UOf a) (FOf a) (routesOf a))
      encA encUnaryDeclaredCNF := by
  have hseg : ComputableInPolyTime (fun p : α × ℕ ↦ segCount (routesOf p.1) p.2)
      (encPair encA encUnary) encUnary := by
    have hr_get : ComputableInPolyTime
        (fun p : α × ℕ ↦ (routesOf p.1).getD p.2 [])
        (encPair encA encUnary) (encList Cslib.Orthogonal.encPoint) := by
      have hr1 : ComputableInPolyTime (fun p : α × ℕ ↦ routesOf p.1)
          (encPair encA encUnary) (encList (encList Cslib.Orthogonal.encPoint)) :=
        (hroutes.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
      exact ComputableInPolyTime.listGetDWithInput hr1 (ComputableInPolyTime.snd _ _) []
    have hlen := (ComputableInPolyTime.length_list Cslib.Orthogonal.encPoint).comp hr_get
    have hmax : ComputableInPolyTime (fun n : ℕ ↦ max 1 (n - 1)) encUnary encUnary := by
      fun_prop
    exact hmax.comp hlen
  have hsegOff : ComputableInPolyTime (fun p : α × ℕ ↦ segOffset (routesOf p.1) p.2)
      (encPair encA encUnary) encUnary := by
    have hrep : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦ List.replicate (segCount (routesOf q.1.1) q.2) false)
        (encPair (encPair encA encUnary) encUnary) (encList encBool) := by
      have hsc : ComputableInPolyTime
          (fun q : (α × ℕ) × ℕ ↦ segCount (routesOf q.1.1) q.2)
          (encPair (encPair encA encUnary) encUnary) encUnary :=
        hseg.comp (((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
      fun_prop
    have hrng : ComputableInPolyTime (fun p : α × ℕ ↦ List.range p.2)
        (encPair encA encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.snd _ _)
    have hflat := ComputableInPolyTime.flatMapWithInput
      (f := fun (p : α × ℕ) (k : ℕ) ↦ List.replicate (segCount (routesOf p.1) k) false)
      hrng hrep
    have hlen := (ComputableInPolyTime.length_list encBool).comp hflat
    refine hlen.of_enc_eq fun ⟨a, e⟩ ↦ ?_
    congr 1
    simp [segOffset_eq_sum, List.length_flatMap]
  have hdvars : ComputableInPolyTime (fun a : α ↦ (FOf a).distinctVars)
      encA (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).comp hF
  have hoccs : ComputableInPolyTime (fun a : α ↦ occurrences (FOf a))
      encA (encList (encOccurrence encNat)) :=
    (Cslib.Logic.PL.computableInPolyTime_occurrences encNat).comp hF
  have hV₀ : ComputableInPolyTime (fun a : α ↦ (FOf a).distinctVars.length)
      encA encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hdvars
  have hE₀ : ComputableInPolyTime (fun a : α ↦ (occurrences (FOf a)).length)
      encA encUnary :=
    (ComputableInPolyTime.length_list (encOccurrence encNat)).comp hoccs
  have htot : ComputableInPolyTime
      (fun a : α ↦ segOffset (routesOf a) (occurrences (FOf a)).length)
      encA encUnary :=
    hsegOff.comp (ComputableInPolyTime.id'.prod hE₀)
  have hN' : ComputableInPolyTime
      (fun a : α ↦
        (FOf a).distinctVars.length +
          segOffset (routesOf a) (occurrences (FOf a)).length + UOf a)
      encA encUnary :=
    (by fun_prop : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + t.1.2 + t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary).comp ((hV₀.prod htot).prod hU)
  have hwEnd : ComputableInPolyTime
      (fun p : α × ℕ ↦
        (FOf p.1).distinctVars.length + segOffset (routesOf p.1) p.2 +
          (segCount (routesOf p.1) p.2 - 1))
      (encPair encA encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp <|
      (by fun_prop : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + t.1.2 + (t.2 - 1))
        (encPair (encPair encUnary encUnary) encUnary) encUnary).comp
        (((hV₀.comp (ComputableInPolyTime.fst _ _)).prod hsegOff).prod hseg)
  have hocc_get : ComputableInPolyTime
      (fun p : α × ℕ ↦ (occurrences (FOf p.1)).getD p.2 dummyOcc)
      (encPair encA encUnary) (encOccurrence encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (hoccs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) dummyOcc
  have hmain : ComputableInPolyTime
      (fun a : α ↦
        (List.range (FOf a).length).map fun j ↦
          ((List.range (occurrences (FOf a)).length).filter fun e ↦
            decide (((occurrences (FOf a)).getD e dummyOcc).clause = j)).map fun e ↦
            ((FOf a).distinctVars.length + segOffset (routesOf a) e +
              (segCount (routesOf a) e - 1),
             ((occurrences (FOf a)).getD e dummyOcc).lit.2))
      encA encCNF := by
    have hcls : ComputableInPolyTime (Occurrence.clause : Occurrence ℕ → ℕ)
        (encOccurrence encNat) encUnary := by fun_prop
    have hlit_pol : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit.2)
        (encOccurrence encNat) encBool := by fun_prop
    have hq_fst : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ r.1)
        (encPair (encPair encA encUnary) encUnary) (encPair encA encUnary) :=
      ComputableInPolyTime.fst (encPair encA encUnary) encUnary
    have ha_from_r : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ r.1.1)
        (encPair (encPair encA encUnary) encUnary) encA :=
      (ComputableInPolyTime.fst encA encUnary).comp hq_fst
    have hj_from_r : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair encA encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encA encUnary).comp hq_fst
    have he_from_r : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ r.2)
        (encPair (encPair encA encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd (encPair encA encUnary) encUnary
    have hocc_r : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦ (occurrences (FOf r.1.1)).getD r.2 dummyOcc)
        (encPair (encPair encA encUnary) encUnary) (encOccurrence encNat) :=
      ComputableInPolyTime.listGetDWithInput (hoccs.comp ha_from_r) he_from_r dummyOcc
    have hseg_r : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦ segCount (routesOf r.1.1) r.2)
        (encPair (encPair encA encUnary) encUnary) encUnary := by
      have hr1 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ routesOf r.1.1)
          (encPair (encPair encA encUnary) encUnary)
          (encList (encList Cslib.Orthogonal.encPoint)) :=
        (hroutes.comp ha_from_r).of_enc_eq fun _ ↦ rfl
      have hr_get := ComputableInPolyTime.listGetDWithInput hr1 he_from_r []
      have hlen := (ComputableInPolyTime.length_list Cslib.Orthogonal.encPoint).comp hr_get
      exact (by fun_prop : ComputableInPolyTime (fun n : ℕ ↦ max 1 (n - 1))
        encUnary encUnary).comp hlen
    have hsegOff_r : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦ segOffset (routesOf r.1.1) r.2)
        (encPair (encPair encA encUnary) encUnary) encUnary := by
      have hrep_r : ComputableInPolyTime
          (fun w : ((α × ℕ) × ℕ) × ℕ ↦ List.replicate (segCount (routesOf w.1.1.1) w.2) false)
          (encPair (encPair (encPair encA encUnary) encUnary) encUnary) (encList encBool) := by
        have hw1 := ComputableInPolyTime.fst (encPair (encPair encA encUnary) encUnary) encUnary
        have hw2 := ComputableInPolyTime.snd (encPair (encPair encA encUnary) encUnary) encUnary
        have hrg : ComputableInPolyTime
            (fun w : ((α × ℕ) × ℕ) × ℕ ↦ (routesOf w.1.1.1).getD w.2 [])
            (encPair (encPair (encPair encA encUnary) encUnary) encUnary)
            (encList Cslib.Orthogonal.encPoint) := by
          have hrw : ComputableInPolyTime (fun w : ((α × ℕ) × ℕ) × ℕ ↦ routesOf w.1.1.1)
              (encPair (encPair (encPair encA encUnary) encUnary) encUnary)
              (encList (encList Cslib.Orthogonal.encPoint)) :=
            (hroutes.comp (ha_from_r.comp hw1)).of_enc_eq fun _ ↦ rfl
          exact ComputableInPolyTime.listGetDWithInput hrw hw2 []
        have hlen := (ComputableInPolyTime.length_list Cslib.Orthogonal.encPoint).comp hrg
        have hsc := (by fun_prop : ComputableInPolyTime (fun n : ℕ ↦ max 1 (n - 1))
          encUnary encUnary).comp hlen
        exact (by fun_prop : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n false)
          encUnary (encList encBool)).comp hsc
      have hrng_r : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ List.range r.2)
          (encPair (encPair encA encUnary) encUnary) (encList encUnary) :=
        ComputableInPolyTime.range.comp he_from_r
      have hflat := ComputableInPolyTime.flatMapWithInput
        (f := fun (r : (α × ℕ) × ℕ) (k : ℕ) ↦
          List.replicate (segCount (routesOf r.1.1) k) false) hrng_r hrep_r
      refine ((ComputableInPolyTime.length_list encBool).comp hflat).of_enc_eq fun _ ↦ ?_
      congr 1; simp [segOffset_eq_sum, List.length_flatMap]
    have hwEnd_r : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦
          (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.2 +
            (segCount (routesOf r.1.1) r.2 - 1))
        (encPair (encPair encA encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp <|
        (by fun_prop : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + t.1.2 + (t.2 - 1))
          (encPair (encPair encUnary encUnary) encUnary) encUnary).comp
          (((hV₀.comp ha_from_r).prod hsegOff_r).prod hseg_r)
    have hperJ : ComputableInPolyTime
        (fun q : α × ℕ ↦
          ((List.range (occurrences (FOf q.1)).length).filter fun e ↦
            decide (((occurrences (FOf q.1)).getD e dummyOcc).clause = q.2)).map fun e ↦
            ((FOf q.1).distinctVars.length + segOffset (routesOf q.1) e +
              (segCount (routesOf q.1) e - 1),
             ((occurrences (FOf q.1)).getD e dummyOcc).lit.2))
        (encPair encA encUnary) (encClause encNat) := by
      have hrE : ComputableInPolyTime
          (fun q : α × ℕ ↦ List.range (occurrences (FOf q.1)).length)
          (encPair encA encUnary) (encList encUnary) :=
        ComputableInPolyTime.range.comp (hE₀.comp (ComputableInPolyTime.fst encA encUnary))
      have hfilt : ComputableInPolyTime
          (fun q : α × ℕ ↦
            (List.range (occurrences (FOf q.1)).length).filter fun e ↦
              decide (((occurrences (FOf q.1)).getD e dummyOcc).clause = q.2))
          (encPair encA encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput
          (test := fun (q : α × ℕ) (e : ℕ) ↦
            decide (((occurrences (FOf q.1)).getD e dummyOcc).clause = q.2)) hrE ?_
        exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 = p.2))
          (encPair encUnary encUnary) encBool).comp ((hcls.comp hocc_r).prod hj_from_r)
      refine ComputableInPolyTime.mapWithInput
        (encB := encPair encNat encBool)
        (f := fun (q : α × ℕ) (e : ℕ) ↦
          ((FOf q.1).distinctVars.length + segOffset (routesOf q.1) e +
            (segCount (routesOf q.1) e - 1),
           ((occurrences (FOf q.1)).getD e dummyOcc).lit.2)) hfilt ?_
      exact hwEnd_r.prod (hlit_pol.comp hocc_r)
    have hrF : ComputableInPolyTime (fun a : α ↦ List.range (FOf a).length)
        encA (encList encUnary) :=
      ComputableInPolyTime.range.comp (CNF.computableInPolyTime_length hF)
    exact ComputableInPolyTime.mapWithInput
      (encB := encClause encNat)
      (f := fun (a : α) (j : ℕ) ↦
        ((List.range (occurrences (FOf a)).length).filter fun e ↦
          decide (((occurrences (FOf a)).getD e dummyOcc).clause = j)).map fun e ↦
          ((FOf a).distinctVars.length + segOffset (routesOf a) e +
            (segCount (routesOf a) e - 1),
           ((occurrences (FOf a)).getD e dummyOcc).lit.2)) hrF hperJ
  have hlinks : ComputableInPolyTime
      (fun a : α ↦
        ((List.range (occurrences (FOf a)).length).flatMap fun e ↦
          (List.range (segCount (routesOf a) e)).map fun i ↦
            (if decide (i = 0) then
              (FOf a).distinctVars.idxOf ((occurrences (FOf a)).getD e dummyOcc).lit.1
             else (FOf a).distinctVars.length + segOffset (routesOf a) e + (i - 1),
             (FOf a).distinctVars.length + segOffset (routesOf a) e + i)).flatMap
          fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]])
      encA encCNF := by
    have hlit_var : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit.1)
        (encOccurrence encNat) encNat := by fun_prop
    have hperEI : ComputableInPolyTime
        (fun r : (α × ℕ) × ℕ ↦
          (if decide (r.2 = 0) then
            (FOf r.1.1).distinctVars.idxOf ((occurrences (FOf r.1.1)).getD r.1.2 dummyOcc).lit.1
           else (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.1.2 + (r.2 - 1),
           (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.1.2 + r.2))
        (encPair (encPair encA encUnary) encUnary) (encPair encNat encNat) := by
      have hphiE := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
      have hphi := (ComputableInPolyTime.fst encA encUnary).comp hphiE
      have hi := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
      have hidx : ComputableInPolyTime
          (fun r : (α × ℕ) × ℕ ↦
            (FOf r.1.1).distinctVars.idxOf ((occurrences (FOf r.1.1)).getD r.1.2 dummyOcc).lit.1)
          (encPair (encPair encA encUnary) encUnary) encUnary := by
        have hdv := hdvars.comp hphi
        have hlit1 : ComputableInPolyTime
            (fun r : (α × ℕ) × ℕ ↦
              ((occurrences (FOf r.1.1)).getD r.1.2 dummyOcc).lit.1)
            (encPair (encPair encA encUnary) encUnary) encNat :=
          hlit_var.comp (hocc_get.comp hphiE)
        exact ComputableInPolyTime.idxOfWithInput hdv hlit1
      have hso := hsegOff.comp hphiE
      have hv0 := hV₀.comp hphi
      have hcond0 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ ↦ decide (r.2 = 0))
          (encPair (encPair encA encUnary) encUnary) encBool :=
        (ComputableInPolyTime.unary_beq hi (ComputableInPolyTime.const 0)).of_enc_eq
          fun _ ↦ by simp [beq_eq_decide]
      have hv0_so := ComputableInPolyTime.unary_add' hv0 hso
      have hu1 : ComputableInPolyTime
          (fun r : (α × ℕ) × ℕ ↦
            if decide (r.2 = 0) then
              (FOf r.1.1).distinctVars.idxOf ((occurrences (FOf r.1.1)).getD r.1.2 dummyOcc).lit.1
            else (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.1.2 + (r.2 - 1))
          (encPair (encPair encA encUnary) encUnary) encUnary :=
        hcond0.ite hidx
          (ComputableInPolyTime.unary_add' hv0_so
            (ComputableInPolyTime.unary_sub' hi (ComputableInPolyTime.const 1)))
      have hu2 : ComputableInPolyTime
          (fun r : (α × ℕ) × ℕ ↦
            (FOf r.1.1).distinctVars.length + segOffset (routesOf r.1.1) r.1.2 + r.2)
          (encPair (encPair encA encUnary) encUnary) encUnary :=
        ComputableInPolyTime.unary_add' hv0_so hi
      exact (ComputableInPolyTime.unary_to_binary.comp hu1).prod
        (ComputableInPolyTime.unary_to_binary.comp hu2)
    have hperE : ComputableInPolyTime
        (fun q : α × ℕ ↦
          (List.range (segCount (routesOf q.1) q.2)).map fun i ↦
            (if decide (i = 0) then
              (FOf q.1).distinctVars.idxOf ((occurrences (FOf q.1)).getD q.2 dummyOcc).lit.1
             else (FOf q.1).distinctVars.length + segOffset (routesOf q.1) q.2 + (i - 1),
             (FOf q.1).distinctVars.length + segOffset (routesOf q.1) q.2 + i))
        (encPair encA encUnary) (encList (encPair encNat encNat)) := by
      have hrS : ComputableInPolyTime
          (fun q : α × ℕ ↦ List.range (segCount (routesOf q.1) q.2))
          (encPair encA encUnary) (encList encUnary) :=
        ComputableInPolyTime.range.comp hseg
      exact ComputableInPolyTime.mapWithInput
        (encB := encPair encNat encNat)
        (f := fun (q : α × ℕ) (i : ℕ) ↦
          (if decide (i = 0) then
            (FOf q.1).distinctVars.idxOf ((occurrences (FOf q.1)).getD q.2 dummyOcc).lit.1
           else (FOf q.1).distinctVars.length + segOffset (routesOf q.1) q.2 + (i - 1),
           (FOf q.1).distinctVars.length + segOffset (routesOf q.1) q.2 + i)) hrS hperEI
    have hrE : ComputableInPolyTime
        (fun a : α ↦ List.range (occurrences (FOf a)).length)
        encA (encList encUnary) :=
      ComputableInPolyTime.range.comp hE₀
    have hraw := ComputableInPolyTime.flatMapWithInput
      (encB := encPair encNat encNat)
      (f := fun (a : α) (e : ℕ) ↦
        (List.range (segCount (routesOf a) e)).map fun i ↦
          (if decide (i = 0) then
            (FOf a).distinctVars.idxOf ((occurrences (FOf a)).getD e dummyOcc).lit.1
           else (FOf a).distinctVars.length + segOffset (routesOf a) e + (i - 1),
           (FOf a).distinctVars.length + segOffset (routesOf a) e + i)) hrE hperE
    have hexpand : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ ([[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]] : CNF ℕ))
        (encPair encNat encNat) (encList (encClause encNat)) := by fun_prop
    exact ComputableInPolyTime.flatMapWith
      (encB := encClause encNat)
      (hexpand.comp (ComputableInPolyTime.snd encBool (encPair encNat encNat)))
      (ComputableInPolyTime.const true) hraw
  have hform := (ComputableInPolyTime.listAppend (encClause encNat)).comp (hmain.prod hlinks)
  exact computableInPolyTime_declaredCNFMk hN' hform

/-- `toPlanarDeclaredCNF` is computable in polynomial time under `encUnaryDeclaredCNF`. -/
@[fun_prop]
theorem computableInPolyTime_toPlanarDeclaredCNF :
    ComputableInPolyTime toPlanarDeclaredCNF encUnaryDeclaredCNF encUnaryDeclaredCNF := by
  have hψ₀ : ComputableInPolyTime (fun φ : DeclaredCNF ↦ normCNF φ.numVars φ.formula)
      encUnaryDeclaredCNF encCNF := computableInPolyTime_normCNF
  have hU : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ φ.numVars - (normCNF φ.numVars φ.formula).numVars)
      encUnaryDeclaredCNF encUnary := by
    have hn := computableInPolyTime_declaredNumVars
    have hnv := SAT.computableInPolyTime_numVars.comp hψ₀
    exact (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - p.2)
      (encPair encUnary encUnary) encUnary).comp (hn.prod hnv)
  have hout : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula)))
      encUnaryDeclaredCNF encDrawnPlanarThreeSATThree :=
    computableInPolyTime_toDrawnPlanarThreeSAT.comp (computableInPolyTime_toSharpThreeSAT.comp hψ₀)
  have hF := encDrawnPlanarThreeSATThree_formula_polyTime hout
  have hroutes : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦
        (toDrawnPlanarThreeSAT (toSharpThreeSAT (normCNF φ.numVars φ.formula))).drawing.2)
      encUnaryDeclaredCNF (encList Cslib.Orthogonal.encRoute) :=
    (ComputableInPolyTime.snd Cslib.Orthogonal.encRoute
      (encList Cslib.Orthogonal.encRoute)).comp
      ((encDrawnPlanarThreeSATThree_drawing_polyTime hout).of_enc_eq fun _ ↦ rfl)
  exact computableInPolyTime_declaredWellFormed.ite
    (computableInPolyTime_routeSubdivideCNF_comp hU hF hroutes)
    (ComputableInPolyTime.const (⟨0, [[]]⟩ : DeclaredCNF))

/-! ### Section 2.1.3: Lemma 1 (`sattoplsat`) and Theorem 1 (`sattoplsatthm`) -/

/-- `toPlanarDeclaredCNF` preserves `SharpDeclaredSAT` on all inputs (parsimonious reduction). -/
theorem SharpDeclaredSAT_toPlanarDeclaredCNF (φ : DeclaredCNF) :
    SharpDeclaredSAT (toPlanarDeclaredCNF φ) = SharpDeclaredSAT φ := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed hwf]
    dsimp only [toPlanarDeclaredCNF]
    rw [ite_eq_left hwft]
    set ψ₀ := normCNF φ.numVars φ.formula
    set U := φ.numVars - ψ₀.numVars
    set ψ₃ := toSharpThreeSAT ψ₀
    set out := toDrawnPlanarThreeSAT ψ₃
    rw [SharpDeclaredSAT_of_wellFormed (routeSubdivideCNF_wellFormed U out.formula out.drawing.2),
      routeSubdivideCNF_modelCount]
    have hmc_F : out.formula.modelCount = ψ₀.modelCount :=
      (modelCount_toPlanarThreeSAT ψ₃ fun _ hc ↦ length_le_three_of_mem_toSharpThreeSAT hc).trans
        (modelCount_toSharpThreeSAT ψ₀)
    rw [hmc_F, ← modelCount_eq_normCNF hwf]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    have hwf0 : (⟨0, [[]]⟩ : DeclaredCNF).WellFormed := fun _ hv ↦ by simp [CNF.vars] at hv
    simp only [toPlanarDeclaredCNF, hwff, Bool.false_eq_true, ↓reduceIte,
      SharpDeclaredSAT_of_wellFormed hwf0, SharpDeclaredSAT_of_wellFormed_false hwff]
    exact CNF.modelCountOn_eq_zero_of_nil_mem (List.mem_singleton_self _) _

/-- `toPlanarDeclaredCNF φ` is always straight-line planar (`IsStraightLinePlanarCNF`), and hence
planar (`IsPlanarCNF`). -/
theorem isStraightLinePlanarCNF_toPlanarDeclaredCNF (φ : DeclaredCNF) :
    IsStraightLinePlanarCNF (toPlanarDeclaredCNF φ) := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    dsimp only [toPlanarDeclaredCNF]
    rw [ite_eq_left hwft]
    exact routeSubdivideCNF_isStraightLinePlanar _ _ _
      (isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT _)
      (toDrawnPlanarThreeSAT_fits _)
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    dsimp only [toPlanarDeclaredCNF]
    rw [ite_eq_right (by simp [hwff])]
    have hwf0 : (⟨0, [[]]⟩ : DeclaredCNF).WellFormed := fun _ hv ↦ by simp [CNF.vars] at hv
    refine ⟨hwf0, isStraightLinePlanar_of_openSegment (fun _ ↦ 0) ?_ ?_ ?_⟩
    · rintro (i | j) (i' | j') _
      exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
        congrArg Sum.inr (Fin.ext (by have := j.2; have := j'.2; simp at *))]
    · rintro (i | j) (i' | j') h
      exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
        ((incidenceSimpleGraph_adj_inr_inr _ j j').mp h).elim]
    · rintro (i | j) (i' | j') _ _ h
      exacts [Fin.elim0 i, Fin.elim0 i, Fin.elim0 i',
        ((incidenceSimpleGraph_adj_inr_inr _ j j').mp h).elim]

theorem isPlanarCNF_toPlanarDeclaredCNF (φ : DeclaredCNF) :
    IsPlanarCNF (toPlanarDeclaredCNF φ) :=
  let ⟨hwf, hsl⟩ := isStraightLinePlanarCNF_toPlanarDeclaredCNF φ
  ⟨hwf, hsl.isTopologicallyPlanar⟩

/-- `toPlanarDeclaredCNF φ` belongs to `kSAT` for every `k ≥ 3` (independent of input width). -/
theorem isKSAT_toPlanarDeclaredCNF {k : ℕ} (hk : 3 ≤ k) (φ : DeclaredCNF) :
    IsKSAT k (toPlanarDeclaredCNF φ) := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    dsimp only [toPlanarDeclaredCNF]
    rw [ite_eq_left hwft]
    exact routeSubdivideCNF_isKSAT hk _ _
      (width_toPlanarThreeSATThree (toThreeSATThree _)) _
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    dsimp only [toPlanarDeclaredCNF]
    rw [ite_eq_right (by simp [hwff])]
    exact ⟨fun _ hv ↦ by simp [CNF.vars] at hv, fun c hc ↦ by
      rw [List.mem_singleton.mp hc]; simp⟩

/-- **Lemma 1 (, `qpl_paper.tex:252–271`)**: polynomial-time parsimonious
planarization mapping any `φ : DeclaredCNF` (`φ ∈ kSAT` for `k ≥ 3`, and in fact any well-formed
CNF) with `n` variables and `m` clauses to a straight-line planar `φ' = toPlanarDeclaredCNF φ` in
`kSAT` with `#(φ') = #(φ)` and `O(n^2 m^2)` variables and clauses (`≤ C * n^2 * m^2` for all
`n ≥ 1`, `m ≥ 1`, and `≤ C * (n * m + n + m + 1)^2` unconditionally). -/
theorem sattoplsat :
    ∃ C : ℕ, ComputableInPolyTime toPlanarDeclaredCNF encUnaryDeclaredCNF encUnaryDeclaredCNF ∧
      ∀ (k : ℕ), 3 ≤ k → ∀ φ : DeclaredCNF,
        let φ' := toPlanarDeclaredCNF φ
        let n := φ.numVars
        let m := φ.formula.length
        IsPlanarCNF φ' ∧ IsStraightLinePlanarCNF φ' ∧ IsKSAT k φ' ∧
          SharpDeclaredSAT φ' = SharpDeclaredSAT φ ∧
          φ'.numVars ≤ C * (n * m + n + m + 1) ^ 2 ∧
          φ'.formula.length ≤ C * (n * m + n + m + 1) ^ 2 ∧
          (1 ≤ n → 1 ≤ m → φ'.numVars ≤ 16 * C * n ^ 2 * m ^ 2 ∧
            φ'.formula.length ≤ 16 * C * n ^ 2 * m ^ 2) := by
  refine ⟨250000000, computableInPolyTime_toPlanarDeclaredCNF, fun k hk φ ↦ ?_⟩
  dsimp only
  refine ⟨isPlanarCNF_toPlanarDeclaredCNF φ, isStraightLinePlanarCNF_toPlanarDeclaredCNF φ,
    isKSAT_toPlanarDeclaredCNF hk φ, SharpDeclaredSAT_toPlanarDeclaredCNF φ, ?_⟩
  let n := φ.numVars
  let m := φ.formula.length
  let B := n * m + n + m + 1
  have h16 : 1 ≤ n → 1 ≤ m → B ^ 2 ≤ 16 * n ^ 2 * m ^ 2 := fun hn hm ↦ by
    have hle : B ≤ 4 * (n * m) := by dsimp [B]; nlinarith
    calc
      B ^ 2 ≤ (4 * (n * m)) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = 16 * n ^ 2 * m ^ 2 := by ring
  suffices hmain :
      (toPlanarDeclaredCNF φ).numVars ≤ 250000000 * B ^ 2 ∧
      (toPlanarDeclaredCNF φ).formula.length ≤ 250000000 * B ^ 2 by
    refine ⟨hmain.1, hmain.2, fun hn hm ↦ ⟨?_, ?_⟩⟩
    · have := h16 hn hm; nlinarith [hmain.1]
    · have := h16 hn hm; nlinarith [hmain.2]
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    dsimp only [toPlanarDeclaredCNF]
    rw [ite_eq_left hwft]
    set ψ₀ := normCNF n φ.formula
    set U := n - ψ₀.numVars
    set ψ₃ := toSharpThreeSAT ψ₀
    set out := toDrawnPlanarThreeSAT ψ₃
    have hψ₀_len : ψ₀.length ≤ m := length_normCNF_le n φ.formula
    have hψ₀_vars : ψ₀.vars.length ≤ m * n := length_vars_normCNF_le n φ.formula
    have hψ₃_vars : ψ₃.vars.length ≤ 7 * (m * n) :=
      (length_vars_toSharpThreeSAT ψ₀).2.trans (Nat.mul_le_mul_left 7 hψ₀_vars)
    have hψ₃_len : ψ₃.length ≤ 3 * (m * n) + m := by
      dsimp only [ψ₃, toSharpThreeSAT, CNF.relabel]
      rw [List.length_map, CNF.length_toExact3CNF]
      have h1 : (ψ₀.map fun c ↦ 3 * (c.length - 3) + 1).sum ≤
          (ψ₀.map fun c ↦ 3 * c.length + 1).sum :=
        List.sum_le_sum fun c _ ↦ by omega
      have h2 : (ψ₀.map fun c ↦ 3 * c.length + 1).sum = 3 * ψ₀.vars.length + ψ₀.length := by
        rw [CNF.length_vars]
        induction ψ₀ with
        | nil => simp
        | cons hd tl ih => simp [ih]; omega
      omega
    have hs₃_le : ψ₃.length + ψ₃.vars.length + 1 ≤ 10 * B := by
      dsimp [B]; nlinarith
    have hs₃_sq : (ψ₃.length + ψ₃.vars.length + 1) ^ 2 ≤ 100 * B ^ 2 := by
      calc
        (ψ₃.length + ψ₃.vars.length + 1) ^ 2 ≤ (10 * B) ^ 2 := Nat.pow_le_pow_left hs₃_le 2
        _ = 100 * B ^ 2 := by ring
    have hcosts := toDrawnPlanarThreeSAT_costs ψ₃
    have hd := isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT ψ₃
    have htot_eq : segOffset out.drawing.2 (occurrences out.formula).length =
        Graph.drawingSegmentCount out.drawing :=
      totalSegs_eq_drawingSegmentCount hd
    have hV₀_le : out.formula.distinctVars.length ≤ out.formula.vars.length := by
      rw [CNF.length_distinctVars]
      exact List.toFinset_card_le _
    have hU_le : U ≤ B := by dsimp [U, B]; omega
    have hlen_links : ∀ l : List (ℕ × ℕ),
        (l.flatMap fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]).length =
          2 * l.length := fun l ↦ by
      induction l with
      | nil => simp
      | cons _ tl ih => simp [ih]; omega
    have hraw_len :
        ((List.range (occurrences out.formula).length).flatMap fun e ↦
          (List.range (segCount out.drawing.2 e)).map fun i ↦
            (if decide (i = 0) then
              out.formula.distinctVars.idxOf ((occurrences out.formula).getD e dummyOcc).lit.1
             else out.formula.distinctVars.length + segOffset out.drawing.2 e + (i - 1),
             out.formula.distinctVars.length + segOffset out.drawing.2 e + i)).length =
        segOffset out.drawing.2 (occurrences out.formula).length := by
      rw [List.length_flatMap, segOffset_eq_sum]
      congr 1
      refine List.ext_getElem (by simp) fun idx _ _ ↦ by simp
    rw [routeSubdivideCNF_numVars, routeSubdivideCNF_formula]
    dsimp only
    simp only [List.length_append, List.length_map, List.length_range, hlen_links, hraw_len,
      htot_eq]
    set s₃ := ψ₃.length + ψ₃.vars.length + 1
    have hs3_sq : s₃ ^ 2 ≤ 100 * B ^ 2 := hs₃_sq
    have hc1 : out.formula.length ≤ 245000 * s₃ ^ 2 := hcosts.1
    have hc2 : out.formula.vars.length ≤ 490000 * s₃ ^ 2 := hcosts.2.1
    have hc3 : Graph.drawingSegmentCount out.drawing ≤ 588000 * s₃ ^ 2 := hcosts.2.2.2.1
    have hB_le_sq : B ≤ B ^ 2 := by nlinarith
    generalize s₃ ^ 2 = s3sq at hs3_sq hc1 hc2 hc3
    generalize B ^ 2 = Bsq at hs3_sq hB_le_sq ⊢
    generalize out.formula.distinctVars.length = dvl at hV₀_le ⊢
    generalize out.formula.vars.length = fvl at hc2 hV₀_le
    generalize out.formula.length = fl at hc1 ⊢
    generalize Graph.drawingSegmentCount out.drawing = dsc at hc3 ⊢
    clear_value s₃ B U
    exact ⟨by omega, by omega⟩
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp only [toPlanarDeclaredCNF, hwff, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    have hB1 : 1 ≤ B := by dsimp [B]; omega
    have : 1 ≤ B ^ 2 := by nlinarith
    exact ⟨by omega, by omega⟩

/-- Domain of planar `k`-SAT instances (`PL-kSAT`). -/
@[expose]
def planarKSATSet (k : ℕ) : Set DeclaredCNF :=
  {φ | IsPlanarCNF φ ∧ IsKSAT k φ}

/-- Domain of planar SAT instances (`PL-SAT`). -/
@[expose]
def planarSATSet : Set DeclaredCNF :=
  {φ | IsPlanarCNF φ}

/-- **Theorem 1, Part 1 (, `qpl_paper.tex:277`)**: `#PL-kSAT` and `#PL-SAT`
are `#P`-complete for every `k ≥ 3`. -/
theorem sattoplsatthm_part1 {k : ℕ} (hk : 3 ≤ k) :
    CountingTuringComplete (encRestricted (planarKSATSet k))
      (sharpRestricted (planarKSATSet k)) ∧
    CountingTuringComplete (encRestricted planarSATSet) (sharpRestricted planarSATSet) := by
  have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toPlanarDeclaredCNF φ).numVars + 1)
      encUnaryDeclaredCNF encUnary := by
    have hn := computableInPolyTime_declaredNumVars.comp computableInPolyTime_toPlanarDeclaredCNF
    fun_prop
  have hred_k : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (planarKSATSet k))
      SharpDeclaredSAT (sharpRestricted (planarKSATSet k)) :=
    countingTuringReducible_to_restricted toPlanarDeclaredCNF
      (fun φ ↦ (toPlanarDeclaredCNF φ).numVars + 1) (fun p ↦ p.2)
      (fun φ ↦ ⟨isPlanarCNF_toPlanarDeclaredCNF φ, isKSAT_toPlanarDeclaredCNF hk φ⟩)
      computableInPolyTime_toPlanarDeclaredCNF hbound (ComputableInPolyTime.snd _ _)
      (fun φ ↦ SharpDeclaredSAT_size_le _)
      (fun φ ↦ SharpDeclaredSAT_toPlanarDeclaredCNF φ)
  have hred_all : CountingTuringReducible encUnaryDeclaredCNF (encRestricted planarSATSet)
      SharpDeclaredSAT (sharpRestricted planarSATSet) :=
    countingTuringReducible_to_restricted toPlanarDeclaredCNF
      (fun φ ↦ (toPlanarDeclaredCNF φ).numVars + 1) (fun p ↦ p.2)
      isPlanarCNF_toPlanarDeclaredCNF
      computableInPolyTime_toPlanarDeclaredCNF hbound (ComputableInPolyTime.snd _ _)
      (fun φ ↦ SharpDeclaredSAT_size_le _)
      (fun φ ↦ SharpDeclaredSAT_toPlanarDeclaredCNF φ)
  rw [← SharpModPComplete_zero_iff, ← SharpModPComplete_zero_iff]
  refine ⟨⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred_k⟩,
    ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred_all⟩⟩

/-- **Theorem 1, Part 2 (, `qpl_paper.tex:278`)**: `#_M PL-kSAT` and
`#_M PL-SAT` are `#_M P`-complete for every `M ≥ 2` and `k ≥ 3` (in fact for all `M : ℕ`). -/
theorem sattoplsatthm_part2 (M : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    SharpModPComplete M (encRestricted (planarKSATSet k))
      (sharpModRestricted M (planarKSATSet k)) ∧
    SharpModPComplete M (encRestricted planarSATSet) (sharpModRestricted M planarSATSet) := by
  have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toPlanarDeclaredCNF φ).numVars + 1)
      encUnaryDeclaredCNF encUnary := by
    have hn := computableInPolyTime_declaredNumVars.comp computableInPolyTime_toPlanarDeclaredCNF
    fun_prop
  have hred_k : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (planarKSATSet k))
      (SharpModDeclaredSAT M) (sharpModRestricted M (planarKSATSet k)) :=
    countingTuringReducible_to_modRestricted toPlanarDeclaredCNF
      (fun φ ↦ (toPlanarDeclaredCNF φ).numVars + 1) (fun p ↦ p.2)
      (fun φ ↦ ⟨isPlanarCNF_toPlanarDeclaredCNF φ, isKSAT_toPlanarDeclaredCNF hk φ⟩)
      computableInPolyTime_toPlanarDeclaredCNF hbound (ComputableInPolyTime.snd _ _)
      (fun φ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
      (fun φ ↦ by simp [SharpModDeclaredSAT_eq_mod, SharpDeclaredSAT_toPlanarDeclaredCNF])
  have hred_all : CountingTuringReducible encUnaryDeclaredCNF (encRestricted planarSATSet)
      (SharpModDeclaredSAT M) (sharpModRestricted M planarSATSet) :=
    countingTuringReducible_to_modRestricted toPlanarDeclaredCNF
      (fun φ ↦ (toPlanarDeclaredCNF φ).numVars + 1) (fun p ↦ p.2)
      isPlanarCNF_toPlanarDeclaredCNF
      computableInPolyTime_toPlanarDeclaredCNF hbound (ComputableInPolyTime.snd _ _)
      (fun φ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
      (fun φ ↦ by simp [SharpModDeclaredSAT_eq_mod, SharpDeclaredSAT_toPlanarDeclaredCNF])
  exact ⟨⟨sharpModRestricted_mem_SharpModP M _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        (SharpModDeclaredSAT_sharpModPComplete M).2 hred_k⟩,
    ⟨sharpModRestricted_mem_SharpModP M _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        (SharpModDeclaredSAT_sharpModPComplete M).2 hred_all⟩⟩

/-- **Theorem 1, Part 3 (, `qpl_paper.tex:279`)**: `PL-kSAT` and `PL-SAT`
are `NP`-complete for every `k ≥ 3`. -/
theorem sattoplsatthm_part3 {k : ℕ} (hk : 3 ≤ k) :
    NPComplete (encRestricted (planarKSATSet k)) (satRestricted (planarKSATSet k)) ∧
    NPComplete (encRestricted planarSATSet) (satRestricted planarSATSet) := by
  let redFn (ψ : CNF ℕ) : DeclaredCNF :=
    toPlanarDeclaredCNF (declaredOfCNF ψ)
  have hred_pt : ComputableInPolyTime redFn encCNF encUnaryDeclaredCNF :=
    computableInPolyTime_toPlanarDeclaredCNF.comp computableInPolyTime_declaredOfCNF
  have hred_sat : ∀ ψ : CNF ℕ, redFn ψ ∈ DeclaredSAT ↔ ψ ∈ SAT := by
    intro ψ
    rw [mem_DeclaredSAT_iff_pos, SharpDeclaredSAT_toPlanarDeclaredCNF,
      SharpDeclaredSAT_declaredOfCNF, SharpSAT, CNF.modelCount_pos_iff]
    rfl
  refine ⟨⟨satRestricted_mem_NP _, CookLevin.SAT_npComplete.2.trans
      ⟨fun ψ ↦ ⟨redFn ψ, isPlanarCNF_toPlanarDeclaredCNF _,
          isKSAT_toPlanarDeclaredCNF hk _⟩,
       hred_pt.of_enc_eq fun _ ↦ rfl,
       fun ψ ↦ (hred_sat ψ).symm⟩⟩,
    ⟨satRestricted_mem_NP _, CookLevin.SAT_npComplete.2.trans
      ⟨fun ψ ↦ ⟨redFn ψ, isPlanarCNF_toPlanarDeclaredCNF _⟩,
       hred_pt.of_enc_eq fun _ ↦ rfl,
       fun ψ ↦ (hred_sat ψ).symm⟩⟩⟩

/-- Non-degenerate intended-domain witness for planar `3`-SAT (`toPlanarDeclaredCNF` applied to a
satisfiable `3`-variable, `2`-clause `3`-CNF with model count `5`). -/
def planarThreeSATWitness : DeclaredCNF :=
  toPlanarDeclaredCNF ⟨3, [[(0, true), (1, true), (2, false)], [(0, false), (1, true)]]⟩

theorem planarThreeSATWitness_spec :
    planarThreeSATWitness ∈ planarKSATSet 3 ∧
      IsStraightLinePlanarCNF planarThreeSATWitness ∧
      SharpDeclaredSAT planarThreeSATWitness = 5 := by
  refine ⟨⟨isPlanarCNF_toPlanarDeclaredCNF _, isKSAT_toPlanarDeclaredCNF le_rfl _⟩,
    isStraightLinePlanarCNF_toPlanarDeclaredCNF _, ?_⟩
  rw [planarThreeSATWitness, SharpDeclaredSAT_toPlanarDeclaredCNF]
  have hwf : (⟨3, [[(0, true), (1, true), (2, false)], [(0, false), (1, true)]]⟩ :
      DeclaredCNF).WellFormed := by
    rw [← DeclaredCNF.wellFormed_eq_true_iff]; decide
  rw [SharpDeclaredSAT_of_wellFormed hwf, modelCount_eq_card_satisfying]
  decide

end Papers.arxiv_2304_02524

end
