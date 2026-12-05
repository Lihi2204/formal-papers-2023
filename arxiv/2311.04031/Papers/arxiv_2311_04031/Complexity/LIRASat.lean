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

public import Papers.arxiv_2311_04031.Complexity.LRASat
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Existential Mixed Linear Arithmetic (LIRA) Satisfiability

This module formalizes **Proposition `prop:sat-mixed`** (`main.tex:802-812`): satisfiability of
existential formulas in Linear Integer Real Arithmetic (LIRA) — and equivalently in `LIRA_ℚ` over
`ℚ` — is `NP`-complete.

Following the paper's proof, we first prove `NP`-membership for separated decompositions
`ExDecompFormula` using the integer small-solution theorem (`exists_small_lia_atoms`) on `.lia`
atoms and the rational small-solution theorem (`exists_small_lra_atoms`) on `.lra` atoms, then
compose with the polynomial-time decomposition `decomposeLIRA` (`lem:decomposition`).

## Main definitions

* `Papers.arxiv_2311_04031.ExistentialDecompSat`, `ExistentialDecompQSat`: satisfiability
  languages for `ExDecompFormula` over `ℝ` and `ℚ`.
* `Papers.arxiv_2311_04031.ExistentialLIRASat`, `ExistentialLIRAQSat`: satisfiability languages
  for `ExLIRAFormula` over `ℝ` and `ℚ`.
* `Papers.arxiv_2311_04031.cnfToExLIRA`: polynomial-time reduction from `SAT` to existential
  LIRA satisfiability.

## Main results

* `Papers.arxiv_2311_04031.existentialDecompSat_mem_NP`: `ExDecompFormula` satisfiability is in
  `NP`.
* `Papers.arxiv_2311_04031.existentialLIRASat_eq_LIRAQSat`: existential LIRA satisfiability over
  `ℝ` and `ℚ` coincide.
* `Papers.arxiv_2311_04031.existentialLIRASat_npComplete`: **Proposition `prop:sat-mixed`**.
* `Papers.arxiv_2311_04031.existentialLIRAQSat_npComplete`: `NP`-completeness over `ℚ`.
-/

public section

namespace Papers.arxiv_2311_04031

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Matrix

/-! ### Satisfiability of Decomposed Formulas (`ExDecompFormula`) -/

/-- Satisfiability language for separated `ExDecompFormula` over `ℝ`. -/
@[expose] def ExistentialDecompSat : Set ExDecompFormula :=
  {φ | φ.IsSat ℝ}

/-- Satisfiability language for separated `ExDecompFormula` over `ℚ`. -/
@[expose] def ExistentialDecompQSat : Set ExDecompFormula :=
  {φ | φ.IsSat ℚ}

/-- Evaluate a `DecompAtom` on integer witness `wInt` and scaled rational witness `(d, wReal)`. -/
@[expose] def DecompAtom.evalBool (wInt : List ℤ) (d : ℤ) (wReal : List ℤ) : DecompAtom → Bool
  | .lia a => a.evalIntBool wInt
  | .lra a => a.evalScaledBool d wReal

/-- `DecompAtom.evalBool` agrees with `DecompAtom.eval` over any linearly ordered field `K`. -/
theorem DecompAtom.evalBool_eq_true_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℤ} (hd : 0 < d) (wInt wReal : List ℤ) (a : DecompAtom) :
    a.evalBool wInt d wReal = true ↔
      a.eval (fun v => wInt.getD v 0) (fun v => (wReal.getD v 0 : K) / (d : K)) := by
  cases a with
  | lia a => exact LinAtom.evalIntBool_eq_true_iff wInt a
  | lra a => exact LinAtom.evalScaledBool_eq_true_iff (K := K) hd wReal a

/-- Polynomial-time verifier for `ExistentialDecompSat` (and `ExistentialDecompQSat`). -/
@[expose] def checkDecompSat (p : ExDecompFormula × (List ℤ × (ℤ × List ℤ))) : Bool :=
  let ψ := p.1
  let wInt := p.2.1.take (ψ.numFree + ψ.numBoundInt)
  let d := p.2.2.1
  let wReal := p.2.2.2.take (ψ.numFree + ψ.numBoundReal)
  decide (0 < d) && ψ.body.evalBool (DecompAtom.evalBool wInt d wReal)

/-- Soundness of `checkDecompSat` over any linearly ordered field `K`. -/
theorem isSat_of_checkDecompSat {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ψ : ExDecompFormula} {w : List ℤ × (ℤ × List ℤ)} (h : checkDecompSat (ψ, w) = true) :
    ψ.IsSat K := by
  simp only [checkDecompSat, Bool.and_eq_true, decide_eq_true_eq,
    BoolFormula.evalBool_eq_true_iff] at h
  obtain ⟨hd, hbody⟩ := h
  let zInt : Fin ψ.numFree → ℤ := fun i => w.1.getD i.val 0
  let uInt : Fin ψ.numBoundInt → ℤ := fun j => w.1.getD (ψ.numFree + j.val) 0
  let d := w.2.1
  let zReal : Fin ψ.numFree → K := fun i => (w.2.2.getD i.val 0 : K) / (d : K)
  let uReal : Fin ψ.numBoundReal → K := fun j => (w.2.2.getD (ψ.numFree + j.val) 0 : K) / (d : K)
  have heqInt : (fun v => (w.1.take (ψ.numFree + ψ.numBoundInt)).getD v 0) =
      extend2 zInt uInt := by
    funext v
    by_cases h1 : v < ψ.numFree
    · rw [extend2_left zInt uInt h1]
      simp only [zInt, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : v < ψ.numFree + ψ.numBoundInt)]
    · by_cases h2 : v - ψ.numFree < ψ.numBoundInt
      · have hv : ψ.numFree + (v - ψ.numFree) = v := by omega
        have hlt : v < ψ.numFree + ψ.numBoundInt := by omega
        conv_rhs => rw [← hv]
        rw [extend2_right zInt uInt h2]
        simp only [uInt, hv, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
      · rw [extend2_ge zInt uInt (by omega)]
        have hlen : (w.1.take (ψ.numFree + ψ.numBoundInt)).length ≤ v := by
          simp only [List.length_take]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
  have heqReal : (fun v => ((w.2.2.take (ψ.numFree + ψ.numBoundReal)).getD v 0 : K) / (d : K)) =
      extend2 zReal uReal := by
    funext v
    by_cases h1 : v < ψ.numFree
    · rw [extend2_left zReal uReal h1]
      simp only [zReal, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega : v < ψ.numFree + ψ.numBoundReal)]
    · by_cases h2 : v - ψ.numFree < ψ.numBoundReal
      · have hv : ψ.numFree + (v - ψ.numFree) = v := by omega
        have hlt : v < ψ.numFree + ψ.numBoundReal := by omega
        conv_rhs => rw [← hv]
        rw [extend2_right zReal uReal h2]
        simp only [uReal, hv, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
      · rw [extend2_ge zReal uReal (by omega)]
        have hlen : (w.2.2.take (ψ.numFree + ψ.numBoundReal)).length ≤ v := by
          simp only [List.length_take]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none,
          Int.cast_zero, zero_div]
  refine ⟨zInt, zReal, uInt, uReal, ?_⟩
  refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp hbody
  rw [DecompAtom.evalBool_eq_true_iff (K := K) hd, heqInt, heqReal]

private noncomputable def witnessPolyDecomp : Polynomial ℕ :=
  let k : Polynomial ℕ := (6 * Polynomial.X) ^ 2 + 2 +
    6 * Polynomial.X * (2 * Polynomial.X + 2 * (6 * Polynomial.X + (2 * Polynomial.X + 2) + 1) + 3)
  let eInt : Polynomial ℕ := k + (6 * Polynomial.X) ^ 2 + 2 +
    6 * Polynomial.X * (2 * Polynomial.X +
      2 * (2 * (2 * Polynomial.X + 2) + 6 * Polynomial.X + k + 1) + 3)
  let m : Polynomial ℕ := 6 * Polynomial.X + 3
  let eReal : Polynomial ℕ := m * m + (6 * Polynomial.X + 4) * m + 1
  2 * (2 * Polynomial.X * (2 * eInt + 3)) +
    (2 * (eReal + 1) + 2 * Polynomial.X * (2 * (eReal + 1) + 1) + 2) + 2

private theorem numFree_le_encDecomp (ψ : ExDecompFormula) :
    ψ.numFree ≤ (encExDecompFormula ψ).length := by
  change ψ.numFree ≤ (encPair encUnary _ (ψ.numFree, ψ.numBoundInt, ψ.numBoundReal, ψ.body)).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]; omega

private theorem numBoundInt_le_encDecomp (ψ : ExDecompFormula) :
    ψ.numBoundInt ≤ (encExDecompFormula ψ).length := by
  change ψ.numBoundInt ≤
    (encPair encUnary (encPair encUnary _)
      (ψ.numFree, ψ.numBoundInt, ψ.numBoundReal, ψ.body)).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]; omega

private theorem numBoundReal_le_encDecomp (ψ : ExDecompFormula) :
    ψ.numBoundReal ≤ (encExDecompFormula ψ).length := by
  change ψ.numBoundReal ≤
    (encPair encUnary (encPair encUnary (encPair encUnary _))
      (ψ.numFree, ψ.numBoundInt, ψ.numBoundReal, ψ.body)).length
  simp only [length_encPair, encUnary_apply, List.length_replicate]; omega

private theorem length_body_le_encDecomp (ψ : ExDecompFormula) :
    (encBoolFormula encDecompAtom ψ.body).length ≤ (encExDecompFormula ψ).length := by
  change _ ≤
    (encPair encUnary (encPair encUnary (encPair encUnary (encBoolFormula encDecompAtom)))
      (ψ.numFree, ψ.numBoundInt, ψ.numBoundReal, ψ.body)).length
  simp only [length_encPair]; omega

private theorem exists_checkDecompSat {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ψ : ExDecompFormula} (hψ : ψ.IsSat K) :
    ∃ w : List ℤ × (ℤ × List ℤ), checkDecompSat (ψ, w) = true ∧
      (encPair (encList encIntBin) (encPair encIntBin (encList encIntBin)) w).length ≤
        witnessPolyDecomp.eval (encExDecompFormula ψ).length := by
  set L := (encExDecompFormula ψ).length
  set NInt := ψ.numFree + ψ.numBoundInt
  set NReal := ψ.numFree + ψ.numBoundReal
  obtain ⟨zInt, zReal, uInt, uReal, hsat⟩ := hψ
  let xInt₀ : Fin NInt → ℤ := fun j => extend2 zInt uInt j.val
  let xReal₀ : Fin NReal → K := fun j => extend2 zReal uReal j.val
  have hextInt₀ : extendFin xInt₀ = extend2 zInt uInt := by
    funext i
    by_cases hi : i < NInt
    · simp [hi, xInt₀]
    · rw [extendFin_of_ge _ (by omega), extend2_ge _ _ (by omega)]
  have hextReal₀ : extendFin xReal₀ = extend2 zReal uReal := by
    funext i
    by_cases hi : i < NReal
    · simp [hi, xReal₀]
    · rw [extendFin_of_ge _ (by omega), extend2_ge _ _ (by omega)]
  have hL_pos : 1 ≤ L := by
    change 1 ≤ (encPair encUnary _ (ψ.numFree, ψ.numBoundInt, ψ.numBoundReal, ψ.body)).length
    simp only [length_encPair]; omega
  let liaAtoms : List LinAtom := ψ.body.atoms.filterMap fun
    | .lia a => some a
    | .lra _ => none
  let lraAtoms : List LinAtom := ψ.body.atoms.filterMap fun
    | .lia _ => none
    | .lra a => some a
  have hlen_lia : ∀ a ∈ liaAtoms, (encLinAtom a).length ≤ L := by
    intro a ha
    rw [List.mem_filterMap] at ha
    obtain ⟨da, hda, hsome⟩ := ha
    cases da with
    | lia a' =>
      simp only [Option.some.injEq] at hsome
      rcases hsome with rfl
      have h1 := (length_encAtom_le_of_mem_atoms encDecompAtom hda).trans
        (length_body_le_encDecomp ψ)
      have h2 : (encLinAtom a').length ≤ (encDecompAtom (.lia a')).length := by
        change _ ≤ (encSum encLinAtom encLinAtom (.inl a')).length; simp
      exact h2.trans h1
    | lra _ => simp at hsome
  have hlen_lra : ∀ a ∈ lraAtoms, (encLinAtom a).length ≤ L := by
    intro a ha
    rw [List.mem_filterMap] at ha
    obtain ⟨da, hda, hsome⟩ := ha
    cases da with
    | lia _ => simp at hsome
    | lra a' =>
      simp only [Option.some.injEq] at hsome
      rcases hsome with rfl
      have h1 := (length_encAtom_le_of_mem_atoms encDecompAtom hda).trans
        (length_body_le_encDecomp ψ)
      have h2 : (encLinAtom a').length ≤ (encDecompAtom (.lra a')).length := by
        change _ ≤ (encSum encLinAtom encLinAtom (.inr a')).length; simp
      exact h2.trans h1
  obtain ⟨xInt, hagreeInt, hboundInt⟩ := exists_small_lia_atoms hL_pos liaAtoms hlen_lia xInt₀
  obtain ⟨d, p, hd, hagreeReal, hdB, hpB⟩ :=
    exists_small_lra_atoms hL_pos lraAtoms hlen_lra xReal₀
  refine ⟨(List.ofFn xInt, (d, List.ofFn p)), ?_, ?_⟩
  · simp only [checkDecompSat, Bool.and_eq_true, decide_eq_true_eq,
      BoolFormula.evalBool_eq_true_iff]
    refine ⟨hd, ?_⟩
    have htakeInt : (List.ofFn xInt).take NInt = List.ofFn xInt :=
      List.take_of_length_le (by simp [NInt])
    have htakeReal : (List.ofFn p).take NReal = List.ofFn p :=
      List.take_of_length_le (by simp [NReal])
    rw [htakeInt, htakeReal]
    refine (BoolFormula.eval_congr_atoms fun da hda => ?_).mpr (hextInt₀ ▸ hextReal₀ ▸ hsat)
    cases da with
    | lia a =>
      simp only [DecompAtom.evalBool, DecompAtom.eval_lia,         LinAtom.evalIntBool_eq_true_iff]
      have hfun : (fun v => (List.ofFn xInt).getD v 0) = extendFin xInt := by
        funext v
        by_cases hv : v < NInt
        · simp [hv]
        · simp [hv, extendFin_of_ge xInt (Nat.not_lt.mp hv)]
      rw [hfun]
      exact hagreeInt a (List.mem_filterMap.mpr ⟨.lia a, hda, rfl⟩)
    | lra a =>
      simp only [DecompAtom.evalBool, DecompAtom.eval_lra]
      exact hagreeReal a (List.mem_filterMap.mpr ⟨.lra a, hda, rfl⟩)
  · have hNInt : NInt ≤ 2 * L := by
      have h1 := numFree_le_encDecomp ψ
      have h2 := numBoundInt_le_encDecomp ψ
      omega
    have hNReal : NReal ≤ 2 * L := by
      have h1 := numFree_le_encDecomp ψ
      have h2 := numBoundReal_le_encDecomp ψ
      omega
    have hK_all : ψ.body.atoms.length ≤ L :=
      (length_atoms_le_encBoolFormula encDecompAtom ψ.body).trans (length_body_le_encDecomp ψ)
    have hK_lia : liaAtoms.length ≤ L :=
      (List.length_filterMap_le _ _).trans hK_all
    have hK_lra : lraAtoms.length ≤ L :=
      (List.length_filterMap_le _ _).trans hK_all
    -- Integer witness length bound
    let DInt := nonnegIntSolutionBound (2 * liaAtoms.length) (2 * NInt + 2 * liaAtoms.length)
      (2 ^ (2 * L) + 1)
    let EInt := nonnegIntSolutionBits (2 * L) (6 * L) (2 * L + 2)
    have hbitsInt : DInt.size ≤ EInt := (size_nonnegIntSolutionBound_le (2 * liaAtoms.length)
        (2 * NInt + 2 * liaAtoms.length) (2 ^ (2 * L) + 1)).trans <| by
      dsimp only [nonnegIntSolutionBits, EInt]
      gcongr <;> first | omega | simpa [Nat.size_pow] using Nat.size_add_le_max (2 ^ (2 * L)) 1
    have hlen_xInt : ∀ z ∈ List.ofFn xInt, (encIntBin z).length ≤ EInt + 1 := fun z hz => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hz
      have habs : (xInt j).natAbs ≤ DInt := by
        have h := hboundInt j
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      rw [length_encIntBin]
      exact Nat.add_le_add_right ((Nat.size_le_size habs).trans hbitsInt) 1
    have hlen_listInt : (encList encIntBin (List.ofFn xInt)).length ≤ 2 * L * (2 * EInt + 3) := by
      have h1 := length_encList_le encIntBin (List.ofFn xInt) hlen_xInt
      rw [List.length_ofFn] at h1
      calc _ ≤ NInt * (2 * (EInt + 1) + 1) := h1
        _ ≤ 2 * L * (2 * (EInt + 1) + 1) := Nat.mul_le_mul_right _ hNInt
        _ = 2 * L * (2 * EInt + 3) := by ring
    -- Real (scaled rational) witness length bound
    set M := 6 * L + 3
    set EReal := M * M + (6 * L + 4) * M + 1
    have hbitsReal : (smallRatBound NReal lraAtoms.length L).size ≤ EReal := by
      refine (size_smallRatBound_le NReal lraAtoms.length L).trans ?_
      dsimp only [EReal, M]
      have hm : 2 * (NReal + 1) + (2 * lraAtoms.length + 1) ≤ 6 * L + 3 := by omega
      have hcoeff : 2 * lraAtoms.length + 4 * L + 4 ≤ 6 * L + 4 := by omega
      have hsq : (2 * (NReal + 1) + (2 * lraAtoms.length + 1)) *
          (2 * (NReal + 1) + (2 * lraAtoms.length + 1)) ≤ (6 * L + 3) * (6 * L + 3) :=
        Nat.mul_le_mul hm hm
      have hlin : (2 * lraAtoms.length + 4 * L + 4) *
          (2 * (NReal + 1) + (2 * lraAtoms.length + 1)) ≤ (6 * L + 4) * (6 * L + 3) :=
        Nat.mul_le_mul hcoeff hm
      omega
    have hlen_d : (encIntBin d).length ≤ EReal + 1 := by
      rw [length_encIntBin]
      have habs : d.natAbs ≤ smallRatBound NReal lraAtoms.length L := by
        have h : |d| ≤ (smallRatBound NReal lraAtoms.length L : ℕ) := by rwa [abs_of_pos hd]
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      exact Nat.add_le_add_right ((Nat.size_le_size habs).trans hbitsReal) 1
    have hlen_p : ∀ z ∈ List.ofFn p, (encIntBin z).length ≤ EReal + 1 := fun z hz => by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hz
      rw [length_encIntBin]
      have habs : (p j).natAbs ≤ smallRatBound NReal lraAtoms.length L := by
        have h := hpB j
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      exact Nat.add_le_add_right ((Nat.size_le_size habs).trans hbitsReal) 1
    have hlen_listReal : (encList encIntBin (List.ofFn p)).length ≤
        2 * L * (2 * (EReal + 1) + 1) := by
      have h1 := length_encList_le encIntBin (List.ofFn p) hlen_p
      rw [List.length_ofFn] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hNReal)
    rw [length_encPair, length_encPair]
    have heval : witnessPolyDecomp.eval L =
        2 * (2 * L * (2 * EInt + 3)) +
          (2 * (EReal + 1) + 2 * L * (2 * (EReal + 1) + 1) + 2) + 2 := by
      simp [witnessPolyDecomp, EInt, nonnegIntSolutionBits, EReal, M, pow_two]
    rw [heval]
    dsimp only
    omega

private theorem computableInPolyTime_checkDecompSat :
    ComputableInPolyTime checkDecompSat
      (encPair encExDecompFormula
        (encPair (encList encIntBin) (encPair encIntBin (encList encIntBin)))) encBool := by
  let encR := encPair encIntBin (encList encIntBin)
  let encW := encPair (encList encIntBin) encR
  let encIn := encPair encExDecompFormula encW
  have htupleIn : ComputableInPolyTime
      (fun ψ : ExDecompFormula => (ψ.numFree, ψ.numBoundInt, ψ.numBoundReal, ψ.body))
      encExDecompFormula
      (encPair encUnary (encPair encUnary (encPair encUnary (encBoolFormula encDecompAtom)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpsi := ComputableInPolyTime.fst encExDecompFormula encW
  have hw := ComputableInPolyTime.snd encExDecompFormula encW
  have hwInt : ComputableInPolyTime (fun p : ExDecompFormula × (List ℤ × (ℤ × List ℤ)) => p.2.1)
      encIn (encList encIntBin) :=
    (ComputableInPolyTime.fst (encList encIntBin) encR).comp' hw
  have hwR : ComputableInPolyTime (fun p : ExDecompFormula × (List ℤ × (ℤ × List ℤ)) => p.2.2)
      encIn encR :=
    (ComputableInPolyTime.snd (encList encIntBin) encR).comp' hw
  have hd : ComputableInPolyTime (fun p : ExDecompFormula × (List ℤ × (ℤ × List ℤ)) => p.2.2.1)
      encIn encIntBin :=
    (ComputableInPolyTime.fst encIntBin (encList encIntBin)).comp' hwR
  have hwReal : ComputableInPolyTime
      (fun p : ExDecompFormula × (List ℤ × (ℤ × List ℤ)) => p.2.2.2) encIn (encList encIntBin) :=
    (ComputableInPolyTime.snd encIntBin (encList encIntBin)).comp' hwR
  have htup := htupleIn.comp' hpsi
  have hnf := (ComputableInPolyTime.fst encUnary _).comp' htup
  have htup2 := (ComputableInPolyTime.snd encUnary _).comp' htup
  have hnbi := (ComputableInPolyTime.fst encUnary _).comp' htup2
  have htup3 := (ComputableInPolyTime.snd encUnary _).comp' htup2
  have hnbr := (ComputableInPolyTime.fst encUnary (encBoolFormula encDecompAtom)).comp' htup3
  have hbody := (ComputableInPolyTime.snd encUnary (encBoolFormula encDecompAtom)).comp' htup3
  have hNInt := ComputableInPolyTime.unary_add' hnf hnbi
  have hNReal := ComputableInPolyTime.unary_add' hnf hnbr
  have hvalsInt := ComputableInPolyTime.listTakeWithInput hwInt hNInt
  have hvalsReal := ComputableInPolyTime.listTakeWithInput hwReal hNReal
  have hctx := ComputableInPolyTime.prod hvalsInt (ComputableInPolyTime.prod hd hvalsReal)
  have hAtomBase : ComputableInPolyTime
      (fun q : (List ℤ × (ℤ × List ℤ)) × DecompAtom =>
        DecompAtom.evalBool q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair encW encDecompAtom) encBool := by
    have hlia : ComputableInPolyTime
        (fun q : (List ℤ × (ℤ × List ℤ)) × LinAtom => q.2.evalIntBool q.1.1)
        (encPair encW encLinAtom) encBool :=
      computableInPolyTime_linAtom_evalIntBool.comp'
        (ComputableInPolyTime.prod
          ((ComputableInPolyTime.fst (encList encIntBin) encR).comp'
            (ComputableInPolyTime.fst encW encLinAtom))
          (ComputableInPolyTime.snd encW encLinAtom))
    have hlra : ComputableInPolyTime
        (fun q : (List ℤ × (ℤ × List ℤ)) × LinAtom => q.2.evalScaledBool q.1.2.1 q.1.2.2)
        (encPair encW encLinAtom) encBool :=
      computableInPolyTime_linAtom_evalScaledBool.comp'
        (ComputableInPolyTime.prod
          ((ComputableInPolyTime.snd (encList encIntBin) encR).comp'
            (ComputableInPolyTime.fst encW encLinAtom))
          (ComputableInPolyTime.snd encW encLinAtom))
    have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinAtom) (eb := encLinAtom)
      (eg := encW) (ed := encBool)
      (left := fun w a => a.evalIntBool w.1)
      (right := fun w a => a.evalScaledBool w.2.1 w.2.2)
      hlia hlra
    have hto : ComputableInPolyTime
        (fun q : (List ℤ × (ℤ × List ℤ)) × DecompAtom => (q.1, q.2.toSum))
        (encPair encW encDecompAtom)
        (encPair encW (encSum encLinAtom encLinAtom)) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    refine (hsum.comp' hto).of_enc_eq fun q => ?_
    cases q.2 <;> rfl
  have hAtom : ComputableInPolyTime
      (fun q : (ExDecompFormula × (List ℤ × (ℤ × List ℤ))) × DecompAtom =>
        DecompAtom.evalBool (q.1.2.1.take (q.1.1.numFree + q.1.1.numBoundInt)) q.1.2.2.1
          (q.1.2.2.2.take (q.1.1.numFree + q.1.1.numBoundReal)) q.2)
      (encPair encIn encDecompAtom) encBool :=
    hAtomBase.comp'
      (ComputableInPolyTime.prod (hctx.comp' (ComputableInPolyTime.fst encIn encDecompAtom))
        (ComputableInPolyTime.snd encIn encDecompAtom))
  have heval := computableInPolyTime_boolFormula_evalBool (encIn := encIn)
    (v := fun p a =>
      DecompAtom.evalBool (p.2.1.take (p.1.numFree + p.1.numBoundInt)) p.2.2.1
        (p.2.2.2.take (p.1.numFree + p.1.numBoundReal)) a) hbody hAtom
  have hpos : ComputableInPolyTime
      (fun p : ExDecompFormula × (List ℤ × (ℤ × List ℤ)) => decide (0 < p.2.2.1))
      encIn encBool := by
    have hneg := ComputableInPolyTime.intBin_isNeg.comp' hd
    have hzero := ComputableInPolyTime.intBin_isZero.comp' hd
    have hcond := ComputableInPolyTime.bool_and.comp'
      (ComputableInPolyTime.prod (ComputableInPolyTime.bool_not.comp' hneg)
        (ComputableInPolyTime.bool_not.comp' hzero))
    refine hcond.of_enc_eq fun p => ?_
    have hbool : (!decide (p.2.2.1 < 0) && !decide (p.2.2.1 = 0)) = decide (0 < p.2.2.1) := by
      by_cases h1 : p.2.2.1 < 0
      · simp [h1, show ¬(0 < p.2.2.1) by omega]
      · by_cases h2 : p.2.2.1 = 0
        · simp [h2]
        · simp [h1, h2, show 0 < p.2.2.1 by omega]
    rw [hbool]
  exact ComputableInPolyTime.bool_and.comp' (ComputableInPolyTime.prod hpos heval)

/-- Existential satisfiability of separated decompositions `ExDecompFormula` is in `NP`. -/
theorem existentialDecompSat_mem_NP : ExistentialDecompSat ∈ NP encExDecompFormula :=
  mem_NP_of_check (.pair (.list .intBin) (.pair .intBin (.list .intBin)))
    computableInPolyTime_checkDecompSat
    (fun _ _ h => isSat_of_checkDecompSat (K := ℝ) h)
    (fun _ h => exists_checkDecompSat (K := ℝ) h)

/-- Satisfiability of `ExDecompFormula` over `ℝ` and over `ℚ` coincide. -/
theorem existentialDecompSat_eq_QSat : ExistentialDecompSat = ExistentialDecompQSat := by
  ext ψ
  constructor
  · intro h
    obtain ⟨w, hchk, _⟩ := exists_checkDecompSat (K := ℝ) h
    exact isSat_of_checkDecompSat (K := ℚ) hchk
  · intro h
    obtain ⟨w, hchk, _⟩ := exists_checkDecompSat (K := ℚ) h
    exact isSat_of_checkDecompSat (K := ℝ) hchk

/-! ### Existential LIRA and `LIRA_ℚ` Satisfiability (`prop:sat-mixed`) -/

/-- Satisfiability language of existential LIRA formulas over `ℝ`. -/
@[expose] def ExistentialLIRASat : Set ExLIRAFormula :=
  {φ | φ.IsSat ℝ}

/-- Satisfiability language of existential `LIRA_ℚ` formulas over `ℚ`. -/
@[expose] def ExistentialLIRAQSat : Set ExLIRAFormula :=
  {φ | φ.IsSat ℚ}

/-- Polynomial-time reduction from `ExistentialLIRASat` to `ExistentialDecompSat` via
`decomposeLIRA` (`lem:decomposition`). -/
theorem decomposeLIRA_polyTimeReducible :
    PolyTimeReducible encExLIRAFormula encExDecompFormula
      ExistentialLIRASat ExistentialDecompSat :=
  ⟨decomposeLIRA, computableInPolyTime_decomposeLIRA,
    fun φ => (decomposeLIRA_isSat_iff (R := ℝ) φ).symm⟩

/-- Existential LIRA satisfiability over `ℝ` and over `ℚ` coincide. -/
theorem existentialLIRASat_eq_LIRAQSat : ExistentialLIRASat = ExistentialLIRAQSat := by
  ext φ
  change φ.IsSat ℝ ↔ φ.IsSat ℚ
  rw [← decomposeLIRA_isSat_iff (R := ℝ), ← decomposeLIRA_isSat_iff (R := ℚ)]
  exact Set.ext_iff.mp existentialDecompSat_eq_QSat (decomposeLIRA φ)

/-- Existential LIRA satisfiability is in `NP`. -/
theorem existentialLIRASat_mem_NP : ExistentialLIRASat ∈ NP encExLIRAFormula :=
  decomposeLIRA_polyTimeReducible.mem_NP existentialDecompSat_mem_NP

/-- Polynomial-time reduction from `SAT` to existential LIRA satisfiability: encodes each variable
in `φ.vars` as an existentially quantified integer variable and each positive literal as
`0 < x_idx`. -/
def cnfToExLIRA (φ : CNF ℕ) : ExLIRAFormula :=
  let vs := φ.vars
  { freeSorts := []
    boundSorts := vs.map fun _ => true
    body := BoolFormula.conjList (φ.map fun c =>
      BoolFormula.disjList (c.map fun lit =>
        let idx := idxOfList vs lit.1
        let atom := BoolFormula.atom (.lt (.const 0) (.var idx))
        if lit.2 then atom else .not atom)) }

/-- Correctness of `cnfToExLIRA` uniformly over `ℝ` and `ℚ` (any linearly ordered commutative
floor ring). -/
theorem cnfToExLIRA_sat_iff {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R] (φ : CNF ℕ) :
    (cnfToExLIRA φ).IsSat R ↔ φ ∈ SAT := by
  classical
  constructor
  · rintro ⟨z, _, w, _, hbody⟩
    simp only [cnfToExLIRA, BoolFormula.eval_conjList, List.mem_map] at hbody
    let σ : ℕ → Bool := fun v => decide (0 < extend2 z w (idxOfList φ.vars v))
    refine ⟨σ, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [Clause.eval_eq_true_iff]
    have hc' := hbody _ ⟨c, hc, rfl⟩
    rw [BoolFormula.eval_disjList] at hc'
    obtain ⟨ψ, hψ, hψ_eval⟩ := hc'
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hψ
    refine ⟨lit, hlit, ?_⟩
    cases hpol : lit.2
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
      BoolFormula.eval_not,         LIRAAtom.eval_lt,         LIRATerm.eval_const,
        LIRATerm.eval_var,           Int.cast_zero] at hψ_eval
      simp only [σ, decide_eq_false_iff_not]
      exact hψ_eval
    · simp only [hpol, ↓reduceIte, BoolFormula.eval_atom,       LIRAAtom.eval_lt,
        LIRATerm.eval_const, LIRATerm.eval_var,         Int.cast_zero] at hψ_eval
      simp only [σ, decide_eq_true_eq]
      exact hψ_eval
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    let w : Fin (φ.vars.map fun _ => true).length → R := fun k =>
      if σ (φ.vars[k.val]'(by simpa using k.isLt)) then 1 else 0
    have hw_sort : RespectsSorts (φ.vars.map fun _ => true) w := by
      intro i _
      dsimp only [w]
      split_ifs
      · simp
      · simp
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, w, hw_sort, ?_⟩
    simp only [cnfToExLIRA, BoolFormula.eval_conjList, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    rw [BoolFormula.eval_disjList]
    have hc' := hσ c hc
    rw [Clause.eval_eq_true_iff] at hc'
    obtain ⟨lit, hlit, hsat⟩ := hc'
    refine ⟨_, List.mem_map.mpr ⟨lit, hlit, rfl⟩, ?_⟩
    have hvmem : lit.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, lit.2, by simpa using hlit⟩
    obtain ⟨hidx, hget⟩ := idxOfList_spec hvmem
    have hidx' : idxOfList φ.vars lit.1 < (φ.vars.map fun _ => true).length := by simpa using hidx
    have hext : extend2 (Fin.elim0 : Fin 0 → R) w (idxOfList φ.vars lit.1) =
        if σ lit.1 then 1 else 0 := by
      have h0 : 0 + idxOfList φ.vars lit.1 = idxOfList φ.vars lit.1 := zero_add _
      conv_lhs => rw [← h0]
      rw [extend2_right _ _ hidx']
      simp [w, hget]
    cases hpol : lit.2
    · rw [hpol] at hsat
      simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,
        BoolFormula.eval_not,           LIRAAtom.eval_lt, LIRATerm.eval_const, LIRATerm.eval_var,
        Int.cast_zero, hext, hsat, lt_irrefl, not_false_eq_true]
    · rw [hpol] at hsat
      simp only [↓reduceIte, BoolFormula.eval_atom,         LIRAAtom.eval_lt,
          LIRATerm.eval_const, LIRATerm.eval_var,             Int.cast_zero,
        hext, hsat, zero_lt_one]

/-- `cnfToExLIRA` is computable in polynomial time. -/
theorem computableInPolyTime_cnfToExLIRA :
    ComputableInPolyTime cnfToExLIRA encCNF encExLIRAFormula := by
  have hvars : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_vars
  have hboundSorts : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.map fun _ => true) encCNF (encList encBool) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.const (encIn := encPair encUnit encNat) true)
      (ComputableInPolyTime.const ()) hvars
  have hlit : ComputableInPolyTime
      (fun p : List ℕ × Literal ℕ =>
        let idx := idxOfList p.1 p.2.1
        let atom := BoolFormula.atom (.lt (.const 0) (.var idx))
        if p.2.2 then atom else .not atom)
      (encPair (encList encNat) (encPair encNat encBool)) (encBoolFormula encLIRAAtom) := by
    let enc := encPair (encList encNat) (encPair encNat encBool)
    have hidx : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => idxOfList p.1 p.2.1)
        enc encNat :=
      computableInPolyTime_idxOfList.comp'
        (ComputableInPolyTime.prod (ComputableInPolyTime.fst (encList encNat) _)
          ((ComputableInPolyTime.fst encNat encBool).comp'
            (ComputableInPolyTime.snd (encList encNat) (encPair encNat encBool))))
    have htok : ComputableInPolyTime
        (fun p : List ℕ × Literal ℕ => (Sum.inr (Sum.inl (idxOfList p.1 p.2.1)) : LIRATok))
        enc encLIRATok :=
      (ComputableInPolyTime.sumInr encIntBin (encSum encNat (encFinEnum (Fin 3)))).comp'
        ((ComputableInPolyTime.sumInl encNat (encFinEnum (Fin 3))).comp' hidx)
    have hnil : ComputableInPolyTime (fun _ : List ℕ × Literal ℕ => ([] : List LIRATok))
        enc (encList encLIRATok) :=
      ComputableInPolyTime.const []
    have hvarTerm : ComputableInPolyTime
        (fun p : List ℕ × Literal ℕ => LIRATerm.var (idxOfList p.1 p.2.1))
        enc encLIRATerm :=
      ((ComputableInPolyTime.cons encLIRATok).comp'
        (ComputableInPolyTime.prod htok hnil)).of_enc_eq fun _ => rfl
    have hzeroTerm : ComputableInPolyTime (fun _ : List ℕ × Literal ℕ => LIRATerm.const 0)
        enc encLIRATerm :=
      ComputableInPolyTime.const (LIRATerm.const 0)
    have hliraAtom : ComputableInPolyTime
        (fun p : List ℕ × Literal ℕ => LIRAAtom.lt (.const 0) (.var (idxOfList p.1 p.2.1)))
        enc encLIRAAtom :=
      ((ComputableInPolyTime.sumInl (encPair encLIRATerm encLIRATerm)
        (encPair encLIRATerm encLIRATerm)).comp'
        (ComputableInPolyTime.prod hzeroTerm hvarTerm)).of_enc_eq fun _ => rfl
    have hatom := computableInPolyTime_boolFormula_atom hliraAtom
    have hneg := computableInPolyTime_boolFormula_not hatom
    have hpol : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.2.2) enc encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp'
        (ComputableInPolyTime.snd (encList encNat) (encPair encNat encBool))
    exact ComputableInPolyTime.ite hpol hatom hneg
  have hclause : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ =>
        BoolFormula.disjList (p.2.map fun lit =>
          let idx := idxOfList p.1 lit.1
          let atom := BoolFormula.atom (.lt (.const 0) (.var idx))
          if lit.2 then atom else .not atom))
      (encPair (encList encNat) (encList (encPair encNat encBool)))
      (encBoolFormula encLIRAAtom) := by
    have hmapped := ComputableInPolyTime.mapWith hlit
      (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encBool)))
      (ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encBool)))
    exact (computableInPolyTime_boolFormula_disjList encLIRAAtom).comp' hmapped
  have hclauses := ComputableInPolyTime.mapWith hclause hvars
    (ComputableInPolyTime.of_eq (f := fun φ : CNF ℕ => φ) fun _ => rfl)
  have hbody := (computableInPolyTime_boolFormula_conjList encLIRAAtom).comp' hclauses
  have htuple := ComputableInPolyTime.prod
    (ComputableInPolyTime.const (encOut := encList encBool) ([] : List Bool))
    (ComputableInPolyTime.prod hboundSorts hbody)
  exact htuple.of_enc_eq fun _ => rfl

/-- `SAT` polynomial-time reduces to existential LIRA satisfiability over `ℝ` (and `ℚ`). -/
theorem sat_polyTimeReducible_exLIRA {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R] :
    PolyTimeReducible encCNF encExLIRAFormula SAT {φ : ExLIRAFormula | φ.IsSat R} :=
  ⟨cnfToExLIRA, computableInPolyTime_cnfToExLIRA, fun φ => (cnfToExLIRA_sat_iff φ).symm⟩

/-- **Proposition `prop:sat-mixed`** (`main.tex:802-812`):
Satisfiability of existential formulas in Linear Integer Real Arithmetic (LIRA) is `NP`-complete.
-/
theorem existentialLIRASat_npComplete : NPComplete encExLIRAFormula ExistentialLIRASat :=
  ⟨existentialLIRASat_mem_NP,
    CookLevin.SAT_npHard.trans (sat_polyTimeReducible_exLIRA (R := ℝ))⟩

/-- Satisfiability of existential formulas in rational mixed linear arithmetic (`LIRA_ℚ`) is
`NP`-complete. -/
theorem existentialLIRAQSat_npComplete : NPComplete encExLIRAFormula ExistentialLIRAQSat := by
  rw [← existentialLIRASat_eq_LIRAQSat]
  exact existentialLIRASat_npComplete

end Papers.arxiv_2311_04031
