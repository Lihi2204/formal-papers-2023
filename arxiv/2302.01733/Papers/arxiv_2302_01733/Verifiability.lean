module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Cao, Hong Yen Tran, Son Hoang Dau,
   Xun Yi, Emanuele Viterbo, Chen Feng, Yu-Chih Huang, Jingge Zhu, Stanislav Kruglik, Han Mao
   Kiah, "Committed Private Information Retrieval", arXiv:2302.01733,
   https://arxiv.org/abs/2302.01733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Sum
public import Papers.arxiv_2302_01733.BilinearGGM
public import Papers.arxiv_2302_01733.FunctionBinding
public import Papers.arxiv_2302_01733.LaiMalavolta
public import Papers.arxiv_2302_01733.PIR

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Verifiability of Committed PIR in the Generic Bilinear Group and Random Oracle Models (Lemma 2)

This module formalizes **Lemma 2** (`lem:verifiability`, `main.tex:644-647`, Appendix A
`main.tex:810-820`) from Quang Cao et al., *"Committed Private Information Retrieval"*
(`arXiv:2302.01733`), unconditionally under standard Lean axioms in the Type-III generic bilinear
group model (GBGM) and the random oracle model (ROM).

## Main definitions

* `Papers.arxiv_2302_01733.mergedExtractMatrix`, `Papers.arxiv_2302_01733.mergedExtractHash`,
  and `Papers.arxiv_2302_01733.comPIRVerifWinExp`: exponent-level Com-PIR winning predicate.
* `Papers.arxiv_2302_01733.comPIRVerifGameFixedHash` and
  `Papers.arxiv_2302_01733.comPIRHashCollGameFixedHash`: Com-PIR verifiability experiment in the
  Type-III GBGM with a fixed hash function `h`.
* `Papers.arxiv_2302_01733.HashOracleSpec`, `Papers.arxiv_2302_01733.IsBilinearQueryBounded`,
  `Papers.arxiv_2302_01733.IsHashQueryBounded`, and
  `Papers.arxiv_2302_01733.comPIRVerifGameROM`: combined Type-III GBGM + Random Oracle Model
  verifiability experiment for the generic Com-PIR construction with Lai–Malavolta LMC.

## Main results

* `Papers.arxiv_2302_01733.comPIRVerifWinExp_iff_verifWin`: exact equivalence between the
  exponent-level GBGM winning check and `ComPIRScheme.verifWin` on `genericComPIR` with
  `laiMalavoltaLMC`.
* `Papers.arxiv_2302_01733.succProbability_comPIRVerifGameFixedHash_le` and
  `Papers.arxiv_2302_01733.succProbability_comPIRVerifGameFixedHash_id_le`: concrete fixed-hash
  GBGM verifiability reduction and collision-free `m = 1` corollary.
* `Papers.arxiv_2302_01733.succProbability_comPIRVerifGameROM_le` and
  `Papers.arxiv_2302_01733.comPIR_k_verifiable`: **Lemma 2** (`lem:verifiability`), concrete
  and asymptotic $k$-verifiability of the generic Com-PIR construction in the GBGM + ROM.
-/

public section

namespace Papers.arxiv_2302_01733

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomOracle Polynomial
open scoped NNReal ENNReal

/-! ### Exponent-Level Com-PIR Verifiability & Fixed-Hash Reduction -/

/-- Reconstruct the candidate column $\hat{\mathbf{x}}_i$ from adversarial answers of servers in `B`
and honest matrix answers of servers outside `B`. -/
@[expose] def mergedExtractMatrix {F : Type*} [Semiring F] {k m n : ℕ} {Q Aux : Type*}
    [DecidableEq (Fin k)]
    (pir₀ : LinearPIRScheme F k n Q Aux) (X : Matrix (Fin m) (Fin n) F) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (B : Finset (Fin k))
    (advAns : (j : B) → (Fin m → F) × F) : Fin m → F :=
  pir₀.extractMatrix i
    (fun j ↦ if hj : j ∈ B then (advAns ⟨j, hj⟩).1 else pir₀.answerGenMatrix X (qa₀.1 j)) qa₀.2

/-- Reconstruct the candidate hash $\hat{h}_i$ from adversarial hash answers of servers in `B`
and honest hash answers of servers outside `B`. -/
@[expose] def mergedExtractHash {F : Type*} [Semiring F] {k m n : ℕ} {Q Aux : Type*}
    [DecidableEq (Fin k)]
    (pir₀ : LinearPIRScheme F k n Q Aux) (h : (Fin m → F) → F)
    (X : Matrix (Fin m) (Fin n) F) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (B : Finset (Fin k))
    (advAns : (j : B) → (Fin m → F) × F) : F :=
  pir₀.extract i
    (fun j ↦ if hj : j ∈ B then (advAns ⟨j, hj⟩).2
      else pir₀.answerGen (colHashes h X) (qa₀.1 j)) qa₀.2

/-- Exponent-level winning predicate for the generic Com-PIR verifiability experiment
(Definition 8, `main.tex:497-516`) instantiated with the Lai–Malavolta LMC. -/
@[expose] noncomputable def comPIRVerifWinExp {p k m n : ℕ} {Q Aux : Type}
    [DecidableEq (Fin k)]
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux)
    (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (B : Finset (Fin k))
    (α : ZMod p) (advAns : (j : B) → (Fin m → ZMod p) × ZMod p) (v : B → ZMod p) : Bool :=
  let colH := colHashes h X
  let xHat := mergedExtractMatrix pir₀ X i qa₀ B advAns
  let hHat := mergedExtractHash pir₀ h X i qa₀ B advAns
  decide ((∀ j : B,
      lmVerifyExp α ((lmPolyX colH).eval α) (pir₀.coeffVec (qa₀.1 j.1)) (advAns j).2 (v j) = true) ∧
    h xHat = hHat ∧ xHat ≠ fun row ↦ X row i)

/-- **Fidelity bridge**: on any prime-order bilinear group `bg` with honest setup
`lmSetupDet bg n α`, `comPIRVerifWinExp` is equivalent to `ComPIRScheme.verifWin` on
`genericComPIR (laiMalavoltaLMC bg n hn) pir₀ h` whenever every adversarial witness in `B` is
written as `powZMod bg.g₂ (v j)`. -/
theorem comPIRVerifWinExp_iff_verifWin {p k m n : ℕ} {Q Aux : Type}
    [DecidableEq (Fin k)]
    (bg : BilinearGroup p) (hn : 1 ≤ n)
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux) (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (B : Finset (Fin k))
    (α : ZMod p) (advAns : (j : B) → (Fin m → ZMod p) × ZMod p) (v : B → ZMod p) :
    comPIRVerifWinExp pir₀ h X i qa₀ B α advAns v = true ↔
      ComPIRScheme.verifWin X i
        ((genericComPIR (laiMalavoltaLMC bg n hn) pir₀ h).extract
          (lmSetupDet bg n α)
          ((genericComPIR (laiMalavoltaLMC bg n hn) pir₀ h).commitmentGen (lmSetupDet bg n α) X) i
          ((genericComPIR (laiMalavoltaLMC bg n hn) pir₀ h).mergeResponses
            (lmSetupDet bg n α) X qa₀.1 B fun j ↦ (advAns j, BilinearGroup.powZMod bg.g₂ (v j)))
          (qa₀.1, qa₀.2)) = true := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  have hpp : lmSetupDet bg n α ∈ (laiMalavoltaLMC bg n hn).setup.support :=
    lmSetupDet_mem_lmSetup_support bg n α
  let cpir := genericComPIR (laiMalavoltaLMC bg n hn) pir₀ h
  let aw := cpir.mergeResponses (lmSetupDet bg n α) X qa₀.1 B
    fun j ↦ (advAns j, BilinearGroup.powZMod bg.g₂ (v j))
  have hver_all :
      (∀ j : Fin k, (laiMalavoltaLMC bg n hn).verify (lmSetupDet bg n α)
          (lmCommit bg (lmSetupDet bg n α) (colHashes h X))
          (pir₀.coeffVec (qa₀.1 j)) (aw j).1.2 (aw j).2 = true) ↔
        ∀ j : B, lmVerifyExp α ((lmPolyX (colHashes h X)).eval α)
          (pir₀.coeffVec (qa₀.1 j.1)) (advAns j).2 (v j) = true := by
    constructor
    · intro hall j
      have hj := hall j.1
      dsimp only [aw, cpir] at hj
      rw [ComPIRScheme.mergeResponses_of_mem _ _ _ _ _ _ j.2, laiMalavoltaLMC_verify,
        lmCommit_lmSetupDet, lmVerify_iff_exponent] at hj
      rw [lmVerifyExp_eq_true_iff]
      exact hj
    · intro hB j
      by_cases hj : j ∈ B
      · have hBj := hB ⟨j, hj⟩
        rw [lmVerifyExp_eq_true_iff] at hBj
        dsimp only [aw, cpir]
        rw [ComPIRScheme.mergeResponses_of_mem _ _ _ _ _ _ hj, laiMalavoltaLMC_verify,
          lmCommit_lmSetupDet, lmVerify_iff_exponent]
        exact hBj
      · dsimp only [aw, cpir]
        rw [ComPIRScheme.mergeResponses_of_notMem _ _ _ _ _ _ hj, genericComPIR_answerGen,
          genericComPIR_witnessGen]
        rw [pir₀.answerGen_eq (colHashes h X) (qa₀.1 j)]
        exact laiMalavoltaLMC_isCorrect bg n hn (lmSetupDet bg n α) hpp
          (colHashes h X) (pir₀.coeffVec (qa₀.1 j))
  have hxEq : pir₀.extractMatrix i (fun j ↦ (aw j).1.1) qa₀.2 =
      mergedExtractMatrix pir₀ X i qa₀ B advAns := by
    unfold mergedExtractMatrix
    congr 1; funext j
    by_cases hj : j ∈ B
    · simp only [aw, ComPIRScheme.mergeResponses_of_mem _ _ _ _ _ _ hj, hj, ↓reduceDIte]
    · simp only [aw, cpir, ComPIRScheme.mergeResponses_of_notMem _ _ _ _ _ _ hj,
        genericComPIR_answerGen, hj, ↓reduceDIte]
  have hhEq : pir₀.extract i (fun j ↦ (aw j).1.2) qa₀.2 =
      mergedExtractHash pir₀ h X i qa₀ B advAns := by
    unfold mergedExtractHash
    congr 1; funext j
    by_cases hj : j ∈ B
    · simp only [aw, ComPIRScheme.mergeResponses_of_mem _ _ _ _ _ _ hj, hj, ↓reduceDIte]
    · simp only [aw, cpir, ComPIRScheme.mergeResponses_of_notMem _ _ _ _ _ _ hj,
        genericComPIR_answerGen, hj, ↓reduceDIte]
  simp only [comPIRVerifWinExp, decide_eq_true_eq, ComPIRScheme.verifWin_eq_true_iff]
  change (∀ j : B, lmVerifyExp α ((lmPolyX (colHashes h X)).eval α)
      (pir₀.coeffVec (qa₀.1 j.1)) (advAns j).2 (v j) = true) ∧
    h (mergedExtractMatrix pir₀ X i qa₀ B advAns) = mergedExtractHash pir₀ h X i qa₀ B advAns ∧
    mergedExtractMatrix pir₀ X i qa₀ B advAns ≠ (fun row ↦ X row i) ↔
    ∃ y, (if ∀ j : Fin k, (laiMalavoltaLMC bg n hn).verify (lmSetupDet bg n α)
          (lmCommit bg (lmSetupDet bg n α) (colHashes h X))
          (pir₀.coeffVec (qa₀.1 j)) (aw j).1.2 (aw j).2 = true then
        if h (pir₀.extractMatrix i (fun j ↦ (aw j).1.1) qa₀.2) =
            pir₀.extract i (fun j ↦ (aw j).1.2) qa₀.2 then
          some (pir₀.extractMatrix i (fun j ↦ (aw j).1.1) qa₀.2)
        else none
      else none) = some y ∧ y ≠ fun row ↦ X row i
  constructor
  · rintro ⟨hv, hhash, hne⟩
    refine ⟨mergedExtractMatrix pir₀ X i qa₀ B advAns, ?_, hne⟩
    rw [ite_eq_left (hver_all.mpr hv), hxEq, hhEq, ite_eq_left hhash]
  · rintro ⟨y, hext, hne⟩
    split_ifs at hext with hv hhash
    · injection hext with hy
      rw [hxEq] at hy hhash
      rw [hhEq] at hhash
      subst hy
      exact ⟨hver_all.mp hv, hhash, hne⟩

/-- Exponent-level Appendix A dichotomy: whenever `pir₀` is correct and `comPIRVerifWinExp` holds,
either `xHat ≠ x_i ∧ h xHat = h x_i` (hash collision) or some server `j ∈ B` forged a verified
wrong hash answer. -/
private theorem comPIRVerifWinExp_dichotomy {p k m n : ℕ} {Q Aux : Type}
    [DecidableEq (Fin k)]
    {pir₀ : LinearPIRScheme (ZMod p) k n Q Aux} (hPIR : pir₀.IsCorrect)
    (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (hqa₀ : qa₀ ∈ (pir₀.queriesGen i).support)
    (B : Finset (Fin k)) (α : ZMod p)
    (advAns : (j : B) → (Fin m → ZMod p) × ZMod p) (v : B → ZMod p)
    (hwin : comPIRVerifWinExp pir₀ h X i qa₀ B α advAns v = true) :
    (mergedExtractMatrix pir₀ X i qa₀ B advAns ≠ (fun row ↦ X row i) ∧
        h (mergedExtractMatrix pir₀ X i qa₀ B advAns) = colHashes h X i) ∨
      ∃ j : B,
        lmVerifyExp α ((lmPolyX (colHashes h X)).eval α)
          (pir₀.coeffVec (qa₀.1 j.1)) (advAns j).2 (v j) = true ∧
        (advAns j).2 ≠ ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes h X r := by
  simp only [comPIRVerifWinExp, decide_eq_true_eq] at hwin
  obtain ⟨hver, hhash, hne⟩ := hwin
  by_cases hheq : mergedExtractHash pir₀ h X i qa₀ B advAns = colHashes h X i
  · left
    exact ⟨hne, hhash.trans hheq⟩
  · right
    have hbad : ∃ j : Fin k,
        (if hj : j ∈ B then (advAns ⟨j, hj⟩).2 else pir₀.answerGen (colHashes h X) (qa₀.1 j)) ≠
          pir₀.answerGen (colHashes h X) (qa₀.1 j) := by
      by_contra hall
      push Not at hall
      have hfun : (fun j : Fin k ↦ if hj : j ∈ B then (advAns ⟨j, hj⟩).2
            else pir₀.answerGen (colHashes h X) (qa₀.1 j)) =
          fun j : Fin k ↦ pir₀.answerGen (colHashes h X) (qa₀.1 j) := funext hall
      apply hheq
      unfold mergedExtractHash
      rw [hfun]
      exact hPIR i (colHashes h X) qa₀ hqa₀
    obtain ⟨j, hj⟩ := hbad
    have hjB : j ∈ B := by
      by_contra hnot
      exact hj (by simp [hnot])
    refine ⟨⟨j, hjB⟩, hver ⟨j, hjB⟩, ?_⟩
    rw [← pir₀.answerGen_eq (colHashes h X) (qa₀.1 j)]
    simpa [hjB] using hj

/-- Compute the commitment label $L_1(f_{\mathbf{x}}(\alpha))$ using `n + 1` bilinear-group queries
from an `LMGGMInput`. -/
private def computeCommitOrb {p n : ℕ} {S₁ S₂ S_T : Type}
    (inp : LMGGMInput n S₁ S₂ S_T) (x : Fin n → ZMod p) :
    ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) S₁ := do
  let acc0 ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T) (.label₁ 0)
  (List.finRange n).foldlM (fun acc j ↦ do
    let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
      (.op₁ acc (inp.g1Pow j) 1 (x j))
    return res.getD acc) acc0

private theorem isQueryBounded_foldlM_op1 {p n : ℕ} {S₁ S₂ S_T : Type}
    (inp : LMGGMInput n S₁ S₂ S_T) (x : Fin n → ZMod p) :
    ∀ (l : List (Fin n)) (acc : S₁),
      (l.foldlM (fun a j ↦ do
        let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
          (.op₁ a (inp.g1Pow j) 1 (x j))
        return res.getD a) acc).IsQueryBounded l.length
  | [], acc => IsCostBounded.pure acc 0
  | j :: l, acc => by
    rw [List.foldlM_cons]
    have h1 : (do
        let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
          (.op₁ acc (inp.g1Pow j) 1 (x j))
        return res.getD acc).IsQueryBounded 1 :=
      ((ProbOracleComp.IsQueryBounded.query
        (spec := BilinearGroupOracleSpec p S₁ S₂ S_T) (.op₁ acc (inp.g1Pow j) 1 (x j))).bind
        fun res ↦ IsCostBounded.pure (res.getD acc) 0).mono (by omega)
    exact (h1.bind fun init ↦ isQueryBounded_foldlM_op1 inp x l init).mono
      (by simp only [List.length_cons]; omega)

private theorem isQueryBounded_computeCommitOrb {p n : ℕ} {S₁ S₂ S_T : Type}
    (inp : LMGGMInput n S₁ S₂ S_T) (x : Fin n → ZMod p) :
    (computeCommitOrb inp x).IsQueryBounded (n + 1) := by
  have h := (ProbOracleComp.IsQueryBounded.query
    (spec := BilinearGroupOracleSpec p S₁ S₂ S_T) (.label₁ 0)).bind fun acc0 ↦
    isQueryBounded_foldlM_op1 inp x (List.finRange n) acc0
  rw [List.length_finRange] at h
  exact h.mono (by omega)

private theorem runBilinearLabeled_foldlM_op1 {p n : ℕ} {S₁ S₂ S_T : Type}
    (L₁ : ZMod p ↪ S₁) (L₂ : ZMod p ↪ S₂) (L_T : ZMod p ↪ S_T) (α : ZMod p)
    (x : Fin n → ZMod p) :
    ∀ (l : List (Fin n)) (s : ZMod p),
      runBilinearLabeled L₁ L₂ L_T
        (l.foldlM (fun a j ↦ do
          let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
            (.op₁ a ((mkLMGGMInput L₁ L₂ L_T n α).g1Pow j) 1 (x j))
          return res.getD a) (L₁ s)) =
      PMF.pure (L₁ (s + (l.map fun j ↦ x j * α ^ (j.val + 1)).sum))
  | [], s => by
    simp [runBilinearLabeled_pure]
  | j :: l, s => by
    have hpi (z : ZMod p) : Function.partialInv (L₁ : ZMod p → S₁) (L₁ z) = some z :=
      Function.partialInv_left L₁.injective z
    have hstep :
        runBilinearLabeled L₁ L₂ L_T
          (do
            let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
              (.op₁ (L₁ s) ((mkLMGGMInput L₁ L₂ L_T n α).g1Pow j) 1 (x j))
            return res.getD (L₁ s)) =
          PMF.pure (L₁ (s + x j * α ^ (j.val + 1))) := by
      rw [runBilinearLabeled_bind, runBilinearLabeled_query, mkLMGGMInput_g1Pow, bgAnswer_op₁,
        hpi, hpi]
      simp [runBilinearLabeled_pure, mul_comm (x j)]
    rw [List.foldlM_cons]
    have hbind :
        runBilinearLabeled L₁ L₂ L_T
          ((do
              let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
                (.op₁ (L₁ s) ((mkLMGGMInput L₁ L₂ L_T n α).g1Pow j) 1 (x j))
              return res.getD (L₁ s)) >>= fun a ↦
            l.foldlM (fun a j ↦ do
              let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
                (.op₁ a ((mkLMGGMInput L₁ L₂ L_T n α).g1Pow j) 1 (x j))
              return res.getD a) a) =
        (PMF.pure (L₁ (s + x j * α ^ (j.val + 1)))).bind fun a ↦
          runBilinearLabeled L₁ L₂ L_T
            (l.foldlM (fun a j ↦ do
              let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
                (.op₁ a ((mkLMGGMInput L₁ L₂ L_T n α).g1Pow j) 1 (x j))
              return res.getD a) a) := by
      rw [runBilinearLabeled_bind, hstep]
    rw [hbind, PMF.pure_bind, runBilinearLabeled_foldlM_op1 L₁ L₂ L_T α x l]
    simp only [List.map_cons, List.sum_cons, add_assoc]

private theorem runBilinearLabeled_computeCommitOrb {p n : ℕ} {S₁ S₂ S_T : Type}
    (L₁ : ZMod p ↪ S₁) (L₂ : ZMod p ↪ S₂) (L_T : ZMod p ↪ S_T) (α : ZMod p)
    (x : Fin n → ZMod p) :
    runBilinearLabeled L₁ L₂ L_T (computeCommitOrb (mkLMGGMInput L₁ L₂ L_T n α) x) =
      PMF.pure (L₁ ((lmPolyX x).eval α)) := by
  have hhead :
      runBilinearLabeled L₁ L₂ L_T
        (ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T) (.label₁ 0)) =
      PMF.pure (L₁ 0) := by
    rw [runBilinearLabeled_query, bgAnswer_label₁]
  have hbind :
      runBilinearLabeled L₁ L₂ L_T (computeCommitOrb (mkLMGGMInput L₁ L₂ L_T n α) x) =
        (PMF.pure (L₁ 0)).bind fun acc0 ↦
          runBilinearLabeled L₁ L₂ L_T
            ((List.finRange n).foldlM (fun a j ↦ do
              let res ← ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T)
                (.op₁ a ((mkLMGGMInput L₁ L₂ L_T n α).g1Pow j) 1 (x j))
              return res.getD a) acc0) := by
    unfold computeCommitOrb
    rw [runBilinearLabeled_bind, hhead]
  rw [hbind, PMF.pure_bind, runBilinearLabeled_foldlM_op1 L₁ L₂ L_T α x (List.finRange n) 0,
    zero_add, eval_lmPolyX, Fin.sum_univ_def]

/-- Fixed-hash GBGM verifiability game for the generic Com-PIR construction with Lai–Malavolta LMC.
The adversary receives the Lai–Malavolta setup labels `mkLMGGMInput L₁ L₂ L_T n α`, the honest
database commitment `L₁ (f_{colHashes h X}(α))`, and the PIR queries `(qs j)_{j ∈ B}` for the
corrupted coalition `B`, queries the Type-III bilinear group oracle, and outputs answers and
witnesses for servers in `B`. -/
@[expose] noncomputable def comPIRVerifGameFixedHash
    {p k m n : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [DecidableEq (Fin k)]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux)
    (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n) (B : Finset (Fin k))
    (A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)) : Game :=
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
    (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (pir₀.queriesGen i).bind fun qa₀ ↦
            (runBilinearLabeled L₁ L₂ L_T
              (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes h X)).eval α))
                fun j ↦ qa₀.1 j.1)).map fun advResp ↦
              decide (∃ v : B → ZMod p,
                (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                comPIRVerifWinExp pir₀ h X i qa₀ B α (fun j ↦ (advResp j).1) v = true)

/-- Hash-collision sub-event game for a fixed hash function `h`: the adversary induces an extracted
column `xHat ≠ x_i` with `h xHat = h x_i`. -/
@[expose] noncomputable def comPIRHashCollGameFixedHash
    {p k m n : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Fintype S₂] [Fintype S_T]
    [DecidableEq (Fin k)]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux)
    (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n) (B : Finset (Fin k))
    (A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)) : Game :=
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
    (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
          (pir₀.queriesGen i).bind fun qa₀ ↦
            (runBilinearLabeled L₁ L₂ L_T
              (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes h X)).eval α))
                fun j ↦ qa₀.1 j.1)).map fun advResp ↦
              decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
                  (fun row ↦ X row i) ∧
                h (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
                  colHashes h X i)

/-- Per-query-tuple GBGM bound for Event 2 (at least one server `j ∈ B` produces a verified
incorrect hash answer against the honest commitment `L₁ (f_{colH}(α))`). -/
private theorem lmForgeryEvent_le {p k m n T : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Nonempty (ZMod p ↪ S₁)]
    [Fintype S₂] [DecidableEq S₂] [Nonempty (ZMod p ↪ S₂)]
    [Fintype S_T] [Nonempty (ZMod p ↪ S_T)]
    [DecidableEq (Fin k)]
    (hp : p.Prime) (hn : 1 ≤ n)
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux)
    (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (qa₀ : (Fin k → Q) × Aux) (B : Finset (Fin k))
    {A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)}
    (hA : ∀ inp com qs, (A inp com qs).IsQueryBounded T) :
    ((PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
        (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
            (runBilinearLabeled L₁ L₂ L_T
              (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes h X)).eval α))
                fun j ↦ qa₀.1 j.1)).map fun advResp ↦
              decide (∃ v : B → ZMod p,
                (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                ∃ j : B,
                  lmVerifyExp α ((lmPolyX (colHashes h X)).eval α)
                    (pir₀.coeffVec (qa₀.1 j.1)) (advResp j).1.2 (v j) = true ∧
                  (advResp j).1.2 ≠
                    ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes h X r)) true ≤
      ((((((3 * T + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) /
        p : ℝ≥0)) : ℝ≥0∞) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let colH := colHashes h X
  let W : ZMod p → (B → ZMod p) → (Empty → ZMod p) → (B → ZMod p) → Bool :=
    fun α ys _ v ↦
      decide (∃ j : B,
        lmVerifyExp α ((lmPolyX colH).eval α) (pir₀.coeffVec (qa₀.1 j.1)) (ys j) (v j) = true ∧
        ys j ≠ ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colH r)
  let A' : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((B → ZMod p) × (Empty → S₁) × (B → S₂)) :=
    fun inp ↦ do
      let com ← computeCommitOrb inp colH
      let advResp ← A inp com (fun j ↦ qa₀.1 j.1)
      return (fun j ↦ (advResp j).1.2, (Empty.elim : Empty → S₁), fun j ↦ (advResp j).2)
  have hA' : ∀ inp, (A' inp).IsQueryBounded (T + n + 1) := by
    intro inp
    have hb := (isQueryBounded_computeCommitOrb inp colH).bind fun com ↦
      (hA inp com (fun j ↦ qa₀.1 j.1)).bind fun advResp ↦
        IsCostBounded.pure
          (fun j ↦ (advResp j).1.2, (Empty.elim : Empty → S₁), fun j ↦ (advResp j).2) 0
    exact hb.mono (by omega)
  have heq :
      ((PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
        (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
          (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
            (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
              (runBilinearLabeled L₁ L₂ L_T
                (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX colH).eval α))
                  fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                decide (∃ v : B → ZMod p,
                  (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                  ∃ j : B,
                    lmVerifyExp α ((lmPolyX colH).eval α)
                      (pir₀.coeffVec (qa₀.1 j.1)) (advResp j).1.2 (v j) = true ∧
                    (advResp j).1.2 ≠
                      ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colH r)) =
      lmBilinearGame inferInstance inferInstance inferInstance W A' := by
    rw [lmBilinearGame_eq_bind]
    refine congrArg _ (funext fun L₁ ↦ congrArg _ (funext fun L₂ ↦
      congrArg _ (funext fun L_T ↦ congrArg _ (funext fun α ↦ ?_))))
    have hrun :
        runBilinearLabeled L₁ L₂ L_T (A' (mkLMGGMInput L₁ L₂ L_T n α)) =
          (runBilinearLabeled L₁ L₂ L_T
            (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX colH).eval α))
              fun j ↦ qa₀.1 j.1)).map fun advResp ↦
            (fun j ↦ (advResp j).1.2, (Empty.elim : Empty → S₁), fun j ↦ (advResp j).2) := by
      have hc := runBilinearLabeled_computeCommitOrb L₁ L₂ L_T α colH
      dsimp only [A']
      rw [runBilinearLabeled_bind, hc, PMF.pure_bind]
      simp only [runBilinearLabeled_bind, runBilinearLabeled_pure, PMF.map, Function.comp_def]
    rw [hrun, PMF.map_comp]
    congr 1
    funext advResp
    simp only [Function.comp_def, W, decide_eq_decide, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, hW⟩
      exact ⟨Empty.elim, v, fun e ↦ Empty.elim e, hv, hW⟩
    · rintro ⟨_, v, _, hv, hW⟩
      exact ⟨v, hv, hW⟩
  rw [heq]
  have hroot : ∀ (ys : B → ZMod p) (P₁ : Empty → (ZMod p)[X]) (P₂ : B → (ZMod p)[X]),
      (∀ e, (P₁ e).natDegree ≤ n) →
      (∀ j, (P₂ j).natDegree ≤ 2 * n ∧ (P₂ j).coeff (n + 1) = 0) →
      (Finset.univ.filter fun α : ZMod p ↦
        W α ys (fun e ↦ (P₁ e).eval α) (fun j ↦ (P₂ j).eval α) = true).card ≤
      B.card * (2 * n) := by
    intro ys P₁ P₂ _ hP₂
    let S (j : B) : Finset (ZMod p) :=
      Finset.univ.filter fun α : ZMod p ↦
        lmVerifyExp α ((lmPolyX colH).eval α) (pir₀.coeffVec (qa₀.1 j.1)) (ys j)
          ((P₂ j).eval α) = true ∧
        ys j ≠ ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colH r
    have hsub : (Finset.univ.filter fun α : ZMod p ↦
        W α ys (fun e ↦ (P₁ e).eval α) (fun j ↦ (P₂ j).eval α) = true) ⊆
        Finset.univ.biUnion S := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, decide_eq_true_eq] at hα
      obtain ⟨j, hjv, hjne⟩ := hα
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [S, hjv, hjne]⟩
    have hcardS (j : B) : (S j).card ≤ 2 * n := by
      by_cases hne : ys j ≠ ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colH r
      · let c := pir₀.coeffVec (qa₀.1 j.1)
        let R : (ZMod p)[X] := lmPolyC c * lmPolyX colH - C (ys j) * Polynomial.X ^ (n + 1) - P₂ j
        have hRne : R ≠ 0 := by
          intro hR0
          have hc := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff (n + 1)) hR0
          simp only [R, coeff_sub, coeff_mul_lmPolyC_lmPolyX, coeff_C_mul_X_pow, ↓reduceIte,
            (hP₂ j).2, sub_zero, coeff_zero] at hc
          exact hne (sub_eq_zero.mp hc).symm
        have hRdeg : R.natDegree ≤ 2 * n := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hP₂ j).1)
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_mul_le (p := lmPolyC c) (q := lmPolyX colH)).trans
              (by have := natDegree_lmPolyC_le c; have := natDegree_lmPolyX_le colH; omega)
          · exact (Polynomial.natDegree_C_mul_X_pow_le (ys j) (n + 1)).trans (by omega)
        have hsub' : S j ⊆ Finset.univ.filter fun α : ZMod p ↦ R.eval α = 0 := by
          intro α hα
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            lmVerifyExp_eq_true_iff] at hα ⊢
          simp only [R, c, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
          rw [mul_comm ((lmPolyC _).eval α), hα.1]
          ring
        exact (Finset.card_le_card hsub').trans (card_filter_poly_eval_zero_le hp hRne hRdeg)
      · have hemp : S j = ∅ := by
          ext α; simp [S, hne]
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    calc (Finset.univ.filter fun α : ZMod p ↦
            W α ys (fun e ↦ (P₁ e).eval α) (fun j ↦ (P₂ j).eval α) = true).card
        ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ j : B, (S j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : B, 2 * n := Finset.sum_le_sum fun j _ ↦ hcardS j
      _ = B.card * (2 * n) := by simp
  have hmain := succProbability_lmBilinearGame_le inferInstance inferInstance inferInstance
    hp W hA' (B.card * (2 * n)) hroot
  have hcard : 3 * (T + n + 1) + 3 * n + 3 + Fintype.card Empty + Fintype.card B =
      3 * T + 6 * n + 6 + B.card := by
    simp only [Fintype.card_empty, Fintype.card_coe]; omega
  rw [hcard] at hmain
  have htop : lmBilinearGame inferInstance inferInstance inferInstance W A' true ≠ ⊤ :=
    ne_of_lt ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top)
  rw [← ENNReal.coe_toNNReal htop]
  exact ENNReal.coe_le_coe.mpr hmain

private theorem pmf_pure_decide_le_add_of_imp {P Q R : Prop} [Decidable P] [Decidable Q]
    [Decidable R] (h : P → Q ∨ R) :
    (PMF.pure (decide P) true : ℝ≥0∞) ≤ PMF.pure (decide Q) true + PMF.pure (decide R) true := by
  by_cases hp : P
  · rcases h hp with hq | hr
    · simp only [PMF.pure_apply, decide_eq_true_eq.mpr hp, decide_eq_true_eq.mpr hq, ↓reduceIte]
      exact le_self_add
    · simp only [PMF.pure_apply, decide_eq_true_eq.mpr hp, decide_eq_true_eq.mpr hr, ↓reduceIte]
      exact le_add_self
  · simp only [PMF.pure_apply, decide_eq_false_iff_not.mpr hp, Bool.true_eq_false, ↓reduceIte]
    exact zero_le

private theorem pmf_bind_apply_eq_zero_of {α β : Type*} (μ : PMF α) (f : α → PMF β) (b : β)
    (h : ∀ a, f a b = 0) : (μ.bind f) b = 0 := by
  rw [PMF.bind_apply]
  exact tsum_eq_zero_iff.mpr fun a ↦ by rw [h a, mul_zero]

/-- **Concrete Lemma 2 (Fixed-Hash GBGM Reduction)**: for any correct linear PIR scheme `pir₀`,
prime `p`, dimension `n ≥ 1`, fixed hash `h`, database `X`, target index `i`, coalition `B`, and
`T`-query bilinear-group adversary `A`, the verifiability winning probability is bounded by the
hash-collision probability plus the GBGM Lai–Malavolta forgery bound. -/
theorem succProbability_comPIRVerifGameFixedHash_le
    {p k m n T : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [DecidableEq (Fin k)]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (hp : p.Prime) (hn : 1 ≤ n)
    {pir₀ : LinearPIRScheme (ZMod p) k n Q Aux} (hPIR : pir₀.IsCorrect)
    (h : (Fin m → ZMod p) → ZMod p)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n) (B : Finset (Fin k))
    {A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)}
    (hA : ∀ inp com qs, (A inp com qs).IsQueryBounded T) :
    (comPIRVerifGameFixedHash hS₁ hS₂ hST pir₀ h X i B A).succProbability ≤
      (comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ h X i B A).succProbability +
      (((3 * T + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) / p := by
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  let gForg : Game :=
    (pir₀.queriesGen i).bind fun qa₀ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
        (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
          (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
            (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
              (runBilinearLabeled L₁ L₂ L_T
                (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes h X)).eval α))
                  fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                decide (∃ v : B → ZMod p,
                  (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                  ∃ j : B,
                    lmVerifyExp α ((lmPolyX (colHashes h X)).eval α)
                      (pir₀.coeffVec (qa₀.1 j.1)) (advResp j).1.2 (v j) = true ∧
                    (advResp j).1.2 ≠
                      ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes h X r)
  have hsplit : comPIRVerifGameFixedHash hS₁ hS₂ hST pir₀ h X i B A true ≤
      comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ h X i B A true + gForg true := by
    have hcomm : gForg =
        (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
          (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
            (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
              (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
                (pir₀.queriesGen i).bind fun qa₀ ↦
                  (runBilinearLabeled L₁ L₂ L_T
                    (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes h X)).eval α))
                      fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                    decide (∃ v : B → ZMod p,
                      (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                      ∃ j : B,
                        lmVerifyExp α ((lmPolyX (colHashes h X)).eval α)
                          (pir₀.coeffVec (qa₀.1 j.1)) (advResp j).1.2 (v j) = true ∧
                        (advResp j).1.2 ≠
                          ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes h X r) := by
      dsimp only [gForg]
      rw [PMF.bind_comm (pir₀.queriesGen i)]
      refine congrArg _ (funext fun L₁ ↦ ?_)
      rw [PMF.bind_comm (pir₀.queriesGen i)]
      refine congrArg _ (funext fun L₂ ↦ ?_)
      rw [PMF.bind_comm (pir₀.queriesGen i)]
      refine congrArg _ (funext fun L_T ↦ ?_)
      rw [PMF.bind_comm (pir₀.queriesGen i)]
    rw [hcomm]
    unfold comPIRVerifGameFixedHash comPIRHashCollGameFixedHash
    refine PMF.bind_apply_le_add_on_support _ true fun L₁ _ ↦
      PMF.bind_apply_le_add_on_support _ true fun L₂ _ ↦
        PMF.bind_apply_le_add_on_support _ true fun L_T _ ↦
          PMF.bind_apply_le_add_on_support _ true fun α _ ↦
            PMF.bind_apply_le_add_on_support _ true fun qa₀ hqa₀ ↦ ?_
    simp only [PMF.map]
    refine PMF.bind_apply_le_add_on_support _ true fun advResp _ ↦
      pmf_pure_decide_le_add_of_imp fun ⟨v, hvL, hvWin⟩ ↦ ?_
    rcases comPIRVerifWinExp_dichotomy hPIR h X i qa₀ hqa₀ B α
        (fun j ↦ (advResp j).1) v hvWin with hcoll | hforg
    · exact Or.inl hcoll
    · exact Or.inr ⟨v, hvL, hforg⟩
  have hforgLe : gForg true ≤
      ((((((3 * T + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) /
        p : ℝ≥0)) : ℝ≥0∞) :=
    PMF.bind_apply_le_on_support _ fun qa₀ _ ↦ lmForgeryEvent_le hp hn pir₀ h X qa₀ B hA
  have hle := hsplit.trans (add_le_add le_rfl hforgLe)
  have hhc : comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ h X i B A true ≠ ⊤ :=
    ne_of_lt ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top)
  have htot :
      comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ h X i B A true +
        ((((((3 * T + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) /
          p : ℝ≥0)) : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hhc, ENNReal.coe_ne_top⟩
  calc (comPIRVerifGameFixedHash hS₁ hS₂ hST pir₀ h X i B A).succProbability
      ≤ (comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ h X i B A true +
          ((((((3 * T + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) /
            p : ℝ≥0)) : ℝ≥0∞)).toNNReal := ENNReal.toNNReal_mono htot hle
    _ = _ := by rw [ENNReal.toNNReal_add hhc ENNReal.coe_ne_top, ENNReal.toNNReal_coe]

/-- **Collision-free `m = 1` corollary**: when each record is a single field element (`m = 1`) and
`h = fun v ↦ v 0` is injective, hash collisions are impossible and verifiability holds purely in the
Type-III GBGM without any hash assumption. -/
theorem succProbability_comPIRVerifGameFixedHash_id_le
    {p k n T : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [DecidableEq (Fin k)]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (hp : p.Prime) (hn : 1 ≤ n)
    {pir₀ : LinearPIRScheme (ZMod p) k n Q Aux} (hPIR : pir₀.IsCorrect)
    (X : Matrix (Fin 1) (Fin n) (ZMod p)) (i : Fin n) (B : Finset (Fin k))
    {A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((j : B) → ((Fin 1 → ZMod p) × ZMod p) × S₂)}
    (hA : ∀ inp com qs, (A inp com qs).IsQueryBounded T) :
    (comPIRVerifGameFixedHash hS₁ hS₂ hST pir₀ (fun v ↦ v 0) X i B A).succProbability ≤
      (((3 * T + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) / p := by
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  have hzero :
      (comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ (fun v ↦ v 0) X i B A).succProbability = 0 := by
    have h0 : comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ (fun v ↦ v 0) X i B A true = 0 := by
      unfold comPIRHashCollGameFixedHash
      refine pmf_bind_apply_eq_zero_of _ _ true fun L₁ ↦
        pmf_bind_apply_eq_zero_of _ _ true fun L₂ ↦
          pmf_bind_apply_eq_zero_of _ _ true fun L_T ↦
            pmf_bind_apply_eq_zero_of _ _ true fun α ↦
              pmf_bind_apply_eq_zero_of _ _ true fun qa₀ ↦ ?_
      rw [PMF.map]
      refine pmf_bind_apply_eq_zero_of _ _ true fun advResp ↦ ?_
      have hfalse : ¬ (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
            (fun row ↦ X row i) ∧
          mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) 0 =
            colHashes (fun v ↦ v 0) X i) := by
        rintro ⟨hne, heq⟩
        apply hne
        funext row
        fin_cases row
        exact heq
      simp only [PMF.pure_apply, Function.comp_def, decide_eq_false_iff_not.mpr hfalse,
        Bool.true_eq_false, ↓reduceIte]
    change (comPIRHashCollGameFixedHash hS₁ hS₂ hST pir₀ (fun v ↦ v 0) X i B A true).toNNReal = 0
    simp [h0]
  simpa only [hzero, zero_add] using
    succProbability_comPIRVerifGameFixedHash_le hS₁ hS₂ hST hp hn hPIR (fun v ↦ v 0) X i B hA

/-! ### Combined GBGM + Random Oracle Model ($k$-Verifiability, Lemma 2) -/

/-- Random oracle specification for hashing database columns in `Fin m → ZMod p` to `ZMod p`. -/
abbrev HashOracleSpec (p m : ℕ) : OracleSpec (Fin m → ZMod p) :=
  fun _ ↦ ZMod p

/-- Combined adversary query bound on bilinear-group oracle queries. -/
@[expose] def IsBilinearQueryBounded {p m : ℕ} {S₁ S₂ S_T α : Type}
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α)
    (T_G : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))) prog T_G

/-- Combined adversary query bound on random-oracle hash queries. -/
@[expose] def IsHashQueryBounded {p m : ℕ} {S₁ S₂ S_T α : Type}
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α)
    (T_H : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))) prog T_H

/-- Run a combined GBGM + ROM program against fixed group labelings `(L₁, L₂, L_T)` and hash
function `H`. -/
@[expose] noncomputable def runBilinearAndHash {p m : ℕ} {S₁ S₂ S_T α : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)
    (H : (Fin m → ZMod p) → ZMod p)
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α) :
    PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      (OracleComp.sumHandler (fun q ↦ PMF.pure (bgAnswer L₁ L₂ L_T q))
        (fun q ↦ PMF.pure (H q))))
    prog

/-- **Com-PIR verifiability experiment in the combined Type-III GBGM + Random Oracle Model**
(Definition 8 & Lemma 2, `main.tex:497-516`, `644-647`): samples a uniform random oracle
`H : (Fin m → ZMod p) → ZMod p`, uniform bilinear group labelings `(L₁, L₂, L_T)`, uniform trapdoor
`α : ZMod p`, and PIR queries `qa₀ ← pir₀.queriesGen i`, then runs adaptive adversary `A` with
access to both the bilinear group oracle and `H` and checks whether the client accepts an
incorrect record $\hat{\mathbf{x}}_i \ne \mathbf{x}_i$. -/
@[expose] noncomputable def comPIRVerifGameROM
    {p k m n : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [DecidableEq (Fin k)]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n) (B : Finset (Fin k))
    (A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)) : Game :=
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
    (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
        (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
            (pir₀.queriesGen i).bind fun qa₀ ↦
              (runBilinearAndHash L₁ L₂ L_T H
                (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                  fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                decide (∃ v : B → ZMod p,
                  (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                  comPIRVerifWinExp pir₀ H X i qa₀ B α (fun j ↦ (advResp j).1) v = true)

/-- Handler fixing the hash oracle `H` while forwarding bilinear-group queries. -/
private def fixHashHandler {p m : ℕ} {S₁ S₂ S_T : Type} (H : (Fin m → ZMod p) → ZMod p) :
    (q : BilinearGroupQuery p S₁ S₂ S_T ⊕ (Fin m → ZMod p)) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        ((BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) q)
  | .inl qG => ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T) qG
  | .inr qH => pure (H qH)

/-- Handler fixing the bilinear group `(L₁, L₂, L_T)` while forwarding hash queries. -/
private noncomputable def fixBGHandler {p m : ℕ} {S₁ S₂ S_T : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T) :
    (q : BilinearGroupQuery p S₁ S₂ S_T ⊕ (Fin m → ZMod p)) →
      ProbOracleComp (fun _ : Fin m → ZMod p ↦ ZMod p)
        ((BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) q)
  | .inl qG => pure (bgAnswer L₁ L₂ L_T qG)
  | .inr qH => ProbOracleComp.query (spec := fun _ : Fin m → ZMod p ↦ ZMod p) qH

private theorem isQueryBounded_simulate_fixHash {p m T_G : ℕ} {S₁ S₂ S_T α : Type}
    (H : (Fin m → ZMod p) → ZMod p)
    {prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α}
    (hG : IsBilinearQueryBounded prog T_G) :
    (ProbOracleComp.simulate (fixHashHandler H) prog).IsQueryBounded T_G := by
  refine ProbOracleComp.isCostBounded_simulate (cost := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    (cost' := fun _ ↦ 1) (fun q ↦ ?_) hG
  cases q with
  | inl qG => exact ProbOracleComp.IsQueryBounded.query qG
  | inr qH => exact IsCostBounded.pure (H qH) 0

private theorem isQueryBounded_simulate_fixBG {p m T_H : ℕ} {S₁ S₂ S_T α : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)
    {prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α}
    (hH : IsHashQueryBounded prog T_H) :
    (ProbOracleComp.simulate (fixBGHandler L₁ L₂ L_T) prog).IsQueryBounded T_H := by
  refine ProbOracleComp.isCostBounded_simulate (cost := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
    (cost' := fun _ ↦ 1) (fun q ↦ ?_) hH
  cases q with
  | inl qG => exact IsCostBounded.pure (bgAnswer L₁ L₂ L_T qG) 0
  | inr qH => exact ProbOracleComp.IsQueryBounded.query qH

private theorem runBilinearLabeled_simulate_fixHash {p m : ℕ} {S₁ S₂ S_T α : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)
    (H : (Fin m → ZMod p) → ZMod p)
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α) :
    runBilinearLabeled L₁ L₂ L_T (ProbOracleComp.simulate (fixHashHandler H) prog) =
      runBilinearAndHash L₁ L₂ L_T H prog := by
  rw [runBilinearLabeled_simulate]
  unfold runBilinearAndHash
  congr 1
  funext q
  cases q with
  | inl k => rfl
  | inr q =>
    cases q with
    | inl qG =>
      simp [fixHashHandler, runBilinearLabeled_query, OracleComp.sumHandler]
    | inr qH =>
      simp [fixHashHandler, runBilinearLabeled_pure, OracleComp.sumHandler]

private theorem interpret_simulate_fixBG {p m : ℕ} {S₁ S₂ S_T α : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)
    (H : (Fin m → ZMod p) → ZMod p)
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m) α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (H q)))
        (ProbOracleComp.simulate (fixBGHandler L₁ L₂ L_T) prog) =
      runBilinearAndHash L₁ L₂ L_T H prog := by
  unfold runBilinearAndHash
  rw [ProbOracleComp.interpret_simulate]
  congr 1
  funext q
  cases q with
  | inl k => rfl
  | inr q =>
    cases q with
    | inl qG =>
      simp [fixBGHandler, OracleComp.sumHandler, interp_norm, PMF.monad_pure_eq_pure]
    | inr qH =>
      simp [fixBGHandler, ProbOracleComp.query, OracleComp.sumHandler, interp_norm]

/-- Query a hash oracle on every key `f k` for `k ∈ l`, building a lookup table. -/
private def queryTable {Query Value K : Type} [DecidableEq K] [Zero Value]
    (f : K → Query) : List K → ProbOracleComp (fun _ : Query ↦ Value) (K → Value)
  | [] => pure 0
  | k :: l => do
    let v ← ProbOracleComp.query (spec := fun _ : Query ↦ Value) (f k)
    let t ← queryTable f l
    return Function.update t k v

private theorem isQueryBounded_queryTable {Query Value K : Type} [DecidableEq K] [Zero Value]
    (f : K → Query) (l : List K) :
    (queryTable (Value := Value) f l).IsQueryBounded l.length := by
  induction l with
  | nil => exact IsCostBounded.pure 0 0
  | cons k l ih =>
    have h := (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Query ↦ Value) (f k)).bind
      fun v ↦ ih.bind fun t ↦ IsCostBounded.pure (Function.update t k v) 0
    exact h.mono (by simp only [List.length_cons]; omega)

private theorem interpret_queryTable_pure {Query Value K : Type} [DecidableEq K] [Zero Value]
    (H : Query → Value) (f : K → Query) (l : List K) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (H q)))
        (queryTable f l) =
      PMF.pure fun k ↦ if k ∈ l then H (f k) else 0 := by
  induction l with
  | nil =>
    simp only [queryTable, interp_norm, PMF.monad_pure_eq_pure, List.not_mem_nil, ite_false]; rfl
  | cons k l ih =>
    simp only [queryTable, ProbOracleComp.query, interp_norm, pmf_norm, ih]
    congr 1 with k' : 1
    by_cases hk : k' = k <;> simp [hk]

private theorem mem_of_lookup_eq_some_ro {Query Value : Type} [BEq Query] [LawfulBEq Query]
    {c : List (Query × Value)} {q : Query} {v : Value} (h : c.lookup q = some v) :
    (q, v) ∈ c := by
  induction c with
  | nil => simp at h
  | cons e c ih =>
    rcases e with ⟨q', v'⟩
    simp only [List.lookup_cons] at h
    cases hq : (q == q') with
    | true =>
      rw [hq] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hq]
      exact List.mem_cons_self
    | false =>
      rw [hq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem memoize_mem_subset {Query Value : Type} [BEq Query]
    (dist : Query → PMF Value) (q : Query) (c : List (Query × Value))
    (res : Value) (c' : List (Query × Value))
    (h : (res, c') ∈ (memoize dist q c).support) :
    ∀ e ∈ c, e ∈ c' := by
  rcases (mem_support_memoize_iff dist q c (res, c')).mp h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩
  · dsimp only at hEq; rw [hEq]; exact fun e he ↦ he
  · dsimp only at hEq; rw [hEq]; exact fun e he ↦ List.mem_cons_of_mem _ he

private theorem memoize_mem_result {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (q : Query) (c : List (Query × Value))
    (res : Value) (c' : List (Query × Value))
    (h : (res, c') ∈ (memoize dist q c).support) :
    (q, res) ∈ c' := by
  rcases (mem_support_memoize_iff dist q c (res, c')).mp h with ⟨hlook, hEq⟩ | ⟨-, -, hEq⟩
  · dsimp only at hlook hEq; rw [hEq]; exact mem_of_lookup_eq_some_ro hlook
  · dsimp only at hEq; rw [hEq]; exact List.mem_cons_self

private theorem runWith_memoize_mem_preserve {Query Value α : Type} [BEq Query]
    (dist : Query → PMF Value) (prog : ProbOracleComp (fun _ : Query ↦ Value) α)
    {e : Query × Value} {c c' : List (Query × Value)} (he : e ∈ c) {a : α}
    (h : (a, c') ∈ (ProbOracleComp.runWith (memoize dist) prog c).support) :
    e ∈ c' :=
  ProbOracleComp.runWith_invariant (memoize dist) (fun l ↦ e ∈ l)
    (fun q l hl r l' hstep ↦ memoize_mem_subset dist q l r l' hstep e hl) prog c he a c' h

private theorem runWith_memoize_queryTable_mem {Query Value K : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq K] [Zero Value]
    (dist : Query → PMF Value) (f : K → Query) (l : List K) :
    ∀ (c c' : List (Query × Value)) (t : K → Value),
      (t, c') ∈ (ProbOracleComp.runWith (memoize dist) (queryTable f l) c).support →
        ∀ k ∈ l, (f k, t k) ∈ c' := by
  induction l with
  | nil =>
    intro _ _ _ _ k hk
    cases hk
  | cons k₀ l ih =>
    intro c c' t hmem k hk
    simp only [queryTable, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_query, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨⟨v, c₁⟩, hv, ⟨t₀, c₂⟩, ht₀, rfl, rfl⟩ := hmem
    by_cases heq : k = k₀
    · subst heq
      simp only [Function.update_self]
      exact runWith_memoize_mem_preserve dist (queryTable f l)
        (memoize_mem_result dist (f k) c v c₁ hv) ht₀
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact absurd rfl heq
      · simp only [Function.update_of_ne heq]
        exact ih c₁ c' t₀ ht₀ k hk'

/-- Hash-collision birthday bound for fixed `(L₁, L₂, L_T, α, qa₀)` over a uniform random oracle
`H : (Fin m → ZMod p) → ZMod p`. -/
private theorem romHashColl_le {p k m n T_H : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [DecidableEq (Fin k)]
    (pir₀ : LinearPIRScheme (ZMod p) k n Q Aux)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n)
    (qa₀ : (Fin k → Q) × Aux) (B : Finset (Fin k))
    (L₁ : ZMod p ↪ S₁) (L₂ : ZMod p ↪ S₂) (L_T : ZMod p ↪ S_T) (α : ZMod p)
    {A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)}
    (hH : ∀ inp com qs, IsHashQueryBounded (A inp com qs) T_H) :
    ((PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
      (runBilinearAndHash L₁ L₂ L_T H
        (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
          fun j ↦ qa₀.1 j.1)).map fun advResp ↦
        decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
            (fun row ↦ X row i) ∧
          H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
            colHashes H X i)) true ≤
      ((T_H + n + 1).choose 2 : ℝ≥0∞) / p := by
  let prog : ProbOracleComp (fun _ : Fin m → ZMod p ↦ ZMod p) Bool := do
    let colH ← queryTable (Value := ZMod p) (fun j : Fin n ↦ fun row ↦ X row j) (List.finRange n)
    let com := L₁ ((lmPolyX colH).eval α)
    let advResp ← ProbOracleComp.simulate (fixBGHandler L₁ L₂ L_T)
      (A (mkLMGGMInput L₁ L₂ L_T n α) com (fun j ↦ qa₀.1 j.1))
    let xHat := mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)
    let hXHat ← ProbOracleComp.query (spec := fun _ : Fin m → ZMod p ↦ ZMod p) xHat
    return decide (xHat ≠ (fun row ↦ X row i) ∧ hXHat = colH i)
  have hqProg : prog.IsQueryBounded (T_H + n + 1) := by
    have h1 := (isQueryBounded_queryTable (Value := ZMod p)
      (fun j : Fin n ↦ fun row ↦ X row j) (List.finRange n)).bind fun colH ↦
      (isQueryBounded_simulate_fixBG L₁ L₂ L_T
        (hH (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX colH).eval α))
          (fun j ↦ qa₀.1 j.1))).bind fun advResp ↦
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Fin m → ZMod p ↦ ZMod p)
          (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1))).bind fun hXHat ↦
          IsCostBounded.pure
            (decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
                (fun row ↦ X row i) ∧ hXHat = colH i)) 0
    rw [List.length_finRange] at h1
    exact h1.mono (by omega)
  have heager (H : (Fin m → ZMod p) → ZMod p) :
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (H q)))
          prog =
        (runBilinearAndHash L₁ L₂ L_T H
          (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
            fun j ↦ qa₀.1 j.1)).map fun advResp ↦
          decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
              (fun row ↦ X row i) ∧
            H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
              colHashes H X i) := by
    have htab := interpret_queryTable_pure H (fun j : Fin n ↦ fun row ↦ X row j) (List.finRange n)
    have hcol : (fun j : Fin n ↦ if j ∈ List.finRange n then H (fun row ↦ X row j) else 0) =
        colHashes H X := by
      funext j
      simp only [List.mem_finRange, ↓reduceIte, colHashes_apply]
    rw [hcol] at htab
    dsimp only [prog]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.query,
      OracleComp.interpret_query, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, htab,
      PMF.pure_bind, interpret_simulate_fixBG, PMF.map, Function.comp_def]
  have heq :
      ((PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
        (runBilinearAndHash L₁ L₂ L_T H
          (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
            fun j ↦ qa₀.1 j.1)).map fun advResp ↦
          decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
              (fun row ↦ X row i) ∧
            H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
              colHashes H X i)) =
      (ProbOracleComp.runWith (memoize fun _ ↦ PMF.uniformOfFintype (ZMod p)) prog []).map
        Prod.fst := by
    simp_rw [← heager]
    have hmemo := RandomOracle.interpret_prob_eq_memoize
      (fun _ : Fin m → ZMod p ↦ PMF.uniformOfFintype (ZMod p)) prog
    simpa only [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] using hmemo
  rw [heq]
  set μ := ProbOracleComp.runWith (memoize fun _ ↦ PMF.uniformOfFintype (ZMod p)) prog []
  have hmeas : (μ.map Prod.fst) true = μ.toOuterMeasure {x | x.1 = true} := by
    have h1 := PMF.bind_pure_decide_apply_true μ (fun x : Bool × List ((Fin m → ZMod p) × ZMod p) ↦
      x.1 = true)
    simp only [Bool.decide_eq_true] at h1
    simpa only [PMF.map, Function.comp_def] using h1
  rw [hmeas]
  have hsub : ∀ x ∈ μ.support, x.1 = true → HasOutputCollision x.2 := by
    intro ⟨b, c'⟩ hmem hb
    subst hb
    simp only [μ, prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_query, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨⟨colH, c₁⟩, h1, ⟨advResp, c₂⟩, h2, ⟨hXHat, c₃⟩, h3, hdec, rfl⟩ := hmem
    have hdec' : mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠ (fun row ↦ X row i) ∧
        hXHat = colH i := by
      simpa only [decide_eq_true_eq] using hdec.symm
    have hi1 : ((fun row ↦ X row i), colH i) ∈ c₁ :=
      runWith_memoize_queryTable_mem _ _ _ [] c₁ colH h1 i (List.mem_finRange i)
    have hi2 : ((fun row ↦ X row i), colH i) ∈ c₂ :=
      runWith_memoize_mem_preserve _ _ hi1 h2
    have hi3 : ((fun row ↦ X row i), colH i) ∈ c' :=
      memoize_mem_subset _ _ c₂ hXHat c' h3 _ hi2
    have hx3 : (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1), hXHat) ∈ c' :=
      memoize_mem_result _ _ c₂ hXHat c' h3
    exact ⟨_, hx3, _, hi3, hdec'.1, hdec'.2⟩
  have hle1 : μ.toOuterMeasure {x | x.1 = true} ≤
      μ.toOuterMeasure {x | HasOutputCollision x.2} := by
    classical
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hmem : x ∈ μ.support
    · by_cases h1 : x.1 = true
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h1, hsub x hmem h1, ↓reduceIte]
        exact le_rfl
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h1]
        exact zero_le
    · simp only [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hmem, ite_self]
      exact le_rfl
  refine hle1.trans ?_
  have hbd := RandomOracle.toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le
    (Digest := ZMod p) hqProg
  simpa only [ZMod.card] using hbd

/-- **Concrete Lemma 2 (`lem:verifiability`, GBGM + ROM)**: for any correct linear PIR scheme
`pir₀`, prime `p`, dimension `n ≥ 1`, database `X`, target index `i`, coalition `B ⊆ Fin k`
(including `B = Finset.univ`, all `k` servers), and adaptive adversary making at most `T_G`
bilinear-group queries and `T_H` random-oracle queries, the Com-PIR verifiability winning
probability is bounded by
`((T_H + n + 1).choose 2) / p +`
`(((3 * T_G + 6 * n + 6 + B.card).choose 2) * (3 * n) + B.card * (2 * n)) / p`. -/
theorem succProbability_comPIRVerifGameROM_le
    {p k m n T_G T_H : ℕ} {S₁ S₂ S_T Q Aux : Type}
    [NeZero p] [Fintype S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    [DecidableEq (Fin k)]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (hp : p.Prime) (hn : 1 ≤ n)
    {pir₀ : LinearPIRScheme (ZMod p) k n Q Aux} (hPIR : pir₀.IsCorrect)
    (X : Matrix (Fin m) (Fin n) (ZMod p)) (i : Fin n) (B : Finset (Fin k))
    {A : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T ⊕ₒ HashOracleSpec p m)
        ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂)}
    (hG : ∀ inp com qs, IsBilinearQueryBounded (A inp com qs) T_G)
    (hH : ∀ inp com qs, IsHashQueryBounded (A inp com qs) T_H) :
    (comPIRVerifGameROM hS₁ hS₂ hST pir₀ X i B A).succProbability ≤
      ((T_H + n + 1).choose 2 : ℝ≥0) / p +
      (((3 * T_G + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) / p := by
  let _ := hS₁
  let _ := hS₂
  let _ := hST
  let gColl : Game :=
    (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
      (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
        (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
          (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
            (pir₀.queriesGen i).bind fun qa₀ ↦
              (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
                (runBilinearAndHash L₁ L₂ L_T H
                  (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                    fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                  decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
                      (fun row ↦ X row i) ∧
                    H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
                      colHashes H X i)
  let gForg : Game :=
    (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
      (pir₀.queriesGen i).bind fun qa₀ ↦
        (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
          (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
            (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
              (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
                (runBilinearAndHash L₁ L₂ L_T H
                  (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                    fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                  decide (∃ v : B → ZMod p,
                    (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                    ∃ j : B,
                      lmVerifyExp α ((lmPolyX (colHashes H X)).eval α)
                        (pir₀.coeffVec (qa₀.1 j.1)) (advResp j).1.2 (v j) = true ∧
                      (advResp j).1.2 ≠
                        ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes H X r)
  have hCollComm : gColl =
      (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
        (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
          (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
            (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
              (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
                (pir₀.queriesGen i).bind fun qa₀ ↦
                  (runBilinearAndHash L₁ L₂ L_T H
                    (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                      fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                    decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
                        (fun row ↦ X row i) ∧
                      H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
                        colHashes H X i) := by
    dsimp only [gColl]
    have h1 : ∀ (L₁ : ZMod p ↪ S₁) (L₂ : ZMod p ↪ S₂) (L_T : ZMod p ↪ S_T) (α : ZMod p),
        ((pir₀.queriesGen i).bind fun qa₀ ↦
          (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
            (runBilinearAndHash L₁ L₂ L_T H
              (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                fun j ↦ qa₀.1 j.1)).map fun advResp ↦
              decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
                  (fun row ↦ X row i) ∧
                H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
                  colHashes H X i)) =
        (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
          (pir₀.queriesGen i).bind fun qa₀ ↦
            (runBilinearAndHash L₁ L₂ L_T H
              (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                fun j ↦ qa₀.1 j.1)).map fun advResp ↦
              decide (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1) ≠
                  (fun row ↦ X row i) ∧
                H (mergedExtractMatrix pir₀ X i qa₀ B (fun j ↦ (advResp j).1)) =
                  colHashes H X i) := fun _ _ _ _ ↦ PMF.bind_comm _ _ _
    simp_rw [h1]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p))
      (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p))]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p ↪ S_T))
      (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p))]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p ↪ S₂))
      (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p))]
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod p ↪ S₁))
      (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p))]
  have hForgComm : gForg =
      (PMF.uniformOfFintype ((Fin m → ZMod p) → ZMod p)).bind fun H ↦
        (PMF.uniformOfFintype (ZMod p ↪ S₁)).bind fun L₁ ↦
          (PMF.uniformOfFintype (ZMod p ↪ S₂)).bind fun L₂ ↦
            (PMF.uniformOfFintype (ZMod p ↪ S_T)).bind fun L_T ↦
              (PMF.uniformOfFintype (ZMod p)).bind fun α ↦
                (pir₀.queriesGen i).bind fun qa₀ ↦
                  (runBilinearAndHash L₁ L₂ L_T H
                    (A (mkLMGGMInput L₁ L₂ L_T n α) (L₁ ((lmPolyX (colHashes H X)).eval α))
                      fun j ↦ qa₀.1 j.1)).map fun advResp ↦
                    decide (∃ v : B → ZMod p,
                      (∀ j : B, L₂ (v j) = (advResp j).2) ∧
                      ∃ j : B,
                        lmVerifyExp α ((lmPolyX (colHashes H X)).eval α)
                          (pir₀.coeffVec (qa₀.1 j.1)) (advResp j).1.2 (v j) = true ∧
                        (advResp j).1.2 ≠
                          ∑ r : Fin n, pir₀.coeffVec (qa₀.1 j.1) r * colHashes H X r) := by
    dsimp only [gForg]
    refine congrArg _ (funext fun H ↦ ?_)
    rw [PMF.bind_comm (pir₀.queriesGen i)]
    refine congrArg _ (funext fun L₁ ↦ ?_)
    rw [PMF.bind_comm (pir₀.queriesGen i)]
    refine congrArg _ (funext fun L₂ ↦ ?_)
    rw [PMF.bind_comm (pir₀.queriesGen i)]
    refine congrArg _ (funext fun L_T ↦ ?_)
    rw [PMF.bind_comm (pir₀.queriesGen i)]
  have hsplit : comPIRVerifGameROM hS₁ hS₂ hST pir₀ X i B A true ≤ gColl true + gForg true := by
    rw [hCollComm, hForgComm]
    unfold comPIRVerifGameROM
    refine PMF.bind_apply_le_add_on_support _ true fun H _ ↦
      PMF.bind_apply_le_add_on_support _ true fun L₁ _ ↦
        PMF.bind_apply_le_add_on_support _ true fun L₂ _ ↦
          PMF.bind_apply_le_add_on_support _ true fun L_T _ ↦
            PMF.bind_apply_le_add_on_support _ true fun α _ ↦
              PMF.bind_apply_le_add_on_support _ true fun qa₀ hqa₀ ↦ ?_
    simp only [PMF.map]
    refine PMF.bind_apply_le_add_on_support _ true fun advResp _ ↦
      pmf_pure_decide_le_add_of_imp fun ⟨v, hvL, hvWin⟩ ↦ ?_
    rcases comPIRVerifWinExp_dichotomy hPIR H X i qa₀ hqa₀ B α
        (fun j ↦ (advResp j).1) v hvWin with hcoll | hforg
    · exact Or.inl hcoll
    · exact Or.inr ⟨v, hvL, hforg⟩
  have hCollBound : gColl true ≤
      ((((((T_H + n + 1).choose 2 : ℝ≥0) / p : ℝ≥0)) : ℝ≥0∞)) := by
    have hp0 : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    refine PMF.bind_apply_le_on_support _ fun L₁ _ ↦
      PMF.bind_apply_le_on_support _ fun L₂ _ ↦
        PMF.bind_apply_le_on_support _ fun L_T _ ↦
          PMF.bind_apply_le_on_support _ fun α _ ↦
            PMF.bind_apply_le_on_support _ fun qa₀ _ ↦ ?_
    refine (romHashColl_le pir₀ X i qa₀ B L₁ L₂ L_T α hH).trans_eq ?_
    rw [ENNReal.coe_div hp0, ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hForgBound : gForg true ≤
      ((((((3 * T_G + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) /
        p : ℝ≥0)) : ℝ≥0∞) := by
    refine PMF.bind_apply_le_on_support _ fun H _ ↦
      PMF.bind_apply_le_on_support _ fun qa₀ _ ↦ ?_
    let A_H : LMGGMInput n S₁ S₂ S_T → S₁ → ((j : B) → Q) →
        ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
          ((j : B) → ((Fin m → ZMod p) × ZMod p) × S₂) :=
      fun inp com qs ↦ ProbOracleComp.simulate (fixHashHandler H) (A inp com qs)
    have hAH : ∀ inp com qs, (A_H inp com qs).IsQueryBounded T_G :=
      fun inp com qs ↦ isQueryBounded_simulate_fixHash H (hG inp com qs)
    simpa only [A_H, runBilinearLabeled_simulate_fixHash] using
      lmForgeryEvent_le hp hn pir₀ H X qa₀ B hAH
  have hle : comPIRVerifGameROM hS₁ hS₂ hST pir₀ X i B A true ≤
      (((((T_H + n + 1).choose 2 : ℝ≥0) / p +
        (((3 * T_G + 6 * n + 6 + B.card).choose 2 * (3 * n) + B.card * (2 * n) : ℕ) : ℝ≥0) /
          p : ℝ≥0)) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact hsplit.trans (add_le_add hCollBound hForgBound)
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

/-- **Lemma 2 (`lem:verifiability`, `main.tex:644-647`, Appendix A `main.tex:810-820`)**:
asymptotic $k$-verifiability of the generic Com-PIR construction instantiated with the
Lai–Malavolta LMC and any correct linear PIR scheme `pir₀` in the combined Type-III generic
bilinear group model and random oracle model.

For polynomially bounded `k(λ)`, `m(λ)`, `n(λ)`, `T_G(λ)`, `T_H(λ)` and prime group orders `p(λ)`
with `1 / p(λ)` negligible, the winning probability of any `(T_G, T_H)`-query adversary corrupting
any subset `B(λ) ⊆ Fin (k λ)` (including all `k(λ)` servers) is negligible in `λ`. -/
theorem comPIR_k_verifiable
    {p k m n T_G T_H : ℕ → ℕ}
    {S₁ S₂ S_T Q Aux : ℕ → Type}
    [∀ lam, NeZero (p lam)]
    [∀ lam, Fintype (S₁ lam)]
    [∀ lam, Fintype (S₂ lam)] [∀ lam, DecidableEq (S₂ lam)]
    [∀ lam, Fintype (S_T lam)]
    (hS₁ : ∀ lam, Nonempty (ZMod (p lam) ↪ S₁ lam))
    (hS₂ : ∀ lam, Nonempty (ZMod (p lam) ↪ S₂ lam))
    (hST : ∀ lam, Nonempty (ZMod (p lam) ↪ S_T lam))
    (hp : ∀ lam, (p lam).Prime)
    (hn : ∀ lam, 1 ≤ n lam)
    (hpolyK : PolynomiallyBounded k)
    (hpolyN : PolynomiallyBounded n)
    (hpolyTG : PolynomiallyBounded T_G)
    (hpolyTH : PolynomiallyBounded T_H)
    (hnegP : Negligible fun lam ↦ (p lam : ℝ≥0)⁻¹)
    (pir₀ : ∀ lam, LinearPIRScheme (ZMod (p lam)) (k lam) (n lam) (Q lam) (Aux lam))
    (hPIR : ∀ lam, (pir₀ lam).IsCorrect)
    (X : ∀ lam, Matrix (Fin (m lam)) (Fin (n lam)) (ZMod (p lam)))
    (i : ∀ lam, Fin (n lam))
    (B : ∀ lam, Finset (Fin (k lam)))
    (A : ∀ lam, LMGGMInput (n lam) (S₁ lam) (S₂ lam) (S_T lam) → S₁ lam →
      ((j : B lam) → Q lam) →
      ProbOracleComp
        (BilinearGroupOracleSpec (p lam) (S₁ lam) (S₂ lam) (S_T lam) ⊕ₒ
          HashOracleSpec (p lam) (m lam))
        ((j : B lam) → ((Fin (m lam) → ZMod (p lam)) × ZMod (p lam)) × S₂ lam))
    (hG : ∀ lam inp com qs, IsBilinearQueryBounded (A lam inp com qs) (T_G lam))
    (hH : ∀ lam inp com qs, IsHashQueryBounded (A lam inp com qs) (T_H lam)) :
    Negligible fun lam ↦
      (comPIRVerifGameROM (hS₁ lam) (hS₂ lam) (hST lam)
        (pir₀ lam) (X lam) (i lam) (B lam) (A lam)).succProbability := by
  have hpolyB : PolynomiallyBounded (fun lam ↦ (B lam).card) :=
    hpolyK.mono_of_le fun lam ↦ (Finset.card_le_univ (B lam)).trans_eq (Fintype.card_fin (k lam))
  have hnum1 : PolynomiallyBounded (fun lam ↦ (T_H lam + n lam + 1).choose 2) :=
    polynomiallyBounded_choose_two ((hpolyTH.add hpolyN).add (PolynomiallyBounded.const 1))
  have hnum2 : PolynomiallyBounded
      (fun lam ↦ (3 * T_G lam + 6 * n lam + 6 + (B lam).card).choose 2 * (3 * n lam) +
        (B lam).card * (2 * n lam)) := by
    have hq : PolynomiallyBounded (fun lam ↦ 3 * T_G lam + 6 * n lam + 6 + (B lam).card) :=
      ((((PolynomiallyBounded.const 3).mul hpolyTG).add
        ((PolynomiallyBounded.const 6).mul hpolyN)).add
        (PolynomiallyBounded.const 6)).add hpolyB
    exact ((polynomiallyBounded_choose_two hq).mul
      ((PolynomiallyBounded.const 3).mul hpolyN)).add
      (hpolyB.mul ((PolynomiallyBounded.const 2).mul hpolyN))
  have hnegSum : Negligible fun lam ↦
      ((T_H lam + n lam + 1).choose 2 : ℝ≥0) / (p lam : ℝ≥0) +
      (((3 * T_G lam + 6 * n lam + 6 + (B lam).card).choose 2 * (3 * n lam) +
        (B lam).card * (2 * n lam) : ℕ) : ℝ≥0) / (p lam : ℝ≥0) :=
    (negligible_poly_div hnum1 hnegP).add (negligible_poly_div hnum2 hnegP)
  exact negligible_of_le hnegSum fun lam ↦
    succProbability_comPIRVerifGameROM_le (hS₁ lam) (hS₂ lam) (hST lam) (hp lam) (hn lam)
      (hPIR lam) (X lam) (i lam) (B lam) (hG lam) (hH lam)

end Papers.arxiv_2302_01733
