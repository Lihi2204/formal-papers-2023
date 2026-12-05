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
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2302_01733.FunctionBinding
public import Papers.arxiv_2302_01733.LaiMalavolta
public import Papers.arxiv_2302_01733.PIR
public import Papers.arxiv_2302_01733.Verifiability
public import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde

import Cslib.Crypto.Protocols.SecretSharing.Shamir
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Finset.Powerset

/-!
# Case Studies: CKGS, Example 1, Woodruff–Yekhanin (WY), and Bitar–El Rouayheb (BE)

This module formalizes Section 4 (`sec:case_studies`, `main.tex:651-722`) and Appendix B
(`main.tex:822-883`) of Quang Cao et al., *"Committed Private Information Retrieval"*
(`arXiv:2302.01733`):

1. **2-CKGS** (`main.tex:655-661`) and **Example 1** (`ex:LMC_Chor`, `main.tex:665-669`),
   including correctness, $1$-privacy, communication metrics, and the exact $m \times 5$ Com-PIR
   walkthrough.
2. **$k$-CKGS** (`main.tex:656`, Table 1 `main.tex:692-694`), with correctness, $(k-1)$-privacy,
   communication metrics, and instantiation of the generic Com-PIR construction together with a
   concrete non-degenerate joint-hypothesis witness for Lemma 2 (`comPIR_k_verifiable`).
3. **Woodruff–Yekhanin (WY)** (`main.tex:672-673`, Appendix B `main.tex:824-842`), proving
   encoding existence for $n \le \binom{\ell}{d}$, answer linearity, the algebraic chain rule,
   correctness via Hermite interpolation (`TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde`),
   and $t$-privacy via Shamir secret sharing (`Cslib.Crypto.Protocols.SecretSharing.Shamir`).
4. **Bitar–El Rouayheb (BE)** (`main.tex:675-676`, Appendix B `main.tex:844-883`), proving
   correctness via Vandermonde invertibility (`Mathlib.LinearAlgebra.Vandermonde`), $t$-privacy,
   optimal download rate $(k-t)/k$, and the block LM-BE Com-PIR construction on $(k-t)n$ hashes.

## Main definitions

* `Papers.arxiv_2302_01733.ckgs2PIR`, `Papers.arxiv_2302_01733.ckgsKPIR`: 2-server and
  $k$-server CKGS linear PIR schemes.
* `Papers.arxiv_2302_01733.WYParams`, `Papers.arxiv_2302_01733.wyPIR`: Woodruff–Yekhanin
  $k$-server $t$-private PIR scheme.
* `Papers.arxiv_2302_01733.BEParams`, `Papers.arxiv_2302_01733.bePIR`, and
  `Papers.arxiv_2302_01733.lmBeBlockComPIR`: Bitar–El Rouayheb block PIR scheme and its
  block LM-BE Com-PIR instantiation on $(k-t)n$ hashes.

## Main results

* `Papers.arxiv_2302_01733.ckgs2PIR_isCorrect`, `Papers.arxiv_2302_01733.ckgs2PIR_isPrivate`,
  `Papers.arxiv_2302_01733.example1_lm_ckgs_execution`.
* `Papers.arxiv_2302_01733.ckgsKPIR_isCorrect`, `Papers.arxiv_2302_01733.ckgsKPIR_isPrivate`,
  `Papers.arxiv_2302_01733.lmCkgs2_verifiability_witness`.
* `Papers.arxiv_2302_01733.exists_wy_encoding`, `Papers.arxiv_2302_01733.wyPIR_isCorrect`,
  `Papers.arxiv_2302_01733.wyPIR_isPrivate`, `Papers.arxiv_2302_01733.exists_wyParams_zmod5`.
* `Papers.arxiv_2302_01733.bePIR_isCorrect`, `Papers.arxiv_2302_01733.bePIR_isPrivate`,
  `Papers.arxiv_2302_01733.bePIR_downloadRate`,
  `Papers.arxiv_2302_01733.lmBeBlockComPIR_isCorrect`,
  `Papers.arxiv_2302_01733.lmBeBlockComPIR_isPrivate`,
  `Papers.arxiv_2302_01733.exists_beParams_zmod5`.
-/

public section

namespace Papers.arxiv_2302_01733

open Cslib Cslib.Crypto Cslib.Probability Polynomial Matrix
open scoped NNReal

/-! ### Section 1: 2-CKGS PIR Scheme and Example 1 (`main.tex:655-669`) -/

/-- Characteristic indicator vector of a subset `J ⊆ Fin n` in `F^n`. -/
@[expose] def subsetIndicator {F : Type*} [Zero F] [One F] {n : ℕ}
    (J : Finset (Fin n)) : Fin n → F :=
  fun j ↦ if j ∈ J then 1 else 0

/-- 2-server CKGS linear PIR scheme over any ring `F` (`main.tex:655-661`).
`aux = true` encodes `aux = 1` ($e_i = q_1 - q_2$, when $i \in J$), and `aux = false` encodes
`aux = 2` ($e_i = q_2 - q_1$, when $i \notin J$). -/
@[expose] noncomputable def ckgs2PIR (F : Type*) [Ring F] (n : ℕ) :
    LinearPIRScheme F 2 n (Fin n → F) Bool where
  queriesGen i :=
    (PMF.uniformOfFintype (Finset (Fin n))).map fun J ↦
      let q₁ := subsetIndicator (F := F) J
      let q₂ := subsetIndicator (F := F) (symmDiff J {i})
      (![q₁, q₂], decide (i ∈ J))
  answerGen x q := ∑ r : Fin n, q r * x r
  extract _ ans aux := if aux then ans 0 - ans 1 else ans 1 - ans 0
  coeffVec q := q
  answerGen_eq _ _ := rfl

/-- Correctness of 2-CKGS over any ring `F` (`main.tex:658-660`). -/
theorem ckgs2PIR_isCorrect (F : Type*) [Ring F] (n : ℕ) :
    (ckgs2PIR F n).IsCorrect := by
  intro i x qa hqa
  simp only [ckgs2PIR, _root_.PMF.mem_support_map_iff] at hqa
  obtain ⟨J, -, rfl⟩ := hqa
  dsimp only [ckgs2PIR]
  by_cases hi : i ∈ J
  · simp only [hi, decide_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [Finset.sum_eq_single i]
    · simp [subsetIndicator, hi, Finset.mem_symmDiff]
    · intro r _ hri
      have hiff : r ∈ symmDiff J {i} ↔ r ∈ J := by
        simp [Finset.mem_symmDiff, hri]
      by_cases hr : r ∈ J <;> simp [subsetIndicator, hr, hiff]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [Finset.sum_eq_single i]
    · simp [subsetIndicator, hi, Finset.mem_symmDiff]
    · intro r _ hri
      have hiff : r ∈ symmDiff J {i} ↔ r ∈ J := by
        simp [Finset.mem_symmDiff, hri]
      by_cases hr : r ∈ J <;> simp [subsetIndicator, hr, hiff]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot

/-- Unconditional $1$-privacy of 2-CKGS (`main.tex:655-658`). -/
theorem ckgs2PIR_isPrivate (F : Type*) [Ring F] (n : ℕ) :
    (ckgs2PIR F n).IsPrivate 1 := by
  intro i i' T _ hcard
  have hview (idx : Fin n) :
      (ckgs2PIR F n).queryViewDist idx T =
        (PMF.uniformOfFintype (Finset (Fin n))).map fun J (j : T) ↦
          ![subsetIndicator (F := F) J, subsetIndicator (F := F) (symmDiff J {idx})] j.1 := by
    simp only [PIRScheme.queryViewDist_eq_map, ckgs2PIR, _root_.PMF.map_comp]
    rfl
  rw [hview i, hview i']
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hT : T = ∅ := Finset.card_eq_zero.mp h0
    subst hT
    congr 1; funext J j
    exact Finset.notMem_empty j.1 j.2 |>.elim
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
    fin_cases s
    · congr 1; funext J ⟨j, hj⟩
      have hj0 : j = 0 := Finset.mem_singleton.mp hj
      subst hj0; rfl
    · let e : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := fun J ↦ symmDiff J (symmDiff {i} {i'})
          invFun := fun J ↦ symmDiff J (symmDiff {i} {i'})
          left_inv := fun J ↦ by simp
          right_inv := fun J ↦ by simp }
      have hsymm (J : Finset (Fin n)) :
          symmDiff (e J) {i'} = symmDiff J {i} := by
        change symmDiff (symmDiff J (symmDiff {i} {i'})) {i'} = symmDiff J {i}
        rw [symmDiff_assoc, symmDiff_symmDiff_cancel_right]
      calc (PMF.uniformOfFintype (Finset (Fin n))).map (fun J (j : ({1} : Finset (Fin 2))) ↦
              ![subsetIndicator (F := F) J, subsetIndicator (F := F) (symmDiff J {i})] j.1)
          = ((PMF.uniformOfFintype (Finset (Fin n))).map e).map
              (fun J (j : ({1} : Finset (Fin 2))) ↦
                ![subsetIndicator (F := F) J, subsetIndicator (F := F) (symmDiff J {i'})] j.1) := by
              rw [_root_.PMF.map_comp]
              congr 1; funext J ⟨j, hj⟩
              have hj1 : j = 1 := Finset.mem_singleton.mp hj
              subst hj1
              simp [hsymm]
        _ = _ := by rw [PMF.uniformOfFintype_map_equiv e]; rfl

/-- Upload cost of 2-CKGS is `2 * n` field elements (Table 1, `main.tex:688`). -/
theorem ckgs2PIR_uploadCost (n : ℕ) [NeZero n] :
    PIRScheme.uploadCost (k := 2) (n := n) (fun _ _ ↦ n) = 2 * n :=
  PIRScheme.uploadCost_const n

/-- Download rate of 2-CKGS is `1 / 2` (Table 1, `main.tex:688`). -/
theorem ckgs2PIR_downloadRate (n : ℕ) [NeZero n] :
    PIRScheme.downloadRate (k := 2) (n := n) 1 (fun _ _ ↦ 1) = 1 / 2 := by
  rw [PIRScheme.downloadRate_const]
  norm_num

/-- **Example 1 (`ex:LMC_Chor`, `main.tex:665-669`)**: concrete walkthrough of the 2-server
$m \times 5$-dimensional LM-CKGS Com-PIR scheme for target item $x_1$ (`i = 0`) and random subset
$J = \{1, 3, 4\}$ (`{0, 2, 3} : Finset (Fin 5)`).

Verifies that:
1. $q_1 = (1, 0, 1, 1, 0)$, $q_2 = (0, 0, 1, 1, 0)$, and $\text{aux} = 1$ (`true`) lie in the
   support of `ckgs2PIR.queriesGen 0`;
2. Server 1's honest answers are $a_1(\mathbf{h}) = h_1 + h_3 + h_4$ and
   $a_1(\mathbf{x}) = x_1 + x_3 + x_4$;
3. Server 2's honest answers are $a_2(\mathbf{h}) = h_3 + h_4$ and
   $a_2(\mathbf{x}) = x_3 + x_4$;
4. Both Lai–Malavolta witnesses pass `lmVerify`, and `genericComPIR.extract` accepts and returns
   `some (fun row ↦ X row 0)`. -/
theorem example1_lm_ckgs_execution {p m : ℕ} (bg : BilinearGroup p)
    (X : Matrix (Fin m) (Fin 5) (ZMod p)) (h : (Fin m → ZMod p) → ZMod p) (α : ZMod p) :
    let q₁ : Fin 5 → ZMod p := ![1, 0, 1, 1, 0]
    let q₂ : Fin 5 → ZMod p := ![0, 0, 1, 1, 0]
    let pir := ckgs2PIR (ZMod p) 5
    let lmc := laiMalavoltaLMC bg 5 (by omega)
    let cpir := genericComPIR lmc pir h
    let pp := lmSetupDet bg 5 α
    let bh := colHashes h X
    ((![q₁, q₂], true) ∈ (pir.queriesGen 0).support) ∧
      pir.answerGen bh q₁ = bh 0 + bh 2 + bh 3 ∧
      pir.answerGen bh q₂ = bh 2 + bh 3 ∧
      (∀ row : Fin m, pir.answerGenMatrix X q₁ row = X row 0 + X row 2 + X row 3) ∧
      (∀ row : Fin m, pir.answerGenMatrix X q₂ row = X row 2 + X row 3) ∧
      lmc.verify pp (lmc.commitmentGen pp bh) q₁ (pir.answerGen bh q₁)
        (lmc.witnessGen pp bh q₁ (pir.answerGen bh q₁)) = true ∧
      lmc.verify pp (lmc.commitmentGen pp bh) q₂ (pir.answerGen bh q₂)
        (lmc.witnessGen pp bh q₂ (pir.answerGen bh q₂)) = true ∧
      cpir.extract pp (cpir.commitmentGen pp X) 0
        (fun j ↦ (cpir.answerGen pp X (![q₁, q₂] j), cpir.witnessGen pp X (![q₁, q₂] j)))
        (![q₁, q₂], true) = some (fun row ↦ X row 0) := by
  have : NeZero p := ⟨bg.prime.ne_zero⟩
  intro q₁ q₂ pir lmc cpir pp bh
  let J : Finset (Fin 5) := {0, 2, 3}
  have hq₁ : subsetIndicator (F := ZMod p) J = q₁ := by
    funext j; fin_cases j <;> simp [subsetIndicator, J, q₁]
  have hq₂ : subsetIndicator (F := ZMod p) (symmDiff J {0}) = q₂ := by
    funext j; fin_cases j <;> simp [subsetIndicator, J, q₂, Finset.mem_symmDiff]
  have hsupp : (![q₁, q₂], true) ∈ (pir.queriesGen 0).support := by
    simp only [pir, ckgs2PIR, _root_.PMF.mem_support_map_iff]
    refine ⟨J, PMF.mem_support_uniformOfFintype J, ?_⟩
    have h0J : (0 : Fin 5) ∈ J := by simp [J]
    simp only [hq₁, hq₂, h0J, decide_true]
  have hpp : pp ∈ lmc.setup.support := lmSetupDet_mem_lmSetup_support bg 5 α
  have hlmcCorr := laiMalavoltaLMC_isCorrect bg 5 (by omega) pp hpp bh
  refine ⟨hsupp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pir, ckgs2PIR, q₁, Fin.sum_univ_five, add_assoc]
  · simp [pir, ckgs2PIR, q₂, Fin.sum_univ_five]
  · intro row; simp [pir, LinearPIRScheme.answerGenMatrix_apply, ckgs2PIR, q₁, Fin.sum_univ_five,
      add_assoc]
  · intro row; simp [pir, LinearPIRScheme.answerGenMatrix_apply, ckgs2PIR, q₂, Fin.sum_univ_five]
  · simpa [pir, ckgs2PIR] using hlmcCorr q₁
  · simpa [pir, ckgs2PIR] using hlmcCorr q₂
  · have hqa_cpir : (![q₁, q₂], (![q₁, q₂], true)) ∈ (cpir.queriesGen pp 0).support := by
      simp only [cpir, genericComPIR_queriesGen, _root_.PMF.mem_support_map_iff]
      exact ⟨(![q₁, q₂], true), hsupp, rfl⟩
    exact genericComPIR_isCorrect (laiMalavoltaLMC_isCorrect bg 5 (by omega))
      (ckgs2PIR_isCorrect (ZMod p) 5) h 0 X pp hpp _ hqa_cpir

/-! ### Section 2: $k$-CKGS PIR Scheme & Concrete Lemma 2 Witness (`main.tex:656`, Table 1) -/

/-- Query tuple for $k$-server CKGS from `k - 1` random vectors `r : Fin (k - 1) → Fin n → F`
(`main.tex:656`). The first `k - 1` servers receive `r s`, and server `k - 1` receives
$e_i - \sum_{s < k - 1} r_s$. -/
@[expose] def ckgsKQuery {F : Type*} [Ring F] {k n : ℕ} (i : Fin n)
    (r : Fin (k - 1) → Fin n → F) (j : Fin k) : Fin n → F :=
  if hj : j.val < k - 1 then r ⟨j.val, hj⟩
  else fun u ↦ (if u = i then 1 else 0) - ∑ s : Fin (k - 1), r s u

/-- $k$-server CKGS linear PIR scheme over any finite field `F` (`main.tex:656`, Table 1
`main.tex:692-694`). -/
@[expose] noncomputable def ckgsKPIR (F : Type*) [Field F] [Fintype F]
    (k n : ℕ) : LinearPIRScheme F k n (Fin n → F) Unit where
  queriesGen i :=
    (PMF.uniformOfFintype (Fin (k - 1) → Fin n → F)).map fun r ↦ (ckgsKQuery i r, ())
  answerGen x q := ∑ u : Fin n, q u * x u
  extract _ ans _ := ∑ j : Fin k, ans j
  coeffVec q := q
  answerGen_eq _ _ := rfl

/-- Correctness of $k$-CKGS for every `k ≥ 1` (`main.tex:656`). -/
theorem ckgsKPIR_isCorrect (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (ckgsKPIR F k n).IsCorrect := by
  intro i x qa hqa
  simp only [ckgsKPIR, _root_.PMF.mem_support_map_iff] at hqa
  obtain ⟨r, -, rfl⟩ := hqa
  dsimp only [ckgsKPIR]
  rw [Finset.sum_comm]
  have hsum (u : Fin n) : ∑ j : Fin k, ckgsKQuery i r j u = if u = i then 1 else 0 := by
    let last : Fin k := ⟨k - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast : ckgsKQuery i r last u = (if u = i then 1 else 0) - ∑ s : Fin (k - 1), r s u := by
      simp [ckgsKQuery, last]
    have herase : ∑ j ∈ Finset.univ.erase last, ckgsKQuery i r j u = ∑ s : Fin (k - 1), r s u := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, by
          have hne : j ≠ last := (Finset.mem_erase.mp hj).1
          have hval : j.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
          have := j.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h))
        (fun s _ ↦ ⟨⟨s.val, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [last] at this; omega,
            Finset.mem_univ _⟩, rfl⟩)
        (fun j hj ↦ by
          have hne : j ≠ last := (Finset.mem_erase.mp hj).1
          have hlt : j.val < k - 1 := by
            have hval : j.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
            have := j.isLt; omega
          simp [ckgsKQuery, hlt])
    rw [hlast, herase, sub_add_cancel]
  calc ∑ u : Fin n, ∑ j : Fin k, ckgsKQuery i r j u * x u
      = ∑ u : Fin n, (∑ j : Fin k, ckgsKQuery i r j u) * x u := by
        refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ u : Fin n, (if u = i then 1 else 0) * x u := by
        simp_rw [hsum]
    _ = x i := by simp

/-- Unconditional $(k - 1)$-privacy of $k$-CKGS (`main.tex:656`, Table 1). -/
theorem ckgsKPIR_isPrivate (F : Type*) [Field F] [Fintype F] (k n : ℕ) :
    (ckgsKPIR F k n).IsPrivate (k - 1) := by
  intro i i' T hT _
  have hnot_univ : T ≠ Finset.univ := ne_of_lt hT
  have hex : ∃ j₀ : Fin k, j₀ ∉ T := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hview (idx : Fin n) :
      (ckgsKPIR F k n).queryViewDist idx T =
        (PMF.uniformOfFintype (Fin (k - 1) → Fin n → F)).map fun r (j : T) ↦
          ckgsKQuery idx r j.1 := by
    simp only [PIRScheme.queryViewDist_eq_map, ckgsKPIR, _root_.PMF.map_comp]
    rfl
  rw [hview i, hview i']
  by_cases hj₀lt : j₀.val < k - 1
  · let s₀ : Fin (k - 1) := ⟨j₀.val, hj₀lt⟩
    let δ : Fin n → F := fun u ↦ (if u = i' then 1 else 0) - (if u = i then 1 else 0)
    let e : (Fin (k - 1) → Fin n → F) ≃ (Fin (k - 1) → Fin n → F) :=
      Equiv.addRight (fun s ↦ if s = s₀ then δ else 0)
    have hmatch (r : Fin (k - 1) → Fin n → F) (j : T) :
        ckgsKQuery i' (e r) j.1 = ckgsKQuery i r j.1 := by
      have hjne : j.1 ≠ j₀ := fun h ↦ hj₀ (h ▸ j.2)
      by_cases hjlt : j.1.val < k - 1
      · have hsne : (⟨j.1.val, hjlt⟩ : Fin (k - 1)) ≠ s₀ := by
          intro h
          exact hjne (Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h))
        simp [ckgsKQuery, hjlt, e, hsne]
      · funext u
        simp only [ckgsKQuery, hjlt, ↓reduceDIte, e, Equiv.coe_addRight, Pi.add_apply]
        rw [Finset.sum_add_distrib]
        have hsumδ : ∑ s : Fin (k - 1), (if s = s₀ then δ else 0) u = δ u := by
          rw [Finset.sum_eq_single s₀]
          · simp
          · intro s _ hs; simp [hs]
          · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
        rw [hsumδ]
        simp only [δ]
        ring
    calc (PMF.uniformOfFintype (Fin (k - 1) → Fin n → F)).map (fun r (j : T) ↦ ckgsKQuery i r j.1)
        = ((PMF.uniformOfFintype (Fin (k - 1) → Fin n → F)).map e).map
            (fun r (j : T) ↦ ckgsKQuery i' r j.1) := by
          rw [_root_.PMF.map_comp]
          congr 1; funext r j
          exact (hmatch r j).symm
      _ = _ := by rw [PMF.uniformOfFintype_map_equiv e]
  · congr 1; funext r j
    have hjne : j.1 ≠ j₀ := fun h ↦ hj₀ (h ▸ j.2)
    have hjlt : j.1.val < k - 1 := by
      have hval : j.1.val ≠ j₀.val := fun h ↦ hjne (Fin.ext h)
      have := j.1.isLt; have := j₀.isLt; omega
    simp [ckgsKQuery, hjlt]

/-- Upload cost of $k$-CKGS is `k * n` field elements (Table 1, `main.tex:692`). -/
theorem ckgsKPIR_uploadCost (k n : ℕ) [NeZero n] :
    PIRScheme.uploadCost (k := k) (n := n) (fun _ _ ↦ n) = k * n :=
  PIRScheme.uploadCost_const n

/-- Download rate of $k$-CKGS is `1 / k` (Table 1, `main.tex:692`). -/
theorem ckgsKPIR_downloadRate (k n : ℕ) [NeZero n] :
    PIRScheme.downloadRate (k := k) (n := n) 1 (fun _ _ ↦ 1) = 1 / (k : ℚ) := by
  rw [PIRScheme.downloadRate_const]
  simp

/-- **Non-degenerate joint-hypothesis witness for Lemma 2 (`comPIR_k_verifiable`)**:
there exists a prime-order family `p(λ) ≥ 2^λ` such that 2-CKGS over `ZMod (p λ)` with
$2 \times (\lambda + 5)$ databases and all-colluding coalition `B = Finset.univ` (`|B| = 2 = k`)
is $2$-verifiable in the combined Type-III GBGM + ROM against every `(T_G, T_H)`-query adversary
with `T_G(λ) = λ + 1` and `T_H(λ) = λ + 1`. -/
theorem lmCkgs2_verifiability_witness :
    ∃ p : ℕ → ℕ, (∀ lam, (p lam).Prime) ∧ (∀ lam, 2 ^ lam ≤ p lam) ∧
      ∀ [∀ lam, NeZero (p lam)]
        (X : ∀ lam, Matrix (Fin 2) (Fin (lam + 5)) (ZMod (p lam)))
        (i : ∀ lam, Fin (lam + 5))
        (A : ∀ lam, LMGGMInput (lam + 5) (ZMod (p lam)) (ZMod (p lam)) (ZMod (p lam)) →
          ZMod (p lam) →
          ((j : (Finset.univ : Finset (Fin 2))) → Fin (lam + 5) → ZMod (p lam)) →
          ProbOracleComp
            (BilinearGroupOracleSpec (p lam) (ZMod (p lam)) (ZMod (p lam)) (ZMod (p lam)) ⊕ₒ
              HashOracleSpec (p lam) 2)
            ((j : (Finset.univ : Finset (Fin 2))) →
              ((Fin 2 → ZMod (p lam)) × ZMod (p lam)) × ZMod (p lam))),
        (∀ lam inp com qs, IsBilinearQueryBounded (A lam inp com qs) (lam + 1)) →
        (∀ lam inp com qs, IsHashQueryBounded (A lam inp com qs) (lam + 1)) →
        Negligible fun lam ↦
          (comPIRVerifGameROM ⟨Function.Embedding.refl _⟩ ⟨Function.Embedding.refl _⟩
            ⟨Function.Embedding.refl _⟩ (ckgs2PIR (ZMod (p lam)) (lam + 5))
            (X lam) (i lam) Finset.univ (A lam)).succProbability := by
  obtain ⟨p, hp, hpow, hneg⟩ := exists_prime_family_inv_negligible
  refine ⟨p, hp, hpow, ?_⟩
  intro instNeZero X i A hG hH
  have hId : PolynomiallyBounded (fun lam : ℕ ↦ lam) := PolynomiallyBounded.id
  exact comPIR_k_verifiable (fun _ ↦ ⟨Function.Embedding.refl _⟩)
    (fun _ ↦ ⟨Function.Embedding.refl _⟩) (fun _ ↦ ⟨Function.Embedding.refl _⟩)
    hp (fun lam ↦ by omega)
    (PolynomiallyBounded.const 2)
    (hId.add (PolynomiallyBounded.const 5))
    (hId.add (PolynomiallyBounded.const 1))
    (hId.add (PolynomiallyBounded.const 1))
    hneg
    (fun lam ↦ ckgs2PIR (ZMod (p lam)) (lam + 5))
    (fun lam ↦ ckgs2PIR_isCorrect (ZMod (p lam)) (lam + 5))
    X i (fun _ ↦ Finset.univ) A hG hH

/-! ### Section 3: Woodruff–Yekhanin (WY) PIR Scheme (`main.tex:672-673`, Appendix B) -/

/-- Existence of a weight-`d` subset encoding $E : [n] \hookrightarrow \{S \subseteq [\ell] :
|S| = d\}$ whenever $n \le \binom{\ell}{d}$ (`main.tex:826`). -/
theorem exists_wy_encoding {n d ℓ : ℕ} (h : n ≤ ℓ.choose d) :
    Nonempty (Fin n ↪ {S : Finset (Fin ℓ) // S.card = d}) := by
  have hcard : n ≤ Fintype.card {S : Finset (Fin ℓ) // S.card = d} := by
    let s : Finset (Finset (Fin ℓ)) := (Finset.univ : Finset (Fin ℓ)).powersetCard d
    let e : {S : Finset (Fin ℓ) // S.card = d} ≃ s :=
      { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
        invFun := fun ⟨S, hS⟩ ↦ ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
    simpa only [s, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h
  exact Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hcard)

/-- Parameters of the Woodruff–Yekhanin (WY) $k$-server $t$-private PIR scheme over a finite
field `F` (Appendix B, `main.tex:824-830`). -/
structure WYParams (F : Type*) [Field F] [Fintype F] (k n t d ℓ : ℕ) where
  /-- Privacy threshold $t \ge 1$. -/
  ht_pos : 1 ≤ t
  /-- Fewer colluding servers than total servers: $t < k$. -/
  ht_lt : t < k
  /-- Degree parameter $d = \lfloor (2k - 1) / t \rfloor$. -/
  hd : d = (2 * k - 1) / t
  /-- Injective weight-$d$ encoding $E : [n] \hookrightarrow \binom{[\ell]}{d}$. -/
  E : Fin n ↪ {S : Finset (Fin ℓ) // S.card = d}
  /-- Evaluation points $\{\beta_j\}_{j \in [k]} \subseteq \mathbb{F}^*$. -/
  β : Fin k → F
  /-- Distinctness of the evaluation points. -/
  β_inj : Function.Injective β
  /-- Nonzeroness of the evaluation points. -/
  β_ne_zero : ∀ j : Fin k, β j ≠ 0

namespace WYParams

variable {F : Type*} [Field F] [Fintype F] {k n t d ℓ : ℕ} (P : WYParams F k n t d ℓ)

/-- Degree bound $d \cdot t \le 2k - 1 < 2k$ (`main.tex:834`). -/
theorem d_mul_t_lt_two_mul_k (P : WYParams F k n t d ℓ) : d * t < 2 * k := by
  have hle : d * t ≤ 2 * k - 1 := by
    rw [P.hd]
    exact Nat.div_mul_le_self (2 * k - 1) t
  have hk : 1 ≤ k := by have := P.ht_pos; have := P.ht_lt; omega
  omega

/-- Encoding polynomial evaluation $F_{\mathbf{x}}(\mathbf{z}) =
\sum_{j \in [n]} x_j \prod_{u \in E(j)} z_u$ (`main.tex:828`). -/
@[expose] def evalPoly (x : Fin n → F) (z : Fin ℓ → F) : F :=
  ∑ j : Fin n, x j * ∏ u ∈ (P.E j).1, z u

/-- Partial derivative $\frac{\partial F_{\mathbf{x}}}{\partial z_u}(\mathbf{z}) =
\sum_{j : u \in E(j)} x_j \prod_{w \in E(j) \setminus \{u\}} z_w$ (`main.tex:833`). -/
@[expose] def partialDeriv (x : Fin n → F) (u : Fin ℓ) (z : Fin ℓ → F) : F :=
  ∑ j : Fin n, if u ∈ (P.E j).1 then x j * ∏ w ∈ (P.E j).1.erase u, z w else 0

/-- Linearity of `evalPoly` in the database `x` (`main.tex:673`, `842`). -/
theorem evalPoly_linear (x : Fin n → F) (q : Fin ℓ → F) :
    P.evalPoly x q = ∑ j : Fin n, (∏ u ∈ (P.E j).1, q u) * x j := by
  unfold evalPoly
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Linearity of each partial-derivative answer component in the database `x`
(`main.tex:673`, `842`). -/
theorem partialDeriv_linear (x : Fin n → F) (u : Fin ℓ) (q : Fin ℓ → F) :
    P.partialDeriv x u q =
      ∑ j : Fin n, (if u ∈ (P.E j).1 then ∏ w ∈ (P.E j).1.erase u, q w else 0) * x j := by
  unfold partialDeriv
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [mul_comm]

/-- Evaluating $F_{\mathbf{x}}$ at the indicator vector $E(i)$ recovers $x_i$ (`main.tex:830`). -/
theorem evalPoly_indicator (x : Fin n → F) (i : Fin n) :
    P.evalPoly x (subsetIndicator (P.E i).1) = x i := by
  unfold evalPoly
  rw [Finset.sum_eq_single i]
  · have h1 : ∏ u ∈ (P.E i).1, subsetIndicator (F := F) (P.E i).1 u = 1 :=
      Finset.prod_eq_one fun u hu ↦ by simp [subsetIndicator, hu]
    rw [h1, mul_one]
  · intro j _ hji
    have hnot : ¬ (P.E j).1 ⊆ (P.E i).1 := by
      intro hsub
      have heq : (P.E j).1 = (P.E i).1 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [(P.E j).2, (P.E i).2])
      exact hji (P.E.injective (Subtype.ext heq))
    obtain ⟨u₀, hu₀j, hu₀i⟩ := Finset.not_subset.mp hnot
    have h0 : ∏ u ∈ (P.E j).1, subsetIndicator (F := F) (P.E i).1 u = 0 :=
      Finset.prod_eq_zero hu₀j (by simp [subsetIndicator, hu₀i])
    rw [h0, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- Query vector $q_j = E(i) + \sum_{s=1}^t \beta_j^s v_s$ sent to server `j` (`main.tex:832`). -/
@[expose] def queryVec (i : Fin n) (v : Fin t → Fin ℓ → F) (j : Fin k) : Fin ℓ → F :=
  fun u ↦ subsetIndicator (P.E i).1 u + ∑ s : Fin t, P.β j ^ (s.val + 1) * v s u

/-- Coordinate curve polynomial $E(i)_u + \sum_{s=1}^t v_{s,u} y^s \in \mathbb{F}[y]$
(`main.tex:834`). -/
@[expose] noncomputable def coordPoly (i : Fin n) (v : Fin t → Fin ℓ → F) (u : Fin ℓ) : F[X] :=
  C (subsetIndicator (P.E i).1 u) + ∑ s : Fin t, C (v s u) * X ^ (s.val + 1)

/-- Univariate restriction $f(y) = F_{\mathbf{x}}(E(i) + \sum_{s=1}^t y^s v_s)$ (`main.tex:834`). -/
@[expose] noncomputable def linePoly (i : Fin n) (v : Fin t → Fin ℓ → F) (x : Fin n → F) : F[X] :=
  ∑ j : Fin n, C (x j) * ∏ u ∈ (P.E j).1, P.coordPoly i v u

private theorem coordPoly_eval_zero (i : Fin n) (v : Fin t → Fin ℓ → F) (u : Fin ℓ) :
    (P.coordPoly i v u).eval 0 = subsetIndicator (P.E i).1 u := by
  simp [coordPoly, Polynomial.eval_finsetSum]

private theorem coordPoly_eval_beta (i : Fin n) (v : Fin t → Fin ℓ → F) (u : Fin ℓ) (j : Fin k) :
    (P.coordPoly i v u).eval (P.β j) = P.queryVec i v j u := by
  simp only [coordPoly, queryVec, eval_add, eval_C, Polynomial.eval_finsetSum, eval_mul,
    eval_pow, eval_X]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

private theorem natDegree_coordPoly_le (i : Fin n) (v : Fin t → Fin ℓ → F) (u : Fin ℓ) :
    (P.coordPoly i v u).natDegree ≤ t := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (v s u) (s.val + 1)).trans (Nat.succ_le_of_lt s.isLt)

/-- Degree bound $\deg(f) \le d \cdot t < 2k$ (`main.tex:834`). -/
theorem natDegree_linePoly_lt (i : Fin n) (v : Fin t → Fin ℓ → F) (x : Fin n → F) :
    (P.linePoly i v x).natDegree < 2 * k := by
  have hle : (P.linePoly i v x).natDegree ≤ d * t := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le (x j) _).trans ?_
    calc (∏ u ∈ (P.E j).1, P.coordPoly i v u).natDegree
        ≤ ∑ u ∈ (P.E j).1, (P.coordPoly i v u).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _u ∈ (P.E j).1, t := Finset.sum_le_sum fun u _ ↦ P.natDegree_coordPoly_le i v u
      _ = d * t := by simp [(P.E j).2]
  exact lt_of_le_of_lt hle P.d_mul_t_lt_two_mul_k

/-- $f(0) = F_{\mathbf{x}}(E(i)) = x_i$ (`main.tex:834`). -/
theorem linePoly_eval_zero (i : Fin n) (v : Fin t → Fin ℓ → F) (x : Fin n → F) :
    (P.linePoly i v x).eval 0 = x i := by
  rw [← P.evalPoly_indicator x i]
  unfold linePoly evalPoly
  simp [Polynomial.eval_finsetSum, Polynomial.eval_prod, P.coordPoly_eval_zero]

/-- $f(\beta_j) = F_{\mathbf{x}}(q_j)$ (`main.tex:834`). -/
theorem linePoly_eval_beta (i : Fin n) (v : Fin t → Fin ℓ → F) (x : Fin n → F) (j : Fin k) :
    (P.linePoly i v x).eval (P.β j) = P.evalPoly x (P.queryVec i v j) := by
  unfold linePoly evalPoly
  simp [Polynomial.eval_finsetSum, Polynomial.eval_prod, P.coordPoly_eval_beta]

/-- **Algebraic chain rule** (`main.tex:837-838`):
$f'(\beta_j) = \sum_{u \in [\ell]} \frac{\partial F_{\mathbf{x}}}{\partial z_u}(q_j) \cdot
\left.\frac{d}{dy}\left(E(i)_u + \sum_{s=1}^t v_{s,u} y^s\right)\right|_{\beta_j}$. -/
theorem linePoly_deriv_beta (i : Fin n) (v : Fin t → Fin ℓ → F) (x : Fin n → F) (j : Fin k) :
    (Polynomial.derivative (P.linePoly i v x)).eval (P.β j) =
      ∑ u : Fin ℓ, P.partialDeriv x u (P.queryVec i v j) *
        (Polynomial.derivative (P.coordPoly i v u)).eval (P.β j) := by
  unfold linePoly partialDeriv
  simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset,
    Polynomial.eval_finsetSum, eval_mul, eval_C, Polynomial.eval_prod, P.coordPoly_eval_beta]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : Finset.univ.filter (fun u : Fin ℓ ↦ u ∈ (P.E r).1) = (P.E r).1 := by
    ext u; simp
  have hite :
      (∑ u : Fin ℓ, (if u ∈ (P.E r).1 then x r * ∏ w ∈ (P.E r).1.erase u, P.queryVec i v j w
          else 0) * (Polynomial.derivative (P.coordPoly i v u)).eval (P.β j)) =
        ∑ u ∈ (P.E r).1,
          x r * (∏ w ∈ (P.E r).1.erase u, P.queryVec i v j w) *
            (Polynomial.derivative (P.coordPoly i v u)).eval (P.β j) := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ (P.E r).1 <;> simp [hu]
  rw [hite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Confluent Vandermonde matrix $V_{\text{WY}}$ of size $2k \times 2k$ for Hermite interpolation
at $\{\beta_j\}_{j \in [k]}$ with multiplicity $2$ at every node
(`TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde`). -/
@[expose] noncomputable def hermiteMatrix :
    Matrix (Fin (∑ _ : Fin k, 2)) (Fin (∑ _ : Fin k, 2)) F :=
  Matrix.confluentVandermonde P.β (fun _ : Fin k ↦ 2)

/-- Hermite-interpolation extraction algorithm of Woodruff–Yekhanin (`main.tex:834-839`). -/
@[expose] noncomputable def extract (i : Fin n)
    (ans : Fin k → F × (Fin ℓ → F)) (v : Fin t → Fin ℓ → F) : F :=
  let rhs : Fin (∑ _ : Fin k, 2) → F := fun ρ ↦
    let idx := finSigmaFinEquiv.symm ρ
    if idx.2.val = 0 then (ans idx.1).1
    else ∑ u : Fin ℓ, (ans idx.1).2 u * (Polynomial.derivative (P.coordPoly i v u)).eval (P.β idx.1)
  have h0 : 0 < ∑ _ : Fin k, 2 := by
    have : 1 ≤ k := by have := P.ht_pos; have := P.ht_lt; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  (P.hermiteMatrix⁻¹.mulVec rhs) ⟨0, h0⟩

/-- Woodruff–Yekhanin $k$-server $t$-private PIR scheme packaged as a `PIRScheme`
(Appendix B, `main.tex:824-841`). -/
@[expose] noncomputable def toPIRScheme :
    PIRScheme F k n (Fin ℓ → F) (F × (Fin ℓ → F)) (Fin t → Fin ℓ → F) where
  queriesGen i :=
    (PMF.uniformOfFintype (Fin t → Fin ℓ → F)).map fun v ↦ (P.queryVec i v, v)
  answerGen x q := (P.evalPoly x q, fun u ↦ P.partialDeriv x u q)
  extract i ans v := P.extract i ans v

/-- **Correctness of Woodruff–Yekhanin PIR** (`main.tex:834-839`): over any finite field `F`
(including characteristic $2$), Hermite interpolation via `Matrix.confluentVandermonde` recovers
$f(0) = x_i$ from all $k$ server answers $(F_{\mathbf{x}}(q_j), \nabla F_{\mathbf{x}}(q_j))$. -/
theorem wyPIR_isCorrect : P.toPIRScheme.IsCorrect := by
  intro i x qa hqa
  simp only [toPIRScheme, _root_.PMF.mem_support_map_iff] at hqa
  obtain ⟨v, -, rfl⟩ := hqa
  dsimp only [toPIRScheme, extract]
  have hsum : ∑ _ : Fin k, 2 = 2 * k := by
    simp [Finset.sum_const, mul_comm]
  have hdeg : (P.linePoly i v x).natDegree < ∑ _ : Fin k, 2 := by
    rw [hsum]; exact P.natDegree_linePoly_lt i v x
  let cVec : Fin (∑ _ : Fin k, 2) → F := fun j ↦ (P.linePoly i v x).coeff j.val
  let rhs : Fin (∑ _ : Fin k, 2) → F := fun ρ ↦
    let idx := finSigmaFinEquiv.symm ρ
    if idx.2.val = 0 then P.evalPoly x (P.queryVec i v idx.1)
    else ∑ u : Fin ℓ, P.partialDeriv x u (P.queryVec i v idx.1) *
      (Polynomial.derivative (P.coordPoly i v u)).eval (P.β idx.1)
  have hmul : P.hermiteMatrix.mulVec cVec = rhs := by
    have hM := Matrix.confluentVandermonde_mul P.β (fun _ : Fin k ↦ 2)
      (fun _ : Unit ↦ P.linePoly i v x) (fun _ ↦ hdeg)
    funext ρ
    have hρ := congrArg (fun M ↦ M ρ ()) hM
    simp only [Matrix.mul_apply, Matrix.of_apply] at hρ
    change ∑ j, P.hermiteMatrix ρ j * cVec j = rhs ρ
    rw [show (∑ j, P.hermiteMatrix ρ j * cVec j) =
        (Polynomial.hasseDeriv ((finSigmaFinEquiv.symm ρ).2 : ℕ) (P.linePoly i v x)).eval
          (P.β (finSigmaFinEquiv.symm ρ).1) from hρ]
    dsimp only [rhs]
    have h2 : ((finSigmaFinEquiv.symm ρ).2 : ℕ) = 0 ∨ ((finSigmaFinEquiv.symm ρ).2 : ℕ) = 1 := by
      have := (finSigmaFinEquiv.symm ρ).2.isLt; omega
    rcases h2 with h0 | h1
    · rw [h0, ite_eq_left rfl, Polynomial.hasseDeriv_zero', P.linePoly_eval_beta]
    · rw [h1, ite_eq_right (by omega), Polynomial.hasseDeriv_one', P.linePoly_deriv_beta]
  have hdet : IsUnit P.hermiteMatrix.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_confluentVandermonde_ne_zero P.β_inj (fun _ : Fin k ↦ 2))
  have hinv : P.hermiteMatrix⁻¹.mulVec rhs = cVec := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hinv]
  change (P.linePoly i v x).coeff 0 = x i
  rw [Polynomial.coeff_zero_eq_eval_zero, P.linePoly_eval_zero]

/-- Underlying Shamir secret-sharing parameters shared by every coordinate of WY queries. -/
private def shamirParams : Cslib.Crypto.Protocols.SecretSharing.Shamir.Params F (Fin k) where
  threshold := t
  threshold_lt_card := by simpa only [Fintype.card_fin] using P.ht_lt
  point := P.β
  point_injective := P.β_inj
  point_nonzero := P.β_ne_zero

private theorem shamir_share_eq (coeffs : Fin t → F) (secret : F) (j : Fin k) :
    Cslib.Crypto.Protocols.SecretSharing.Shamir.share P.shamirParams coeffs secret j =
      secret + ∑ s : Fin t, P.β j ^ (s.val + 1) * coeffs s := by
  change (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.sharingPolynomial secret
    (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial t coeffs)).eval
      (P.shamirParams.point j) = _
  rw [Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.sharingPolynomial_eval]
  dsimp only [shamirParams]
  congr 1
  have htail :
      (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial t coeffs).eval
        (P.β j) = ∑ s : Fin t, coeffs s * P.β j ^ s.val := by
    set p := Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial t coeffs
    have hlt : p.degree < t :=
      Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial_degree_lt t coeffs
    rw [Polynomial.eval_eq_sum_range' (n := t) (by
      by_cases hp0 : p = 0
      · rw [hp0, Polynomial.natDegree_zero]; exact P.ht_pos
      · rw [Polynomial.degree_eq_natDegree hp0] at hlt
        exact_mod_cast hlt)]
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ p.coeff m * P.β j ^ m)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    exact Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.tailPolynomial_coeff t coeffs s
  rw [htail, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pow_succ']
  ring

/-- **Unconditional $t$-privacy of Woodruff–Yekhanin PIR** (`main.tex:826`, `832`):
each coordinate $u \in [\ell]$ of the query tuple is an independent Shamir secret sharing of
$E(i)_u$ with threshold $t$, so any coalition $T \subseteq [k]$ of size $|T| \le t$ sees a view
independent of $i$ (proved directly via `Cslib.Crypto.Protocols.SecretSharing.Shamir`). -/
theorem wyPIR_isPrivate : P.toPIRScheme.IsPrivate t := by
  intro i i' T _ hcard
  have hnotAuth : ¬ Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized P.shamirParams T := by
    change ¬ (t + 1 ≤ T.card)
    omega
  let eFlip : (Fin t → Fin ℓ → F) ≃ (Fin ℓ → Fin t → F) :=
    { toFun := fun f u s ↦ f s u
      invFun := fun g s u ↦ g u s
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eView : (Fin ℓ → T → F) ≃ (T → Fin ℓ → F) :=
    { toFun := fun f j u ↦ f u j
      invFun := fun g u j ↦ g j u
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfactor (idx : Fin n) :
      P.toPIRScheme.queryViewDist idx T =
        (PMF.pi fun u : Fin ℓ ↦
          Cslib.Crypto.Protocols.SecretSharing.viewDistOf
            (Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformTailSampler P.shamirParams).gen
            (Cslib.Crypto.Protocols.SecretSharing.Shamir.share P.shamirParams) T
            (subsetIndicator (P.E idx).1 u)).map eView := by
    simp only [PIRScheme.queryViewDist_eq_map, toPIRScheme, _root_.PMF.map_comp]
    have hunif :
        PMF.uniformOfFintype (Fin t → Fin ℓ → F) =
          (PMF.pi fun _ : Fin ℓ ↦ PMF.uniformOfFintype (Fin t → F)).map eFlip.symm := by
      rw [PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv eFlip.symm]
    rw [hunif, _root_.PMF.map_comp]
    have hpi :
        (PMF.pi fun u : Fin ℓ ↦
          Cslib.Crypto.Protocols.SecretSharing.viewDistOf
            (Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformTailSampler P.shamirParams).gen
            (Cslib.Crypto.Protocols.SecretSharing.Shamir.share P.shamirParams) T
            (subsetIndicator (P.E idx).1 u)) =
        (PMF.pi fun _ : Fin ℓ ↦ PMF.uniformOfFintype (Fin t → F)).map
          (fun w u (j : T) ↦ Cslib.Crypto.Protocols.SecretSharing.Shamir.share P.shamirParams (w u)
            (subsetIndicator (P.E idx).1 u) j.1) := by
      change (PMF.pi fun u : Fin ℓ ↦
          (PMF.uniformOfFintype (Fin t → F)).map fun (coeffs : Fin t → F) (j : T) ↦
            Cslib.Crypto.Protocols.SecretSharing.Shamir.share P.shamirParams coeffs
              (subsetIndicator (P.E idx).1 u) j.1) = _
      exact PMF.pi_map (fun _ : Fin ℓ ↦ PMF.uniformOfFintype (Fin t → F))
        (fun u (coeffs : Fin t → F) (j : T) ↦
          Cslib.Crypto.Protocols.SecretSharing.Shamir.share P.shamirParams coeffs
            (subsetIndicator (P.E idx).1 u) j.1)
    rw [hpi, _root_.PMF.map_comp]
    congr 1
    funext w j u
    simp only [Function.comp_def, eFlip, eView, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      queryVec, P.shamir_share_eq]
  rw [hfactor i, hfactor i']
  congr 2
  funext u
  exact Cslib.Crypto.Protocols.SecretSharing.Shamir.view_indist_of_tailSampler
    P.shamirParams (Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformTailSampler P.shamirParams)
    T hnotAuth (subsetIndicator (P.E i).1 u) (subsetIndicator (P.E i').1 u)

/-- Upload cost of Woodruff–Yekhanin PIR is `k * ℓ` field elements (Table 1, `main.tex:697`). -/
theorem wyPIR_uploadCost [NeZero n] :
    PIRScheme.uploadCost (k := k) (n := n) (fun _ _ ↦ ℓ) = k * ℓ :=
  PIRScheme.uploadCost_const ℓ

end WYParams

/-- Non-degenerate parameter witness for Woodruff–Yekhanin PIR: over `ZMod 5`, there exist valid
parameters with `k = 2`, `t = 1`, `d = 3`, `ℓ = 4`, `n = 4` (`4 ≤ 4.choose 3 = 4`),
`β = ![1, 2]`. -/
theorem exists_wyParams_zmod5 :
    ∃ (_ : Fact (Nat.Prime 5)), Nonempty (WYParams (ZMod 5) 2 4 1 3 4) := by
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨hp5, ⟨{
    ht_pos := le_rfl
    ht_lt := by omega
    hd := by decide
    E := Classical.choice (exists_wy_encoding (n := 4) (d := 3) (ℓ := 4) (by decide))
    β := ![1, 2]
    β_inj := by
      intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h h12
      · exact absurd h.symm h12
      · rfl
    β_ne_zero := by
      intro j
      fin_cases j
      · exact h10
      · exact h20
  }⟩⟩

/-! ### Section 4: Bitar–El Rouayheb (BE) Block PIR & LM-BE (`main.tex:675-676`, Appendix B) -/

/-- Parameters of the Bitar–El Rouayheb (BE) $k$-server $t$-private block PIR scheme over a finite
field `F`, retrieving blocks of $k - t$ field elements (Appendix B, `main.tex:844-883`). -/
structure BEParams (F : Type*) [Field F] [Fintype F] (k n t : ℕ) where
  /-- Fewer colluding servers than total servers: $t < k$. -/
  ht : t < k
  /-- $k$ distinct evaluation points $\{\beta_a\}_{a \in [k]} \subseteq \mathbb{F}$. -/
  β : Fin k → F
  /-- Distinctness of the evaluation points. -/
  β_inj : Function.Injective β

namespace BEParams

variable {F : Type*} [Field F] [Fintype F] {k n t : ℕ} (P : BEParams F k n t)

/-- The $k \times k$ Vandermonde matrix $\mathbf{V} = (\beta_a^{b-1})_{a, b \in [k]}$
(`main.tex:849`). -/
@[expose] def vandermondeMat : Matrix (Fin k) (Fin k) F :=
  Matrix.vandermonde P.β

/-- The $k \times (k-t)n$ matrix $\mathbf{M}$ stacking $t$ random vectors $\mathbf{v}_1, \dots,
\mathbf{v}_t$ above the $k - t$ standard basis vectors for block $i$ (`main.tex:864-877`). -/
@[expose] def msgMat (P : BEParams F k n t) (i : Fin n)
    (v : Fin t → Fin n × Fin (k - t) → F) :
    Matrix (Fin k) (Fin n × Fin (k - t)) F :=
  let _ := P
  fun r col ↦
    if hr : r.val < t then v ⟨r.val, hr⟩ col
    else if col = (i, ⟨r.val - t, by have := r.isLt; omega⟩) then 1 else 0

/-- Query matrix $\mathbf{Q} = \mathbf{V}\mathbf{M}$ (`main.tex:852-878`). -/
@[expose] def queryMat (i : Fin n) (v : Fin t → Fin n × Fin (k - t) → F) :
    Matrix (Fin k) (Fin n × Fin (k - t)) F :=
  P.vandermondeMat * P.msgMat i v

/-- Bitar–El Rouayheb block PIR scheme retrieving a block of $k - t$ field elements
(Appendix B, `main.tex:844-881`). -/
@[expose] noncomputable def toBlockPIRScheme :
    BlockPIRScheme F k n (k - t) (Fin n × Fin (k - t) → F) F Unit where
  queriesGen i :=
    (PMF.uniformOfFintype (Fin t → Fin n × Fin (k - t) → F)).map fun v ↦
      (fun j ↦ P.queryMat i v j, ())
  answerGen x q := ∑ col : Fin n × Fin (k - t), q col * x col
  extract _ ans _ :=
    fun s : Fin (k - t) ↦ (P.vandermondeMat⁻¹.mulVec ans) ⟨t + s.val, by have := s.isLt; omega⟩

/-- **Correctness of Bitar–El Rouayheb block PIR** (`main.tex:880`):
$\mathbf{V}^{-1}\mathbf{Q}\mathbf{x} = \mathbf{M}\mathbf{x}$ recovers the $i$-th block
$(x_{i, 1}, \dots, x_{i, k - t})$. -/
theorem bePIR_isCorrect : P.toBlockPIRScheme.IsCorrect := by
  intro i x qa hqa
  simp only [toBlockPIRScheme, _root_.PMF.mem_support_map_iff] at hqa
  obtain ⟨v, -, rfl⟩ := hqa
  dsimp only [toBlockPIRScheme]
  have hans : (fun j : Fin k ↦ ∑ col : Fin n × Fin (k - t), P.queryMat i v j col * x col) =
      P.vandermondeMat.mulVec ((P.msgMat i v).mulVec x) := by
    funext j
    change ((P.vandermondeMat * P.msgMat i v).mulVec x) j = _
    rw [Matrix.mulVec_mulVec]
  have hdet : IsUnit P.vandermondeMat.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr P.β_inj)
  rw [hans, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  funext s
  simp only [Matrix.mulVec, dotProduct, msgMat]
  have hnotlt : ¬ (t + s.val < t) := by omega
  simp only [hnotlt, ↓reduceDIte]
  have hsub : t + s.val - t = s.val := Nat.add_sub_cancel_left t s.val
  rw [Finset.sum_eq_single (i, s)]
  · simp [hsub]
  · intro col _ hne
    have hne' : col ≠ (i, ⟨t + s.val - t, by have := s.isLt; omega⟩) := by
      intro heq; exact hne (by simpa [hsub] using heq)
    rw [ite_eq_right hne', zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (i, s)) hnot

/-- **Unconditional $t$-privacy of Bitar–El Rouayheb block PIR** (`main.tex:882`):
for any coalition $T \subseteq [k]$ of size $|T| \le t$, the $t \times t$ Vandermonde submatrix
formed by $t$ rows containing $T$ and the first $t$ columns is invertible, so the $t$ random
vectors $\mathbf{v}_1, \dots, \mathbf{v}_t$ mask the deterministic block rows completely. -/
theorem bePIR_isPrivate : P.toBlockPIRScheme.IsPrivate t := by
  intro i i' T _ hcard
  have hview (idx : Fin n) :
      P.toBlockPIRScheme.queryViewDist idx T =
        (PMF.uniformOfFintype (Fin t → Fin n × Fin (k - t) → F)).map fun v (j : T) ↦
          P.queryMat idx v j.1 := by
    simp only [BlockPIRScheme.queryViewDist_eq_map, toBlockPIRScheme, _root_.PMF.map_comp]
    rfl
  rw [hview i, hview i']
  have hsub_le : t ≤ Fintype.card (Fin k) := by
    simpa only [Fintype.card_fin] using Nat.le_of_lt P.ht
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hcard hsub_le
  have hcardS : Fintype.card S = t := by simpa only [Fintype.card_coe] using hScard
  let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
  let rowIdx : Fin t → Fin k := fun r ↦ (eS r).1
  have hrow_inj : Function.Injective rowIdx :=
    Subtype.val_injective.comp eS.injective
  let V_S : Matrix (Fin t) (Fin t) F := Matrix.vandermonde (P.β ∘ rowIdx)
  have hdetS : IsUnit V_S.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (P.β_inj.comp hrow_inj))
  let detPart (idx : Fin n) (j : Fin k) (col : Fin n × Fin (k - t)) : F :=
    ∑ s : Fin (k - t), P.β j ^ (t + s.val) * if col = (idx, s) then 1 else 0
  have hdecomp (idx : Fin n) (v : Fin t → Fin n × Fin (k - t) → F)
      (j : Fin k) (col : Fin n × Fin (k - t)) :
      P.queryMat idx v j col =
        (∑ s : Fin t, P.β j ^ s.val * v s col) + detPart idx j col := by
    rw [queryMat, Matrix.mul_apply]
    unfold vandermondeMat msgMat
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r : Fin k ↦ r.val < t)]
    congr 1
    · refine Finset.sum_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
        (fun s _ ↦ ⟨⟨s.val, by have := P.ht; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
        (fun r hr ↦ by
          have hlt : r.val < t := (Finset.mem_filter.mp hr).2
          simp [Matrix.vandermonde_apply, hlt])
    · refine Finset.sum_bij (fun r hr ↦ ⟨r.val - t, by
          have hge : ¬ r.val < t := (Finset.mem_filter.mp hr).2
          have := r.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have h₁ : ¬ r₁.val < t := (Finset.mem_filter.mp hr₁).2
          have h₂ : ¬ r₂.val < t := (Finset.mem_filter.mp hr₂).2
          have hv := congrArg (Fin.val : Fin (k - t) → ℕ) h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun s _ ↦ ⟨⟨t + s.val, by have := s.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (Nat.add_sub_cancel_left t s.val)⟩)
        (fun r hr ↦ by
          have hge : ¬ r.val < t := (Finset.mem_filter.mp hr).2
          have hadd : t + (r.val - t) = r.val := by omega
          simp [Matrix.vandermonde_apply, hge, hadd])
  let δ : Fin t → Fin n × Fin (k - t) → F :=
    fun s col ↦
      (V_S⁻¹.mulVec fun r : Fin t ↦ detPart i (rowIdx r) col - detPart i' (rowIdx r) col) s
  let e : (Fin t → Fin n × Fin (k - t) → F) ≃ (Fin t → Fin n × Fin (k - t) → F) :=
    Equiv.addRight δ
  have hshift (v : Fin t → Fin n × Fin (k - t) → F) (j : T) :
      P.queryMat i' (e v) j.1 = P.queryMat i v j.1 := by
    funext col
    let r : Fin t := eS.symm ⟨j.1, hTS j.2⟩
    have hr : rowIdx r = j.1 := by simp [rowIdx, r]
    rw [hdecomp i' (e v) j.1 col, hdecomp i v j.1 col]
    have hmulδ : ∑ s : Fin t, P.β j.1 ^ s.val * δ s col =
        detPart i j.1 col - detPart i' j.1 col := by
      have hV :
          (V_S.mulVec (V_S⁻¹.mulVec
            fun a : Fin t ↦ detPart i (rowIdx a) col - detPart i' (rowIdx a) col)) r =
          detPart i (rowIdx r) col - detPart i' (rowIdx r) col := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetS, Matrix.one_mulVec]
      simpa only [Matrix.mulVec, dotProduct, V_S, Matrix.vandermonde_apply, Function.comp_apply,
        hr, δ] using hV
    have hsum_add : ∑ s : Fin t, P.β j.1 ^ s.val * (e v) s col =
        (∑ s : Fin t, P.β j.1 ^ s.val * v s col) + ∑ s : Fin t, P.β j.1 ^ s.val * δ s col := by
      simp only [e, Equiv.coe_addRight, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsum_add, hmulδ]
    ring
  calc (PMF.uniformOfFintype (Fin t → Fin n × Fin (k - t) → F)).map
          (fun v (j : T) ↦ P.queryMat i v j.1)
      = ((PMF.uniformOfFintype (Fin t → Fin n × Fin (k - t) → F)).map e).map
          (fun v (j : T) ↦ P.queryMat i' v j.1) := by
        rw [_root_.PMF.map_comp]
        congr 1; funext v j
        exact (hshift v j).symm
    _ = _ := by rw [PMF.uniformOfFintype_map_equiv e]

/-- Upload cost of Bitar–El Rouayheb PIR is `k * (k - t) * n` field elements
(Table 1, `main.tex:702`). -/
theorem bePIR_uploadCost [NeZero n] :
    PIRScheme.uploadCost (k := k) (n := n) (fun _ _ ↦ (k - t) * n) = k * ((k - t) * n) :=
  PIRScheme.uploadCost_const ((k - t) * n)

/-- Download rate of Bitar–El Rouayheb block PIR is `(k - t) / k` (optimal download rate,
Table 1 `main.tex:702`, `721`). -/
theorem bePIR_downloadRate [NeZero n] :
    PIRScheme.downloadRate (k := k) (n := n) (k - t) (fun _ _ ↦ 1) =
      ((k - t : ℕ) : ℚ) / (k : ℚ) := by
  rw [PIRScheme.downloadRate_const]
  simp

end BEParams

/-- A $k$-server block Committed PIR scheme retrieving blocks of `b` $m$-element columns
(`main.tex:675-676`, `846-848`). -/
structure BlockComPIRScheme (F : Type*) (k m n b : ℕ) (PP C Q A W : Type*) where
  /-- Randomized setup outputting public parameters `pp`. -/
  setup : PMF PP
  /-- Deterministic commitment generator on $n$ blocks of $b$ columns of length $m$. -/
  commitmentGen : PP → (Fin n × Fin b → Fin m → F) → C
  /-- Randomized query generator taking block index `i : Fin n`. -/
  queriesGen : Fin n → PMF (Fin k → Q)
  /-- Deterministic server answer and witness generator. -/
  respond : PP → (Fin n × Fin b → Fin m → F) → Q → A × W
  /-- Deterministic client verification and block extractor returning `some block` or `none`. -/
  extract : PP → C → (Fin k → Q) → (Fin k → A × W) → Option (Fin b → Fin m → F)

/-- Block LM-BE Committed PIR scheme combining the Lai–Malavolta LMC on $(k - t)n$ column hashes
(`main.tex:676`, `721`) with the Bitar–El Rouayheb block PIR scheme (`main.tex:844-883`).
Each block $i \in [n]$ consists of $k - t$ columns in $\mathbb{Z}_p^m$, hashed individually into
$(k - t)n$ digests committed by a single $(k - t)n$-dimensional Lai–Malavolta LMC. -/
@[expose] noncomputable def lmBeBlockComPIR {p k m n t : ℕ} [Fact p.Prime]
    (bg : BilinearGroup p) (hn : 1 ≤ n)
    (P : BEParams (ZMod p) k n t)
    (h : (Fin m → ZMod p) → ZMod p) :
    BlockComPIRScheme (ZMod p) k m n (k - t)
      (LMPublicParams bg (n * (k - t))) bg.G₁
      (Fin n × Fin (k - t) → ZMod p) ((Fin m → ZMod p) × ZMod p) bg.G₂ :=
  let e : Fin n × Fin (k - t) ≃ Fin (n * (k - t)) := finProdFinEquiv
  let hn' : 1 ≤ n * (k - t) := Nat.mul_pos hn (Nat.sub_pos_of_lt P.ht)
  let lmc := laiMalavoltaLMC bg (n * (k - t)) hn'
  let hashes (X : Fin n × Fin (k - t) → Fin m → ZMod p) : Fin (n * (k - t)) → ZMod p :=
    fun idx ↦ h (X (e.symm idx))
  { setup := lmc.setup
    commitmentGen := fun pp X ↦ lmc.commitmentGen pp (hashes X)
    queriesGen := fun i ↦ (P.toBlockPIRScheme.queriesGen i).map Prod.fst
    respond := fun pp X q ↦
      let aX : Fin m → ZMod p := fun row ↦ P.toBlockPIRScheme.answerGen (fun col ↦ X col row) q
      let ah : ZMod p := P.toBlockPIRScheme.answerGen (fun col ↦ h (X col)) q
      let c : Fin (n * (k - t)) → ZMod p := fun idx ↦ q (e.symm idx)
      ((aX, ah), lmc.witnessGen pp (hashes X) c ah)
    extract := fun pp com qs aw ↦
      if ∀ j : Fin k,
          lmc.verify pp com (fun idx ↦ qs j (e.symm idx)) (aw j).1.2 (aw j).2 = true then
        let hHat : Fin (k - t) → ZMod p :=
          P.toBlockPIRScheme.extract ⟨0, hn⟩ (fun j ↦ (aw j).1.2) ()
        let xHat : Fin (k - t) → Fin m → ZMod p :=
          fun s row ↦ P.toBlockPIRScheme.extract ⟨0, hn⟩ (fun j ↦ (aw j).1.1 row) () s
        if ∀ s : Fin (k - t), h (xHat s) = hHat s then some xHat else none
      else none }

/-- **Correctness of block LM-BE Com-PIR** (`main.tex:675-676`, `721`): when all `k` servers act
honestly, every server's Lai–Malavolta witness over the `(k - t) * n` column hashes verifies and
the client recovers all `k - t` columns of block `i`. -/
theorem lmBeBlockComPIR_isCorrect {p k m n t : ℕ} [Fact p.Prime]
    (bg : BilinearGroup p) (hn : 1 ≤ n)
    (P : BEParams (ZMod p) k n t)
    (h : (Fin m → ZMod p) → ZMod p)
    (i : Fin n) (X : Fin n × Fin (k - t) → Fin m → ZMod p)
    (pp : LMPublicParams bg (n * (k - t)))
    (hpp : pp ∈ (lmBeBlockComPIR bg hn P h).setup.support)
    (qs : Fin k → Fin n × Fin (k - t) → ZMod p)
    (hqs : qs ∈ ((lmBeBlockComPIR bg hn P h).queriesGen i).support) :
    let comp := lmBeBlockComPIR bg hn P h
    comp.extract pp (comp.commitmentGen pp X) qs (fun j ↦ comp.respond pp X (qs j)) =
      some (fun s ↦ X (i, s)) := by
  dsimp only [lmBeBlockComPIR] at hpp hqs ⊢
  simp only [_root_.PMF.mem_support_map_iff] at hqs
  obtain ⟨qa, hqa, rfl⟩ := hqs
  let e : Fin n × Fin (k - t) ≃ Fin (n * (k - t)) := finProdFinEquiv
  let hn' : 1 ≤ n * (k - t) := Nat.mul_pos hn (Nat.sub_pos_of_lt P.ht)
  have hver : ∀ j : Fin k,
      (laiMalavoltaLMC bg (n * (k - t)) hn').verify pp
        ((laiMalavoltaLMC bg (n * (k - t)) hn').commitmentGen pp (fun idx ↦ h (X (e.symm idx))))
        (fun idx ↦ qa.1 j (e.symm idx))
        (P.toBlockPIRScheme.answerGen (fun col ↦ h (X col)) (qa.1 j))
        ((laiMalavoltaLMC bg (n * (k - t)) hn').witnessGen pp (fun idx ↦ h (X (e.symm idx)))
          (fun idx ↦ qa.1 j (e.symm idx))
          (P.toBlockPIRScheme.answerGen (fun col ↦ h (X col)) (qa.1 j))) = true := by
    intro j
    have hdot : P.toBlockPIRScheme.answerGen (fun col ↦ h (X col)) (qa.1 j) =
        ∑ idx : Fin (n * (k - t)), qa.1 j (e.symm idx) * h (X (e.symm idx)) := by
      dsimp only [BEParams.toBlockPIRScheme]
      exact (Equiv.sum_comp e.symm (fun col ↦ qa.1 j col * h (X col))).symm
    rw [hdot]
    exact laiMalavoltaLMC_isCorrect bg (n * (k - t)) hn' pp hpp
      (fun idx ↦ h (X (e.symm idx))) (fun idx ↦ qa.1 j (e.symm idx))
  rw [ite_eq_left hver]
  have hcorrH :
      P.toBlockPIRScheme.extract ⟨0, hn⟩
        (fun j ↦ P.toBlockPIRScheme.answerGen (fun col ↦ h (X col)) (qa.1 j)) () =
        fun s ↦ h (X (i, s)) := by
    have h1 := P.bePIR_isCorrect i (fun col ↦ h (X col)) qa hqa
    simpa only [BEParams.toBlockPIRScheme] using h1
  have hcorrX :
      (fun s row ↦ P.toBlockPIRScheme.extract ⟨0, hn⟩
        (fun j ↦ P.toBlockPIRScheme.answerGen (fun col ↦ X col row) (qa.1 j)) () s) =
        fun s ↦ X (i, s) := by
    funext s row
    have h1 := congrFun (P.bePIR_isCorrect i (fun col ↦ X col row) qa hqa) s
    simpa only [BEParams.toBlockPIRScheme] using h1
  have hmatch : ∀ s : Fin (k - t),
      h (fun row ↦ P.toBlockPIRScheme.extract ⟨0, hn⟩
        (fun j ↦ P.toBlockPIRScheme.answerGen (fun col ↦ X col row) (qa.1 j)) () s) =
        P.toBlockPIRScheme.extract ⟨0, hn⟩
          (fun j ↦ P.toBlockPIRScheme.answerGen (fun col ↦ h (X col)) (qa.1 j)) () s := by
    intro s
    rw [congrFun hcorrH s, congrFun hcorrX s]
  rw [ite_eq_left hmatch, hcorrX]

/-- **Unconditional $t$-privacy of block LM-BE Com-PIR** (`main.tex:675-676`, `882`):
server-visible queries match `P.toBlockPIRScheme` identically, so every proper coalition of size
at most `t` has identical query distribution for all block indices `i, i'`. -/
theorem lmBeBlockComPIR_isPrivate {p k m n t : ℕ} [Fact p.Prime]
    (bg : BilinearGroup p) (hn : 1 ≤ n)
    (P : BEParams (ZMod p) k n t)
    (h : (Fin m → ZMod p) → ZMod p) :
    ∀ (i i' : Fin n) (T : Finset (Fin k)),
      T ⊂ Finset.univ → T.card ≤ t →
        ((lmBeBlockComPIR bg hn P h).queriesGen i).map (fun qs (j : T) ↦ qs j.1) =
          ((lmBeBlockComPIR bg hn P h).queriesGen i').map (fun qs (j : T) ↦ qs j.1) := by
  intro i i' T hT hcard
  have hview (idx : Fin n) :
      ((lmBeBlockComPIR bg hn P h).queriesGen idx).map (fun qs (j : T) ↦ qs j.1) =
        P.toBlockPIRScheme.queryViewDist idx T := by
    simp only [lmBeBlockComPIR, BlockPIRScheme.queryViewDist_eq_map, _root_.PMF.map_comp]
    rfl
  rw [hview i, hview i']
  exact P.bePIR_isPrivate i i' T hT hcard

/-- Non-degenerate parameter witness for Bitar–El Rouayheb PIR: over `ZMod 5`, there exist valid
parameters with `k = 3`, `n = 2`, `t = 1`, `β = ![1, 2, 3]` (optimal download rate `2 / 3`). -/
theorem exists_beParams_zmod5 :
    ∃ (_ : Fact (Nat.Prime 5)), Nonempty (BEParams (ZMod 5) 3 2 1) := by
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have h13 : (1 : ZMod 5) ≠ 3 := by decide
  have h23 : (2 : ZMod 5) ≠ 3 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨hp5, ⟨{
    ht := by omega
    β := ![1, 2, 3]
    β_inj := by
      intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h h12
      · exact absurd h h13
      · exact absurd h.symm h12
      · rfl
      · exact absurd h h23
      · exact absurd h.symm h13
      · exact absurd h.symm h23
      · rfl
  }⟩⟩

end Papers.arxiv_2302_01733
