module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.AltDepthTwoBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Limited Hazard-Freeness: Example 33 and Theorem 34 (Section 8)

This module formalizes Section 8 of the paper:
* **Helper characterization** (`isHazardFreeOn_iff_split`): reducing limited
  hazard-freeness on any set `S` containing all Boolean inputs to `IsHazardFreeOn` on
  `(f̃⁻¹(1) ∩ S) ∪ (f̃⁻¹(0) ∩ S)`.
* **Example 33** (`example33_mux2_noUU_size`): for `MUX_2`, requiring hazard-freeness only on
  inputs where at least one selector bit is stable reduces the exact optimal leaf size from `17`
  (`thm23_mux2_size`) to `16`. Both the explicit 16-leaf protocol and the 16×16 rank-16 block
  matrix lower bound are verified formally.
* **Theorem 34** (`thm34_simultaneous`, `thm34_kBit_depth`, `thm34_kBit_size`): every Boolean
  function `f` admits a `k`-bit hazard-free De Morgan formula of depth at most
  `2 * ⌈log₂ (∑_{i ≤ k} choose n i)⌉ + 2 * k + depth(f)` and simultaneously leaf size at most
  `(∑_{i ≤ k} choose n i)² * 4^k * size(f)`.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Helper for Splitting `IsHazardFreeOn` via Proposition 32 -/

public theorem isHazardFreeOn_iff_split {n : ℕ} {f : BooleanFunction n}
    {S : Set (TernaryString n)} (F : Formula Boolean.signature n) :
    IsHazardFreeOn F f S ↔
      IsHazardFreeOn F f (({α | IsImplicant f α} ∩ S) ∪ ({β | IsImplicate f β} ∩ S)) := by
  constructor
  · intro ⟨hc, hS⟩
    refine ⟨hc, fun γ hγ => ?_⟩
    rcases hγ with ⟨_, hγS⟩ | ⟨_, hγS⟩
    · exact hS γ hγS
    · exact hS γ hγS
  · intro ⟨hc, hAB⟩
    refine ⟨hc, fun γ hγS => ?_⟩
    cases hval : hazardFreeExt f γ with
    | some b =>
      cases b
      · exact (hAB γ (Or.inr ⟨hval, hγS⟩)).trans hval
      · exact (hAB γ (Or.inl ⟨hval, hγS⟩)).trans hval
    | none =>
      cases hF : F.eval kleeneInterpretation γ with
      | none => rfl
      | some c =>
        have := eval_kleene_instabLe_hazardFreeExt hc γ c hF
        rw [hval] at this
        cases this

public theorem limitedHazardFreeDepth_eq_split {n : ℕ} {f : BooleanFunction n}
    (S : Set (TernaryString n)) :
    limitedHazardFreeDepth f S =
      limitedHazardFreeDepth f
        (({α | IsImplicant f α} ∩ S) ∪ ({β | IsImplicate f β} ∩ S)) := by
  refine le_antisymm ?_ ?_
  · exact le_limitedHazardFreeDepth_iff.mpr fun F hF =>
      limitedHazardFreeDepth_le ((isHazardFreeOn_iff_split F).mpr hF)
  · exact le_limitedHazardFreeDepth_iff.mpr fun F hF =>
      limitedHazardFreeDepth_le ((isHazardFreeOn_iff_split F).mp hF)

public theorem limitedHazardFreeSize_eq_split {n : ℕ} {f : BooleanFunction n}
    (S : Set (TernaryString n)) :
    limitedHazardFreeSize f S =
      limitedHazardFreeSize f
        (({α | IsImplicant f α} ∩ S) ∪ ({β | IsImplicate f β} ∩ S)) := by
  refine le_antisymm ?_ ?_
  · exact le_limitedHazardFreeSize_iff.mpr fun F hF =>
      limitedHazardFreeSize_le ((isHazardFreeOn_iff_split F).mpr hF)
  · exact le_limitedHazardFreeSize_iff.mpr fun F hF =>
      limitedHazardFreeSize_le ((isHazardFreeOn_iff_split F).mp hF)

/-! ### Example 33: `MUX_2` with at Least One Stable Selector Bit -/

/-- Inputs to `MUX_2` where at least one selector bit `s_1` or `s_2` is stable (not `u`). -/
@[expose] public def mux2NoUU : Set (TernaryString (2 + 2 ^ 2)) :=
  {γ | γ (selIdx 2 0) ≠ none ∨ γ (selIdx 2 1) ≠ none}

private def selPairFun (a b : Option Bool) : TernaryString 2 :=
  fun i => if i.1 = 0 then a else b

private def selPairs8 : Fin 8 → TernaryString 2
  | 0 => selPairFun (some false) (some false)
  | 1 => selPairFun (some false) none
  | 2 => selPairFun (some false) (some true)
  | 3 => selPairFun none (some false)
  | 4 => selPairFun none (some true)
  | 5 => selPairFun (some true) (some false)
  | 6 => selPairFun (some true) none
  | 7 => selPairFun (some true) (some true)

private theorem selPairs8_mem_noUU (i : Fin 8) :
    selPairs8 i 0 ≠ none ∨ selPairs8 i 1 ≠ none := by
  fin_cases i <;> decide

private theorem exists_selPairs8_of_ne_none {σ : TernaryString 2}
    (h : σ 0 ≠ none ∨ σ 1 ≠ none) : ∃ i : Fin 8, σ = selPairs8 i := by
  have hcheck : ∀ σ0 σ1 : Option Bool, σ0 ≠ none ∨ σ1 ≠ none →
      ∃ i : Fin 8, selPairFun σ0 σ1 = selPairs8 i := by decide
  have heq : σ = selPairFun (σ 0) (σ 1) := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨i, hi⟩ := hcheck (σ 0) (σ 1) h
  exact ⟨i, heq.trans hi⟩

private def ex33Res (σ : TernaryString 2) (s : BitString 2) : Bool :=
  decide (∀ i : Fin 2, ∀ b : Bool, σ i = some b → s i = b)

private theorem ex33Res_iff (σ : TernaryString 2) (s : BitString 2) :
    ex33Res σ s = true ↔ IsResolution σ s := by
  simp [ex33Res, isResolution_iff, imp_iff_not_or]

private def ex33BitsOfFin (j : Fin 4) : BitString 2 :=
  fun i => if i.1 = 0 then decide (j.1 / 2 = 1) else decide (j.1 % 2 = 1)

private theorem ex33BitsOfFin_eq (j : Fin 4) : ex33BitsOfFin j = bitsOfFin 2 j := by
  fin_cases j
  · rw [bitsOfFin_succ_lt _ (by decide), bitsOfFin_succ_lt _ (by decide)]
    ext i; fin_cases i <;> rfl
  · rw [bitsOfFin_succ_lt _ (by decide), bitsOfFin_succ_ge _ (by decide)]
    ext i; fin_cases i <;> rfl
  · rw [bitsOfFin_succ_ge _ (by decide), bitsOfFin_succ_lt _ (by decide)]
    ext i; fin_cases i <;> rfl
  · rw [bitsOfFin_succ_ge _ (by decide), bitsOfFin_succ_ge _ (by decide)]
    ext i; fin_cases i <;> rfl

private def ex33Imp (i : Fin 8) : TernaryString 6 :=
  fun k =>
    if hk : k.1 < 2 then selPairs8 i ⟨k.1, hk⟩
    else if ex33Res (selPairs8 i) (ex33BitsOfFin ⟨k.1 - 2, by have := k.isLt; omega⟩) then
      some true
    else none

private def ex33Imp0 (j : Fin 8) : TernaryString 6 :=
  fun k =>
    if hk : k.1 < 2 then selPairs8 j ⟨k.1, hk⟩
    else if ex33Res (selPairs8 j) (ex33BitsOfFin ⟨k.1 - 2, by have := k.isLt; omega⟩) then
      some false
    else none

private theorem ex33Imp_eq_muxPrimeImp (i : Fin 8) :
    ex33Imp i = muxPrimeImp (selPairs8 i) := by
  funext k
  by_cases hk : k.1 < 2
  · let i₀ : Fin 2 := ⟨k.1, hk⟩
    have hki : k = selIdx 2 i₀ := Fin.ext rfl
    rw [hki, muxPrimeImp_selIdx]
    simp [ex33Imp, hk, selIdx_val, i₀]
  · let j : Fin 4 := ⟨k.1 - 2, by have := k.isLt; omega⟩
    have hkj : k = dataIdx 2 j := Fin.ext (by rw [dataIdx_val]; dsimp [j]; omega)
    rw [hkj]
    have h1 : ex33Res (selPairs8 i) (ex33BitsOfFin j) = true ↔
        IsResolution (selPairs8 i) (bitsOfFin 2 j) := by
      rw [ex33Res_iff, ex33BitsOfFin_eq]
    classical
    rw [muxPrimeImp_dataIdx]
    have hex : ex33Imp i (dataIdx 2 j) =
        if ex33Res (selPairs8 i) (ex33BitsOfFin j) then some true else none := by
      have hn : ¬(dataIdx 2 j).1 < 2 := by rw [dataIdx_val]; omega
      simp only [ex33Imp, hn, ↓reduceDIte]
      simp only [dataIdx_val, Nat.add_sub_cancel_left, Fin.eta]
    rw [hex]
    by_cases hr : IsResolution (selPairs8 i) (bitsOfFin 2 j)
    · have hrt : ex33Res (selPairs8 i) (ex33BitsOfFin j) = true := h1.mpr hr
      simp [hr, hrt]
    · have hrf : ex33Res (selPairs8 i) (ex33BitsOfFin j) = false :=
        Bool.eq_false_iff.mpr fun ht => hr (h1.mp ht)
      simp [hr, hrf]

private theorem ex33Imp0_eq_muxPrimeImp0 (j : Fin 8) :
    ex33Imp0 j = muxPrimeImp0 (selPairs8 j) := by
  funext k
  by_cases hk : k.1 < 2
  · let i₀ : Fin 2 := ⟨k.1, hk⟩
    have hki : k = selIdx 2 i₀ := Fin.ext rfl
    rw [hki, muxPrimeImp0_selIdx]
    simp [ex33Imp0, hk, selIdx_val, i₀]
  · let q : Fin 4 := ⟨k.1 - 2, by have := k.isLt; omega⟩
    have hkq : k = dataIdx 2 q := Fin.ext (by rw [dataIdx_val]; dsimp [q]; omega)
    rw [hkq]
    have h1 : ex33Res (selPairs8 j) (ex33BitsOfFin q) = true ↔
        IsResolution (selPairs8 j) (bitsOfFin 2 q) := by
      rw [ex33Res_iff, ex33BitsOfFin_eq]
    classical
    rw [muxPrimeImp0_dataIdx]
    have hex : ex33Imp0 j (dataIdx 2 q) =
        if ex33Res (selPairs8 j) (ex33BitsOfFin q) then some false else none := by
      have hn : ¬(dataIdx 2 q).1 < 2 := by rw [dataIdx_val]; omega
      simp only [ex33Imp0, hn, ↓reduceDIte]
      simp only [dataIdx_val, Nat.add_sub_cancel_left, Fin.eta]
    rw [hex]
    by_cases hr : IsResolution (selPairs8 j) (bitsOfFin 2 q)
    · have hrt : ex33Res (selPairs8 j) (ex33BitsOfFin q) = true := h1.mpr hr
      simp [hr, hrt]
    · have hrf : ex33Res (selPairs8 j) (ex33BitsOfFin q) = false :=
        Bool.eq_false_iff.mpr fun ht => hr (h1.mp ht)
      simp [hr, hrf]

private def ex33Differs (i j : Fin 8) (k : Fin 6) : Bool :=
  decide (ex33Imp i k ≠ ex33Imp0 j k ∧ ex33Imp i k ≠ none ∧ ex33Imp0 j k ≠ none)

private theorem ex33Differs_iff (i j : Fin 8) (k : Fin 6) :
    ex33Differs i j k = true ↔
      DiffersStableAt (muxPrimeImp (selPairs8 i)) (muxPrimeImp0 (selPairs8 j)) k := by
  rw [← ex33Imp_eq_muxPrimeImp i, ← ex33Imp0_eq_muxPrimeImp0 j, ex33Differs, decide_eq_true_eq]
  exact Iff.rfl

private def ex33Protocol : Protocol (Fin 8) (Fin 8) (Fin 6) :=
  .alice (fun i => decide (i = 0 ∨ i = 1))
    (.alice (fun i => decide (i = 2 ∨ i = 4))
      (.alice (fun i => decide (i = 3 ∨ i = 5))
        (.bob (fun j => decide (j = 0 ∨ j = 1 ∨ j = 2))
          (.bob (fun j => decide (j = 3 ∨ j = 5))
            (.output 5)
            (.alice (fun i => decide (i = 6)) (.output 1) (.output 4)))
          (.output 0))
        (.bob (fun j => decide (j = 0 ∨ j = 1))
          (.bob (fun j => decide (j = 3 ∨ j = 5 ∨ j = 6)) (.output 1) (.output 4))
          (.alice (fun i => decide (i = 3)) (.output 0) (.output 2))))
      (.bob (fun j => decide (j = 1 ∨ j = 2 ∨ j = 4))
        (.bob (fun j => decide (j = 0 ∨ j = 3 ∨ j = 5))
          (.alice (fun i => decide (i = 2)) (.output 5) (.output 0))
          (.output 1))
        (.output 3)))
    (.bob (fun j => decide (j = 0 ∨ j = 1 ∨ j = 3))
      (.bob (fun j => decide (j = 2 ∨ j = 4))
        (.output 0)
        (.alice (fun i => decide (i = 0)) (.output 3) (.output 1)))
      (.output 2))

private theorem ex33Protocol_leafCount : ex33Protocol.leafCount = 16 := by decide

private theorem ex33Protocol_solves :
    ∀ i j : Fin 8, ex33Differs i j (ex33Protocol.run i j) = true := by decide

private def B16Int : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun r c =>
    let i : Fin 8 := ⟨r.1 / 2, by omega⟩
    let j : Fin 8 := ⟨c.1 / 2, by omega⟩
    if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then
      if (List.finRange 6).any fun k => decide (k.1 < 2) && ex33Differs i j k then 1 else 0
    else if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then
      if (List.finRange 6).any fun k => decide (2 ≤ k.1) && ex33Differs i j k then 1 else 0
    else 0

private def N16Int : Matrix (Fin 16) (Fin 16) ℤ :=
  !![ 0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  1,  0, -1,  0;
      0, -1,  0,  1,  0, -1,  0,  1,  0,  0,  0, -1,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  0, -1,  0,  1,  0, -1,  0,  1,  0;
      0,  1,  0, -1,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  1,  0,  0,  0, -1,  0,  1,  0,  0,  0;
      0, -1,  0,  1,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0, -1;
      0,  0, -1,  0,  1,  0,  0,  0, -1,  0,  0,  0, -1,  0,  1,  0;
      0,  1,  0,  0,  0,  0,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0;
      1,  0, -1,  0,  0,  0, -1,  0,  0,  0,  1,  0, -1,  0,  0,  0;
      0,  0,  0,  0,  0,  1,  0,  0,  0, -1,  0,  0,  0,  0,  0,  1;
      0,  0,  1,  0, -1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0;
      0, -1,  0,  0,  0,  0,  0,  1,  0,  0,  0, -1,  0,  1,  0, -1;
      1,  0, -1,  0,  1,  0, -1,  0, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -1,  0,  1;
     -1,  0,  1,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0,  0,  0,  1,  0, -1,  0,  1,  0, -1]

private theorem B16Int_mul_N16Int : B16Int * N16Int = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert r c
  decide

private theorem ex33Differs_pure (i j : Fin 8) (k : Fin 6) :
    ex33Differs i j k = true →
      (k.1 < 2 → ¬∃ k' : Fin 6, 2 ≤ k'.1 ∧ ex33Differs i j k' = true) ∧
      (2 ≤ k.1 → ¬∃ k' : Fin 6, k'.1 < 2 ∧ ex33Differs i j k' = true) := by
  revert i j k
  decide

private theorem matrix_rank_add_le {m n : Type*} [Fintype n]
    (A B : Matrix m n ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  have hlin : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext fun v => Matrix.add_mulVec A B v
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [hlin, LinearMap.add_apply]
    have h1 : A.mulVecLin v ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :=
      Submodule.mem_sup_left ⟨v, rfl⟩
    have h2 : B.mulVecLin v ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :=
      Submodule.mem_sup_right ⟨v, rfl⟩
    exact (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin).add_mem h1 h2
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  exact (Submodule.finrank_mono hle).trans (by omega)

private noncomputable def blockMatrixOfProtocol (p : Protocol (Fin 8) (Fin 8) (Fin 6))
    (S T : Set (Fin 8)) : Matrix (Fin 16) (Fin 16) ℚ :=
  match p with
  | .output k =>
    Matrix.vecMulVec
      (fun r : Fin 16 =>
        @ite _ ((⟨r.1 / 2, by omega⟩ : Fin 8) ∈ S ∧
            (if k.1 < 2 then r.1 % 2 = 0 else r.1 % 2 = 1)) (Classical.propDecidable _)
          (1 : ℚ) 0)
      (fun c : Fin 16 =>
        @ite _ ((⟨c.1 / 2, by omega⟩ : Fin 8) ∈ T ∧
            (if k.1 < 2 then c.1 % 2 = 0 else c.1 % 2 = 1)) (Classical.propDecidable _)
          (1 : ℚ) 0)
  | .alice send p₀ p₁ =>
    blockMatrixOfProtocol p₀ {i ∈ S | send i = false} T +
    blockMatrixOfProtocol p₁ {i ∈ S | send i = true} T
  | .bob send p₀ p₁ =>
    blockMatrixOfProtocol p₀ S {j ∈ T | send j = false} +
    blockMatrixOfProtocol p₁ S {j ∈ T | send j = true}

private theorem rank_blockMatrixOfProtocol_le (p : Protocol (Fin 8) (Fin 8) (Fin 6))
    (S T : Set (Fin 8)) : (blockMatrixOfProtocol p S T).rank ≤ p.leafCount := by
  induction p generalizing S T with
  | output k =>
    simpa [blockMatrixOfProtocol] using Matrix.rank_vecMulVec_le _ _
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [blockMatrixOfProtocol, Protocol.leafCount]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add (ih₀ _ _) (ih₁ _ _))
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [blockMatrixOfProtocol, Protocol.leafCount]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add (ih₀ _ _) (ih₁ _ _))

private theorem blockMatrixOfProtocol_apply (p : Protocol (Fin 8) (Fin 8) (Fin 6))
    (S T : Set (Fin 8)) (r c : Fin 16) :
    let i : Fin 8 := ⟨r.1 / 2, by omega⟩
    let j : Fin 8 := ⟨c.1 / 2, by omega⟩
    blockMatrixOfProtocol p S T r c =
      @ite _ (i ∈ S ∧ j ∈ T) (Classical.propDecidable _)
        (let k := p.run i j
        if (k.1 < 2 ∧ r.1 % 2 = 0 ∧ c.1 % 2 = 0) ∨
           (2 ≤ k.1 ∧ r.1 % 2 = 1 ∧ c.1 % 2 = 1) then 1 else 0)
        0 := by
  classical
  induction p generalizing S T with
  | output k =>
    simp only [blockMatrixOfProtocol, Matrix.vecMulVec_apply, Protocol.run_output]
    by_cases hST : (⟨r.1 / 2, by omega⟩ : Fin 8) ∈ S ∧ (⟨c.1 / 2, by omega⟩ : Fin 8) ∈ T
    · simp only [hST, true_and, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr <;>
        rcases Nat.mod_two_eq_zero_or_one c.1 with hc | hc <;>
        by_cases hk : k.1 < 2 <;>
        simp [hr, hc, hk, (by omega : 2 ≤ k.1 ↔ ¬k.1 < 2)]
    · simp only [hST, ↓reduceIte]
      by_cases hrS : (⟨r.1 / 2, by omega⟩ : Fin 8) ∈ S <;>
        by_cases hcT : (⟨c.1 / 2, by omega⟩ : Fin 8) ∈ T
      · exact absurd ⟨hrS, hcT⟩ hST
      · simp [hcT]
      · simp [hrS]
      · simp [hrS]
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [blockMatrixOfProtocol, Matrix.add_apply, ih₀, ih₁]
    rcases Bool.eq_false_or_eq_true (send ⟨r.1 / 2, by omega⟩) with hs | hs <;>
      simp [Protocol.run, hs]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [blockMatrixOfProtocol, Matrix.add_apply, ih₀, ih₁]
    rcases Bool.eq_false_or_eq_true (send ⟨c.1 / 2, by omega⟩) with hs | hs <;>
      simp [Protocol.run, hs]

private theorem blockMatrixOfProtocol_eq_B16 (p : Protocol (Fin 8) (Fin 8) (Fin 6))
    (hp : p.Solves (fun i j k => ex33Differs i j k = true) Set.univ Set.univ) :
    blockMatrixOfProtocol p Set.univ Set.univ = B16Int.map (Int.castRingHom ℚ) := by
  ext r c
  rw [blockMatrixOfProtocol_apply]
  let i : Fin 8 := ⟨r.1 / 2, by omega⟩
  let j : Fin 8 := ⟨c.1 / 2, by omega⟩
  have hsol : ex33Differs i j (p.run i j) = true := hp i trivial j trivial
  have hpure := ex33Differs_pure i j (p.run i j) hsol
  simp only [Set.mem_univ, and_self, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom]
  dsimp only [B16Int, Matrix.of_apply]
  rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one c.1 with hc | hc
  · simp only [hr, hc, and_self, ↓reduceIte, Nat.zero_ne_one, and_false, or_false, and_true]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : (p.run i j).1 < 2
    · have hk' : (p.run i j).1 ≤ 1 := by omega
      have hex : ∃ x : Fin 6, x.1 ≤ 1 ∧ ex33Differs i j x = true := ⟨p.run i j, hk', hsol⟩
      dsimp only [i, j] at hk' hex
      simp [hk', hex]
    · have hk' : ¬(p.run i j).1 ≤ 1 := by omega
      have hnex : ¬∃ x : Fin 6, x.1 ≤ 1 ∧ ex33Differs i j x = true :=
        fun ⟨k, hk1, hk2⟩ => hpure.2 (by omega) ⟨k, by omega, hk2⟩
      dsimp only [i, j] at hk' hnex
      simp [hk', hnex]
  · simp [hr, hc]
  · simp [hr, hc]
  · simp only [hr, hc, and_self, ↓reduceIte, Nat.one_ne_zero, and_false, false_or, and_true]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : 2 ≤ (p.run i j).1
    · have hex : ∃ x : Fin 6, 2 ≤ x.1 ∧ ex33Differs i j x = true := ⟨p.run i j, hk, hsol⟩
      have hk' := hk
      dsimp only [i, j] at hk' hex
      simp [hk', hex]
    · have hnex : ¬∃ x : Fin 6, 2 ≤ x.1 ∧ ex33Differs i j x = true :=
        fun ⟨k, hk1, hk2⟩ => hpure.1 (by omega) ⟨k, hk1, hk2⟩
      have hk' := hk
      dsimp only [i, j] at hk' hnex
      simp [hk', hnex]

private theorem B16_rat_rank : (B16Int.map (Int.castRingHom ℚ)).rank = 16 := by
  refine le_antisymm ((B16Int.map (Int.castRingHom ℚ)).rank_le_width) ?_
  have hmul : B16Int.map (Int.castRingHom ℚ) * N16Int.map (Int.castRingHom ℚ) =
      (1 : Matrix (Fin 16) (Fin 16) ℚ) := by
    rw [← Matrix.map_mul, B16Int_mul_N16Int, Matrix.map_one _ (map_zero _) (map_one _)]
  have hr : (1 : Matrix (Fin 16) (Fin 16) ℚ).rank ≤
      (B16Int.map (Int.castRingHom ℚ)).rank := by
    rw [← hmul]
    exact Matrix.rank_mul_le_left _ _
  simpa [Matrix.rank_one] using hr

/-- **Example 33**: Requiring `MUX_2` to be hazard-free only on inputs where at least one selector
bit is stable (`mux2NoUU`) yields exact optimal formula leaf size `16` (strictly smaller than `17`
from `thm23_mux2_size`). -/
public theorem example33_mux2_noUU_size :
    limitedHazardFreeSize (mux 2) mux2NoUU = 16 := by
  classical
  let A : Set (TernaryString 6) := {α | IsImplicant (mux 2) α} ∩ mux2NoUU
  let B : Set (TernaryString 6) := {β | IsImplicate (mux 2) β} ∩ mux2NoUU
  have hbool : ∀ a : BitString 6, ofBitString a ∈ mux2NoUU := fun a =>
    Or.inl (by simp [ofBitString_apply])
  have hsplit := limitedHazardFreeSize_eq_split (f := mux 2) mux2NoUU
  have hA1 : ofBitString '' {a | mux 2 a = true} ⊆ A := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨show hazardFreeExt (mux 2) (ofBitString a) = some true by
      rw [hazardFreeExt_ofBitString, ha], hbool a⟩
  have hB1 : ofBitString '' {b | mux 2 b = false} ⊆ B := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨show hazardFreeExt (mux 2) (ofBitString b) = some false by
      rw [hazardFreeExt_ofBitString, hb], hbool b⟩
  have hkw := (prop32_limited_hf_kw hA1 Set.inter_subset_left hB1 Set.inter_subset_left).2
  change limitedHazardFreeSize (mux 2) (A ∪ B) = emonorect DiffersStableAt A B at hkw
  rw [hsplit]
  change limitedHazardFreeSize (mux 2) (A ∪ B) = 16
  rw [hkw]
  let R := fun (i j : Fin 8) (k : Fin 6) => ex33Differs i j k = true
  have hmono : emonorect DiffersStableAt A B = emonorect R Set.univ Set.univ := by
    let fa : TernaryString 6 → Fin 8 := fun α =>
      if h : selPart (n := 2) α 0 ≠ none ∨ selPart (n := 2) α 1 ≠ none then
        (exists_selPairs8_of_ne_none (σ := selPart (n := 2) α) h).choose
      else 0
    let fb : TernaryString 6 → Fin 8 := fun β =>
      if h : selPart (n := 2) β 0 ≠ none ∨ selPart (n := 2) β 1 ≠ none then
        (exists_selPairs8_of_ne_none (σ := selPart (n := 2) β) h).choose
      else 0
    refine le_antisymm ?_ ?_
    · refine emonorect_comap_le fa fb (fun _ _ => trivial) (fun _ _ => trivial) ?_
      intro α hα β hβ k hk
      have hα_nu : selPart (n := 2) α 0 ≠ none ∨ selPart (n := 2) α 1 ≠ none := hα.2
      have hβ_nu : selPart (n := 2) β 0 ≠ none ∨ selPart (n := 2) β 1 ≠ none := hβ.2
      have hfa : selPairs8 (fa α) = selPart (n := 2) α := by
        simp only [fa, hα_nu, ↓reduceDIte]
        exact (exists_selPairs8_of_ne_none (σ := selPart (n := 2) α) hα_nu).choose_spec.symm
      have hfb : selPairs8 (fb β) = selPart (n := 2) β := by
        simp only [fb, hβ_nu, ↓reduceDIte]
        exact (exists_selPairs8_of_ne_none (σ := selPart (n := 2) β) hβ_nu).choose_spec.symm
      have hda := (ex33Differs_iff (fa α) (fb β) k).mp hk
      rw [hfa, hfb] at hda
      exact differsStableAt_mono
        (muxPrimeImp_instabLe_of_isImplicant hα.1)
        (muxPrimeImp0_instabLe_of_isImplicate hβ.1) hda
    · refine emonorect_comap_le (fun i => muxPrimeImp (selPairs8 i))
        (fun j => muxPrimeImp0 (selPairs8 j)) ?_ ?_ ?_
      · intro i _
        refine ⟨isImplicant_muxPrimeImp _, ?_⟩
        simpa [mux2NoUU, selPart_muxPrimeImp] using selPairs8_mem_noUU i
      · intro j _
        refine ⟨isImplicate_muxPrimeImp0 _, ?_⟩
        simpa [mux2NoUU, selPart_muxPrimeImp0] using selPairs8_mem_noUU j
      · intro i _ j _ k hk
        exact (ex33Differs_iff i j k).mpr hk
  rw [hmono]
  refine le_antisymm ?_ ?_
  · have hps : ex33Protocol.Solves R Set.univ Set.univ := fun i _ j _ => ex33Protocol_solves i j
    simpa [ex33Protocol_leafCount] using emonorect_le_leafCount hps
  · refine le_emonorect_iff.mpr fun p hp => ?_
    have hrk := rank_blockMatrixOfProtocol_le p Set.univ Set.univ
    rw [blockMatrixOfProtocol_eq_B16 p hp, B16_rat_rank] at hrk
    exact_mod_cast hrk

/-! ### Theorem 34: `k`-Bit Hazard-Free Formulas -/

/-- The set of ternary inputs with at most `k` unstable (`u`) coordinates (`k`-bit hazards). -/
@[expose] public def kBitSet (n k : ℕ) : Set (TernaryString n) :=
  {α | uCount α ≤ k}

/-- Combinatorial sum `∑_{i=0}^{k} choose n i`. -/
@[expose] public def binomPrefixSum (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), Nat.choose n i

public theorem binomPrefixSum_pos (n k : ℕ) : 0 < binomPrefixSum n k := by
  have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hle : 1 ≤ binomPrefixSum n k := by
    have hs := Finset.single_le_sum (f := fun i => Nat.choose n i) (fun _ _ => Nat.zero_le _) hmem
    simpa [binomPrefixSum] using hs
  omega

private def uPositions {n : ℕ} (α : TernaryString n) : Finset (Fin n) :=
  Finset.univ.filter fun i => α i = none

private theorem card_uPositions {n : ℕ} (α : TernaryString n) :
    (uPositions α).card = uCount α := rfl

private def subsetsCardLe (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ k

private theorem card_subsetsCardLe (n k : ℕ) :
    (subsetsCardLe n k).card = binomPrefixSum n k := by
  have heq : subsetsCardLe n k =
      (Finset.range (k + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext A
    simp only [subsetsCardLe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨A.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [heq, Finset.card_biUnion]
  · simp [binomPrefixSum, Finset.card_powersetCard]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hAi hAj
    exact hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2)

private def protoNode {X Y Z : Type*} (onAlice : Bool)
    (sendA : X → Bool) (sendB : Y → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z :=
  if onAlice then .alice sendA p₀ p₁ else .bob sendB p₀ p₁

private theorem protoNode_depth {X Y Z : Type*} (onAlice : Bool)
    (sendA : X → Bool) (sendB : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (protoNode onAlice sendA sendB p₀ p₁).depth = max p₀.depth p₁.depth + 1 := by
  cases onAlice <;> simp [protoNode]

private theorem protoNode_leafCount {X Y Z : Type*} (onAlice : Bool)
    (sendA : X → Bool) (sendB : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (protoNode onAlice sendA sendB p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := by
  cases onAlice <;> simp [protoNode]

private def sendList {X Y Z T : Type*} [DecidableEq T] (onAlice : Bool)
    (L : List T) (fA : X → T) (fB : Y → T)
    (cont : T → Protocol X Y Z) (dflt : Protocol X Y Z) : Protocol X Y Z :=
  match L with
  | [] => dflt
  | [t] => cont t
  | a :: b :: rest =>
    let k := (a :: b :: rest).length / 2
    protoNode onAlice
      (fun x => decide (fA x ∈ (a :: b :: rest).drop k))
      (fun y => decide (fB y ∈ (a :: b :: rest).drop k))
      (sendList onAlice ((a :: b :: rest).take k) fA fB cont dflt)
      (sendList onAlice ((a :: b :: rest).drop k) fA fB cont dflt)
termination_by L.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

private theorem sendList_run {X Y Z T : Type*} [DecidableEq T] (onAlice : Bool)
    (L : List T) (fA : X → T) (fB : Y → T)
    (cont : T → Protocol X Y Z) (dflt : Protocol X Y Z) {x : X} {y : Y}
    (hmem : (if onAlice then fA x else fB y) ∈ L) :
    (sendList onAlice L fA fB cont dflt).run x y =
      (cont (if onAlice then fA x else fB y)).run x y := by
  fun_induction sendList onAlice L fA fB cont dflt with
  | case1 => simp at hmem
  | case2 t =>
    simp only [List.mem_singleton] at hmem
    rw [hmem]
  | case3 a b rest k ih1 ih2 =>
    have hsp : (a :: b :: rest).take k ++ (a :: b :: rest).drop k = a :: b :: rest :=
      List.take_append_drop k _
    have hsplit : (if onAlice then fA x else fB y) ∈ (a :: b :: rest).take k ∨
        (if onAlice then fA x else fB y) ∈ (a :: b :: rest).drop k :=
      List.mem_append.mp (hsp.symm ▸ hmem)
    cases onAlice <;> dsimp only [protoNode]
    · by_cases hdrop : fB y ∈ (a :: b :: rest).drop k
      · simp only [Bool.false_eq_true, ↓reduceIte, Protocol.run_bob, hdrop, decide_true]
        exact ih2 hdrop
      · have htake : fB y ∈ (a :: b :: rest).take k := by simpa [hdrop] using hsplit
        simp only [Bool.false_eq_true, ↓reduceIte, Protocol.run_bob, hdrop, decide_false]
        exact ih1 htake
    · by_cases hdrop : fA x ∈ (a :: b :: rest).drop k
      · simp only [↓reduceIte, Protocol.run_alice, hdrop, decide_true]
        exact ih2 hdrop
      · have htake : fA x ∈ (a :: b :: rest).take k := by simpa [hdrop] using hsplit
        simp only [↓reduceIte, Protocol.run_alice, hdrop, decide_false]
        exact ih1 htake

private theorem clog_half_add_one_le {m : ℕ} (hm : 2 ≤ m) {r : ℕ} (hr : r ≤ (m + 1) / 2) :
    Nat.clog 2 r + 1 ≤ Nat.clog 2 m := by
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
  have hle : Nat.clog 2 r ≤ Nat.clog 2 m - 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) m
    have heq : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  omega

private theorem sendList_depth_le {X Y Z T : Type*} [DecidableEq T] (onAlice : Bool)
    (L : List T) (fA : X → T) (fB : Y → T)
    (cont : T → Protocol X Y Z) (dflt : Protocol X Y Z) {D : ℕ}
    (hne : L ≠ []) (hd : ∀ t ∈ L, (cont t).depth ≤ D) :
    (sendList onAlice L fA fB cont dflt).depth ≤ Nat.clog 2 L.length + D := by
  fun_induction sendList onAlice L fA fB cont dflt with
  | case1 => exact absurd rfl hne
  | case2 t => simp [hd t (by simp)]
  | case3 a b rest k ih1 ih2 =>
    have hlen : 2 ≤ (a :: b :: rest).length := by simp
    have hk_pos : 0 < k := by dsimp [k]; omega
    have htake_ne : (a :: b :: rest).take k ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
    have hdrop_ne : (a :: b :: rest).drop k ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_drop] at this; dsimp [k] at this
      omega
    have h1 := ih1 htake_ne fun t ht => hd t (List.mem_of_mem_take ht)
    have h2 := ih2 hdrop_ne fun t ht => hd t (List.mem_of_mem_drop ht)
    have hlen1 : ((a :: b :: rest).take k).length ≤ ((a :: b :: rest).length + 1) / 2 := by
      rw [List.length_take]
      exact le_trans (Nat.min_le_left _ _) (Nat.div_le_div_right (Nat.le_succ _))
    have hlen2 : ((a :: b :: rest).drop k).length ≤ ((a :: b :: rest).length + 1) / 2 := by
      rw [List.length_drop]; dsimp [k]; omega
    have hc1 := clog_half_add_one_le hlen hlen1
    have hc2 := clog_half_add_one_le hlen hlen2
    rw [protoNode_depth]
    have hm1 : (sendList onAlice ((a :: b :: rest).take k) fA fB cont dflt).depth + 1 ≤
        Nat.clog 2 (a :: b :: rest).length + D := by omega
    have hm2 : (sendList onAlice ((a :: b :: rest).drop k) fA fB cont dflt).depth + 1 ≤
        Nat.clog 2 (a :: b :: rest).length + D := by omega
    have hm := max_le hm1 hm2
    omega

private theorem sendList_leafCount_le {X Y Z T : Type*} [DecidableEq T] (onAlice : Bool)
    (L : List T) (fA : X → T) (fB : Y → T)
    (cont : T → Protocol X Y Z) (dflt : Protocol X Y Z) {M : ℕ}
    (hne : L ≠ []) (hs : ∀ t ∈ L, (cont t).leafCount ≤ M) :
    (sendList onAlice L fA fB cont dflt).leafCount ≤ L.length * M := by
  fun_induction sendList onAlice L fA fB cont dflt with
  | case1 => exact absurd rfl hne
  | case2 t => simpa using hs t (by simp)
  | case3 a b rest k ih1 ih2 =>
    have hlen : 2 ≤ (a :: b :: rest).length := by simp
    have hk_pos : 0 < k := by dsimp [k]; omega
    have htake_ne : (a :: b :: rest).take k ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_take] at this; omega
    have hdrop_ne : (a :: b :: rest).drop k ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_drop] at this; dsimp [k] at this
      omega
    have h1 := ih1 htake_ne fun t ht => hs t (List.mem_of_mem_take ht)
    have h2 := ih2 hdrop_ne fun t ht => hs t (List.mem_of_mem_drop ht)
    rw [protoNode_leafCount]
    have hsum : ((a :: b :: rest).take k).length + ((a :: b :: rest).drop k).length =
        (a :: b :: rest).length := by
      rw [← List.length_append, List.take_append_drop]
    calc
      (sendList onAlice ((a :: b :: rest).take k) fA fB cont dflt).leafCount +
          (sendList onAlice ((a :: b :: rest).drop k) fA fB cont dflt).leafCount
          ≤ ((a :: b :: rest).take k).length * M + ((a :: b :: rest).drop k).length * M :=
        Nat.add_le_add h1 h2
      _ = (a :: b :: rest).length * M := by rw [← Nat.add_mul, hsum]

private def sendBools {n : ℕ} {X Y Z : Type*} (onAlice : Bool)
    (bitA : X → Fin n → Bool) (bitB : Y → Fin n → Bool) :
    List (Fin n) → (List Bool → Protocol X Y Z) → Protocol X Y Z
  | [], cont => cont []
  | i :: rest, cont =>
    protoNode onAlice (fun x => bitA x i) (fun y => bitB y i)
      (sendBools onAlice bitA bitB rest fun bs => cont (false :: bs))
      (sendBools onAlice bitA bitB rest fun bs => cont (true :: bs))

private theorem sendBools_run {n : ℕ} {X Y Z : Type*} (onAlice : Bool)
    (bitA : X → Fin n → Bool) (bitB : Y → Fin n → Bool)
    (l : List (Fin n)) (cont : List Bool → Protocol X Y Z) (x : X) (y : Y) :
    (sendBools onAlice bitA bitB l cont).run x y =
      (cont (l.map (if onAlice then bitA x else bitB y))).run x y := by
  induction l generalizing cont with
  | nil => rfl
  | cons i rest ih =>
    cases onAlice <;> dsimp only [sendBools, protoNode]
    · cases hs : bitB y i <;> simp [Protocol.run_bob, hs, ih]
    · cases hs : bitA x i <;> simp [Protocol.run_alice, hs, ih]

private theorem sendBools_depth_le {n : ℕ} {X Y Z : Type*} (onAlice : Bool)
    (bitA : X → Fin n → Bool) (bitB : Y → Fin n → Bool)
    (l : List (Fin n)) (cont : List Bool → Protocol X Y Z) {D : ℕ}
    (hd : ∀ bs, (cont bs).depth ≤ D) :
    (sendBools onAlice bitA bitB l cont).depth ≤ l.length + D := by
  induction l generalizing cont with
  | nil => simp [sendBools, hd []]
  | cons i rest ih =>
    rw [sendBools, protoNode_depth, List.length_cons]
    have h0 := ih (fun bs => cont (false :: bs)) (fun bs => hd (false :: bs))
    have h1 := ih (fun bs => cont (true :: bs)) (fun bs => hd (true :: bs))
    omega

private theorem sendBools_leafCount_le {n : ℕ} {X Y Z : Type*} (onAlice : Bool)
    (bitA : X → Fin n → Bool) (bitB : Y → Fin n → Bool)
    (l : List (Fin n)) (cont : List Bool → Protocol X Y Z) {M : ℕ}
    (hs : ∀ bs, (cont bs).leafCount ≤ M) :
    (sendBools onAlice bitA bitB l cont).leafCount ≤ 2 ^ l.length * M := by
  induction l generalizing cont with
  | nil => simp [sendBools, hs []]
  | cons i rest ih =>
    rw [sendBools, protoNode_leafCount, List.length_cons, pow_succ']
    have h0 := ih (fun bs => cont (false :: bs)) (fun bs => hs (false :: bs))
    have h1 := ih (fun bs => cont (true :: bs)) (fun bs => hs (true :: bs))
    calc
      (sendBools onAlice bitA bitB rest fun bs => cont (false :: bs)).leafCount +
          (sendBools onAlice bitA bitB rest fun bs => cont (true :: bs)).leafCount
          ≤ 2 ^ rest.length * M + 2 ^ rest.length * M := Nat.add_le_add h0 h1
      _ = 2 * 2 ^ rest.length * M := by ring

private def applyBitList {n : ℕ} : List (Fin n) → List Bool → BitString n → BitString n
  | [], _, v => v
  | _, [], v => v
  | i :: l, b :: bs, v => Function.update (applyBitList l bs v) i b

private theorem applyBitList_map_mem {n : ℕ} (l : List (Fin n)) (g : Fin n → Bool)
    (v : BitString n) {i : Fin n} (hi : i ∈ l) :
    applyBitList l (l.map g) v i = g i := by
  induction l with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.map_cons, applyBitList]
    rcases List.mem_cons.mp hi with rfl | hmem
    · simp
    · by_cases hia : i = a
      · subst hia; simp
      · simp [Function.update_of_ne hia, ih hmem]

private theorem applyBitList_map_not_mem {n : ℕ} (l : List (Fin n)) (g : Fin n → Bool)
    (v : BitString n) {i : Fin n} (hi : i ∉ l) :
    applyBitList l (l.map g) v i = v i := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : i ≠ a := fun h => hi (h ▸ List.mem_cons_self)
    have hr : i ∉ rest := fun h => hi (List.mem_cons_of_mem a h)
    simp only [List.map_cons, applyBitList, Function.update_of_ne ha]
    exact ih hr

private def mkBitA {n : ℕ} (A B : Finset (Fin n)) (bsA : List Bool)
    (α : TernaryString n) : BitString n :=
  applyBitList ((A \ B).sort (· ≤ ·)) bsA
    (fun i => if i ∈ A ∩ B then false else (α i).getD false)

private def mkBitB {n : ℕ} (A B : Finset (Fin n)) (bsB : List Bool)
    (β : TernaryString n) : BitString n :=
  applyBitList ((B \ A).sort (· ≤ ·)) bsB
    (fun i => if i ∈ A ∩ B then false else (β i).getD false)

private theorem thm34_hp_solves {m : ℕ} (f : BooleanFunction (m + 1)) (k : ℕ)
    {F : Formula Boolean.signature (m + 1)} (hF : F.Computes Boolean.interpretation f)
    (L : List (Finset (Fin (m + 1)))) (hL : ∀ A, A.card ≤ k → A ∈ L) :
    let q : KWProtocol (Fin (m + 1)) := F.kwProtocol true
    let leafCont := fun (A B : Finset (Fin (m + 1))) (bsA bsB : List Bool) =>
      q.comap (mkBitA A B bsA) (mkBitB A B bsB)
    let bitF : TernaryString (m + 1) → Fin (m + 1) → Bool := fun γ i => (γ i).getD false
    let p : HFKWProtocol (m + 1) :=
      sendList true L uPositions uPositions (fun A =>
        sendList false L uPositions uPositions (fun B =>
          sendBools false bitF bitF ((A \ B).sort (· ≤ ·)) (fun bsA =>
            sendBools true bitF bitF ((B \ A).sort (· ≤ ·)) (fun bsB =>
              leafCont A B bsA bsB)))
          (Protocol.output 0))
        (Protocol.output 0)
    let Ak : Set (TernaryString (m + 1)) := {α | IsImplicant f α} ∩ kBitSet (m + 1) k
    let Bk : Set (TernaryString (m + 1)) := {β | IsImplicate f β} ∩ kBitSet (m + 1) k
    p.Solves DiffersStableAt Ak Bk := by
  intro q leafCont bitF p Ak Bk α hα β hβ
  have hαL : uPositions α ∈ L := hL (uPositions α) hα.2
  have hβL : uPositions β ∈ L := hL (uPositions β) hβ.2
  dsimp only [p]
  rw [sendList_run true L uPositions uPositions _ _ (by simpa using hαL),
    sendList_run false L uPositions uPositions _ _ (by simpa using hβL),
    sendBools_run false bitF bitF, sendBools_run true bitF bitF]
  simp only [Bool.false_eq_true, ↓reduceIte, leafCont, Protocol.run_comap]
  let A := uPositions α
  let B := uPositions β
  let a := mkBitA A B (((A \ B).sort (· ≤ ·)).map fun i => (β i).getD false) α
  let b := mkBitB A B (((B \ A).sort (· ≤ ·)).map fun i => (α i).getD false) β
  have ha_res : IsResolution α a := by
    intro i c hc
    have hiA : i ∉ A := by simp [A, uPositions, hc]
    have hiAB : i ∉ (A \ B).sort (· ≤ ·) := by
      rw [Finset.mem_sort, Finset.mem_sdiff]
      exact fun h => hiA h.1
    have hiI : i ∉ A ∩ B := fun h => hiA (Finset.mem_inter.mp h).1
    simp only [a, mkBitA, applyBitList_map_not_mem _ _ _ hiAB, hiI, ↓reduceIte]
    simp [hc]
  have hb_res : IsResolution β b := by
    intro i c hc
    have hiB : i ∉ B := by simp [B, uPositions, hc]
    have hiBA : i ∉ (B \ A).sort (· ≤ ·) := by
      rw [Finset.mem_sort, Finset.mem_sdiff]
      exact fun h => hiB h.1
    have hiI : i ∉ A ∩ B := fun h => hiB (Finset.mem_inter.mp h).2
    simp only [b, mkBitB, applyBitList_map_not_mem _ _ _ hiBA, hiI, ↓reduceIte]
    simp [hc]
  have hfa : f a = true := (hazardFreeExt_eq_some_iff f α true).mp hα.1 a ha_res
  have hfb : f b = false := (hazardFreeExt_eq_some_iff f β false).mp hβ.1 b hb_res
  have hdiff : DiffersAt a b (q.run a b) :=
    F.differsAt_run_kwProtocol true ((hF a).trans hfa) ((hF b).trans hfb)
  have hsame : ∀ i : Fin (m + 1), i ∈ A ∨ i ∈ B → a i = b i := by
    intro i hi
    by_cases hiA : i ∈ A
    · by_cases hiB : i ∈ B
      · have hi1 : i ∉ (A \ B).sort (· ≤ ·) := by simp [Finset.mem_sort, hiB]
        have hi2 : i ∉ (B \ A).sort (· ≤ ·) := by simp [Finset.mem_sort, hiA]
        have hiI : i ∈ A ∩ B := Finset.mem_inter.mpr ⟨hiA, hiB⟩
        simp only [a, b, mkBitA, mkBitB, applyBitList_map_not_mem _ _ _ hi1,
          applyBitList_map_not_mem _ _ _ hi2, hiI, ↓reduceIte]
      · have hi1 : i ∈ (A \ B).sort (· ≤ ·) := by simp [Finset.mem_sort, hiA, hiB]
        have hi2 : i ∉ (B \ A).sort (· ≤ ·) := by simp [Finset.mem_sort, hiB]
        have hiI : i ∉ A ∩ B := fun h => hiB (Finset.mem_inter.mp h).2
        simp only [a, b, mkBitA, mkBitB, applyBitList_map_mem _ _ _ hi1,
          applyBitList_map_not_mem _ _ _ hi2, hiI, ↓reduceIte]
    · have hiB := hi.resolve_left hiA
      have hi1 : i ∉ (A \ B).sort (· ≤ ·) := by simp [Finset.mem_sort, hiA]
      have hi2 : i ∈ (B \ A).sort (· ≤ ·) := by simp [Finset.mem_sort, hiB, hiA]
      have hiI : i ∉ A ∩ B := fun h => hiA (Finset.mem_inter.mp h).1
      simp only [a, b, mkBitA, mkBitB, applyBitList_map_not_mem _ _ _ hi1,
        applyBitList_map_mem _ _ _ hi2, hiI, ↓reduceIte]
  let i₀ := q.run a b
  have hi₀_not : ¬(i₀ ∈ A ∨ i₀ ∈ B) := fun hmem => hdiff (hsame i₀ hmem)
  push Not at hi₀_not
  have hα_st : α i₀ = some (a i₀) := by
    cases hv : α i₀ with
    | none => exact absurd (by simp [A, uPositions, hv]) hi₀_not.1
    | some c => exact congrArg some (ha_res i₀ c hv).symm
  have hβ_st : β i₀ = some (b i₀) := by
    cases hv : β i₀ with
    | none => exact absurd (by simp [B, uPositions, hv]) hi₀_not.2
    | some c => exact congrArg some (hb_res i₀ c hv).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hα_st, hβ_st]
    exact fun h => hdiff (Option.some.inj h)
  · rw [hα_st]; simp
  · rw [hβ_st]; simp

private theorem thm34_simultaneous_succ {m : ℕ} (f : BooleanFunction (m + 1)) (k : ℕ)
    {F : Formula Boolean.signature (m + 1)} (hF : F.Computes Boolean.interpretation f) :
    ∃ F' : Formula Boolean.signature (m + 1),
      IsHazardFreeOn F' f (kBitSet (m + 1) k) ∧
      deMorganDepth F' ≤ 2 * Nat.clog 2 (binomPrefixSum (m + 1) k) + 2 * k + deMorganDepth F ∧
      deMorganLeafCount F' ≤ (binomPrefixSum (m + 1) k) ^ 2 * 4 ^ k * deMorganLeafCount F := by
  let S_card := binomPrefixSum (m + 1) k
  let L := (subsetsCardLe (m + 1) k).toList
  have hLlen : L.length = S_card := by
    rw [Finset.length_toList, card_subsetsCardLe]
  have hLne : L ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    rw [hLlen, List.length_nil] at h0
    have hpos := binomPrefixSum_pos (m + 1) k
    omega
  let q : KWProtocol (Fin (m + 1)) := F.kwProtocol true
  let leafCont (A B : Finset (Fin (m + 1))) (bsA bsB : List Bool) :
      HFKWProtocol (m + 1) :=
    q.comap (mkBitA A B bsA) (mkBitB A B bsB)
  let bitF : TernaryString (m + 1) → Fin (m + 1) → Bool := fun γ i => (γ i).getD false
  let p : HFKWProtocol (m + 1) :=
    sendList true L uPositions uPositions (fun A =>
      sendList false L uPositions uPositions (fun B =>
        sendBools false bitF bitF ((A \ B).sort (· ≤ ·)) (fun bsA =>
          sendBools true bitF bitF ((B \ A).sort (· ≤ ·)) (fun bsB =>
            leafCont A B bsA bsB)))
        (Protocol.output 0))
      (Protocol.output 0)
  have hleaf_depth : ∀ (A B : Finset (Fin (m + 1))) (bsA bsB : List Bool),
      (leafCont A B bsA bsB).depth ≤ deMorganDepth F := fun A B bsA bsB => by
    simpa [leafCont] using Formula.depth_kwProtocol_le F true
  have hleaf_size : ∀ (A B : Finset (Fin (m + 1))) (bsA bsB : List Bool),
      (leafCont A B bsA bsB).leafCount = deMorganLeafCount F := fun A B bsA bsB => by
    simpa [leafCont] using leafCount_kwProtocol F true
  have hp_depth : p.depth ≤ 2 * Nat.clog 2 S_card + 2 * k + deMorganDepth F := by
    refine (sendList_depth_le true L uPositions uPositions _ _
      (D := Nat.clog 2 S_card + 2 * k + deMorganDepth F) hLne fun A hA => ?_).trans ?_
    · refine (sendList_depth_le false L uPositions uPositions _ _
        (D := 2 * k + deMorganDepth F) hLne fun B hB => ?_).trans
        (by rw [hLlen, Nat.add_assoc])
      have hA_le : A.card ≤ k :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).2
      have hB_le : B.card ≤ k :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).2
      have hlA : ((A \ B).sort (· ≤ ·)).length ≤ k := by
        rw [Finset.length_sort]
        exact (Finset.card_le_card Finset.sdiff_subset).trans hA_le
      have hlB : ((B \ A).sort (· ≤ ·)).length ≤ k := by
        rw [Finset.length_sort]
        exact (Finset.card_le_card Finset.sdiff_subset).trans hB_le
      refine (sendBools_depth_le false bitF bitF _ _ (D := k + deMorganDepth F)
        fun bsA => ?_).trans ?_
      · exact (sendBools_depth_le true bitF bitF _ _ fun bsB => hleaf_depth A B bsA bsB).trans
          (by omega)
      · omega
    · rw [hLlen]; omega
  have hp_size : p.leafCount ≤ S_card ^ 2 * 4 ^ k * deMorganLeafCount F := by
    refine (sendList_leafCount_le true L uPositions uPositions _ _
      (M := S_card * (4 ^ k * deMorganLeafCount F)) hLne fun A hA => ?_).trans ?_
    · refine (sendList_leafCount_le false L uPositions uPositions _ _
        (M := 4 ^ k * deMorganLeafCount F) hLne fun B hB => ?_).trans (by rw [hLlen])
      have hA_le : A.card ≤ k :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).2
      have hB_le : B.card ≤ k :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).2
      have hlA : ((A \ B).sort (· ≤ ·)).length ≤ k := by
        rw [Finset.length_sort]
        exact (Finset.card_le_card Finset.sdiff_subset).trans hA_le
      have hlB : ((B \ A).sort (· ≤ ·)).length ≤ k := by
        rw [Finset.length_sort]
        exact (Finset.card_le_card Finset.sdiff_subset).trans hB_le
      refine (sendBools_leafCount_le false bitF bitF _ _
        (M := 2 ^ k * deMorganLeafCount F) fun bsA => ?_).trans ?_
      · refine (sendBools_leafCount_le true bitF bitF _ _
          (M := deMorganLeafCount F) fun bsB => (hleaf_size A B bsA bsB).le).trans ?_
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlB)
      · have hp1 : 2 ^ ((A \ B).sort (· ≤ ·)).length ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by decide) hlA
        calc
          2 ^ ((A \ B).sort (· ≤ ·)).length * (2 ^ k * deMorganLeafCount F)
              ≤ 2 ^ k * (2 ^ k * deMorganLeafCount F) := Nat.mul_le_mul_right _ hp1
          _ = 4 ^ k * deMorganLeafCount F := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow, mul_assoc]
    · rw [hLlen]
      exact le_of_eq (by ring)
  have hp_solves : p.Solves DiffersStableAt
      ({α | IsImplicant f α} ∩ kBitSet (m + 1) k)
      ({β | IsImplicate f β} ∩ kBitSet (m + 1) k) :=
    thm34_hp_solves f k hF L fun A hA => by
      rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
  have hA1 : ofBitString '' {a | f a = true} ⊆
      {α | IsImplicant f α} ∩ kBitSet (m + 1) k := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨show hazardFreeExt f (ofBitString a) = some true by
      rw [hazardFreeExt_ofBitString, ha], ?_⟩
    simp [kBitSet]
  have hB1 : ofBitString '' {b | f b = false} ⊆
      {β | IsImplicate f β} ∩ kBitSet (m + 1) k := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨show hazardFreeExt f (ofBitString b) = some false by
      rw [hazardFreeExt_ofBitString, hb], ?_⟩
    simp [kBitSet]
  have hres := lemma30_limited hA1 Set.inter_subset_left hB1 Set.inter_subset_left hp_solves
  exact ⟨hres.choose, (isHazardFreeOn_iff_split hres.choose).mpr hres.choose_spec.1,
    hres.choose_spec.2.1.trans hp_depth, hres.choose_spec.2.2.trans hp_size⟩

/-- **Theorem 34 (Parametric simultaneous bound)**: Given any De Morgan formula `F` computing `f`,
for every `k : ℕ` there exists a `k`-bit hazard-free formula `F'` for `f` whose depth is at most
`2 * ⌈log₂ (∑_{i ≤ k} choose n i)⌉ + 2 * k + depth(F)` and simultaneously whose leaf size is at
most `(∑_{i ≤ k} choose n i)² * 4^k * size(F)`. -/
public theorem thm34_simultaneous {n : ℕ} (f : BooleanFunction n) (k : ℕ)
    {F : Formula Boolean.signature n} (hF : F.Computes Boolean.interpretation f) :
    ∃ F' : Formula Boolean.signature n,
      IsHazardFreeOn F' f (kBitSet n k) ∧
      deMorganDepth F' ≤ 2 * Nat.clog 2 (binomPrefixSum n k) + 2 * k + deMorganDepth F ∧
      deMorganLeafCount F' ≤ (binomPrefixSum n k) ^ 2 * 4 ^ k * deMorganLeafCount F := by
  cases n with
  | zero =>
    refine ⟨F, ⟨hF, fun α _ => ?_⟩, Nat.le_add_left _ _, ?_⟩
    · let b0 : BitString 0 := Fin.elim0
      have hαeq : α = ofBitString b0 := funext fun i => i.elim0
      rw [hαeq, eval_kleene_ofBitString, hazardFreeExt_ofBitString, hF b0]
    · have hpos : 0 < (binomPrefixSum 0 k) ^ 2 * 4 ^ k :=
        Nat.mul_pos (Nat.pow_pos (binomPrefixSum_pos 0 k)) (Nat.pow_pos (by decide))
      exact Nat.le_mul_of_pos_left (deMorganLeafCount F) hpos
  | succ m => exact thm34_simultaneous_succ f k hF

private theorem exists_computes_formula {n : ℕ} (f : BooleanFunction n) :
    ∃ F : Formula Boolean.signature n, F.Computes Boolean.interpretation f := by
  cases n with
  | zero =>
    refine ⟨Formula.const (f Fin.elim0), fun x => ?_⟩
    simp only [Formula.const, Formula.eval_gate, Boolean.interpretation]
    congr 1
    exact funext fun i => i.elim0
  | succ m =>
    obtain ⟨F, hF, _⟩ := Boolean.exists_computes_depthWith_eq_formulaDepth f
    exact ⟨F, hF⟩

private theorem exists_min_depth {n : ℕ} (f : BooleanFunction n) :
    ∃ F : Formula Boolean.signature n, F.Computes Boolean.interpretation f ∧
      (deMorganDepth F : ℕ∞) = deMorganFormulaDepth f := by
  classical
  obtain ⟨F₀, hF₀⟩ := exists_computes_formula f
  let S := {m : ℕ | ∃ F : Formula Boolean.signature n,
    F.Computes Boolean.interpretation f ∧ deMorganDepth F = m}
  have hS : S.Nonempty := ⟨deMorganDepth F₀, F₀, hF₀, rfl⟩
  obtain ⟨F, hF, hFeq⟩ := Nat.find_spec hS
  refine ⟨F, hF, le_antisymm ?_ (deMorganFormulaDepth_le hF)⟩
  rw [hFeq]
  exact le_deMorganFormulaDepth_iff.mpr fun G hG => by
    exact_mod_cast Nat.find_min' hS ⟨G, hG, rfl⟩

private theorem exists_min_size {n : ℕ} (f : BooleanFunction n) :
    ∃ F : Formula Boolean.signature n, F.Computes Boolean.interpretation f ∧
      (deMorganLeafCount F : ℕ∞) = deMorganFormulaSize f := by
  classical
  obtain ⟨F₀, hF₀⟩ := exists_computes_formula f
  let S := {m : ℕ | ∃ F : Formula Boolean.signature n,
    F.Computes Boolean.interpretation f ∧ deMorganLeafCount F = m}
  have hS : S.Nonempty := ⟨deMorganLeafCount F₀, F₀, hF₀, rfl⟩
  obtain ⟨F, hF, hFeq⟩ := Nat.find_spec hS
  refine ⟨F, hF, le_antisymm ?_ (deMorganFormulaSize_le hF)⟩
  rw [hFeq]
  exact le_deMorganFormulaSize_iff.mpr fun G hG => by
    exact_mod_cast Nat.find_min' hS ⟨G, hG, rfl⟩

/-- **Theorem 34 (Optimal depth bound)**:
`depth_kBit(f) ≤ 2 * ⌈log₂ (∑_{i ≤ k} choose n i)⌉ + 2 * k + depth(f)`. -/
public theorem thm34_kBit_depth {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    limitedHazardFreeDepth f (kBitSet n k) ≤
      ((2 * Nat.clog 2 (binomPrefixSum n k) + 2 * k : ℕ) : ℕ∞) + deMorganFormulaDepth f := by
  obtain ⟨F, hF, hFeq⟩ := exists_min_depth f
  obtain ⟨F', hF', hd, _⟩ := thm34_simultaneous f k hF
  rw [← hFeq, ← Nat.cast_add]
  exact (limitedHazardFreeDepth_le hF').trans (by exact_mod_cast hd)

/-- **Theorem 34 (Optimal size bound)**:
`size_kBit(f) ≤ (∑_{i ≤ k} choose n i)² * 4^k * size(f)`. -/
public theorem thm34_kBit_size {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    limitedHazardFreeSize f (kBitSet n k) ≤
      (((binomPrefixSum n k) ^ 2 * 4 ^ k : ℕ) : ℕ∞) * deMorganFormulaSize f := by
  obtain ⟨F, hF, hFeq⟩ := exists_min_size f
  obtain ⟨F', hF', _, hs⟩ := thm34_simultaneous f k hF
  rw [← hFeq, ← Nat.cast_mul]
  exact (limitedHazardFreeSize_le hF').trans (by exact_mod_cast hs)

end Papers.lipics_itcs_2023_74

end
