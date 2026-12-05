module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Chrisnata, Han Mao Kiah, Van Long
   Phuoc Pham, "Deletion Correcting Codes for Efficient DNA Synthesis", arXiv:2305.07274 (v1),
   https://arxiv.org/abs/2305.07274. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_07274.Defs
public import «Papers».arxiv_2305_07274.GeneratingFunction
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Varshamov–Tenengolts Quaternary Codes and Synthesis-Constrained VT Bounds

This module formalizes the quaternary Varshamov–Tenengolts (VT) codes $\mathrm{VT}_n(a, b)$ of
Tenengolts, their single-indel correction property and decoder, and the synthesis-constrained
subcodes $\mathrm{VT}_n(a, b, T)$ with cardinality and redundancy bounds:
1. Binary VT syndrome `binVTSyndrome` and auxiliary binary sequence `auxBinSeq` encoding adjacent
   non-decreasing transitions $x_i \le x_{i+1}$ in a quaternary word $\mathbf{x} \in \Sigma^n$.
2. Quaternary Tenengolts codes `tenengoltsVT n a b` and `tenengoltsVTFinset n a b`, constructive
   proofs of single-deletion uniqueness `tenengoltsVT_single_deletion_unique` and single-insertion
   uniqueness `tenengoltsVT_single_insertion_unique`, single-indel correction
   `isSingleIndelCorrecting_tenengoltsVT`, explicit decoder `tenengoltsDec` with correctness
   `tenengoltsDec_correct`, pigeonhole cardinality and redundancy existence
   `exists_tenengoltsVT_card_ge` and `exists_tenengoltsVT_card_and_redundancy`, and concrete
   witness `exists_tenengoltsVT_witness`.
3. Synthesis-constrained VT codes `tenengoltsVTSynth n a b T` and `tenengoltsVTSynthFinset n a b T`,
   Theorem `\ref{thm:VTabT}` (`isIndelSynthesisCode_tenengoltsVTSynth`,
   `exists_tenengoltsVTSynth_card_ge`, `exists_tenengoltsVTSynth_card_real_ge`,
   `synthCodeSize_le_four_mul_maxIndelSynthCodeSize`, `div_le_maxIndelSynthCodeSize_real`), the
   complement-halving bound `four_pow_le_two_mul_synthCodeSize` for $T \ge 2.5 n$, Corollary
   `\ref{cor:VTabT}` (`exists_tenengoltsVTSynth_card_and_redundancy`,
   `exists_tenengoltsVTSynth_real_bound`, `cor_VTabT_maxIndelSynthCodeSize`), and the concrete
   non-degenerate witness `exists_tenengoltsVTSynth_witness`.

## Main declarations

* `binVTSyndrome`, `binVTSyndrome_eq`, `auxBinSeq`, `auxBinSeq_apply`: binary VT syndrome and
  auxiliary binary sequence.
* `tenengoltsVT`, `tenengoltsVTFinset`, `tenengoltsVT_single_deletion_unique`,
  `tenengoltsVT_single_insertion_unique`, `isSingleIndelCorrecting_tenengoltsVT`,
  `tenengoltsDec`, `tenengoltsDec_correct`, `isIndelSynthesisCode_tenengoltsVT`,
  `exists_tenengoltsVT_card_ge`, `exists_tenengoltsVT_card_and_redundancy`,
  `exists_tenengoltsVT_redundancy_le_clog`, `exists_tenengoltsVT_witness`: quaternary Tenengolts
  codes, single-indel decoding, pigeonhole existence, redundancy bound, and concrete witness.
* `tenengoltsVTSynth`, `tenengoltsVTSynthFinset`, `isIndelSynthesisCode_tenengoltsVTSynth`,
  `exists_tenengoltsVTSynth_card_ge`, `exists_tenengoltsVTSynth_card_real_ge`,
  `tenengoltsVTSynthFinset_card_le_maxIndelSynthCodeSize`,
  `synthCodeSize_le_four_mul_maxIndelSynthCodeSize`, `div_le_maxIndelSynthCodeSize_real`,
  `synthCodeSize_le_four_mul_indelSynthCodeSize`, `div_le_indelSynthCodeSize_real`,
  `infoRate_indelSynthCodeSize_bounds`,
  `four_pow_le_two_mul_synthCodeSize`, `codeRedundancy_le_three_add_logb`,
  `exists_tenengoltsVTSynth_card_and_redundancy`, `exists_tenengoltsVTSynth_real_bound`,
  `cor_VTabT_maxIndelSynthCodeSize`, `exists_tenengoltsVTSynth_witness`:
  synthesis-constrained Tenengolts codes, extremal $(n, T, \mathcal{B})$-code size bounds,
  cardinality/redundancy bounds, and concrete witness.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (`\label{sec:problem}`):
  * Binary VT syndrome & auxiliary binary sequence (lines 381–394): `binVTSyndrome`,
    `binVTSyndrome_eq`, `auxBinSeq`.
  * Construction (lines 395–398): `tenengoltsVT`, `tenengoltsVTFinset`.
  * Tenengolts theorems & `\label{thm:indeldecoder}` (lines 399–407):
    `tenengoltsVT_single_deletion_unique`, `tenengoltsVT_single_insertion_unique`,
    `isSingleIndelCorrecting_tenengoltsVT`, `tenengoltsDec`, `tenengoltsDec_correct`,
    `isIndelSynthesisCode_tenengoltsVT`, `exists_tenengoltsVT_card_ge`,
    `exists_tenengoltsVT_card_and_redundancy`, `exists_tenengoltsVT_witness`.
  * Definition & Theorem `\label{thm:VTabT}` (lines 410–420): `tenengoltsVTSynth`,
    `tenengoltsVTSynthFinset`, `isIndelSynthesisCode_tenengoltsVTSynth`,
    `exists_tenengoltsVTSynth_card_ge`, `exists_tenengoltsVTSynth_card_real_ge`,
    `tenengoltsVTSynthFinset_card_le_maxIndelSynthCodeSize`,
    `synthCodeSize_le_four_mul_maxIndelSynthCodeSize`, `div_le_maxIndelSynthCodeSize_real`.
  * Corollary `\label{cor:VTabT}` (lines 423–425): `four_pow_le_two_mul_synthCodeSize`,
    `codeRedundancy_le_three_add_logb`, `exists_tenengoltsVTSynth_card_and_redundancy`,
    `exists_tenengoltsVTSynth_real_bound`, `cor_VTabT_maxIndelSynthCodeSize`,
    `exists_tenengoltsVTSynth_witness`.
-/

public section

namespace Papers.arxiv_2305_07274

/-! ### Binary VT syndrome and auxiliary binary sequence -/

/-- The first-order binary Varshamov–Tenengolts syndrome
$\mathrm{VT}(\mathbf{u}) = \sum_{i=1}^m i u_i$ of a binary word $\mathbf{u} \in \{0, 1\}^m$. -/
@[expose] def binVTSyndrome {m : ℕ} (u : Fin m → ZMod 2) : ℕ :=
  TauCeti.vtSyndrome 1 u

theorem binVTSyndrome_def {m : ℕ} (u : Fin m → ZMod 2) :
    binVTSyndrome u = TauCeti.vtSyndrome 1 u := rfl

theorem binVTSyndrome_eq {m : ℕ} (u : Fin m → ZMod 2) :
    binVTSyndrome u = ∑ i : Fin m, (i.val + 1) * (u i).val :=
  TauCeti.vtSyndrome_one_eq u

/-- The auxiliary binary sequence $\tilde{\mathbf{x}} \in \{0, 1\}^{n-1}$ of a quaternary word
$\mathbf{x} \in \Sigma^n$, with $\tilde{x}_i = 1$ if $x_i \le x_{i+1}$ and $0$ otherwise. -/
@[expose] def auxBinSeq {n : ℕ} (x : Fin n → Fin 4) : Fin (n - 1) → ZMod 2 :=
  fun i ↦ if x ⟨i.val, by omega⟩ ≤ x ⟨i.val + 1, by omega⟩ then 1 else 0

theorem auxBinSeq_def {n : ℕ} (x : Fin n → Fin 4) :
    auxBinSeq x = fun i : Fin (n - 1) ↦
      if x ⟨i.val, by omega⟩ ≤ x ⟨i.val + 1, by omega⟩ then 1 else 0 := rfl

@[simp]
theorem auxBinSeq_apply {n : ℕ} (x : Fin n → Fin 4) (i : Fin (n - 1)) :
    auxBinSeq x i = if x ⟨i.val, by omega⟩ ≤ x ⟨i.val + 1, by omega⟩ then 1 else 0 := rfl

theorem auxBinSeq_eq_one_iff {n : ℕ} (x : Fin n → Fin 4) (i : Fin (n - 1)) :
    auxBinSeq x i = 1 ↔ x ⟨i.val, by omega⟩ ≤ x ⟨i.val + 1, by omega⟩ := by
  rw [auxBinSeq_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem auxBinSeq_eq_zero_iff {n : ℕ} (x : Fin n → Fin 4) (i : Fin (n - 1)) :
    auxBinSeq x i = 0 ↔ x ⟨i.val + 1, by omega⟩ < x ⟨i.val, by omega⟩ := by
  rw [auxBinSeq_apply]
  split_ifs with h
  · exact iff_of_false (by decide) (not_lt.mpr h)
  · exact iff_of_true rfl (lt_of_not_ge h)

/-! ### Quaternary Tenengolts codes and single-indel correction -/

/-- The quaternary Tenengolts code
$\mathrm{VT}_n(a, b) = \{\mathbf{x} \in \Sigma^n \mid \mathrm{VT}(\tilde{\mathbf{x}}) \equiv a
\pmod n,\ \sum_{i=1}^n x_i \equiv b \pmod 4\}$. -/
@[expose] def tenengoltsVT (n : ℕ) (a : ZMod n) (b : ZMod 4) : Set (Fin n → Fin 4) :=
  {x | (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
    (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b}

theorem tenengoltsVT_def (n : ℕ) (a : ZMod n) (b : ZMod 4) :
    tenengoltsVT n a b =
      {x | (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
        (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b} := rfl

@[simp]
theorem mem_tenengoltsVT_iff {n : ℕ} {a : ZMod n} {b : ZMod 4} {x : Fin n → Fin 4} :
    x ∈ tenengoltsVT n a b ↔
      (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
        (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b := Iff.rfl

/-- The quaternary Tenengolts code $\mathrm{VT}_n(a, b)$ as a finite set. -/
@[expose] def tenengoltsVTFinset (n : ℕ) (a : ZMod n) (b : ZMod 4) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter (fun x ↦
    (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
      (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b)

theorem tenengoltsVTFinset_def (n : ℕ) (a : ZMod n) (b : ZMod 4) :
    tenengoltsVTFinset n a b =
      Finset.univ.filter (fun x ↦
        (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
          (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b) := rfl

@[simp]
theorem mem_tenengoltsVTFinset_iff {n : ℕ} {a : ZMod n} {b : ZMod 4} {x : Fin n → Fin 4} :
    x ∈ tenengoltsVTFinset n a b ↔ x ∈ tenengoltsVT n a b := by
  simp [tenengoltsVTFinset_def, mem_tenengoltsVT_iff]

@[simp]
theorem coe_tenengoltsVTFinset (n : ℕ) (a : ZMod n) (b : ZMod 4) :
    (tenengoltsVTFinset n a b : Set (Fin n → Fin 4)) = tenengoltsVT n a b := by
  ext x
  simp

private lemma eq_of_symVal_zmod_eq {u v : Fin 4}
    (h : (symVal u : ZMod 4) = (symVal v : ZMod 4)) : u = v := by
  fin_cases u <;> fin_cases v <;> first | rfl | exact absurd h (by decide)

private lemma auxBinSeq_apply_eq_of_idx {n : ℕ} (x : Fin n → Fin 4)
    {i : Fin (n - 1)} {a b : Fin n} (ha : a.val = i.val) (hb : b.val = i.val + 1) :
    auxBinSeq x i = if x a ≤ x b then 1 else 0 := by
  have ha' : (⟨i.val, by omega⟩ : Fin n) = a := Fin.ext ha.symm
  have hb' : (⟨i.val + 1, by omega⟩ : Fin n) = b := Fin.ext hb.symm
  rw [auxBinSeq_apply, ha', hb']

private lemma auxBinSeq_deleteAt_apply {k : ℕ} (x : Fin (k + 2) → Fin 4)
    (d : Fin (k + 2)) (i : Fin k) {a b : Fin (k + 2)}
    (ha : (Fin.deleteIdx d ⟨i.val, by omega⟩).val = a.val)
    (hb : (Fin.deleteIdx d ⟨i.val + 1, by omega⟩).val = b.val) :
    auxBinSeq (TauCeti.deleteAt x d) i = if x a ≤ x b then 1 else 0 := by
  have ha' : Fin.deleteIdx d ⟨i.val, by omega⟩ = a := Fin.ext ha
  have hb' : Fin.deleteIdx d ⟨i.val + 1, by omega⟩ = b := Fin.ext hb
  rw [auxBinSeq_apply, TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, ha', hb']

private lemma exists_deleteAt_auxBinSeq {k : ℕ} (x : Fin (k + 2) → Fin 4) (d : Fin (k + 2)) :
    ∃ d' : Fin (k + 1),
      auxBinSeq (TauCeti.deleteAt x d) = TauCeti.deleteAt (auxBinSeq x) d' := by
  rcases d with ⟨_ | r, hd⟩
  · refine ⟨0, funext fun i ↦ ?_⟩
    have h0i : (Fin.deleteIdx (0 : Fin (k + 1)) i).val = i.val + 1 :=
      Fin.deleteIdx_of_ge (Nat.zero_le _)
    rw [auxBinSeq_deleteAt_apply x ⟨0, hd⟩ i (a := ⟨i.val + 1, by omega⟩)
        (b := ⟨i.val + 2, by omega⟩)
        (Fin.deleteIdx_of_ge (Nat.zero_le _)) (Fin.deleteIdx_of_ge (Nat.zero_le _)),
      TauCeti.deleteAt_apply,
      auxBinSeq_apply_eq_of_idx x (a := ⟨i.val + 1, by omega⟩) (b := ⟨i.val + 2, by omega⟩)
        h0i.symm (by dsimp only; omega)]
  · by_cases hr : r = k
    · subst r
      refine ⟨Fin.last k, funext fun i ↦ ?_⟩
      have hli : (Fin.deleteIdx (Fin.last k) i).val = i.val :=
        Fin.deleteIdx_of_lt (by simp [Fin.last])
      rw [auxBinSeq_deleteAt_apply x ⟨k + 1, hd⟩ i (a := ⟨i.val, by omega⟩)
          (b := ⟨i.val + 1, by omega⟩)
          (Fin.deleteIdx_of_lt (by simp)) (Fin.deleteIdx_of_lt (by simp)),
        TauCeti.deleteAt_apply,
        auxBinSeq_apply_eq_of_idx x (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩)
          hli.symm (by dsimp only; omega)]
    · have hrk : r < k := by omega
      let rFin : Fin k := ⟨r, hrk⟩
      by_cases heq_left :
          auxBinSeq (TauCeti.deleteAt x ⟨r + 1, hd⟩) rFin = auxBinSeq x rFin.castSucc
      · refine ⟨rFin.succ, funext fun i ↦ ?_⟩
        rcases lt_trichotomy i.val r with hir | hir | hri
        · have hsi : (Fin.deleteIdx rFin.succ i).val = i.val :=
            Fin.deleteIdx_of_lt (by simp [rFin]; omega)
          rw [auxBinSeq_deleteAt_apply x ⟨r + 1, hd⟩ i (a := ⟨i.val, by omega⟩)
              (b := ⟨i.val + 1, by omega⟩)
              (Fin.deleteIdx_of_lt (by simp; omega)) (Fin.deleteIdx_of_lt (by simp; omega)),
            TauCeti.deleteAt_apply,
            auxBinSeq_apply_eq_of_idx x (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩)
              hsi.symm (by dsimp only; omega)]
        · have hi_eq : i = rFin := Fin.ext hir
          subst hi_eq
          rw [heq_left, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := rFin))]
        · have hsi : (Fin.deleteIdx rFin.succ i).val = i.val + 1 :=
            Fin.deleteIdx_of_ge (by simp [rFin]; omega)
          rw [auxBinSeq_deleteAt_apply x ⟨r + 1, hd⟩ i (a := ⟨i.val + 1, by omega⟩)
              (b := ⟨i.val + 2, by omega⟩)
              (Fin.deleteIdx_of_ge (by simp; omega)) (Fin.deleteIdx_of_ge (by simp; omega)),
            TauCeti.deleteAt_apply,
            auxBinSeq_apply_eq_of_idx x (a := ⟨i.val + 1, by omega⟩) (b := ⟨i.val + 2, by omega⟩)
              hsi.symm (by dsimp only; omega)]
      · have heq_right :
            auxBinSeq (TauCeti.deleteAt x ⟨r + 1, hd⟩) rFin = auxBinSeq x rFin.succ := by
          rw [auxBinSeq_deleteAt_apply x ⟨r + 1, hd⟩ rFin (a := ⟨r, by omega⟩)
              (b := ⟨r + 2, by omega⟩)
              (Fin.deleteIdx_of_lt (by simp [rFin])) (Fin.deleteIdx_of_ge (by simp [rFin])),
            auxBinSeq_apply_eq_of_idx x (a := ⟨r, by omega⟩) (b := ⟨r + 1, by omega⟩)
              rfl rfl] at heq_left
          rw [auxBinSeq_deleteAt_apply x ⟨r + 1, hd⟩ rFin (a := ⟨r, by omega⟩)
              (b := ⟨r + 2, by omega⟩)
              (Fin.deleteIdx_of_lt (by simp [rFin])) (Fin.deleteIdx_of_ge (by simp [rFin])),
            auxBinSeq_apply_eq_of_idx x (a := ⟨r + 1, by omega⟩) (b := ⟨r + 2, by omega⟩)
              rfl rfl]
          split_ifs at heq_left ⊢ <;> simp only [Fin.le_def] at * <;>
            first | omega | (simp at heq_left)
        refine ⟨rFin.castSucc, funext fun i ↦ ?_⟩
        rcases lt_trichotomy i.val r with hir | hir | hri
        · have hci : (Fin.deleteIdx rFin.castSucc i).val = i.val :=
            Fin.deleteIdx_of_lt (by simp [rFin]; omega)
          rw [auxBinSeq_deleteAt_apply x ⟨r + 1, hd⟩ i (a := ⟨i.val, by omega⟩)
              (b := ⟨i.val + 1, by omega⟩)
              (Fin.deleteIdx_of_lt (by simp; omega)) (Fin.deleteIdx_of_lt (by simp; omega)),
            TauCeti.deleteAt_apply,
            auxBinSeq_apply_eq_of_idx x (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩)
              hci.symm (by dsimp only; omega)]
        · have hi_eq : i = rFin := Fin.ext hir
          subst hi_eq
          rw [heq_right, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
            Fin.succAbove_of_le_castSucc _ _ le_rfl]
        · have hci : (Fin.deleteIdx rFin.castSucc i).val = i.val + 1 :=
            Fin.deleteIdx_of_ge (by simp [rFin]; omega)
          rw [auxBinSeq_deleteAt_apply x ⟨r + 1, hd⟩ i (a := ⟨i.val + 1, by omega⟩)
              (b := ⟨i.val + 2, by omega⟩)
              (Fin.deleteIdx_of_ge (by simp; omega)) (Fin.deleteIdx_of_ge (by simp; omega)),
            TauCeti.deleteAt_apply,
            auxBinSeq_apply_eq_of_idx x (a := ⟨i.val + 1, by omega⟩) (b := ⟨i.val + 2, by omega⟩)
              hci.symm (by dsimp only; omega)]

private lemma eq_of_deleteAt_eq_of_auxBinSeq_eq_le {k : ℕ} {x x' : Fin (k + 2) → Fin 4}
    {d₁ d₂ : Fin (k + 2)} (hd : d₁ ≤ d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂)
    (hval : x d₁ = x' d₂) (haux : auxBinSeq x = auxBinSeq x') :
    x = x' := by
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · funext i
    by_cases hi : i = d₁
    · subst hi
      exact hval
    · have hne_val : i.val ≠ d₁.val := Fin.val_ne_of_ne hi
      let j : Fin (k + 1) :=
        ⟨if i.val < d₁.val then i.val else i.val - 1, by split_ifs <;> omega⟩
      have hidx : Fin.deleteIdx d₁ j = i := by
        ext
        by_cases hlt : i.val < d₁.val
        · have hj : j.val < d₁.val := by simp [j, hlt]
          rw [Fin.deleteIdx_of_lt hj]
          simp [j, hlt]
        · have hj : d₁.val ≤ j.val := by simp [j, hlt]; omega
          rw [Fin.deleteIdx_of_ge hj]
          simp [j, hlt]; omega
      have hj := congrFun hdel j
      simp only [TauCeti.deleteAt_apply, hidx] at hj
      exact hj
  · have hshift : ∀ (t : ℕ) (ht1 : d₁.val ≤ t) (ht2 : t < d₂.val),
        x ⟨t + 1, by omega⟩ = x' ⟨t, by omega⟩ := by
      intro t ht1 ht2
      have hj := congrFun hdel ⟨t, by omega⟩
      simp only [TauCeti.deleteAt_apply] at hj
      have h1 : Fin.deleteIdx d₁ ⟨t, by omega⟩ = ⟨t + 1, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge ht1)
      have h2 : Fin.deleteIdx d₂ ⟨t, by omega⟩ = ⟨t, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_lt ht2)
      rw [h1, h2] at hj
      exact hj
    have hstep_iff : ∀ (t : ℕ) (ht : t + 1 < k + 2),
        x ⟨t, by omega⟩ ≤ x ⟨t + 1, by omega⟩ ↔ x' ⟨t, by omega⟩ ≤ x' ⟨t + 1, by omega⟩ := by
      intro t ht
      have h := congrFun haux ⟨t, by omega⟩
      simp only [auxBinSeq_apply] at h
      split_ifs at h with h1 h2 h2
      · exact iff_of_true h1 h2
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact iff_of_false h1 h2
    by_cases hle0 : x d₁ ≤ x ⟨d₁.val + 1, by omega⟩
    · have hup : ∀ (s : ℕ) (hs : d₁.val + s ≤ d₂.val),
          x d₁ ≤ x' ⟨d₁.val + s, by omega⟩ ∧
            ∀ (hs' : d₁.val + s < d₂.val),
              x ⟨d₁.val + s, by omega⟩ ≤ x ⟨d₁.val + s + 1, by omega⟩ := by
        intro s
        induction s with
        | zero =>
          intro hs
          have h0 : x' ⟨d₁.val + 0, by omega⟩ = x ⟨d₁.val + 1, by omega⟩ :=
            (hshift d₁.val le_rfl hd_lt).symm
          exact ⟨h0 ▸ hle0, fun _ ↦ hle0⟩
        | succ s ih =>
          intro hs
          obtain ⟨ih1, ih2⟩ := ih (by omega)
          have hst : d₁.val + s < d₂.val := by omega
          have hle_x := ih2 hst
          have hle_x' : x' ⟨d₁.val + s, by omega⟩ ≤ x' ⟨d₁.val + s + 1, by omega⟩ :=
            (hstep_iff (d₁.val + s) (by omega)).mp hle_x
          have h1 : x d₁ ≤ x' ⟨d₁.val + (s + 1), by omega⟩ := ih1.trans hle_x'
          refine ⟨h1, fun hs' ↦ ?_⟩
          have hl : x ⟨d₁.val + (s + 1), by omega⟩ = x' ⟨d₁.val + s, by omega⟩ :=
            hshift (d₁.val + s) (by omega) hst
          have hr : x ⟨d₁.val + (s + 1) + 1, by omega⟩ = x' ⟨d₁.val + s + 1, by omega⟩ :=
            hshift (d₁.val + s + 1) (by omega) hs'
          rw [hl, hr]
          exact hle_x'
      have hconst_x' : ∀ (r : ℕ) (hr : r ≤ d₂.val - d₁.val),
          x' ⟨d₂.val - r, by omega⟩ = x d₁ := by
        intro r
        induction r with
        | zero =>
          intro _
          have heq : (⟨d₂.val - 0, by omega⟩ : Fin (k + 2)) = d₂ := Fin.ext (by simp)
          rw [heq]
          exact hval.symm
        | succ r ih =>
          intro hr
          have ihr := ih (by omega)
          let t := d₂.val - (r + 1)
          have ht_eq : t = d₁.val + (t - d₁.val) := by omega
          have hlt_t : d₁.val + (t - d₁.val) < d₂.val := by omega
          have hle_x := (hup (t - d₁.val) (by omega)).2 hlt_t
          have hle_x' : x' ⟨d₁.val + (t - d₁.val), by omega⟩ ≤
              x' ⟨d₁.val + (t - d₁.val) + 1, by omega⟩ :=
            (hstep_iff (d₁.val + (t - d₁.val)) (by omega)).mp hle_x
          have hidx1 : (⟨d₁.val + (t - d₁.val), by omega⟩ : Fin (k + 2)) =
              ⟨d₂.val - (r + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          have hidx2 : (⟨d₁.val + (t - d₁.val) + 1, by omega⟩ : Fin (k + 2)) =
              ⟨d₂.val - r, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx1, hidx2, ihr] at hle_x'
          have hge_x' := (hup (t - d₁.val) (by omega)).1
          rw [hidx1] at hge_x'
          exact le_antisymm hle_x' hge_x'
      funext i
      rcases lt_or_ge i.val d₁.val with hi1 | hi1
      · let j : Fin (k + 1) := ⟨i.val, by omega⟩
        have h1 : Fin.deleteIdx d₁ j = i := Fin.ext (Fin.deleteIdx_of_lt hi1)
        have h2 : Fin.deleteIdx d₂ j = i :=
          Fin.ext (Fin.deleteIdx_of_lt (hi1.trans hd_lt))
        have hj := congrFun hdel j
        simp only [TauCeti.deleteAt_apply, h1, h2] at hj
        exact hj
      · rcases le_or_gt i.val d₂.val with hi2 | hi2
        · have hxi' : x' i = x d₁ := by
            have heq := hconst_x' (d₂.val - i.val) (by omega)
            have hidx : (⟨d₂.val - (d₂.val - i.val), by omega⟩ : Fin (k + 2)) = i :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx] at heq
          have hxi : x i = x d₁ := by
            rcases eq_or_lt_of_le hi1 with heq | hlt1
            · have hidx : i = d₁ := Fin.ext heq.symm
              rw [hidx]
            · have hs := hshift (i.val - 1) (by omega) (by omega)
              have hidx1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 2)) = i :=
                Fin.ext (by dsimp only; omega)
              rw [hidx1] at hs
              have hprev := hconst_x' (d₂.val - (i.val - 1)) (by omega)
              have hidx2 : (⟨d₂.val - (d₂.val - (i.val - 1)), by omega⟩ : Fin (k + 2)) =
                  ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx2] at hprev
              exact hs.trans hprev
          exact hxi.trans hxi'.symm
        · let j : Fin (k + 1) := ⟨i.val - 1, by omega⟩
          have h1 : Fin.deleteIdx d₁ j = i :=
            Fin.ext (by rw [Fin.deleteIdx_of_ge (by simp [j]; omega)]; simp [j]; omega)
          have h2 : Fin.deleteIdx d₂ j = i :=
            Fin.ext (by rw [Fin.deleteIdx_of_ge (by simp [j]; omega)]; simp [j]; omega)
          have hj := congrFun hdel j
          simp only [TauCeti.deleteAt_apply, h1, h2] at hj
          exact hj
    · exfalso
      have hup_lt : ∀ (s : ℕ) (hs : d₁.val + s ≤ d₂.val),
          x' ⟨d₁.val + s, by omega⟩ < x d₁ ∧
            ∀ (hs' : d₁.val + s < d₂.val),
              ¬ (x ⟨d₁.val + s, by omega⟩ ≤ x ⟨d₁.val + s + 1, by omega⟩) := by
        intro s
        induction s with
        | zero =>
          intro _
          have h0 : x' ⟨d₁.val + 0, by omega⟩ = x ⟨d₁.val + 1, by omega⟩ :=
            (hshift d₁.val le_rfl hd_lt).symm
          exact ⟨h0 ▸ lt_of_not_ge hle0, fun _ ↦ hle0⟩
        | succ s ih =>
          intro hs
          obtain ⟨ih1, ih2⟩ := ih (by omega)
          have hst : d₁.val + s < d₂.val := by omega
          have hnle_x := ih2 hst
          have hnle_x' : ¬ (x' ⟨d₁.val + s, by omega⟩ ≤ x' ⟨d₁.val + s + 1, by omega⟩) :=
            fun h ↦ hnle_x ((hstep_iff (d₁.val + s) (by omega)).mpr h)
          have h1 : x' ⟨d₁.val + (s + 1), by omega⟩ < x d₁ :=
            (lt_of_not_ge hnle_x').trans ih1
          refine ⟨h1, fun hs' ↦ ?_⟩
          have hl : x ⟨d₁.val + (s + 1), by omega⟩ = x' ⟨d₁.val + s, by omega⟩ :=
            hshift (d₁.val + s) (by omega) hst
          have hr : x ⟨d₁.val + (s + 1) + 1, by omega⟩ = x' ⟨d₁.val + s + 1, by omega⟩ :=
            hshift (d₁.val + s + 1) (by omega) hs'
          rw [hl, hr]
          exact hnle_x'
      have hbad := (hup_lt (d₂.val - d₁.val) (by omega)).1
      have hidx : (⟨d₁.val + (d₂.val - d₁.val), by omega⟩ : Fin (k + 2)) = d₂ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, ← hval] at hbad
      exact lt_irrefl _ hbad

private lemma eq_of_deleteAt_eq_of_auxBinSeq_eq {k : ℕ} {x x' : Fin (k + 2) → Fin 4}
    {d₁ d₂ : Fin (k + 2)}
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂)
    (hval : x d₁ = x' d₂) (haux : auxBinSeq x = auxBinSeq x') :
    x = x' := by
  rcases le_total d₁ d₂ with hd | hd
  · exact eq_of_deleteAt_eq_of_auxBinSeq_eq_le hd hdel hval haux
  · exact (eq_of_deleteAt_eq_of_auxBinSeq_eq_le hd hdel.symm hval.symm haux.symm).symm

/-- Single-deletion uniqueness for $\mathrm{VT}_n(a, b)$: if two codewords in
$\mathrm{VT}_n(a, b)$ yield the same length-$(n-1)$ word after deleting one symbol each,
then the two codewords are equal. -/
theorem tenengoltsVT_single_deletion_unique {n : ℕ} {a : ZMod n} {b : ZMod 4}
    {x x' : Fin n → Fin 4} (hx : x ∈ tenengoltsVT n a b) (hx' : x' ∈ tenengoltsVT n a b)
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂) :
    x = x' := by
  cases n with
  | zero => exact Subsingleton.elim x x'
  | succ m =>
    cases m with
    | zero =>
      funext i
      fin_cases i
      have h1 := hx.2
      have h2 := hx'.2
      rw [Fin.sum_univ_one] at h1 h2
      exact eq_of_symVal_zmod_eq (h1.trans h2.symm)
    | succ k =>
      have hvt : auxBinSeq x ∈ TauCeti.vtCode (k + 1) a := hx.1
      have hvt' : auxBinSeq x' ∈ TauCeti.vtCode (k + 1) a := hx'.1
      obtain ⟨d₁', hd₁'⟩ := exists_deleteAt_auxBinSeq x d₁
      obtain ⟨d₂', hd₂'⟩ := exists_deleteAt_auxBinSeq x' d₂
      have hdel_aux : TauCeti.deleteAt (auxBinSeq x) d₁' = TauCeti.deleteAt (auxBinSeq x') d₂' := by
        rw [← hd₁', ← hd₂', hdel]
      have haux : auxBinSeq x = auxBinSeq x' :=
        TauCeti.vtCode_single_deletion_unique hvt hvt' hdel_aux
      have hsum1 := Fin.sum_univ_deleteIdx (fun i : Fin (k + 2) ↦ (symVal (x i) : ZMod 4)) d₁
      have hsum2 := Fin.sum_univ_deleteIdx (fun i : Fin (k + 2) ↦ (symVal (x' i) : ZMod 4)) d₂
      have hdel_sum :
          (∑ i : Fin (k + 2 - 1), (symVal (x (d₁.deleteIdx i)) : ZMod 4)) =
            ∑ i : Fin (k + 2 - 1), (symVal (x' (d₂.deleteIdx i)) : ZMod 4) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congrFun hdel i
        simp only [TauCeti.deleteAt_apply] at hi
        rw [hi]
      have hsum_eq :
          (∑ i : Fin (k + 2), (symVal (x i) : ZMod 4)) =
            ∑ i : Fin (k + 2), (symVal (x' i) : ZMod 4) := hx.2.trans hx'.2.symm
      rw [← hsum1, ← hsum2, hdel_sum] at hsum_eq
      have hval_zmod : (symVal (x d₁) : ZMod 4) = (symVal (x' d₂) : ZMod 4) :=
        add_left_cancel hsum_eq
      exact eq_of_deleteAt_eq_of_auxBinSeq_eq hdel (eq_of_symVal_zmod_eq hval_zmod) haux

private lemma exists_deleteAt_of_sublist_ofFn {m : ℕ} {w : List (Fin 4)}
    {x : Fin (m + 1) → Fin 4} (hw : List.Sublist w (List.ofFn x)) (hm : w.length = m) :
    ∃ d : Fin (m + 1), List.ofFn (TauCeti.deleteAt x d) = w := by
  classical
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  have hlen_w : w.length = m := hm
  have hlen_x : (List.ofFn x).length = m + 1 := List.length_ofFn
  let ι : Fin m ↪o Fin (m + 1) :=
    (Fin.castOrderIso hlen_w.symm).toOrderEmbedding.trans
      (e.trans (Fin.castOrderIso hlen_x).toOrderEmbedding)
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
    have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq_emb := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hι_apply : ∀ j : Fin m, ι j = d.succAbove j := by
    intro j
    have hj := congrFun heq_emb j
    rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb,
      Fin.succAboveOrderEmb_apply] at hj
    exact hj
  refine List.ext_getElem (by simp [hm]) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn]
  simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, ← hι_apply]
  have hget := he ⟨i, by omega⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  have hidx : ι ⟨i, by omega⟩ = ⟨(e ⟨i, by omega⟩).val, by omega⟩ := Fin.ext rfl
  rw [hidx]
  exact hget.symm

/-- Theorem (Tenengolts 1984): for every $a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$, the
quaternary code $\mathrm{VT}_n(a, b)$ is single-indel correcting. -/
theorem isSingleIndelCorrecting_tenengoltsVT (n : ℕ) (a : ZMod n) (b : ZMod 4) :
    IsSingleIndelCorrecting n (tenengoltsVT n a b) := by
  rw [isSingleIndelCorrecting_iff_isInsdelCorrecting, isInsdelCorrecting_iff_lcsLength]
  intro x hx x' hx' hne
  by_contra hlt
  cases n with
  | zero => exact hne (Subsingleton.elim x x')
  | succ m =>
    have hlcs_ge : m ≤ lcsLength (List.ofFn x) (List.ofFn x') := by omega
    obtain ⟨w, hwx, hwx', hlen⟩ :=
      exists_sublist_length_eq_lcsLength (List.ofFn x) (List.ofFn x')
    let w₀ := w.take m
    have hw₀_len : w₀.length = m := by
      simp only [w₀, List.length_take, hlen, Nat.min_eq_left hlcs_ge]
    have hw₀_x : List.Sublist w₀ (List.ofFn x) := (List.take_sublist m w).trans hwx
    have hw₀_x' : List.Sublist w₀ (List.ofFn x') := (List.take_sublist m w).trans hwx'
    obtain ⟨d₁, hd₁⟩ := exists_deleteAt_of_sublist_ofFn hw₀_x hw₀_len
    obtain ⟨d₂, hd₂⟩ := exists_deleteAt_of_sublist_ofFn hw₀_x' hw₀_len
    have hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt x' d₂ :=
      List.ofFn_inj.mp (hd₁.trans hd₂.symm)
    exact hne (tenengoltsVT_single_deletion_unique hx hx' hdel)

/-- Single-insertion uniqueness for $\mathrm{VT}_n(a, b)$: if a received word
$\mathbf{y} \in \Sigma^{n+1}$ arises by inserting one symbol into each of two codewords
$\mathbf{x}, \mathbf{x}' \in \mathrm{VT}_n(a, b)$, then $\mathbf{x} = \mathbf{x}'$. -/
theorem tenengoltsVT_single_insertion_unique {n : ℕ} {a : ZMod n} {b : ZMod 4}
    {x x' : Fin n → Fin 4} (hx : x ∈ tenengoltsVT n a b) (hx' : x' ∈ tenengoltsVT n a b)
    {y : Fin (n + 1) → Fin 4} {e₁ e₂ : Fin (n + 1)}
    (hy₁ : TauCeti.deleteAt y e₁ = x) (hy₂ : TauCeti.deleteAt y e₂ = x') :
    x = x' := by
  have hsub₁ : List.Sublist (List.ofFn x) (List.ofFn y) := by
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding.trans
      (e₁.succAboveOrderEmb.trans
        (Fin.castOrderIso (List.length_ofFn (f := y)).symm).toOrderEmbedding), fun i ↦ ?_⟩
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
    have hi_lt : i.val < n := by simpa using i.isLt
    have hi : x ⟨i.val, hi_lt⟩ = TauCeti.deleteAt y e₁ ⟨i.val, by omega⟩ :=
      congrFun hy₁.symm ⟨i.val, hi_lt⟩
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hi
    convert hi using 2
    exact Fin.ext rfl
  have hsub₂ : List.Sublist (List.ofFn x') (List.ofFn y) := by
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x'))).toOrderEmbedding.trans
      (e₂.succAboveOrderEmb.trans
        (Fin.castOrderIso (List.length_ofFn (f := y)).symm).toOrderEmbedding), fun i ↦ ?_⟩
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
    have hi_lt : i.val < n := by simpa using i.isLt
    have hi : x' ⟨i.val, hi_lt⟩ = TauCeti.deleteAt y e₂ ⟨i.val, by omega⟩ :=
      congrFun hy₂.symm ⟨i.val, hi_lt⟩
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hi
    convert hi using 2
    exact Fin.ext rfl
  have hins₁ : HasInsdelSeq (List.ofFn x) (List.ofFn y) 1 := by
    have h := (HasInsdelSeq.of_sublist hsub₁).symm
    simpa using h
  have hins₂ : HasInsdelSeq (List.ofFn x') (List.ofFn y) 1 := by
    have h := (HasInsdelSeq.of_sublist hsub₂).symm
    simpa using h
  exact ((isSingleIndelCorrecting_iff_isInsdelCorrecting n (tenengoltsVT n a b)).mp
    (isSingleIndelCorrecting_tenengoltsVT n a b)) x hx x' hx' (List.ofFn y) 1 1 le_rfl le_rfl
    hins₁ hins₂

/-- Single-indel decoder $\mathrm{DEC}_{a, b} : \Sigma^{n*} \to \Sigma^n$ for
$\mathrm{VT}_n(a, b)$ (Theorem `\ref{thm:indeldecoder}`). -/
@[expose] noncomputable def tenengoltsDec (n : ℕ) (a : ZMod n) (b : ZMod 4) (y : List (Fin 4)) :
    Fin n → Fin 4 :=
  Classical.epsilon (fun x : Fin n → Fin 4 ↦ x ∈ tenengoltsVT n a b ∧ y ∈ indelBall x)

theorem tenengoltsDec_def (n : ℕ) (a : ZMod n) (b : ZMod 4) (y : List (Fin 4)) :
    tenengoltsDec n a b y =
      Classical.epsilon (fun x : Fin n → Fin 4 ↦ x ∈ tenengoltsVT n a b ∧ y ∈ indelBall x) :=
  rfl

/-- Theorem `\ref{thm:indeldecoder}` (Tenengolts 1984): for every
$\mathbf{x} \in \mathrm{VT}_n(a, b)$ and every $\mathbf{y} \in \mathcal{B}(\mathbf{x})$,
$\mathrm{DEC}_{a, b}(\mathbf{y}) = \mathbf{x}$. -/
theorem tenengoltsDec_correct {n : ℕ} (a : ZMod n) (b : ZMod 4)
    {x : Fin n → Fin 4} (hx : x ∈ tenengoltsVT n a b)
    {y : List (Fin 4)} (hy : y ∈ indelBall x) :
    tenengoltsDec n a b y = x := by
  have hex : ∃ z : Fin n → Fin 4, z ∈ tenengoltsVT n a b ∧ y ∈ indelBall z := ⟨x, hx, hy⟩
  have hspec := Classical.epsilon_spec hex
  by_contra hne
  exact Set.disjoint_left.mp
    (isSingleIndelCorrecting_tenengoltsVT n a b _ hspec.1 x hx hne) hspec.2 hy

/-- Every quaternary Tenengolts code $\mathrm{VT}_n(a, b)$ is an $(n, 4n, \mathcal{B})$-synthesis
code. -/
theorem isIndelSynthesisCode_tenengoltsVT (n : ℕ) (a : ZMod n) (b : ZMod 4) :
    IsIndelSynthesisCode n (4 * n) (tenengoltsVT n a b) :=
  ⟨fun x _ ↦ synthesisTime_le_four_mul x, isSingleIndelCorrecting_tenengoltsVT n a b⟩

private lemma exists_fiber_card_ge {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Fin 4)) :
    ∃ (a : ZMod n) (b : ZMod 4),
      S.card ≤ 4 * n *
        (S.filter (fun x ↦
          (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
            (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b)).card := by
  have : NeZero n := ⟨by omega⟩
  let syn : (Fin n → Fin 4) → ZMod n × ZMod 4 := fun x ↦
    ((binVTSyndrome (auxBinSeq x) : ZMod n), ∑ i : Fin n, (symVal (x i) : ZMod 4))
  by_contra hno
  push Not at hno
  have hsum :
      (∑ p : ZMod n × ZMod 4, (S.filter (fun x ↦ syn x = p)).card * (4 * n)) <
        ∑ _p : ZMod n × ZMod 4, S.card := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ ?_
    have hp := hno p.1 p.2
    have hfilt : (S.filter (fun x ↦ syn x = p)).card =
        (S.filter (fun x ↦
          (binVTSyndrome (auxBinSeq x) : ZMod n) = p.1 ∧
            (∑ i : Fin n, (symVal (x i) : ZMod 4)) = p.2)).card := by
      congr 1
    rw [hfilt, Nat.mul_comm _ (4 * n)]
    exact hp
  have hpart : (∑ p : ZMod n × ZMod 4, (S.filter (fun x ↦ syn x = p)).card) = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hpq (hx1.2.symm.trans hx2.2)
  rw [← Finset.sum_mul, hpart, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, ZMod.card, smul_eq_mul] at hsum
  have hmul_eq : n * 4 * S.card = S.card * (4 * n) := by ring
  omega

/-- Pigeonhole existence for $\mathrm{VT}_n(a, b)$ (Tenengolts 1984): for every $n \ge 1$, there
exist $a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ with
$|\mathrm{VT}_n(a, b)| \ge 4^n / (4n)$. -/
theorem exists_tenengoltsVT_card_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ZMod n) (b : ZMod 4), 4 ^ n ≤ 4 * n * (tenengoltsVTFinset n a b).card := by
  obtain ⟨a, b, hcard⟩ := exists_fiber_card_ge hn Finset.univ
  have huniv : (Finset.univ : Finset (Fin n → Fin 4)).card = 4 ^ n := by
    simp
  rw [huniv] at hcard
  refine ⟨a, b, ?_⟩
  simpa [tenengoltsVTFinset_def] using hcard

/-- Tenengolts' existence and redundancy theorem (Tenengolts 1984): for every $n \ge 1$, there
exist $a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ such that $\mathrm{VT}_n(a, b)$ is an
$(n, 4n, \mathcal{B})$-synthesis code with $|\mathrm{VT}_n(a, b)| \ge 4^n / (4n)$ and bit
redundancy $2n - \log_2 |\mathrm{VT}_n(a, b)| \le \log_2 n + 2 \le \lceil \log_2 n \rceil + 2$. -/
theorem exists_tenengoltsVT_card_and_redundancy {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ZMod n) (b : ZMod 4),
      IsIndelSynthesisCode n (4 * n) (tenengoltsVT n a b) ∧
      4 ^ n ≤ 4 * n * (tenengoltsVTFinset n a b).card ∧
      codeRedundancy n (tenengoltsVTFinset n a b).card ≤ Real.logb 2 n + 2 ∧
      codeRedundancy n (tenengoltsVTFinset n a b).card ≤ (Nat.clog 2 n : ℝ) + 2 := by
  obtain ⟨a, b, hcard⟩ := exists_tenengoltsVT_card_ge hn
  have hpow_pos_nat : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by decide)
  have hcard_pos_nat : 1 ≤ (tenengoltsVTFinset n a b).card := by
    by_contra h0
    have hc0 : (tenengoltsVTFinset n a b).card = 0 := by omega
    rw [hc0, mul_zero] at hcard
    omega
  have hcast : ((4 : ℝ) ^ n) ≤ 4 * (n : ℝ) * ((tenengoltsVTFinset n a b).card : ℝ) := by
    exact_mod_cast hcard
  have hlog_le : Real.logb 2 ((4 : ℝ) ^ n) ≤
      Real.logb 2 (4 * (n : ℝ) * ((tenengoltsVTFinset n a b).card : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog_lhs : Real.logb 2 ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
    rw [Real.logb_pow, h4]
    ring
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hc_ne : ((tenengoltsVTFinset n a b).card : ℝ) ≠ 0 := by positivity
  have hlog_rhs : Real.logb 2 (4 * (n : ℝ) * ((tenengoltsVTFinset n a b).card : ℝ)) =
      2 + Real.logb 2 (n : ℝ) + Real.logb 2 ((tenengoltsVTFinset n a b).card : ℝ) := by
    rw [Real.logb_mul (by positivity) hc_ne, Real.logb_mul (by norm_num) hn_ne, h4]
  have hred_log : codeRedundancy n (tenengoltsVTFinset n a b).card ≤ Real.logb 2 n + 2 := by
    rw [codeRedundancy]
    linarith
  have hclog_cast : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide) n
  have hlog_clog : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    calc Real.logb 2 (n : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 n) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hclog_cast
      _ = (Nat.clog 2 n : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hred_clog :
      codeRedundancy n (tenengoltsVTFinset n a b).card ≤ (Nat.clog 2 n : ℝ) + 2 := by
    linarith
  exact ⟨a, b, isIndelSynthesisCode_tenengoltsVT n a b, hcard, hred_log, hred_clog⟩

/-- Explicit Tenengolts ceiling-logarithm redundancy theorem (`Deletion_Correcting_Codes_arxiv.tex`,
lines 399–401): for every $n \ge 1$, there exist $a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ such
that $\mathrm{VT}_n(a, b)$ is an $(n, 4n, \mathcal{B})$-synthesis code with bit redundancy at most
$\lceil \log_2 n \rceil + 2$. -/
theorem exists_tenengoltsVT_redundancy_le_clog {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ZMod n) (b : ZMod 4),
      IsIndelSynthesisCode n (4 * n) (tenengoltsVT n a b) ∧
      codeRedundancy n (tenengoltsVTFinset n a b).card ≤ (Nat.clog 2 n : ℝ) + 2 := by
  obtain ⟨a, b, hcode, _, _, hred_clog⟩ := exists_tenengoltsVT_card_and_redundancy hn
  exact ⟨a, b, hcode, hred_clog⟩

/-- Concrete non-degenerate joint witness for Tenengolts' redundancy theorem
(`exists_tenengoltsVT_card_and_redundancy`) at `n = 2`: there exist `a : ZMod 2` and `b : ZMod 4`
such that `tenengoltsVT 2 a b` is a `(2, 8, \mathcal{B})`-synthesis code with nonempty code size
`1 ≤ (tenengoltsVTFinset 2 a b).card` and redundancy
`codeRedundancy 2 (tenengoltsVTFinset 2 a b).card ≤ Real.logb 2 2 + 2` (and
`≤ (Nat.clog 2 2 : ℝ) + 2`). -/
theorem exists_tenengoltsVT_witness :
    ∃ (a : ZMod 2) (b : ZMod 4),
      IsIndelSynthesisCode 2 8 (tenengoltsVT 2 a b) ∧
      (tenengoltsVTFinset 2 a b).Nonempty ∧
      1 ≤ (tenengoltsVTFinset 2 a b).card ∧
      codeRedundancy 2 (tenengoltsVTFinset 2 a b).card ≤ Real.logb 2 2 + 2 ∧
      codeRedundancy 2 (tenengoltsVTFinset 2 a b).card ≤ (Nat.clog 2 2 : ℝ) + 2 := by
  obtain ⟨a, b, hcode, hcard, hred_log, hred_clog⟩ :=
    exists_tenengoltsVT_card_and_redundancy (n := 2) (by decide)
  have hcode' : IsIndelSynthesisCode 2 8 (tenengoltsVT 2 a b) := by
    simpa using hcode
  have hcard_one : 1 ≤ (tenengoltsVTFinset 2 a b).card := by
    omega
  have hne : (tenengoltsVTFinset 2 a b).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hred_log' : codeRedundancy 2 (tenengoltsVTFinset 2 a b).card ≤ Real.logb 2 2 + 2 := by
    simpa using hred_log
  exact ⟨a, b, hcode', hne, hcard_one, hred_log', hred_clog⟩

/-! ### Synthesis-constrained Tenengolts codes $\mathrm{VT}_n(a, b, T)$ -/

/-- The synthesis-constrained quaternary Tenengolts code
$\mathrm{VT}_n(a, b, T) = \{\mathbf{x} \in \Sigma^n \mid S(\mathbf{x}) \le T,\
\mathrm{VT}(\tilde{\mathbf{x}}) \equiv a \pmod n,\ \sum_{i=1}^n x_i \equiv b \pmod 4\}$. -/
@[expose] def tenengoltsVTSynth (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    Set (Fin n → Fin 4) :=
  tenengoltsVT n a b ∩ {x | synthesisTime x ≤ T}

theorem tenengoltsVTSynth_def (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    tenengoltsVTSynth n a b T = tenengoltsVT n a b ∩ {x | synthesisTime x ≤ T} := rfl

@[simp]
theorem mem_tenengoltsVTSynth_iff {n : ℕ} {a : ZMod n} {b : ZMod 4} {T : ℕ}
    {x : Fin n → Fin 4} :
    x ∈ tenengoltsVTSynth n a b T ↔ x ∈ tenengoltsVT n a b ∧ synthesisTime x ≤ T := Iff.rfl

theorem tenengoltsVTSynth_subset_tenengoltsVT (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    tenengoltsVTSynth n a b T ⊆ tenengoltsVT n a b :=
  Set.inter_subset_left

/-- The synthesis-constrained Tenengolts code $\mathrm{VT}_n(a, b, T)$ as a finite set. -/
@[expose] def tenengoltsVTSynthFinset (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    Finset (Fin n → Fin 4) :=
  (synthCodeSet n T).filter (fun x ↦
    (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
      (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b)

theorem tenengoltsVTSynthFinset_def (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    tenengoltsVTSynthFinset n a b T =
      (synthCodeSet n T).filter (fun x ↦
        (binVTSyndrome (auxBinSeq x) : ZMod n) = a ∧
          (∑ i : Fin n, (symVal (x i) : ZMod 4)) = b) := rfl

@[simp]
theorem mem_tenengoltsVTSynthFinset_iff {n : ℕ} {a : ZMod n} {b : ZMod 4} {T : ℕ}
    {x : Fin n → Fin 4} :
    x ∈ tenengoltsVTSynthFinset n a b T ↔ x ∈ tenengoltsVTSynth n a b T := by
  simp only [tenengoltsVTSynthFinset_def, Finset.mem_filter, mem_synthCodeSet_iff,
    mem_tenengoltsVTSynth_iff, mem_tenengoltsVT_iff]
  tauto

@[simp]
theorem coe_tenengoltsVTSynthFinset (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    (tenengoltsVTSynthFinset n a b T : Set (Fin n → Fin 4)) = tenengoltsVTSynth n a b T := by
  ext x
  simp

/-- Theorem `\ref{thm:VTabT}` (Part 1): for all $n, T \in \mathbb{N}$, $a \in \mathbb{Z}_n$, and
$b \in \mathbb{Z}_4$, $\mathrm{VT}_n(a, b, T)$ is an $(n, T, \mathcal{B})$-synthesis code. -/
theorem isIndelSynthesisCode_tenengoltsVTSynth (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    IsIndelSynthesisCode n T (tenengoltsVTSynth n a b T) := by
  refine ⟨fun _ hx ↦ hx.2, fun x hx y hy hne ↦ ?_⟩
  exact isSingleIndelCorrecting_tenengoltsVT n a b x hx.1 y hy.1 hne

/-- Theorem `\ref{thm:VTabT}` (Part 2): for every $n \ge 1$ and $T \in \mathbb{N}$, there exist
$a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ such that
$|\mathrm{VT}_n(a, b, T)| \ge A(n, T) / (4n)$. -/
theorem exists_tenengoltsVTSynth_card_ge {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    ∃ (a : ZMod n) (b : ZMod 4),
      synthCodeSize n T ≤ 4 * n * (tenengoltsVTSynthFinset n a b T).card := by
  obtain ⟨a, b, hcard⟩ := exists_fiber_card_ge hn (synthCodeSet n T)
  refine ⟨a, b, ?_⟩
  simpa [synthCodeSize_def, tenengoltsVTSynthFinset_def] using hcard

/-- Redundancy upper bound for a code of length $n \ge 1$ with $|\mathcal{C}| \ge 4^{n-1} / (2n)$:
$2n - \log_2 |\mathcal{C}| \le 3 + \log_2 n$. -/
theorem codeRedundancy_le_three_add_logb {n cardC : ℕ} (hn : 1 ≤ n)
    (hcard : 4 ^ (n - 1) ≤ 2 * n * cardC) :
    codeRedundancy n cardC ≤ 3 + Real.logb 2 n := by
  have hpow_pos_nat : 1 ≤ 4 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
  have hcard_pos_nat : 1 ≤ cardC := by
    by_contra h0
    have hc0 : cardC = 0 := by omega
    rw [hc0, mul_zero] at hcard
    omega
  have hcast : ((4 : ℝ) ^ (n - 1)) ≤ 2 * (n : ℝ) * (cardC : ℝ) := by
    exact_mod_cast hcard
  have hlog_le : Real.logb 2 ((4 : ℝ) ^ (n - 1)) ≤
      Real.logb 2 (2 * (n : ℝ) * (cardC : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog_lhs : Real.logb 2 ((4 : ℝ) ^ (n - 1)) = 2 * (n : ℝ) - 2 := by
    rw [Real.logb_pow, h4, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hc_ne : (cardC : ℝ) ≠ 0 := by positivity
  have hlog_rhs : Real.logb 2 (2 * (n : ℝ) * (cardC : ℝ)) =
      1 + Real.logb 2 (n : ℝ) + Real.logb 2 (cardC : ℝ) := by
    rw [Real.logb_mul (by positivity) hc_ne, Real.logb_mul (by norm_num) hn_ne,
      Real.logb_self_eq_one (by norm_num)]
  rw [codeRedundancy]
  linarith

/-- Corollary `\ref{cor:VTabT}`: for $n \ge 1$ and $5n \le 2T$ (i.e., $T \ge 2.5n$), there exist
$a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ such that $\mathrm{VT}_n(a, b, T)$ is an
$(n, T, \mathcal{B})$-synthesis code of size at least $4^{n-1} / (2n)$ and redundancy at most
$3 + \log_2 n$ bits. -/
theorem exists_tenengoltsVTSynth_card_and_redundancy {n T : ℕ} (hn : 1 ≤ n) (hT : 5 * n ≤ 2 * T) :
    ∃ (a : ZMod n) (b : ZMod 4),
      IsIndelSynthesisCode n T (tenengoltsVTSynth n a b T) ∧
      4 ^ (n - 1) ≤ 2 * n * (tenengoltsVTSynthFinset n a b T).card ∧
      codeRedundancy n (tenengoltsVTSynthFinset n a b T).card ≤ 3 + Real.logb 2 n := by
  obtain ⟨a, b, hvt⟩ := exists_tenengoltsVTSynth_card_ge hn T
  have hhalf := four_pow_le_two_mul_synthCodeSize hT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one] at hvt hhalf
  have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
  rw [hpow] at hhalf
  have hmul : 4 * (m + 1) * (tenengoltsVTSynthFinset (m + 1) a b T).card =
      2 * (2 * (m + 1) * (tenengoltsVTSynthFinset (m + 1) a b T).card) := by ring
  have hcard : 4 ^ ((m + 1) - 1) ≤ 2 * (m + 1) * (tenengoltsVTSynthFinset (m + 1) a b T).card := by
    simp only [Nat.add_sub_cancel]
    omega
  exact ⟨a, b, isIndelSynthesisCode_tenengoltsVTSynth (m + 1) a b T, hcard,
    codeRedundancy_le_three_add_logb hn hcard⟩

/-- Every synthesis-constrained Tenengolts code $\mathrm{VT}_n(a, b, T)$ has cardinality at most
the maximum $(n, T, \mathcal{B})$-synthesis code size $A(n, T, \mathcal{B})$. -/
theorem tenengoltsVTSynthFinset_card_le_maxIndelSynthCodeSize
    (n : ℕ) (a : ZMod n) (b : ZMod 4) (T : ℕ) :
    (tenengoltsVTSynthFinset n a b T).card ≤ maxIndelSynthCodeSize n T := by
  refine card_le_maxIndelSynthCodeSize ?_
  rw [coe_tenengoltsVTSynthFinset]
  exact isIndelSynthesisCode_tenengoltsVTSynth n a b T

/-- Theorem `\ref{thm:VTabT}` (real quotient form): for every $n \ge 1$ and $T \in \mathbb{N}$,
there exist $a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ such that
$|\mathrm{VT}_n(a, b, T)| \ge A(n, T) / (4n)$. -/
theorem exists_tenengoltsVTSynth_card_real_ge {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    ∃ (a : ZMod n) (b : ZMod 4),
      (synthCodeSize n T : ℝ) / (4 * (n : ℝ)) ≤
        ((tenengoltsVTSynthFinset n a b T).card : ℝ) := by
  obtain ⟨a, b, hvt⟩ := exists_tenengoltsVTSynth_card_ge hn T
  have hn_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  refine ⟨a, b, ?_⟩
  rw [div_le_iff₀ hn_pos]
  have hcast :
      (synthCodeSize n T : ℝ) ≤ 4 * (n : ℝ) * ((tenengoltsVTSynthFinset n a b T).card : ℝ) := by
    exact_mod_cast hvt
  linarith

/-- Theorem `\ref{thm:VTabT}` (extremal code-size bound): for $n \ge 1$ and $T \in \mathbb{N}$,
$A(n, T) \le 4n A(n, T, \mathcal{B})$. -/
theorem synthCodeSize_le_four_mul_maxIndelSynthCodeSize {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    synthCodeSize n T ≤ 4 * n * maxIndelSynthCodeSize n T := by
  obtain ⟨a, b, hvt⟩ := exists_tenengoltsVTSynth_card_ge hn T
  exact hvt.trans
    (Nat.mul_le_mul_left (4 * n) (tenengoltsVTSynthFinset_card_le_maxIndelSynthCodeSize n a b T))

/-- Theorem `\ref{thm:VTabT}` (real quotient extremal code-size bound): for every $n \ge 1$ and
$T \in \mathbb{N}$, $A(n, T) / (4n) \le A(n, T, \mathcal{B})$. -/
theorem div_le_maxIndelSynthCodeSize_real {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    (synthCodeSize n T : ℝ) / (4 * (n : ℝ)) ≤ (maxIndelSynthCodeSize n T : ℝ) := by
  have hn_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  rw [div_le_iff₀ hn_pos]
  have hcast : (synthCodeSize n T : ℝ) ≤ 4 * (n : ℝ) * (maxIndelSynthCodeSize n T : ℝ) := by
    exact_mod_cast synthCodeSize_le_four_mul_maxIndelSynthCodeSize hn T
  linarith

/-- Theorem `\ref{thm:VTabT}` in terms of `indelSynthCodeSize` ($A(n, T, \mathcal{B})$): for every
$n \ge 1$ and $T \in \mathbb{N}$, $A(n, T) \le 4n A(n, T, \mathcal{B})$. -/
theorem synthCodeSize_le_four_mul_indelSynthCodeSize {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    synthCodeSize n T ≤ 4 * n * indelSynthCodeSize n T :=
  synthCodeSize_le_four_mul_maxIndelSynthCodeSize hn T

/-- Theorem `\ref{thm:VTabT}` real quotient bound on `indelSynthCodeSize` ($A(n, T, \mathcal{B})$):
for every $n \ge 1$ and $T \in \mathbb{N}$, $A(n, T) / (4n) \le A(n, T, \mathcal{B})$. -/
theorem div_le_indelSynthCodeSize_real {n : ℕ} (hn : 1 ≤ n) (T : ℕ) :
    (synthCodeSize n T : ℝ) / (4 * (n : ℝ)) ≤ (indelSynthCodeSize n T : ℝ) :=
  div_le_maxIndelSynthCodeSize_real hn T

/-- Information-rate sandwich between $A(n, T)$ and $A(n, T, \mathcal{B})$ for $1 \le n \le T$:
$\frac{\log_2 A(n, T) - (\log_2 n + 2)}{T} \le R(A(n, T, \mathcal{B}), T) \le R(A(n, T), T)$. -/
theorem infoRate_indelSynthCodeSize_bounds {n T : ℕ} (hn : 1 ≤ n) (hT : n ≤ T) :
    infoRate (synthCodeSize n T) T - (Real.logb 2 (n : ℝ) + 2) / (T : ℝ) ≤
      infoRate (indelSynthCodeSize n T) T ∧
      infoRate (indelSynthCodeSize n T) T ≤ infoRate (synthCodeSize n T) T := by
  have hA1 : 1 ≤ synthCodeSize n T := one_le_synthCodeSize_of_le hT
  have hmul : synthCodeSize n T ≤ 4 * n * indelSynthCodeSize n T :=
    synthCodeSize_le_four_mul_indelSynthCodeSize hn T
  have hI1 : 1 ≤ indelSynthCodeSize n T := by
    by_contra h0
    have hI0 : indelSynthCodeSize n T = 0 := by omega
    rw [hI0, mul_zero] at hmul
    omega
  have hcast_lo : (synthCodeSize n T : ℝ) ≤ 4 * (n : ℝ) * (indelSynthCodeSize n T : ℝ) := by
    exact_mod_cast hmul
  have hcast_hi : (indelSynthCodeSize n T : ℝ) ≤ (synthCodeSize n T : ℝ) := by
    exact_mod_cast indelSynthCodeSize_le_synthCodeSize n T
  have hlog_lo : Real.logb 2 (synthCodeSize n T : ℝ) ≤
      Real.logb 2 (4 * (n : ℝ) * (indelSynthCodeSize n T : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast_lo
  have hlog_hi : Real.logb 2 (indelSynthCodeSize n T : ℝ) ≤
      Real.logb 2 (synthCodeSize n T : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast_hi
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hI_ne : (indelSynthCodeSize n T : ℝ) ≠ 0 := by positivity
  have hlog_rhs : Real.logb 2 (4 * (n : ℝ) * (indelSynthCodeSize n T : ℝ)) =
      2 + Real.logb 2 (n : ℝ) + Real.logb 2 (indelSynthCodeSize n T : ℝ) := by
    rw [Real.logb_mul (by positivity) hI_ne, Real.logb_mul (by norm_num) hn_ne, h4]
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  refine ⟨?_, ?_⟩
  · rw [infoRate, infoRate, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hT_nonneg
  · rw [infoRate, infoRate]
    exact div_le_div_of_nonneg_right hlog_hi hT_nonneg

/-- Companion real-valued division form for Theorem `\ref{thm:VTabT}` and Corollary
`\ref{cor:VTabT}`: for $n \ge 1$ and $5n \le 2T$ (i.e., $T \ge 2.5n$), there exist
$a \in \mathbb{Z}_n$ and $b \in \mathbb{Z}_4$ such that $\mathrm{VT}_n(a, b, T)$ is an
$(n, T, \mathcal{B})$-synthesis code with $|\mathrm{VT}_n(a, b, T)| \ge A(n, T) / (4n)$,
$|\mathrm{VT}_n(a, b, T)| \ge 4^{n-1} / (2n)$, and
$2n - \log_2 |\mathrm{VT}_n(a, b, T)| \le 3 + \log_2 n$. -/
theorem exists_tenengoltsVTSynth_real_bound {n T : ℕ} (hn : 1 ≤ n) (hT : 5 * n ≤ 2 * T) :
    ∃ (a : ZMod n) (b : ZMod 4),
      IsIndelSynthesisCode n T (tenengoltsVTSynth n a b T) ∧
      (synthCodeSize n T : ℝ) / (4 * (n : ℝ)) ≤ ((tenengoltsVTSynthFinset n a b T).card : ℝ) ∧
      (4 : ℝ) ^ (n - 1) / (2 * (n : ℝ)) ≤ ((tenengoltsVTSynthFinset n a b T).card : ℝ) ∧
      codeRedundancy n (tenengoltsVTSynthFinset n a b T).card ≤ 3 + Real.logb 2 n := by
  obtain ⟨a, b, hvt⟩ := exists_tenengoltsVTSynth_card_ge hn T
  have hhalf := four_pow_le_two_mul_synthCodeSize hT
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one] at hvt hhalf
  have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
  rw [hpow] at hhalf
  have hmul : 4 * (m + 1) * (tenengoltsVTSynthFinset (m + 1) a b T).card =
      2 * (2 * (m + 1) * (tenengoltsVTSynthFinset (m + 1) a b T).card) := by ring
  have hcard :
      4 ^ ((m + 1) - 1) ≤ 2 * (m + 1) * (tenengoltsVTSynthFinset (m + 1) a b T).card := by
    simp only [Nat.add_sub_cancel]
    omega
  have hn4_pos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hreal_vt :
      (synthCodeSize (m + 1) T : ℝ) / (4 * ((m + 1 : ℕ) : ℝ)) ≤
        ((tenengoltsVTSynthFinset (m + 1) a b T).card : ℝ) := by
    rw [div_le_iff₀ hn4_pos]
    have hcast :
        (synthCodeSize (m + 1) T : ℝ) ≤
          4 * ((m + 1 : ℕ) : ℝ) * ((tenengoltsVTSynthFinset (m + 1) a b T).card : ℝ) := by
      exact_mod_cast hvt
    linarith
  have hn2_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hreal_cor :
      (4 : ℝ) ^ ((m + 1) - 1) / (2 * ((m + 1 : ℕ) : ℝ)) ≤
        ((tenengoltsVTSynthFinset (m + 1) a b T).card : ℝ) := by
    rw [div_le_iff₀ hn2_pos]
    have hcast :
        ((4 : ℝ) ^ ((m + 1) - 1)) ≤
          2 * ((m + 1 : ℕ) : ℝ) * ((tenengoltsVTSynthFinset (m + 1) a b T).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  exact ⟨a, b, isIndelSynthesisCode_tenengoltsVTSynth (m + 1) a b T, hreal_vt, hreal_cor,
    codeRedundancy_le_three_add_logb hn hcard⟩

/-- Corollary `\ref{cor:VTabT}` (extremal code-size bound): for every $n \ge 1$ and $5n \le 2T$
(i.e., $T \ge 2.5n$), $4^{n-1} \le 2n A(n, T, \mathcal{B})$ and
$4^{n-1} / (2n) \le A(n, T, \mathcal{B})$. -/
theorem cor_VTabT_maxIndelSynthCodeSize {n T : ℕ} (hn : 1 ≤ n) (hT : 5 * n ≤ 2 * T) :
    4 ^ (n - 1) ≤ 2 * n * maxIndelSynthCodeSize n T ∧
      (4 : ℝ) ^ (n - 1) / (2 * (n : ℝ)) ≤ (maxIndelSynthCodeSize n T : ℝ) := by
  obtain ⟨a, b, _, hcard, _⟩ := exists_tenengoltsVTSynth_card_and_redundancy hn hT
  have hnat : 4 ^ (n - 1) ≤ 2 * n * maxIndelSynthCodeSize n T :=
    hcard.trans
      (Nat.mul_le_mul_left (2 * n)
        (tenengoltsVTSynthFinset_card_le_maxIndelSynthCodeSize n a b T))
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hreal : (4 : ℝ) ^ (n - 1) / (2 * (n : ℝ)) ≤ (maxIndelSynthCodeSize n T : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hcast : ((4 : ℝ) ^ (n - 1)) ≤ 2 * (n : ℝ) * (maxIndelSynthCodeSize n T : ℝ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨hnat, hreal⟩

/-- Concrete non-degenerate joint witness for Corollary `\ref{cor:VTabT}`
(`exists_tenengoltsVTSynth_card_and_redundancy`) at `n = 2, T = 5` (where `5 * 2 ≤ 2 * 5` and
`5 ≤ 4 * 2`): there exist `a : ZMod 2` and `b : ZMod 4` such that `tenengoltsVTSynth 2 a b 5` is a
`(2, 5, \mathcal{B})`-synthesis code with nonempty code size
`1 ≤ (tenengoltsVTSynthFinset 2 a b 5).card` and redundancy
`codeRedundancy 2 (tenengoltsVTSynthFinset 2 a b 5).card ≤ 3 + Real.logb 2 2` (and `≤ 4`). -/
theorem exists_tenengoltsVTSynth_witness :
    ∃ (a : ZMod 2) (b : ZMod 4),
      IsIndelSynthesisCode 2 5 (tenengoltsVTSynth 2 a b 5) ∧
      (tenengoltsVTSynthFinset 2 a b 5).Nonempty ∧
      1 ≤ (tenengoltsVTSynthFinset 2 a b 5).card ∧
      codeRedundancy 2 (tenengoltsVTSynthFinset 2 a b 5).card ≤ 3 + Real.logb 2 2 ∧
      codeRedundancy 2 (tenengoltsVTSynthFinset 2 a b 5).card ≤ 4 := by
  obtain ⟨a, b, hcode, hcard, hred⟩ :=
    exists_tenengoltsVTSynth_card_and_redundancy (n := 2) (T := 5) (by decide) (by decide)
  have hcard_one : 1 ≤ (tenengoltsVTSynthFinset 2 a b 5).card := by
    omega
  have hne : (tenengoltsVTSynthFinset 2 a b 5).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hlog2 : (3 : ℝ) + Real.logb 2 ((2 : ℕ) : ℝ) = 4 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hred_eq : codeRedundancy 2 (tenengoltsVTSynthFinset 2 a b 5).card ≤ 3 + Real.logb 2 2 := by
    simpa using hred
  have hred_four : codeRedundancy 2 (tenengoltsVTSynthFinset 2 a b 5).card ≤ 4 := by
    linarith [hred_eq, hlog2]
  exact ⟨a, b, hcode, hne, hcard_one, hred_eq, hred_four⟩

end Papers.arxiv_2305_07274

