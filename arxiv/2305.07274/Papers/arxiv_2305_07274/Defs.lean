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

public import PaperLib.InformationTheory.Coding.Insdel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quaternary Synthesis Codes, Differential Words, and Single-Indel Encoders

This module defines the foundational carriers and invariants for quaternary synthesis codes over the
four-letter nucleotide alphabet $\Sigma = \{1, 2, 3, 4\}$ (represented canonically by `Fin 4` via
`symVal a = a.val + 1`):
1. Shifted modulo arithmetic `shiftMod4 : ℤ → Fin 4` mapping integers to residue classes in
   $\{1, 2, 3, 4\}$.
2. The alternating quaternary supersequence `altSeq T` (`12341234...` of length $T$), the
   differential word bijection `diffWordEquiv n : (Fin n → Fin 4) ≃ (Fin n → Fin 4)`, the $L_1$-norm
   `wordNorm x`, and the synthesis time `synthesisTime x` together with the exact identity
   `synthesisTime x = wordNorm (diffWord x)` and Example 1 ($\bx = 23144$).
3. Synthesis codes `IsSynthesisCode n T C`, single-indel error balls `indelBall x`, single-indel
   correcting codes `IsSingleIndelCorrecting n C` (bridged to `Set.IsInsdelCorrecting C 1`),
   $(n, T, \mathcal{B})$-synthesis codes `IsIndelSynthesisCode n T C`, largest $(n, T)$-synthesis
   codes `synthCodeSet n T` and their sizes `synthCodeSize n T`, maximum $(n, T, \mathcal{B})$-code
   sizes `maxIndelSynthCodeSize n T`, code redundancy, information rate, capacity `synthCapacity`,
   asymptotic rate `indelSynthAsymptoticRate`, and single-indel correcting synthesis-constrained
   encoders `IsSingleIndelSynthEncoder`.

## Main declarations

* `symVal`, `shiftMod4`: nucleotide value in $\{1, 2, 3, 4\}$ and shifted modulo-$4$ reduction.
* `altSym`, `altSeq`, `diffWord`, `invDiffWord`, `diffWordEquiv`, `wordNorm`, `synthesisTime`,
  `synthesisTime_eq_wordNorm_diffWord`: alternating supersequence, differential word bijection,
  and synthesis-time formula $S(\bx) = \|D(\bx)\|$.
* `IsSynthesisCode`, `indelBall`, `IsSingleIndelCorrecting`,
  `isSingleIndelCorrecting_iff_isInsdelCorrecting`, `IsIndelSynthesisCode`, `synthCodeSet`,
  `synthCodeSize`, `one_le_synthCodeSize_of_le`, `maxIndelSynthCodeSize`, `indelSynthCodeSize`,
  `card_le_maxIndelSynthCodeSize`, `exists_isIndelSynthesisCode_card_eq_maxIndelSynthCodeSize`,
  `maxIndelSynthCodeSize_le_synthCodeSize`, `codeRedundancy`, `infoRate`, `synthCapacity`,
  `indelSynthAsymptoticRate`, `indelSynthAsymptoticRate_le_synthCapacity`,
  `IsSingleIndelSynthEncoder`: synthesis-code predicates, extremal code sizes $A(n, T)$ and
  $A(n, T, \mathcal{B})$, capacity $C(\gamma)$, asymptotic rate $C(\gamma, \mathcal{B})$, and
  constrained encoder specification.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (`\label{sec:problem}`):
  * Preliminaries (lines 332–341): `symVal`, `shiftMod4`, `altSeq`, `diffWord`, `invDiffWord`,
    `diffWordEquiv`, `wordNorm`, `synthesisTime`, `synthesisTime_eq_wordNorm_diffWord`,
    `example_synthesisTime_23144`.
  * Code definitions (lines 344–353): `IsSynthesisCode`, `indelBall`, `IsSingleIndelCorrecting`,
    `IsIndelSynthesisCode`, `synthCodeSet`, `synthCodeSize`, `maxIndelSynthCodeSize`,
    `indelSynthCodeSize`, `codeRedundancy`, `infoRate`, `synthCapacity`,
    `indelSynthAsymptoticRate`.
  * Definition `\label{def:constrainedencoder}` (lines 367–374): `IsSingleIndelSynthEncoder`,
    `IsSingleIndelSynthEncoder.isIndelSynthesisCode`, `IsSingleIndelSynthEncoder.injective`.
-/

@[expose] public section

namespace Papers.arxiv_2305_07274

/-- One-step single-indel relation on lists: deleting one element, inserting one element, or
congruence under `cons`. -/
inductive SingleInsdelStep {α : Type*} : List α → List α → Prop
  | delete (a : α) (u : List α) : SingleInsdelStep (a :: u) u
  | insert (a : α) (u : List α) : SingleInsdelStep u (a :: u)
  | cons (b : α) {u v : List α} : SingleInsdelStep u v → SingleInsdelStep (b :: u) (b :: v)

/-- Multi-step indel relation `HasInsdelSeq u v k`: `v` is obtained from `u` by `k` single-indel
steps. -/
inductive HasInsdelSeq {α : Type*} : List α → List α → ℕ → Prop
  | refl (u : List α) : HasInsdelSeq u u 0
  | step {u v w : List α} {k : ℕ} :
      SingleInsdelStep u v → HasInsdelSeq v w k → HasInsdelSeq u w (k + 1)

theorem hasInsdelSeq_zero_iff {α : Type*} {u v : List α} :
    HasInsdelSeq u v 0 ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .refl _

theorem hasInsdelSeq_succ_iff {α : Type*} {u w : List α} {k : ℕ} :
    HasInsdelSeq u w (k + 1) ↔ ∃ v, SingleInsdelStep u v ∧ HasInsdelSeq v w k := by
  constructor
  · intro h
    cases h with
    | step h1 h2 => exact ⟨_, h1, h2⟩
  · rintro ⟨v, h1, h2⟩
    exact .step h1 h2

theorem SingleInsdelStep.symm {α : Type*} {u v : List α} (h : SingleInsdelStep u v) :
    SingleInsdelStep v u := by
  induction h with
  | delete a u => exact .insert a u
  | insert a u => exact .delete a u
  | cons b _ ih => exact .cons b ih

theorem HasInsdelSeq.trans {α : Type*} {u v w : List α} {k₁ k₂ : ℕ}
    (h₁ : HasInsdelSeq u v k₁) (h₂ : HasInsdelSeq v w k₂) :
    HasInsdelSeq u w (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step hstep _ ih =>
    rw [Nat.add_right_comm]
    exact .step hstep (ih h₂)

theorem HasInsdelSeq.symm {α : Type*} {u v : List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    HasInsdelSeq v u k := by
  induction h with
  | refl => exact .refl _
  | step hstep _ ih => exact ih.trans (.step hstep.symm (.refl _))

theorem SingleInsdelStep.length_sub_le {α : Type*} {u v : List α} (h : SingleInsdelStep u v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 := by
  induction h with
  | delete => simp; omega
  | insert => simp; omega
  | cons _ _ ih => simp; omega

theorem HasInsdelSeq.length_sub_le {α : Type*} {u v : List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    u.length ≤ v.length + k ∧ v.length ≤ u.length + k := by
  induction h with
  | refl => simp
  | step hstep _ ih =>
    have h1 := hstep.length_sub_le
    omega

theorem HasInsdelSeq.cons {α : Type*} (a : α) {u v : List α} {k : ℕ}
    (h : HasInsdelSeq u v k) : HasInsdelSeq (a :: u) (a :: v) k := by
  induction h with
  | refl => exact .refl _
  | step hstep _ ih => exact .step (.cons a hstep) ih

theorem HasInsdelSeq.of_sublist {α : Type*} {u v : List α} (h : List.Sublist u v) :
    HasInsdelSeq v u (v.length - u.length) := by
  induction h with
  | slnil => simp only [List.length_nil, tsub_self]; exact .refl _
  | @cons l₁ l₂ a h' ih =>
    have hle : l₁.length ≤ l₂.length := h'.length_le
    have hsub : (a :: l₂).length - l₁.length = (l₂.length - l₁.length) + 1 := by
      simp; omega
    rw [hsub]
    exact .step (.delete a l₂) ih
  | @cons_cons l₁ l₂ a _ ih =>
    simpa using ih.cons a

/-- Longest common subsequence length of two lists. -/
noncomputable def lcsLength {α : Type*} (u v : List α) : ℕ :=
  sSup {k : ℕ | ∃ w : List α, List.Sublist w u ∧ List.Sublist w v ∧ w.length = k}

theorem exists_sublist_length_eq_lcsLength {α : Type*} (u v : List α) :
    ∃ w : List α, List.Sublist w u ∧ List.Sublist w v ∧ w.length = lcsLength u v := by
  have hmem : lcsLength u v ∈
      {k : ℕ | ∃ w : List α, List.Sublist w u ∧ List.Sublist w v ∧ w.length = k} := by
    refine Nat.sSup_mem ⟨0, [], List.nil_sublist u, List.nil_sublist v, rfl⟩ ?_
    refine ⟨u.length, ?_⟩
    rintro k ⟨w, hw, _, rfl⟩
    exact hw.length_le
  exact hmem

theorem le_lcsLength_of_sublist {α : Type*} {u v w : List α}
    (hu : List.Sublist w u) (hv : List.Sublist w v) : w.length ≤ lcsLength u v := by
  refine le_csSup ?_ ⟨w, hu, hv, rfl⟩
  refine ⟨u.length, ?_⟩
  rintro k ⟨w', hw', _, rfl⟩
  exact hw'.length_le

private theorem sublist_step_back {α : Type*} {u₀ u w : List α}
    (hstep : SingleInsdelStep u₀ u) (hw : List.Sublist w u) :
    ∃ w₀ : List α, List.Sublist w₀ u₀ ∧ List.Sublist w₀ w ∧
      (u₀.length - w₀.length) + (w.length - w₀.length) ≤ (u.length - w.length) + 1 := by
  induction hstep generalizing w with
  | delete a u' =>
    have hle := hw.length_le
    refine ⟨w, .cons a hw, List.Sublist.refl w, ?_⟩
    simp; omega
  | insert a u' =>
    cases hw with
    | cons _ hw' =>
      have hle := hw'.length_le
      refine ⟨w, hw', List.Sublist.refl w, ?_⟩
      simp; omega
    | cons_cons _ hw' =>
      rename_i w'
      have hle := hw'.length_le
      refine ⟨w', hw', .cons a (List.Sublist.refl w'), ?_⟩
      simp
  | cons b h' ih =>
    cases hw with
    | cons _ hw' =>
      obtain ⟨w₀, hw₀u, hw₀w, hsum⟩ := ih hw'
      have hle := hw₀u.length_le
      have hle' := hw'.length_le
      refine ⟨w₀, .cons b hw₀u, hw₀w, ?_⟩
      simp; omega
    | cons_cons _ hw' =>
      rename_i w'
      obtain ⟨w₀, hw₀u, hw₀w, hsum⟩ := ih hw'
      have hle := hw₀u.length_le
      have hle' := hw'.length_le
      refine ⟨b :: w₀, .cons_cons b hw₀u, .cons_cons b hw₀w, ?_⟩
      simp; omega

theorem exists_sublist_of_hasInsdelSeq {α : Type*} {u v : List α} {k : ℕ}
    (h : HasInsdelSeq u v k) :
    ∃ w : List α, List.Sublist w u ∧ List.Sublist w v ∧
      (u.length - w.length) + (v.length - w.length) ≤ k := by
  induction h with
  | refl u => exact ⟨u, List.Sublist.refl u, List.Sublist.refl u, by simp⟩
  | step hstep _ ih =>
    obtain ⟨w, hwu, hwv, hsum⟩ := ih
    obtain ⟨w₀, hw₀u, hw₀w, hstep_sum⟩ := sublist_step_back hstep hwu
    have hle_w := hw₀w.length_le
    have hle_v := hwv.length_le
    refine ⟨w₀, hw₀u, hw₀w.trans hwv, ?_⟩
    omega

/-- A quaternary code `C ⊆ (Fin n → α)` is `t`-indel correcting if any two codewords sharing a
word within `t` indel steps are equal. -/
def IsInsdelCorrecting {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (t : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, ∀ y : List α, ∀ t₁ t₂ : ℕ, t₁ ≤ t → t₂ ≤ t →
    HasInsdelSeq (List.ofFn c) y t₁ → HasInsdelSeq (List.ofFn c') y t₂ → c = c'

theorem isInsdelCorrecting_iff_le {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (t : ℕ) :
    IsInsdelCorrecting C t ↔
      ∀ c ∈ C, ∀ c' ∈ C, ∀ y : List α, ∀ t₁ t₂ : ℕ, t₁ ≤ t → t₂ ≤ t →
        HasInsdelSeq (List.ofFn c) y t₁ → HasInsdelSeq (List.ofFn c') y t₂ → c = c' :=
  Iff.rfl

theorem isInsdelCorrecting_iff_lcsLength {n : ℕ} {α : Type*} (C : Set (Fin n → α)) (t : ℕ) :
    IsInsdelCorrecting C t ↔
      ∀ x ∈ C, ∀ x' ∈ C, x ≠ x' → lcsLength (List.ofFn x) (List.ofFn x') + t < n := by
  constructor
  · intro hC x hx x' hx' hne
    by_contra hge
    obtain ⟨w, hwx, hwx', hlen⟩ :=
      exists_sublist_length_eq_lcsLength (List.ofFn x) (List.ofFn x')
    have h1 := HasInsdelSeq.of_sublist hwx
    have h2 := HasInsdelSeq.of_sublist hwx'
    simp only [List.length_ofFn, hlen] at h1 h2
    exact hne (hC x hx x' hx' w (n - lcsLength (List.ofFn x) (List.ofFn x'))
      (n - lcsLength (List.ofFn x) (List.ofFn x')) (by omega) (by omega) h1 h2)
  · intro hC c hc c' hc' y t₁ t₂ ht₁ ht₂ h₁ h₂
    by_contra hne
    have hlt := hC c hc c' hc' hne
    have h12 := h₁.trans h₂.symm
    obtain ⟨w, hwc, hwc', hsum⟩ := exists_sublist_of_hasInsdelSeq h12
    have hlcs := le_lcsLength_of_sublist hwc hwc'
    have hlen1 := hwc.length_le
    simp only [List.length_ofFn] at hsum hlen1
    omega

/-! ### Shifted modulo 4 and nucleotide values -/

/-- The nucleotide value in $\{1, 2, 3, 4\}$ associated to a symbol `a : Fin 4`. -/
def symVal (a : Fin 4) : ℕ := a.val + 1

theorem symVal_def (a : Fin 4) : symVal a = a.val + 1 := rfl

@[simp]
theorem symVal_pos (a : Fin 4) : 1 ≤ symVal a := by
  simp [symVal]

@[simp]
theorem symVal_le_four (a : Fin 4) : symVal a ≤ 4 := by
  have := a.isLt
  simp only [symVal]
  omega

theorem symVal_injective : Function.Injective symVal := by
  intro a b h
  ext
  simp only [symVal] at h
  omega

@[simp]
theorem symVal_inj {a b : Fin 4} : symVal a = symVal b ↔ a = b :=
  symVal_injective.eq_iff

/-- Shifted modulo-$4$ reduction mapping an integer `z` to the symbol in `Fin 4` whose
`symVal` lies in $\{1, 2, 3, 4\}$ and is congruent to `z` modulo $4$. -/
def shiftMod4 (z : ℤ) : Fin 4 :=
  ⟨((z - 1) % 4).toNat, by
    have h0 : 0 ≤ (z - 1) % 4 := Int.emod_nonneg (z - 1) (by decide)
    have h4 : (z - 1) % 4 < 4 := Int.emod_lt_of_pos (z - 1) (by decide)
    omega⟩

theorem shiftMod4_val (z : ℤ) : (shiftMod4 z).val = ((z - 1) % 4).toNat := rfl

@[simp]
theorem shiftMod4_symVal (a : Fin 4) : shiftMod4 (symVal a : ℤ) = a := by
  ext
  rw [shiftMod4_val, symVal_def]
  have ha := a.isLt
  have hsub : ((a.val + 1 : ℕ) : ℤ) - 1 = (a.val : ℤ) := by push_cast; ring
  rw [hsub]
  have hmod : (a.val : ℤ) % 4 = (a.val : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  exact Int.toNat_natCast a.val

theorem symVal_shiftMod4_modEq (z : ℤ) : (symVal (shiftMod4 z) : ℤ) ≡ z [ZMOD 4] := by
  rw [Int.modEq_iff_dvd, symVal_def, shiftMod4_val]
  have h0 : 0 ≤ (z - 1) % 4 := Int.emod_nonneg (z - 1) (by decide)
  have hcast : (((z - 1) % 4).toNat : ℤ) = (z - 1) % 4 := Int.toNat_of_nonneg h0
  refine ⟨(z - 1) / 4, ?_⟩
  push_cast
  rw [hcast]
  have hdiv : 4 * ((z - 1) / 4) + (z - 1) % 4 = z - 1 := Int.mul_ediv_add_emod (z - 1) 4
  linarith [hdiv]

theorem shiftMod4_congr {z₁ z₂ : ℤ} (h : z₁ ≡ z₂ [ZMOD 4]) : shiftMod4 z₁ = shiftMod4 z₂ := by
  ext
  rw [shiftMod4_val, shiftMod4_val]
  have hsub : z₁ - 1 ≡ z₂ - 1 [ZMOD 4] := h.sub_right 1
  have heq : (z₁ - 1) % 4 = (z₂ - 1) % 4 := hsub
  rw [heq]

@[simp]
theorem shiftMod4_add_four (z : ℤ) : shiftMod4 (z + 4) = shiftMod4 z :=
  shiftMod4_congr (by rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩)

@[simp]
theorem shiftMod4_sub_four (z : ℤ) : shiftMod4 (z - 4) = shiftMod4 z :=
  shiftMod4_congr (by rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩)

theorem shiftMod4_symVal_add_shiftMod4 (a : Fin 4) (z : ℤ) :
    shiftMod4 ((symVal a : ℤ) + (symVal (shiftMod4 z) : ℤ)) =
      shiftMod4 ((symVal a : ℤ) + z) :=
  shiftMod4_congr (Int.ModEq.add_left _ (symVal_shiftMod4_modEq z))

theorem shiftMod4_symVal_shiftMod4_sub (a : Fin 4) (z : ℤ) :
    shiftMod4 ((symVal (shiftMod4 z) : ℤ) - (symVal a : ℤ)) =
      shiftMod4 (z - (symVal a : ℤ)) :=
  shiftMod4_congr (Int.ModEq.sub_right _ (symVal_shiftMod4_modEq z))

/-! ### Alternating supersequence, differential words, and synthesis time -/

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
  induction n with
  | zero =>
    simp [List.ofFn_succ, Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ (f := Fin.snoc f a), List.ofFn_succ (f := f), List.cons_append]
    simp only [List.cons.injEq]
    refine ⟨by simp [Fin.snoc], ?_⟩
    rw [← ih (fun i : Fin n ↦ f i.succ)]
    congr 1
    ext ⟨i, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · simp [Fin.snoc, hlt]
    · simp [Fin.snoc, heq]

/-- The `t`-th symbol (0-indexed) of the alternating quaternary supersequence `12341234...`. -/
def altSym (t : ℕ) : Fin 4 :=
  ⟨t % 4, Nat.mod_lt t (by decide)⟩

theorem altSym_val (t : ℕ) : (altSym t).val = t % 4 := rfl

@[simp]
theorem altSym_add_four (t : ℕ) : altSym (t + 4) = altSym t := by
  ext
  simp [altSym_val]

/-- The alternating quaternary supersequence $\mathbf{a}_T = 12341234\cdots$ of length $T$. -/
def altSeq (T : ℕ) : List (Fin 4) :=
  List.ofFn (fun i : Fin T ↦ altSym i.val)

theorem altSeq_def (T : ℕ) : altSeq T = List.ofFn (fun i : Fin T ↦ altSym i.val) := rfl

@[simp]
theorem altSeq_zero : altSeq 0 = [] := rfl

@[simp]
theorem length_altSeq (T : ℕ) : (altSeq T).length = T := by
  rw [altSeq_def, List.length_ofFn]

theorem altSeq_succ (T : ℕ) : altSeq (T + 1) = altSeq T ++ [altSym T] := by
  rw [altSeq_def, altSeq_def, ← list_ofFn_snoc]
  congr 1
  ext ⟨i, hi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · simp [Fin.snoc, hlt]
  · simp [Fin.snoc, heq]

theorem altSeq_mono {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) : List.Sublist (altSeq T₁) (altSeq T₂) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | @step m _ ih =>
    rw [altSeq_succ]
    exact ih.trans (List.sublist_append_left _ _)

private lemma altSeq_take (T k : ℕ) (hk : k ≤ T) : (altSeq T).take k = altSeq k := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    simp [altSeq]

/-- The differential word $D(\bx) = (x_1 \bmod 4, x_2 - x_1 \bmod 4, \dots, x_n - x_{n-1} \bmod 4)$
of a quaternary word $\bx \in \Sigma^n$. -/
def diffWord {n : ℕ} (x : Fin n → Fin 4) : Fin n → Fin 4
  | ⟨0, _⟩ => x ⟨0, by omega⟩
  | ⟨i + 1, hi⟩ =>
    shiftMod4 ((symVal (x ⟨i + 1, hi⟩) : ℤ) - (symVal (x ⟨i, by omega⟩) : ℤ))

@[simp]
theorem diffWord_zero {n : ℕ} (x : Fin (n + 1) → Fin 4) : diffWord x 0 = x 0 := rfl

@[simp]
theorem diffWord_succ {n : ℕ} (x : Fin (n + 1) → Fin 4) (i : Fin n) :
    diffWord x i.succ =
      shiftMod4 ((symVal (x i.succ) : ℤ) - (symVal (x i.castSucc) : ℤ)) := rfl

/-- The inverse differential word map $D^{-1} : \Sigma^n \to \Sigma^n$ reconstructing a quaternary
word from its step differences. -/
def invDiffWord {n : ℕ} (d : Fin n → Fin 4) : Fin n → Fin 4
  | ⟨0, _⟩ => d ⟨0, by omega⟩
  | ⟨i + 1, hi⟩ =>
    shiftMod4 ((symVal (invDiffWord d ⟨i, by omega⟩) : ℤ) + (symVal (d ⟨i + 1, hi⟩) : ℤ))

@[simp]
theorem invDiffWord_zero {n : ℕ} (d : Fin (n + 1) → Fin 4) : invDiffWord d 0 = d 0 := by
  unfold invDiffWord
  rfl

@[simp]
theorem invDiffWord_succ {n : ℕ} (d : Fin (n + 1) → Fin 4) (i : Fin n) :
    invDiffWord d i.succ =
      shiftMod4 ((symVal (invDiffWord d i.castSucc) : ℤ) + (symVal (d i.succ) : ℤ)) := by
  rcases i with ⟨i, hi⟩
  simp [invDiffWord]

@[simp]
theorem invDiffWord_diffWord {n : ℕ} (x : Fin n → Fin 4) : invDiffWord (diffWord x) = x := by
  ext ⟨i, hi⟩
  induction i with
  | zero =>
    unfold invDiffWord diffWord
    rfl
  | succ i ih =>
    have hprev : invDiffWord (diffWord x) ⟨i, by omega⟩ = x ⟨i, by omega⟩ :=
      Fin.ext (ih (by omega))
    simp only [invDiffWord, diffWord, hprev]
    rw [shiftMod4_symVal_add_shiftMod4]
    have hsub : (symVal (x ⟨i, by omega⟩) : ℤ) +
        ((symVal (x ⟨i + 1, hi⟩) : ℤ) - (symVal (x ⟨i, by omega⟩) : ℤ)) =
        (symVal (x ⟨i + 1, hi⟩) : ℤ) := by ring
    rw [hsub, shiftMod4_symVal]

@[simp]
theorem diffWord_invDiffWord {n : ℕ} (d : Fin n → Fin 4) : diffWord (invDiffWord d) = d := by
  ext ⟨i, hi⟩
  induction i with
  | zero =>
    unfold diffWord invDiffWord
    rfl
  | succ i ih =>
    simp only [diffWord, invDiffWord]
    rw [shiftMod4_symVal_shiftMod4_sub]
    have hsub : (symVal (invDiffWord d ⟨i, by omega⟩) : ℤ) +
        (symVal (d ⟨i + 1, hi⟩) : ℤ) - (symVal (invDiffWord d ⟨i, by omega⟩) : ℤ) =
        (symVal (d ⟨i + 1, hi⟩) : ℤ) := by ring
    rw [hsub, shiftMod4_symVal]

/-- The differential word map as an explicit equivalence `(Fin n → Fin 4) ≃ (Fin n → Fin 4)`. -/
def diffWordEquiv (n : ℕ) : (Fin n → Fin 4) ≃ (Fin n → Fin 4) where
  toFun := diffWord
  invFun := invDiffWord
  left_inv := invDiffWord_diffWord
  right_inv := diffWord_invDiffWord

@[simp]
theorem diffWordEquiv_apply (n : ℕ) (x : Fin n → Fin 4) : diffWordEquiv n x = diffWord x := rfl

@[simp]
theorem diffWordEquiv_symm_apply (n : ℕ) (d : Fin n → Fin 4) :
    (diffWordEquiv n).symm d = invDiffWord d := rfl

/-- The $L_1$-norm $\|\bx\| = \sum_{i=1}^n x_i$ of a quaternary word $\bx \in \Sigma^n$. -/
def wordNorm {n : ℕ} (x : Fin n → Fin 4) : ℕ :=
  ∑ i : Fin n, symVal (x i)

theorem wordNorm_def {n : ℕ} (x : Fin n → Fin 4) : wordNorm x = ∑ i : Fin n, symVal (x i) := rfl

@[simp]
theorem wordNorm_zero (x : Fin 0 → Fin 4) : wordNorm x = 0 := by
  simp [wordNorm_def]

theorem wordNorm_snoc {n : ℕ} (x : Fin n → Fin 4) (a : Fin 4) :
    wordNorm (Fin.snoc x a) = wordNorm x + symVal a := by
  simp [wordNorm_def, Fin.sum_univ_castSucc]

theorem diffWord_snoc_castSucc {n : ℕ} (x : Fin n → Fin 4) (a : Fin 4) (i : Fin n) :
    diffWord (Fin.snoc x a) i.castSucc = diffWord x i := by
  rcases i with ⟨_ | i, hi⟩
  · unfold diffWord
    simp only [Fin.castSucc_mk, Fin.snoc, hi, dite_true, Fin.castLT_mk, cast_eq]
  · unfold diffWord
    have hi' : i < n := Nat.lt_of_succ_lt hi
    simp only [Fin.castSucc_mk, Fin.snoc, hi, hi', dite_true, Fin.castLT_mk, cast_eq]

theorem diffWord_snoc_last {n : ℕ} (x : Fin (n + 1) → Fin 4) (a : Fin 4) :
    diffWord (Fin.snoc x a) (Fin.last (n + 1)) =
      shiftMod4 ((symVal a : ℤ) - (symVal (x (Fin.last n)) : ℤ)) := by
  unfold diffWord
  simp [Fin.snoc, Fin.last]

theorem wordNorm_diffWord_snoc {n : ℕ} (x : Fin (n + 1) → Fin 4) (a : Fin 4) :
    wordNorm (diffWord (Fin.snoc x a)) =
      wordNorm (diffWord x) +
        symVal (shiftMod4 ((symVal a : ℤ) - (symVal (x (Fin.last n)) : ℤ))) := by
  rw [wordNorm_def, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin (n + 1), symVal (diffWord (Fin.snoc x a) i.castSucc)) =
      wordNorm (diffWord x) := by
    rw [wordNorm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffWord_snoc_castSucc]
  rw [hcast, diffWord_snoc_last]

private lemma sublist_altSeq_succ_iff {l : List (Fin 4)} {a : Fin 4} {T : ℕ} :
    List.Sublist (l ++ [a]) (altSeq (T + 1)) ↔
      List.Sublist (l ++ [a]) (altSeq T) ∨ (List.Sublist l (altSeq T) ∧ altSym T = a) := by
  rw [altSeq_succ, List.sublist_append_iff]
  constructor
  · rintro ⟨u₁, u₂, heq, hu₁, hu₂⟩
    rcases List.sublist_singleton.mp hu₂ with rfl | rfl
    · simp only [List.append_nil] at heq
      subst heq
      exact Or.inl hu₁
    · have h2 := List.append_inj_right' heq rfl
      simp only [List.singleton_inj] at h2
      subst h2
      have h1 := List.append_cancel_right heq
      subst h1
      exact Or.inr ⟨hu₁, rfl⟩
  · rintro (h | ⟨hl, rfl⟩)
    · exact ⟨l ++ [a], [], by simp, h, List.nil_sublist _⟩
    · exact ⟨l, [altSym T], rfl, hl, List.Sublist.refl _⟩

private lemma mod_four_eq_of_sublist_altSeq {n T : ℕ} {x : Fin (n + 1) → Fin 4}
    (hsub : List.Sublist (List.ofFn x) (altSeq T))
    (hmin : ∀ T' < T, ¬ List.Sublist (List.ofFn x) (altSeq T')) :
    ∃ T₀ : ℕ, T = T₀ + 1 ∧ altSym T₀ = x (Fin.last n) := by
  cases T with
  | zero =>
    exfalso
    have hlen := hsub.length_le
    simp at hlen
  | succ T₀ =>
    refine ⟨T₀, rfl, ?_⟩
    have hofFn : List.ofFn x = List.ofFn (Fin.init x) ++ [x (Fin.last n)] := by
      rw [← list_ofFn_snoc, Fin.snoc_init_self]
    rw [hofFn, sublist_altSeq_succ_iff] at hsub
    rcases hsub with hprev | ⟨_, heq⟩
    · exfalso
      rw [← hofFn] at hprev
      exact hmin T₀ (Nat.lt_succ_self T₀) hprev
    · exact heq

private lemma symVal_shiftMod4_step (b a : Fin 4) :
    (b.val + 1 + symVal (shiftMod4 ((symVal a : ℤ) - (symVal b : ℤ))) - 1) % 4 = a.val ∧
      ∀ k : ℕ, 1 ≤ k → k < symVal (shiftMod4 ((symVal a : ℤ) - (symVal b : ℤ))) →
        (b.val + k) % 4 ≠ a.val := by
  fin_cases b <;> fin_cases a <;> decide

private lemma nat_sublist_altSeq_single (a : Fin 4) (T : ℕ) :
    List.Sublist [a] (altSeq T) ↔ symVal a ≤ T := by
  have hofFn : [a] = ([] : List (Fin 4)) ++ [a] := rfl
  rw [hofFn]
  induction T with
  | zero =>
    simp [symVal_def]
  | succ T ihT =>
    rw [sublist_altSeq_succ_iff]
    simp only [ihT, List.nil_sublist, true_and]
    have ha := a.isLt
    constructor
    · rintro (hle | hmod)
      · omega
      · have hval : T % 4 = a.val := by
          rw [← altSym_val]
          exact congrArg Fin.val hmod
        rw [symVal_def]
        omega
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (by omega)
      · right
        ext
        rw [altSym_val]
        rw [symVal_def] at heq
        omega

/-- A quaternary word $\bx \in \Sigma^n$ is a subsequence of the alternating supersequence
$\mathbf{a}_T$ if and only if $\|D(\bx)\| \le T$. -/
theorem ofFn_sublist_altSeq_iff {n T : ℕ} (x : Fin n → Fin 4) :
    List.Sublist (List.ofFn x) (altSeq T) ↔ wordNorm (diffWord x) ≤ T := by
  induction n generalizing T with
  | zero =>
    simp
  | succ n ih =>
    cases n with
    | zero =>
      have hnorm : wordNorm (diffWord x) = symVal (x 0) := by
        simp [wordNorm_def]
      have hofFn : List.ofFn x = [x 0] := by
        simp [List.ofFn_succ]
      rw [hnorm, hofFn, nat_sublist_altSeq_single]
    | succ n =>
      let x' : Fin (n + 1) → Fin 4 := Fin.init x
      let a : Fin 4 := x (Fin.last (n + 1))
      have hx_eq : x = Fin.snoc x' a := (Fin.snoc_init_self x).symm
      have hofFn : List.ofFn x = List.ofFn x' ++ [a] := by
        rw [hx_eq, list_ofFn_snoc]
      let T₀ := wordNorm (diffWord x')
      let step := symVal (shiftMod4 ((symVal a : ℤ) - (symVal (x' (Fin.last n)) : ℤ)))
      have hnorm : wordNorm (diffWord x) = T₀ + step := by
        rw [hx_eq, wordNorm_diffWord_snoc]
      rw [hnorm]
      have hx'_mem : List.Sublist (List.ofFn x') (altSeq T₀) := (ih x').mpr le_rfl
      have hx'_min : ∀ T' < T₀, ¬ List.Sublist (List.ofFn x') (altSeq T') := by
        intro T' hlt hsub
        have := (ih x').mp hsub
        omega
      obtain ⟨t₀, ht₀_eq, halt_t₀⟩ := mod_four_eq_of_sublist_altSeq hx'_mem hx'_min
      obtain ⟨hstep_mod, hstep_min⟩ := symVal_shiftMod4_step (x' (Fin.last n)) a
      have halt_val : t₀ % 4 = (x' (Fin.last n)).val := by
        rw [← altSym_val]
        exact congrArg Fin.val halt_t₀
      have hstep_pos : 1 ≤ step := symVal_pos _
      dsimp only [T₀] at ht₀_eq hx'_min
      rw [hofFn]
      constructor
      · intro hsub
        by_contra hlt
        rw [not_le] at hlt
        have hsub' : List.Sublist (List.ofFn x' ++ [a]) (altSeq (t₀ + step)) :=
          hsub.trans (altSeq_mono (by omega))
        rw [List.append_sublist_iff] at hsub'
        rcases hsub' with ⟨u₁, u₂, heq, hu₁, hu₂⟩
        have hlen := congrArg List.length heq
        simp only [length_altSeq, List.length_append] at hlen
        have hu₁_eq : u₁ = altSeq u₁.length := by
          have htake := congrArg (List.take u₁.length) heq
          rw [List.take_left, altSeq_take _ _ (by omega)] at htake
          exact htake.symm
        rw [hu₁_eq] at hu₁
        have ht₀_lt : t₀ + 1 ≤ u₁.length := by
          by_contra hlt2
          exact hx'_min u₁.length (by omega) hu₁
        have ha_mem : a ∈ u₂ := hu₂.mem (by simp)
        rw [List.mem_iff_getElem] at ha_mem
        rcases ha_mem with ⟨j, hj_lt, hj_eq⟩
        have hj_bound1 : u₁.length + j < (altSeq (t₀ + step)).length := by
          rw [length_altSeq]
          omega
        have hj_bound2 : u₁.length + j < (u₁ ++ u₂).length := by
          rw [List.length_append]
          omega
        have hj_get : (altSeq (t₀ + step))[u₁.length + j]'hj_bound1 = a := by
          have h1 : (u₁ ++ u₂)[u₁.length + j]'hj_bound2 = u₂[j] := by
            rw [List.getElem_append_right (Nat.le_add_right u₁.length j)]
            simp
          simp [heq, hj_eq]
        have hsym_eq : altSym (u₁.length + j) = a := by
          simpa [altSeq] using hj_get
        have hlen := congrArg List.length heq
        simp only [length_altSeq, List.length_append] at hlen
        have hk1 : 1 ≤ u₁.length + j - t₀ := by omega
        have hk2 : u₁.length + j - t₀ < step := by omega
        have heq_idx : t₀ + (u₁.length + j - t₀) = u₁.length + j := by omega
        rw [← heq_idx] at hsym_eq
        have hval : (t₀ + (u₁.length + j - t₀)) % 4 = a.val := by
          rw [← altSym_val]
          exact congrArg Fin.val hsym_eq
        rw [Nat.add_mod, halt_val] at hval
        have hmod3 : ((x' (Fin.last n)).val + (u₁.length + j - t₀) % 4) % 4 =
            ((x' (Fin.last n)).val + (u₁.length + j - t₀)) % 4 := by omega
        rw [hmod3] at hval
        exact hstep_min (u₁.length + j - t₀) hk1 hk2 hval
      · intro hle
        refine List.Sublist.trans ?_ (altSeq_mono hle)
        have heq_t : T₀ + step = (T₀ + step - 1) + 1 := by omega
        rw [heq_t, sublist_altSeq_succ_iff]
        right
        refine ⟨hx'_mem.trans (altSeq_mono (by omega)), ?_⟩
        ext
        rw [altSym_val]
        have heq_s : T₀ + step - 1 = t₀ + step := by
          dsimp only [T₀]
          omega
        rw [heq_s, Nat.add_mod, halt_val]
        have hmod3 : ((x' (Fin.last n)).val + step % 4) % 4 =
            ((x' (Fin.last n)).val + step) % 4 := by omega
        rw [hmod3]
        have hadd2 : (x' (Fin.last n)).val + step =
            (x' (Fin.last n)).val + 1 + step - 1 := by omega
        rw [hadd2]
        exact hstep_mod

/-- The synthesis time $S(\bx)$ of a quaternary word $\bx \in \Sigma^n$: the smallest
$T \in \mathbb{N}$ such that $\bx$ is a subsequence of the alternating quaternary
supersequence $\mathbf{a}_T$. -/
noncomputable def synthesisTime {n : ℕ} (x : Fin n → Fin 4) : ℕ :=
  Nat.find (⟨wordNorm (diffWord x), (ofFn_sublist_altSeq_iff x).mpr le_rfl⟩ :
    ∃ T : ℕ, List.Sublist (List.ofFn x) (altSeq T))

/-- Fundamental identity $S(\bx) = \|D(\bx)\|$ relating synthesis time to the $L_1$-norm of the
differential word. -/
theorem synthesisTime_eq_wordNorm_diffWord {n : ℕ} (x : Fin n → Fin 4) :
    synthesisTime x = wordNorm (diffWord x) := by
  classical
  have hex : ∃ T : ℕ, List.Sublist (List.ofFn x) (altSeq T) :=
    ⟨wordNorm (diffWord x), (ofFn_sublist_altSeq_iff x).mpr le_rfl⟩
  refine le_antisymm ?_ ?_
  · exact Nat.find_min' hex ((ofFn_sublist_altSeq_iff x).mpr le_rfl)
  · exact (ofFn_sublist_altSeq_iff x).mp (Nat.find_spec hex)

theorem ofFn_sublist_altSeq_iff_synthesisTime {n T : ℕ} (x : Fin n → Fin 4) :
    List.Sublist (List.ofFn x) (altSeq T) ↔ synthesisTime x ≤ T := by
  rw [ofFn_sublist_altSeq_iff, synthesisTime_eq_wordNorm_diffWord]

@[simp]
theorem synthesisTime_zero (x : Fin 0 → Fin 4) : synthesisTime x = 0 := by
  rw [synthesisTime_eq_wordNorm_diffWord, wordNorm_zero]

theorem synthesisTime_le_four_mul {n : ℕ} (x : Fin n → Fin 4) : synthesisTime x ≤ 4 * n := by
  rw [synthesisTime_eq_wordNorm_diffWord, wordNorm_def]
  calc ∑ i : Fin n, symVal (diffWord x i)
    _ ≤ ∑ _ : Fin n, 4 := Finset.sum_le_sum fun i _ ↦ symVal_le_four _
    _ = 4 * n := by simp [Nat.mul_comm]

theorem length_le_synthesisTime {n : ℕ} (x : Fin n → Fin 4) : n ≤ synthesisTime x := by
  rw [synthesisTime_eq_wordNorm_diffWord, wordNorm_def]
  calc n = ∑ _ : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, symVal (diffWord x i) := Finset.sum_le_sum fun i _ ↦ symVal_pos _

/-- Concrete verification of Example 1: for $\bx = 23144$, $D(\bx) = 21234$ and $S(\bx) = 12$. -/
theorem example_synthesisTime_23144 :
    let x : Fin 5 → Fin 4 := ![1, 2, 0, 3, 3]
    diffWord x = ![1, 0, 1, 2, 3] ∧ synthesisTime x = 12 := by
  intro x
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> decide
  · rw [synthesisTime_eq_wordNorm_diffWord]
    decide

/-! ### Synthesis codes, single-indel balls, extremal sizes, and encoders -/

/-- A quaternary code $\cC \subseteq \Sigma^n$ is an $(n, T)$-synthesis code if every codeword has
synthesis time at most $T$. -/
def IsSynthesisCode (n T : ℕ) (C : Set (Fin n → Fin 4)) : Prop :=
  ∀ x ∈ C, synthesisTime x ≤ T

theorem isSynthesisCode_def (n T : ℕ) (C : Set (Fin n → Fin 4)) :
    IsSynthesisCode n T C ↔ ∀ x ∈ C, synthesisTime x ≤ T := Iff.rfl

/-- The single-indel error ball $\mathcal{B}(\bx) \subseteq \Sigma^{n*}$ of words obtainable from
$\bx$ by at most one deletion or at most one insertion. -/
def indelBall {n : ℕ} (x : Fin n → Fin 4) : Set (List (Fin 4)) :=
  {y : List (Fin 4) | ∃ k ≤ 1, HasInsdelSeq (List.ofFn x) y k}

theorem mem_indelBall_iff {n : ℕ} (x : Fin n → Fin 4) (y : List (Fin 4)) :
    y ∈ indelBall x ↔ ∃ k ≤ 1, HasInsdelSeq (List.ofFn x) y k := Iff.rfl

theorem ofFn_mem_indelBall {n : ℕ} (x : Fin n → Fin 4) : List.ofFn x ∈ indelBall x :=
  ⟨0, Nat.zero_le 1, HasInsdelSeq.refl _⟩

theorem mem_indelBall_length_bounds {n : ℕ} {x : Fin n → Fin 4} {y : List (Fin 4)}
    (hy : y ∈ indelBall x) : n ≤ y.length + 1 ∧ y.length ≤ n + 1 := by
  rcases hy with ⟨k, hk, hseq⟩
  have hlen := hseq.length_sub_le
  simp only [List.length_ofFn] at hlen
  omega

/-- A quaternary code $\cC \subseteq \Sigma^n$ is single-indel correcting if distinct codewords
have disjoint single-indel error balls. -/
def IsSingleIndelCorrecting (n : ℕ) (C : Set (Fin n → Fin 4)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (indelBall x) (indelBall y)

/-- Equivalence between disjoint single-indel error balls and `IsInsdelCorrecting C 1`. -/
theorem isSingleIndelCorrecting_iff_isInsdelCorrecting (n : ℕ) (C : Set (Fin n → Fin 4)) :
    IsSingleIndelCorrecting n C ↔ IsInsdelCorrecting C 1 := by
  rw [isInsdelCorrecting_iff_le]
  constructor
  · intro hC c hc c' hc' y t₁ t₂ ht₁ ht₂ h₁ h₂
    by_contra hne
    exact Set.disjoint_left.mp (hC c hc c' hc' hne) ⟨t₁, ht₁, h₁⟩ ⟨t₂, ht₂, h₂⟩
  · intro hC x hx y hy hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, h₁⟩ ⟨t₂, ht₂, h₂⟩
    exact hne (hC x hx y hy z t₁ t₂ ht₁ ht₂ h₁ h₂)

/-- A quaternary code $\cC \subseteq \Sigma^n$ is an $(n, T, \mathcal{B})$-synthesis code if it is
an $(n, T)$-synthesis code and single-indel correcting. -/
def IsIndelSynthesisCode (n T : ℕ) (C : Set (Fin n → Fin 4)) : Prop :=
  IsSynthesisCode n T C ∧ IsSingleIndelCorrecting n C

/-- The largest $(n, T)$-synthesis code $W(n, T) = \{\bx \in \Sigma^n \mid S(\bx) \le T\}$ as a
finite set. -/
def synthCodeSet (n T : ℕ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter (fun x ↦ wordNorm (diffWord x) ≤ T)

theorem mem_synthCodeSet_iff {n T : ℕ} {x : Fin n → Fin 4} :
    x ∈ synthCodeSet n T ↔ synthesisTime x ≤ T := by
  simp [synthCodeSet, synthesisTime_eq_wordNorm_diffWord]

/-- The size $A(n, T) = |W(n, T)|$ of the largest $(n, T)$-synthesis code. -/
def synthCodeSize (n T : ℕ) : ℕ :=
  (synthCodeSet n T).card

theorem synthCodeSize_def (n T : ℕ) : synthCodeSize n T = (synthCodeSet n T).card := rfl

/-- Whenever `k ≤ B`, the alternating prefix `fun i : Fin k ↦ altSym i.val` has synthesis time
`k ≤ B`, so $W(k, B)$ is nonempty (`1 ≤ synthCodeSize k B`). -/
theorem one_le_synthCodeSize_of_le {k B : ℕ} (hkB : k ≤ B) : 1 ≤ synthCodeSize k B := by
  let x : Fin k → Fin 4 := fun i ↦ altSym i.val
  have hsub : List.Sublist (List.ofFn x) (altSeq B) := by
    rw [← altSeq_def k]
    exact altSeq_mono hkB
  have hmem : x ∈ synthCodeSet k B :=
    mem_synthCodeSet_iff.mpr ((ofFn_sublist_altSeq_iff_synthesisTime x).mp hsub)
  exact Finset.card_pos.mpr ⟨x, hmem⟩

private theorem card_le_synthCodeSize_of_isIndelSynthesisCode {n T : ℕ}
    {C : Finset (Fin n → Fin 4)} (hC : IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4))) :
    C.card ≤ synthCodeSize n T := by
  rw [synthCodeSize_def]
  apply Finset.card_le_card
  intro x hx
  rw [mem_synthCodeSet_iff]
  exact hC.1 x hx

/-- The maximum size $A(n, T, \mathcal{B})$ of an $(n, T, \mathcal{B})$-synthesis code. -/
noncomputable def maxIndelSynthCodeSize (n T : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (Fin n → Fin 4),
    IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4)) ∧ C.card = k}

private theorem indelSynthCodeCardSet_nonempty (n T : ℕ) :
    {k : ℕ | ∃ C : Finset (Fin n → Fin 4),
      IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4)) ∧ C.card = k}.Nonempty := by
  refine ⟨0, ∅, ⟨?_, ?_⟩, Finset.card_empty⟩
  · intro x hx
    simp at hx
  · intro x hx
    simp at hx

private theorem indelSynthCodeCardSet_bddAbove (n T : ℕ) :
    BddAbove {k : ℕ | ∃ C : Finset (Fin n → Fin 4),
      IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4)) ∧ C.card = k} := by
  refine ⟨synthCodeSize n T, ?_⟩
  rintro k ⟨C, hC, rfl⟩
  exact card_le_synthCodeSize_of_isIndelSynthesisCode hC

theorem card_le_maxIndelSynthCodeSize {n T : ℕ} {C : Finset (Fin n → Fin 4)}
    (hC : IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4))) :
    C.card ≤ maxIndelSynthCodeSize n T :=
  le_csSup (indelSynthCodeCardSet_bddAbove n T) ⟨C, hC, rfl⟩

theorem exists_isIndelSynthesisCode_card_eq_maxIndelSynthCodeSize (n T : ℕ) :
    ∃ C : Finset (Fin n → Fin 4),
      IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4)) ∧
      C.card = maxIndelSynthCodeSize n T :=
  Nat.sSup_mem (indelSynthCodeCardSet_nonempty n T) (indelSynthCodeCardSet_bddAbove n T)

theorem maxIndelSynthCodeSize_le_synthCodeSize (n T : ℕ) :
    maxIndelSynthCodeSize n T ≤ synthCodeSize n T := by
  rcases exists_isIndelSynthesisCode_card_eq_maxIndelSynthCodeSize n T with ⟨C, hC, hcard⟩
  rw [← hcard]
  exact card_le_synthCodeSize_of_isIndelSynthesisCode hC

/-- Canonical alias $A(n, T, \mathcal{B})$ (`indelSynthCodeSize`) for the maximum size of an
$(n, T, \mathcal{B})$-synthesis code (`Deletion_Correcting_Codes_arxiv.tex:348`). -/
noncomputable abbrev indelSynthCodeSize (n T : ℕ) : ℕ :=
  maxIndelSynthCodeSize n T

theorem indelSynthCodeSize_eq_maxIndelSynthCodeSize (n T : ℕ) :
    indelSynthCodeSize n T = maxIndelSynthCodeSize n T :=
  rfl

theorem card_le_indelSynthCodeSize {n T : ℕ} {C : Finset (Fin n → Fin 4)}
    (hC : IsIndelSynthesisCode n T (C : Set (Fin n → Fin 4))) :
    C.card ≤ indelSynthCodeSize n T :=
  card_le_maxIndelSynthCodeSize hC

theorem indelSynthCodeSize_le_synthCodeSize (n T : ℕ) :
    indelSynthCodeSize n T ≤ synthCodeSize n T :=
  maxIndelSynthCodeSize_le_synthCodeSize n T

/-- The redundancy $2n - \log_2 |\cC|$ (in bits) of a finite quaternary code of length $n$. -/
noncomputable def codeRedundancy (n cardC : ℕ) : ℝ :=
  2 * (n : ℝ) - Real.logb 2 (cardC : ℝ)

/-- The information rate $\frac{\log_2 |\cC|}{T}$ (bits per synthesis cycle) of a code of size
`cardC` with synthesis time $T$. -/
noncomputable def infoRate (cardC T : ℕ) : ℝ :=
  Real.logb 2 (cardC : ℝ) / (T : ℝ)

/-- The capacity $C(\gamma) = \limsup_{n \to \infty} \frac{\log_2 A(n, \lfloor \gamma n \rfloor)}
{\gamma n}$ (bits per synthesis cycle) of $(n, \lfloor \gamma n \rfloor)$-synthesis codes. -/
noncomputable def synthCapacity (γ : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb 2 (synthCodeSize n ⌊γ * (n : ℝ)⌋₊ : ℝ) / (γ * (n : ℝ)))
    Filter.atTop

/-- The asymptotic rate $C(\gamma, \mathcal{B}) = \limsup_{n \to \infty}
\frac{\log_2 A(n, \lfloor \gamma n \rfloor, \mathcal{B})}{\gamma n}$ (bits per synthesis cycle)
of $(n, \lfloor \gamma n \rfloor, \mathcal{B})$-synthesis codes. -/
noncomputable def indelSynthAsymptoticRate (γ : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.logb 2 (maxIndelSynthCodeSize n ⌊γ * (n : ℝ)⌋₊ : ℝ) / (γ * (n : ℝ)))
    Filter.atTop

private theorem logb_two_natCast_nonneg (k : ℕ) : 0 ≤ Real.logb 2 (k : ℝ) := by
  rcases k with _ | k
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos k)

private theorem logb_two_natCast_mono {a b : ℕ} (hab : a ≤ b) :
    Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) := by
  rcases a with _ | a
  · simpa using logb_two_natCast_nonneg b
  · exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hab)

theorem indelSynthAsymptoticRate_le_synthCapacity {γ : ℝ} (hγ : 0 < γ) :
    indelSynthAsymptoticRate γ ≤ synthCapacity γ := by
  refine Filter.limsup_le_limsup ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    exact div_le_div_of_nonneg_right
      (logb_two_natCast_mono (maxIndelSynthCodeSize_le_synthCodeSize n ⌊γ * (n : ℝ)⌋₊))
      (mul_nonneg hγ.le (Nat.cast_nonneg n))
  · refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦ ?_
    exact div_nonneg (logb_two_natCast_nonneg _) (mul_nonneg hγ.le (Nat.cast_nonneg n))
  · refine Filter.isBoundedUnder_of_eventually_le (a := 2 / γ) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hcard : synthCodeSize n ⌊γ * (n : ℝ)⌋₊ ≤ 4 ^ n := by
      calc synthCodeSize n ⌊γ * (n : ℝ)⌋₊
          = (synthCodeSet n ⌊γ * (n : ℝ)⌋₊).card := rfl
        _ ≤ Fintype.card (Fin n → Fin 4) := Finset.card_le_univ _
        _ = 4 ^ n := by simp
    have hlog : Real.logb 2 (synthCodeSize n ⌊γ * (n : ℝ)⌋₊ : ℝ) ≤ 2 * (n : ℝ) := by
      calc Real.logb 2 (synthCodeSize n ⌊γ * (n : ℝ)⌋₊ : ℝ)
          ≤ Real.logb 2 ((4 ^ n : ℕ) : ℝ) := logb_two_natCast_mono hcard
        _ = Real.logb 2 ((2 : ℝ) ^ (2 * n)) := by
            congr 1
            push_cast
            rw [pow_mul]
            norm_num
        _ = ((2 * n : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 (2 * n)
        _ = 2 * (n : ℝ) := by
            rw [Real.logb_self_eq_one (by norm_num)]
            push_cast
            ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    calc Real.logb 2 (synthCodeSize n ⌊γ * (n : ℝ)⌋₊ : ℝ) / (γ * (n : ℝ))
        ≤ (2 * (n : ℝ)) / (γ * (n : ℝ)) :=
          div_le_div_of_nonneg_right hlog (mul_nonneg hγ.le hn_pos.le)
      _ = 2 / γ := mul_div_mul_right 2 γ hn_pos.ne'

/-- Definition `\ref{def:constrainedencoder}`: `enc : (Fin m → ZMod 2) → (Fin n → Fin 4)` is a
single-indel correcting synthesis-constrained encoder for parameters `(n, T)` if there exists a
decoder `dec : List (Fin 4) → (Fin m → ZMod 2)` correcting every single indel and every output
word has synthesis time at most `T`. -/
def IsSingleIndelSynthEncoder (m n T : ℕ) (enc : (Fin m → ZMod 2) → (Fin n → Fin 4)) : Prop :=
  (∃ dec : List (Fin 4) → (Fin m → ZMod 2),
    ∀ x : Fin m → ZMod 2, ∀ y ∈ indelBall (enc x), dec y = x) ∧
  (∀ x : Fin m → ZMod 2, synthesisTime (enc x) ≤ T)

theorem IsSingleIndelSynthEncoder.isIndelSynthesisCode {m n T : ℕ}
    {enc : (Fin m → ZMod 2) → (Fin n → Fin 4)}
    (henc : IsSingleIndelSynthEncoder m n T enc) :
    IsIndelSynthesisCode n T (Set.range enc) := by
  rcases henc with ⟨⟨dec, hdec⟩, htime⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact htime x
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    congr 1
    exact (hdec x₁ y hy₁).symm.trans (hdec x₂ y hy₂)

theorem IsSingleIndelSynthEncoder.injective {m n T : ℕ}
    {enc : (Fin m → ZMod 2) → (Fin n → Fin 4)}
    (henc : IsSingleIndelSynthEncoder m n T enc) :
    Function.Injective enc := by
  rcases henc with ⟨⟨dec, hdec⟩, _⟩
  intro x₁ x₂ heq
  have h1 := hdec x₁ (List.ofFn (enc x₁)) (ofFn_mem_indelBall _)
  have h2 := hdec x₂ (List.ofFn (enc x₂)) (ofFn_mem_indelBall _)
  rw [heq] at h1
  exact h1.symm.trans h2

end Papers.arxiv_2305_07274
