module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Optimal Synthesis of Linear Reversible Circuits (`arXiv:2302.06074`, Lemma 2)

This module gives a self-contained proof under standard Lean axioms of the Patel–Markov–Hayes
(2008) synthesis theorem cited as Lemma 2 (`\label{thorem:res}`, `main.tex:187-189`) in
Xian Wu and Lvzhou Li, *Asymptotically Optimal Synthesis of Reversible Circuits*
(`arXiv:2302.06074`).

Every invertible `n × n` matrix over `ZMod 2` (equivalently every `n`-bit linear reversible
function) is synthesized using only `CNOT` gates with gate count `O(n^2 / log n)` via
section-based Gaussian elimination (the Four Russians method).

## Main results

* `Papers.arxiv_2302_06074.cnot_synthesis_gl_explicit`: explicit CNOT gate bound
  `2 * ((n + m - 1) / m) * (n + m * 2 ^ m)` for any block width `m ≥ 1` and
  `R : GL (Fin n) (ZMod 2)`.
* `Papers.arxiv_2302_06074.patel_markov_hayes_gl`: `O(n^2 / log n)` CNOT synthesis for all
  `n ≥ 2` and all `R : GL (Fin n) (ZMod 2)`.
* `Papers.arxiv_2302_06074.linear_reversible_synthesis`: Lemma 2,
  `O(n^2 / log n)` CNOT synthesis for any `n`-bit linear reversible function (`n ≥ 2`).
-/

public section

namespace Papers.arxiv_2302_06074

open Cslib.Quantum Matrix

/-! ### Elementary row-addition operations over `ZMod 2` -/

private structure CnotOp (n : ℕ) where
  ctrl : Fin n
  target : Fin n
  ne : ctrl ≠ target

private def rowAddMat {n : ℕ} (c t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = t ∧ j = c then 1 else 0)

private lemma rowAddMat_apply {n : ℕ} (c t i j : Fin n) :
    rowAddMat c t i j = (if i = j then 1 else 0) + (if i = t ∧ j = c then 1 else 0) := rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  calc a + a = (2 : ZMod 2) * a := by ring
    _ = 0 * a := by rw [h]
    _ = 0 := zero_mul a

private lemma zmod2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

private lemma rowAddMat_mul_self {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    rowAddMat c t * rowAddMat c t = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [rowAddMat_apply, add_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, (if i = k then (1 : ZMod 2) else 0) * (if k = j then 1 else 0) =
      if i = j then 1 else 0 := by
    simp
  have h2 : ∑ k : Fin n, (if i = k then (1 : ZMod 2) else 0) * (if k = t ∧ j = c then 1 else 0) =
      if i = t ∧ j = c then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h3 : ∑ k : Fin n, (if i = t ∧ k = c then (1 : ZMod 2) else 0) * (if k = j then 1 else 0) =
      if i = t ∧ j = c then 1 else 0 := by
    rw [Finset.sum_eq_single c]
    · by_cases hit : i = t <;> by_cases hcj : c = j
      · subst hit; subst hcj; simp
      · have hne : j ≠ c := Ne.symm hcj
        simp [hit, hcj, hne]
      · simp [hit]
      · simp [hit]
    · intro k _ hkc
      simp [hkc]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  have h4 : ∑ k : Fin n, (if i = t ∧ k = c then (1 : ZMod 2) else 0) *
      (if k = t ∧ j = c then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkc : k = c
    · subst hkc
      simp [h]
    · simp [hkc]
  rw [h1, h2, h3, h4, add_zero, add_assoc, zmod2_add_self, add_zero]

private def rowAddGL {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  ⟨rowAddMat c t, rowAddMat c t, rowAddMat_mul_self c t h, rowAddMat_mul_self c t h⟩

private lemma rowAddGL_mul_self {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    rowAddGL c t h * rowAddGL c t h = 1 := by
  ext i j
  exact congrFun (congrFun (rowAddMat_mul_self c t h) i) j

private lemma rowAddGL_mul_apply {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (i j : Fin n) :
    (rowAddGL c t h * A).val i j =
      if i = t then A.val t j + A.val c j else A.val i j := by
  change (rowAddMat c t * A.val) i j = _
  rw [Matrix.mul_apply]
  simp only [rowAddMat_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, (if i = k then (1 : ZMod 2) else 0) * A.val k j = A.val i j := by
    simp
  have h2 : ∑ k : Fin n, (if i = t ∧ k = c then (1 : ZMod 2) else 0) * A.val k j =
      if i = t then A.val c j else 0 := by
    by_cases hit : i = t
    · subst hit; simp
    · simp [hit]
  rw [h1, h2]
  by_cases hit : i = t
  · subst hit; simp
  · simp [hit]

private lemma permOfGL_rowAddGL {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    permOfGL (rowAddGL c t h) = cnotPerm c t h := by
  ext x i
  have hx : bitVecEquiv n (permOfGL (rowAddGL c t h) x) =
      bitVecEquiv n (cnotPerm c t h x) := by
    rw [bitVecEquiv_permOfGL]
    ext j
    change (rowAddMat c t *ᵥ bitVecEquiv n x) j = _
    rw [Matrix.mulVec, dotProduct]
    simp only [rowAddMat_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, (if j = k then (1 : ZMod 2) else 0) * bitVecEquiv n x k =
        bitVecEquiv n x j := by
      simp
    have h2 : ∑ k : Fin n, (if j = t ∧ k = c then (1 : ZMod 2) else 0) * bitVecEquiv n x k =
        if j = t then bitVecEquiv n x c else 0 := by
      by_cases hjt : j = t
      · subst hjt; simp
      · simp [hjt]
    rw [h1, h2, cnotPerm_apply, bitVecEquiv_apply, bitVecEquiv_apply, bitVecEquiv_apply]
    by_cases hjt : j = t
    · subst hjt
      simp only [↓reduceIte, Function.update_self]
      exact (boolEquivZMod2_xor (x j) (x c)).symm
    · simp [hjt]
  exact congrFun ((bitVecEquiv n).injective hx) i

private def applyOps {n : ℕ} :
    List (CnotOp n) → Matrix.GeneralLinearGroup (Fin n) (ZMod 2) →
      Matrix.GeneralLinearGroup (Fin n) (ZMod 2)
  | [], A => A
  | op :: rest, A => applyOps rest (rowAddGL op.ctrl op.target op.ne * A)

private lemma applyOps_append {n : ℕ} (ops₁ ops₂ : List (CnotOp n))
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    applyOps (ops₁ ++ ops₂) A = applyOps ops₂ (applyOps ops₁ A) := by
  induction ops₁ generalizing A with
  | nil => rfl
  | cons op rest ih => exact ih _

private noncomputable def opsToCircuit {n : ℕ} (ops : List (CnotOp n)) : Circuit n :=
  ops.reverse.map fun op ↦ placeCnot op.ctrl op.target op.ne

private lemma opsToCircuit_length {n : ℕ} (ops : List (CnotOp n)) :
    (opsToCircuit ops).length = ops.length := by
  simp [opsToCircuit]

private lemma opsToCircuit_isOver {n : ℕ} (ops : List (CnotOp n)) :
    (opsToCircuit ops).IsOver {⟨2, Gate.cnot⟩} := by
  intro g hg
  simp only [opsToCircuit, List.mem_map, List.mem_reverse] at hg
  rcases hg with ⟨op, _, rfl⟩
  rw [placeCnot_sig]
  exact Set.mem_singleton _

private def opsProduct {n : ℕ} :
    List (CnotOp n) → Matrix.GeneralLinearGroup (Fin n) (ZMod 2)
  | [] => 1
  | op :: rest => rowAddGL op.ctrl op.target op.ne * opsProduct rest

private lemma opsProduct_mul_applyOps {n : ℕ} (ops : List (CnotOp n))
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    opsProduct ops * applyOps ops A = A := by
  induction ops generalizing A with
  | nil => simp [opsProduct, applyOps]
  | cons op rest ih =>
    simp only [opsProduct, applyOps, mul_assoc]
    rw [ih, ← mul_assoc, rowAddGL_mul_self, one_mul]

private lemma computesPerm_opsToCircuit_product {n : ℕ} (ops : List (CnotOp n)) :
    ComputesPerm (opsToCircuit ops) (permOfGL (opsProduct ops)) := by
  induction ops with
  | nil =>
    simp only [opsToCircuit, List.reverse_nil, List.map_nil, opsProduct, permOfGL_one]
    exact computesPerm_nil n
  | cons op rest ih =>
    simp only [opsToCircuit, List.reverse_cons, List.map_append, List.map_singleton,
      opsProduct, permOfGL_mul, permOfGL_rowAddGL]
    have hsingle : ComputesPerm [placeCnot op.ctrl op.target op.ne]
        (cnotPerm op.ctrl op.target op.ne) :=
      computesPerm_singleton (eval_placeCnot_ket op.ctrl op.target op.ne)
    exact ih.append hsingle

private lemma computesPerm_opsToCircuit {n : ℕ} {ops : List (CnotOp n)}
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (h : applyOps ops A = 1) :
    ComputesPerm (opsToCircuit ops) (permOfGL A) := by
  have hprod : opsProduct ops = A := by
    have := opsProduct_mul_applyOps ops A
    rw [h, mul_one] at this
    exact this
  rw [← hprod]
  exact computesPerm_opsToCircuit_product ops

/-! ### Matrix invariants and pivot existence -/

private def ClearedPrefix {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ (i j : Fin n), j.val < k → (j < i → M i j = 0) ∧ M j j = 1

private def IsUnitLowerTri {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : Fin n, i < j → M i j = 0) ∧ (∀ i : Fin n, M i i = 1)

private lemma clearedPrefix_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ClearedPrefix 0 M :=
  fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)

private lemma clearedPrefix_rowAddGL {n k : ℕ} {c t : Fin n} (h : c ≠ t)
    (hc : k ≤ c.val) (ht : k ≤ t.val)
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hA : ClearedPrefix k A.val) :
    ClearedPrefix k (rowAddGL c t h * A).val := by
  intro i j hj
  have hjt : j < t := Nat.lt_of_lt_of_le hj ht
  have hjc : j < c := Nat.lt_of_lt_of_le hj hc
  have hjnet : j ≠ t := ne_of_lt hjt
  constructor
  · intro hji
    rw [rowAddGL_mul_apply]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte, (hA i j hj).1 hji, (hA c j hj).1 hjc, add_zero]
    · simp [hit, (hA i j hj).1 hji]
  · rw [rowAddGL_mul_apply]
    simp [hjnet, (hA j j hj).2]

private lemma isUnitLowerTri_rowAddGL {n : ℕ} {c t : Fin n} (hct : c < t)
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)}
    (hA : IsUnitLowerTri A.val) :
    IsUnitLowerTri (rowAddGL c t (ne_of_lt hct) * A).val := by
  constructor
  · intro i j hij
    rw [rowAddGL_mul_apply]
    by_cases hit : i = t
    · subst hit
      have hcj : c < j := lt_trans hct hij
      simp [hA.1 i j hij, hA.1 c j hcj]
    · simp [hit, hA.1 i j hij]
  · intro i
    rw [rowAddGL_mul_apply]
    by_cases hit : i = t
    · subst hit
      simp [hA.2 i, hA.1 c i hct]
    · simp [hit, hA.2 i]

private lemma exists_pivot_row {n col : ℕ} (hcol : col < n)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hA : ClearedPrefix col A.val) :
    ∃ p : Fin n, col ≤ p.val ∧ A.val p ⟨col, hcol⟩ = 1 := by
  by_contra hno
  push Not at hno
  have hzero : ∀ p : Fin n, col ≤ p.val → A.val p ⟨col, hcol⟩ = 0 :=
    fun p hp ↦ zmod2_eq_zero_of_ne_one (hno p hp)
  let T : (Fin (col + 1) → ZMod 2) → (Fin col → ZMod 2) := fun x i ↦
    ∑ j : Fin (col + 1),
      A.val ⟨i.val, lt_trans i.isLt hcol⟩ ⟨j.val, by omega⟩ * x j
  have hcard : Fintype.card (Fin col → ZMod 2) < Fintype.card (Fin (col + 1) → ZMod 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self col)
  rcases Fintype.exists_ne_map_eq_of_card_lt T hcard with ⟨x₁, x₂, hne, heq⟩
  let c : Fin (col + 1) → ZMod 2 := fun j ↦ x₁ j - x₂ j
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hne
    ext j
    have hj : x₁ j - x₂ j = 0 := congrFun hc0 j
    exact sub_eq_zero.mp hj
  let w : Fin n → ZMod 2 := fun k ↦ if hk : k.val < col + 1 then c ⟨k.val, hk⟩ else 0
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hc_ne
    ext j
    have hj := congrFun hw0 ⟨j.val, by omega⟩
    simp only [w, j.isLt, ↓reduceDIte, Pi.zero_apply] at hj
    exact hj
  have hAw : A.val *ᵥ w = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsplit : ∑ k : Fin n, A.val i k * w k =
        ∑ j : Fin (col + 1), A.val i ⟨j.val, by omega⟩ * c j := by
      let emb : Fin (col + 1) ↪ Fin n :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      let f : Fin n → ZMod 2 := fun k ↦ A.val i k * w k
      have hsub : ∑ k ∈ Finset.univ.map emb, f k = ∑ k ∈ Finset.univ, f k := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hge : ¬k.val < col + 1 := by
          intro hlt
          apply hk
          rw [Finset.mem_map]
          exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp only [f, w, hge, ↓reduceDIte, mul_zero]
      rw [← hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change A.val i ⟨j.val, by omega⟩ *
          (if hk : j.val < col + 1 then c ⟨j.val, hk⟩ else 0) = _
      simp only [j.isLt, ↓reduceDIte]
    rw [hsplit]
    by_cases hi : i.val < col
    · have hT := congrFun heq ⟨i.val, hi⟩
      have hsub : T x₁ ⟨i.val, hi⟩ - T x₂ ⟨i.val, hi⟩ = 0 := sub_eq_zero.mpr hT
      simpa only [T, c, ← Finset.sum_sub_distrib, ← mul_sub] using hsub
    · have hige : col ≤ i.val := Nat.le_of_not_lt hi
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < col
      · have hji : (⟨j.val, by omega⟩ : Fin n) < i := Nat.lt_of_lt_of_le hj hige
        rw [(hA i ⟨j.val, by omega⟩ hj).1 hji, zero_mul]
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = ⟨col, hcol⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hjeq, hzero i hige, zero_mul]
  have hw0 : w = 0 := by
    calc w = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = ((A.inv : Matrix _ _ _) * A.val) *ᵥ w := by rw [A.inv_val]
      _ = (A.inv : Matrix _ _ _) *ᵥ (A.val *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (A.inv : Matrix _ _ _) *ᵥ 0 := by rw [hAw]
      _ = 0 := Matrix.mulVec_zero _
  exact hw_ne hw0

/-! ### Section-based reduction (Patel–Markov–Hayes Four Russians step) -/

private def secPat {n : ℕ} (c0 w : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) :
    Fin w → ZMod 2 :=
  fun k ↦ if h : c0 + k.val < n then M i ⟨c0 + k.val, h⟩ else 0

private lemma secPat_rowAddGL_self {n c0 w : ℕ} {c t : Fin n} (h : c ≠ t)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    secPat c0 w (rowAddGL c t h * A).val t =
      secPat c0 w A.val t + secPat c0 w A.val c := by
  ext k
  simp only [secPat, Pi.add_apply]
  split_ifs with hk
  · rw [rowAddGL_mul_apply]; simp
  · simp

private lemma secPat_rowAddGL_ne {n c0 w : ℕ} {c t i : Fin n} (h : c ≠ t) (hi : i ≠ t)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    secPat c0 w (rowAddGL c t h * A).val i = secPat c0 w A.val i := by
  ext k
  simp only [secPat]
  split_ifs with hk
  · rw [rowAddGL_mul_apply]; simp [hi]
  · rfl

private lemma elimDupPatterns_aux {n c0 w : ℕ} (r : ℕ) (hr : r ≤ n)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hpref : ClearedPrefix c0 A.val) :
    ∃ ops : List (CnotOp n),
      ops.length ≤ r ∧
      (∀ op ∈ ops, c0 ≤ op.ctrl.val ∧ op.ctrl < op.target) ∧
      ClearedPrefix c0 (applyOps ops A).val ∧
      (IsUnitLowerTri A.val → IsUnitLowerTri (applyOps ops A).val) ∧
      (∀ i₁ i₂ : Fin n, c0 ≤ i₁.val → i₁.val < r → c0 ≤ i₂.val → i₂.val < r →
        secPat c0 w (applyOps ops A).val i₁ ≠ 0 →
        secPat c0 w (applyOps ops A).val i₁ = secPat c0 w (applyOps ops A).val i₂ →
        i₁ = i₂) := by
  classical
  induction r with
  | zero =>
    refine ⟨[], Nat.le_refl 0, by simp, hpref, fun h ↦ h,
      fun _ _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
  | succ r ih =>
    rcases ih (Nat.le_of_succ_le hr) with ⟨ops, hlen, hops, hpref1, hlt1, huniq⟩
    let B := applyOps ops A
    let rowR : Fin n := ⟨r, hr⟩
    by_cases hrc : c0 ≤ r
    · by_cases hdup : ∃ r' : Fin n, c0 ≤ r'.val ∧ r'.val < r ∧
          secPat c0 w B.val r' = secPat c0 w B.val rowR ∧
          secPat c0 w B.val rowR ≠ 0
      · rcases hdup with ⟨r', hr'c, hr'lt, hpat, _⟩
        have hlt_op : r' < rowR := hr'lt
        let op : CnotOp n := ⟨r', rowR, ne_of_lt hlt_op⟩
        refine ⟨ops ++ [op], ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_singleton]; omega
        · intro o ho
          rcases List.mem_append.mp ho with ho | ho
          · exact hops o ho
          · rw [List.mem_singleton.mp ho]
            exact ⟨hr'c, hlt_op⟩
        · rw [applyOps_append]
          exact clearedPrefix_rowAddGL op.ne hr'c hrc hpref1
        · intro htri
          rw [applyOps_append]
          exact isUnitLowerTri_rowAddGL hlt_op (hlt1 htri)
        · intro i₁ i₂ h1c h1lt h2c h2lt hnz heq
          rw [applyOps_append] at hnz heq
          change secPat c0 w (rowAddGL r' rowR op.ne * B).val i₁ ≠ 0 at hnz
          change secPat c0 w (rowAddGL r' rowR op.ne * B).val i₁ =
            secPat c0 w (rowAddGL r' rowR op.ne * B).val i₂ at heq
          have hrowR0 : secPat c0 w (rowAddGL r' rowR op.ne * B).val rowR = 0 := by
            rw [secPat_rowAddGL_self, hpat]
            ext k; exact zmod2_add_self _
          have hi1_ne : i₁ ≠ rowR := fun h ↦ hnz (by rw [h, hrowR0])
          have hi2_ne : i₂ ≠ rowR := fun h ↦ hnz (by rw [heq, h, hrowR0])
          rw [secPat_rowAddGL_ne op.ne hi1_ne] at hnz heq
          rw [secPat_rowAddGL_ne op.ne hi2_ne] at heq
          have h1lt' : i₁.val < r := by
            have : i₁.val ≠ r := fun h ↦ hi1_ne (Fin.ext h)
            omega
          have h2lt' : i₂.val < r := by
            have : i₂.val ≠ r := fun h ↦ hi2_ne (Fin.ext h)
            omega
          exact huniq i₁ i₂ h1c h1lt' h2c h2lt' hnz heq
      · refine ⟨ops, Nat.le_trans hlen (Nat.le_succ r), hops, hpref1, hlt1, ?_⟩
        intro i₁ i₂ h1c h1lt h2c h2lt hnz heq
        by_cases h1 : i₁.val < r
        · by_cases h2 : i₂.val < r
          · exact huniq i₁ i₂ h1c h1 h2c h2 hnz heq
          · have hi2 : i₂ = rowR := Fin.ext (by dsimp [rowR]; omega)
            rw [hi2] at heq
            exfalso
            exact hdup ⟨i₁, h1c, h1, heq, by rw [← heq]; exact hnz⟩
        · have hi1 : i₁ = rowR := Fin.ext (by dsimp [rowR]; omega)
          by_cases h2 : i₂.val < r
          · rw [hi1] at heq hnz
            exfalso
            exact hdup ⟨i₂, h2c, h2, heq.symm, hnz⟩
          · have hi2 : i₂ = rowR := Fin.ext (by dsimp [rowR]; omega)
            rw [hi1, hi2]
    · refine ⟨ops, Nat.le_trans hlen (Nat.le_succ r), hops, hpref1, hlt1, ?_⟩
      intro i₁ i₂ h1c h1lt h2c h2lt hnz heq
      have h1 : i₁.val < r := by omega
      have h2 : i₂.val < r := by omega
      exact huniq i₁ i₂ h1c h1 h2c h2 hnz heq

private lemma card_nonzero_secPat_lt {n c0 w : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (huniq : ∀ i₁ i₂ : Fin n, c0 ≤ i₁.val → c0 ≤ i₂.val →
      secPat c0 w M i₁ ≠ 0 → secPat c0 w M i₁ = secPat c0 w M i₂ → i₁ = i₂) :
    (Finset.univ.filter fun i : Fin n ↦ c0 ≤ i.val ∧ secPat c0 w M i ≠ 0).card < 2 ^ w := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ c0 ≤ i.val ∧ secPat c0 w M i ≠ 0
  let img := S.image (secPat c0 w M)
  have hmemS : ∀ i : Fin n, i ∈ S → c0 ≤ i.val ∧ secPat c0 w M i ≠ 0 := fun i hi ↦
    (Finset.mem_filter.mp hi).2
  have hcard_eq : img.card = S.card := by
    apply Finset.card_image_of_injOn
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := hmemS i₁ (Finset.mem_coe.mp hi₁)
    have h2 := hmemS i₂ (Finset.mem_coe.mp hi₂)
    exact huniq i₁ i₂ h1.1 h2.1 h1.2 heq
  have hsub : img ⊆ Finset.univ.erase (0 : Fin w → ZMod 2) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.mem_erase.mpr ⟨(hmemS i hi).2, Finset.mem_univ _⟩
  have hle : S.card ≤ (Finset.univ.erase (0 : Fin w → ZMod 2)).card := by
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  have herase : (Finset.univ.erase (0 : Fin w → ZMod 2)).card = 2 ^ w - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  change S.card < 2 ^ w
  omega

private lemma elimCols_one {n c0 w col : ℕ} (hcol_ge : c0 ≤ col) (hcol_lt_w : col < c0 + w)
    (hcol_lt_n : col < n) (active : Finset (Fin n))
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hpref : ClearedPrefix col A.val)
    (hact : ∀ i : Fin n, col ≤ i.val → secPat c0 w A.val i ≠ 0 → i ∈ active) :
    ∃ ops : List (CnotOp n),
      ops.length ≤ active.card + 1 ∧
      ClearedPrefix (col + 1) (applyOps ops A).val ∧
      (IsUnitLowerTri A.val → IsUnitLowerTri (applyOps ops A).val) ∧
      (∀ i : Fin n, col + 1 ≤ i.val → secPat c0 w (applyOps ops A).val i ≠ 0 → i ∈ active) := by
  classical
  let colFin : Fin n := ⟨col, hcol_lt_n⟩
  have hstep1 : ∃ ops1 : List (CnotOp n),
      ops1.length ≤ 1 ∧
      ClearedPrefix col (applyOps ops1 A).val ∧
      (applyOps ops1 A).val colFin colFin = 1 ∧
      (IsUnitLowerTri A.val → IsUnitLowerTri (applyOps ops1 A).val) ∧
      (∀ i : Fin n, col + 1 ≤ i.val → secPat c0 w (applyOps ops1 A).val i ≠ 0 → i ∈ active) := by
    by_cases hdiag : A.val colFin colFin = 1
    · exact ⟨[], Nat.zero_le 1, hpref, hdiag, fun h ↦ h,
        fun i hi hnz ↦ hact i (Nat.le_of_succ_le hi) hnz⟩
    · rcases exists_pivot_row hcol_lt_n A hpref with ⟨p, hp_ge, hp1⟩
      have hp_ne : p ≠ colFin := fun heq ↦ by
        rw [heq] at hp1
        exact hdiag hp1
      let op : CnotOp n := ⟨p, colFin, hp_ne⟩
      refine ⟨[op], Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
      · exact clearedPrefix_rowAddGL hp_ne hp_ge (Nat.le_refl col) hpref
      · change (rowAddGL p colFin hp_ne * A).val colFin colFin = 1
        rw [rowAddGL_mul_apply]
        simp only [↓reduceIte]
        rw [zmod2_eq_zero_of_ne_one hdiag, zero_add]
        exact hp1
      · intro htri
        exfalso
        exact hdiag (htri.2 colFin)
      · intro i hi hnz
        have hine : i ≠ colFin := fun h ↦ by
          have : i.val = col := congrArg Fin.val h
          omega
        change secPat c0 w (rowAddGL p colFin hp_ne * A).val i ≠ 0 at hnz
        rw [secPat_rowAddGL_ne hp_ne hine] at hnz
        exact hact i (Nat.le_of_succ_le hi) hnz
  rcases hstep1 with ⟨ops1, hlen1, hpref1, hdiag1, htri1, hact1⟩
  let B := applyOps ops1 A
  let targets : List (Fin n) := (active.filter fun r ↦ col < r.val).toList
  have htargets_nd : targets.Nodup := Finset.nodup_toList _
  have htargets_len : targets.length ≤ active.card := by
    calc targets.length
        = (active.filter fun r ↦ col < r.val).card := Finset.length_toList _
      _ ≤ active.card := Finset.card_filter_le _ _
  have htargets_mem : ∀ r ∈ targets, r ∈ active ∧ col < r.val := by
    intro r hr
    exact Finset.mem_filter.mp (Finset.mem_toList.mp hr)
  have hstep2 : ∀ (rs : List (Fin n)), rs.Nodup → (∀ r ∈ rs, r ∈ active ∧ col < r.val) →
      ∀ (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)),
        ClearedPrefix col M.val →
        M.val colFin colFin = 1 →
        (∀ i : Fin n, col + 1 ≤ i.val → secPat c0 w M.val i ≠ 0 → i ∈ active) →
        ∃ ops2 : List (CnotOp n),
          ops2.length ≤ rs.length ∧
          ClearedPrefix col (applyOps ops2 M).val ∧
          (applyOps ops2 M).val colFin colFin = 1 ∧
          (IsUnitLowerTri M.val → IsUnitLowerTri (applyOps ops2 M).val) ∧
          (∀ i : Fin n, col + 1 ≤ i.val → secPat c0 w (applyOps ops2 M).val i ≠ 0 → i ∈ active) ∧
          (∀ r ∈ rs, (applyOps ops2 M).val r colFin = 0) ∧
          (∀ r : Fin n, r ∉ rs → (applyOps ops2 M).val r colFin = M.val r colFin) := by
    intro rs
    induction rs with
    | nil =>
      intro _ _ M hMp hMd hMa
      exact ⟨[], Nat.le_refl 0, hMp, hMd, fun h ↦ h, hMa, by simp, fun _ _ ↦ rfl⟩
    | cons r rest ih =>
      intro hnd hrs M hMp hMd hMa
      rw [List.nodup_cons] at hnd
      have hr_info := hrs r (List.mem_cons_self ..)
      have hrest_info : ∀ x ∈ rest, x ∈ active ∧ col < x.val :=
        fun x hx ↦ hrs x (List.mem_cons_of_mem r hx)
      have hcr : colFin < r := hr_info.2
      have hne_cr : colFin ≠ r := ne_of_lt hcr
      by_cases hr1 : M.val r colFin = 1
      · let M1 := rowAddGL colFin r hne_cr * M
        have hM1p : ClearedPrefix col M1.val :=
          clearedPrefix_rowAddGL hne_cr (Nat.le_refl col) (Nat.le_of_lt hr_info.2) hMp
        have hM1d : M1.val colFin colFin = 1 := by
          rw [rowAddGL_mul_apply]; simp [hne_cr, hMd]
        have hM1a : ∀ i : Fin n, col + 1 ≤ i.val → secPat c0 w M1.val i ≠ 0 → i ∈ active := by
          intro i hi hnz
          by_cases hir : i = r
          · rw [hir]; exact hr_info.1
          · rw [secPat_rowAddGL_ne hne_cr hir] at hnz
            exact hMa i hi hnz
        have hM1r : M1.val r colFin = 0 := by
          rw [rowAddGL_mul_apply]
          simp only [↓reduceIte, hr1, hMd]
          exact zmod2_add_self 1
        rcases ih hnd.2 hrest_info M1 hM1p hM1d hM1a with
          ⟨ops2, hlen2, hp2, hd2, ht2, ha2, hzero2, hpres2⟩
        refine ⟨⟨colFin, r, hne_cr⟩ :: ops2, Nat.succ_le_succ hlen2, hp2, hd2,
          fun htri ↦ ht2 (isUnitLowerTri_rowAddGL hcr htri), ha2, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with hxr | hx
          · rw [hxr, applyOps, hpres2 r hnd.1, hM1r]
          · exact hzero2 x hx
        · intro x hx
          have hxr : x ≠ r := fun h ↦ hx (by rw [h]; exact List.mem_cons_self ..)
          have hxrest : x ∉ rest := fun h ↦ hx (List.mem_cons_of_mem r h)
          rw [applyOps, hpres2 x hxrest, rowAddGL_mul_apply]
          simp [hxr]
      · have hr0 : M.val r colFin = 0 := zmod2_eq_zero_of_ne_one hr1
        rcases ih hnd.2 hrest_info M hMp hMd hMa with
          ⟨ops2, hlen2, hp2, hd2, ht2, ha2, hzero2, hpres2⟩
        refine ⟨ops2, Nat.le_trans hlen2 (Nat.le_succ _), hp2, hd2, ht2, ha2, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with hxr | hx
          · rw [hxr, hpres2 r hnd.1, hr0]
          · exact hzero2 x hx
        · intro x hx
          exact hpres2 x (fun h ↦ hx (List.mem_cons_of_mem r h))
  rcases hstep2 targets htargets_nd htargets_mem B hpref1 hdiag1 hact1 with
    ⟨ops2, hlen2, hpref2, hdiag2, htri2, hact2, hzero2, hpres2⟩
  refine ⟨ops1 ++ ops2, ?_, ?_, fun htri ↦ by rw [applyOps_append]; exact htri2 (htri1 htri),
    fun i hi hnz ↦ by rw [applyOps_append] at hnz; exact hact2 i hi hnz⟩
  · rw [List.length_append]; omega
  · rw [applyOps_append]
    intro i j hj
    by_cases hjlt : j.val < col
    · exact hpref2 i j hjlt
    · have hjeq : j = colFin := Fin.ext (by dsimp [colFin]; omega)
      subst hjeq
      refine ⟨fun hji ↦ ?_, hdiag2⟩
      by_cases hi_in : i ∈ targets
      · exact hzero2 i hi_in
      · rw [hpres2 i hi_in]
        have hi_not_act : i ∉ active := by
          intro hia
          apply hi_in
          rw [Finset.mem_toList]
          exact Finset.mem_filter.mpr ⟨hia, hji⟩
        have hpat0 : secPat c0 w B.val i = 0 := by
          by_contra hnz
          exact hi_not_act (hact1 i hji hnz)
        have hidx : col - c0 < w := by omega
        have hk := congrFun hpat0 ⟨col - c0, hidx⟩
        simp only [secPat, Pi.zero_apply] at hk
        have hadd : c0 + (col - c0) = col := by omega
        have hlt_n : c0 + (col - c0) < n := by omega
        simp only [hlt_n, ↓reduceDIte] at hk
        have hfin : (⟨c0 + (col - c0), hlt_n⟩ : Fin n) = colFin := Fin.ext hadd
        rwa [hfin] at hk

private lemma reduceSection {n c0 w : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hpref : ClearedPrefix c0 A.val) :
    ∃ ops : List (CnotOp n),
      ops.length ≤ n + w * 2 ^ w ∧
      ClearedPrefix (c0 + w) (applyOps ops A).val ∧
      (IsUnitLowerTri A.val → IsUnitLowerTri (applyOps ops A).val) := by
  classical
  rcases elimDupPatterns_aux (c0 := c0) (w := w) n (Nat.le_refl n) A hpref with
    ⟨opsA, hlenA, _, hprefA, htriA, huniqA⟩
  let A1 := applyOps opsA A
  let active : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ c0 ≤ i.val ∧ secPat c0 w A1.val i ≠ 0
  have hact_card : active.card < 2 ^ w :=
    card_nonzero_secPat_lt A1.val fun i₁ i₂ h1 h2 hnz heq ↦
      huniqA i₁ i₂ h1 i₁.isLt h2 i₂.isLt hnz heq
  have hact_init : ∀ i : Fin n, c0 ≤ i.val → secPat c0 w A1.val i ≠ 0 → i ∈ active :=
    fun i hi hnz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hnz⟩
  have hcols : ∀ d : ℕ, d ≤ w →
      ∃ opsB : List (CnotOp n),
        opsB.length ≤ d * 2 ^ w ∧
        ClearedPrefix (c0 + d) (applyOps opsB A1).val ∧
        (IsUnitLowerTri A1.val → IsUnitLowerTri (applyOps opsB A1).val) ∧
        (∀ i : Fin n, c0 + d ≤ i.val → secPat c0 w (applyOps opsB A1).val i ≠ 0 → i ∈ active) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨[], Nat.zero_le _, hprefA, fun h ↦ h, hact_init⟩
    | succ d ih =>
      intro hd
      rcases ih (Nat.le_of_succ_le hd) with ⟨opsB, hlenB, hprefB, htriB, hactB⟩
      by_cases hlt_n : c0 + d < n
      · rcases elimCols_one (c0 := c0) (w := w) (col := c0 + d)
          (Nat.le_add_right c0 d) (by omega) hlt_n active (applyOps opsB A1) hprefB hactB with
          ⟨ops1, hlen1, hpref1, htri1, hact1⟩
        refine ⟨opsB ++ ops1, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, Nat.succ_mul]
          omega
        · rw [applyOps_append, ← Nat.add_assoc]; exact hpref1
        · intro htri
          rw [applyOps_append]; exact htri1 (htriB htri)
        · intro i hi hnz
          rw [applyOps_append] at hnz
          rw [← Nat.add_assoc] at hi
          exact hact1 i hi hnz
      · refine ⟨opsB, Nat.le_trans hlenB (Nat.mul_le_mul_right _ (Nat.le_succ d)), ?_, htriB, ?_⟩
        · intro i j hj
          exact hprefB i j (by omega)
        · intro i hi hnz
          exact hactB i (by omega) hnz
  rcases hcols w (Nat.le_refl w) with ⟨opsB, hlenB, hprefB, htriB, _⟩
  refine ⟨opsA ++ opsB, ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [applyOps_append]; exact hprefB
  · intro htri
    rw [applyOps_append]; exact htriB (htriA htri)

private lemma reduceToUpper {n m : ℕ} (hm : 1 ≤ m)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    ∃ ops : List (CnotOp n),
      ops.length ≤ ((n + m - 1) / m) * (n + m * 2 ^ m) ∧
      ClearedPrefix n (applyOps ops A).val ∧
      (IsUnitLowerTri A.val → IsUnitLowerTri (applyOps ops A).val) := by
  have haux : ∀ s : ℕ,
      ∃ ops : List (CnotOp n),
        ops.length ≤ s * (n + m * 2 ^ m) ∧
        ClearedPrefix (s * m) (applyOps ops A).val ∧
        (IsUnitLowerTri A.val → IsUnitLowerTri (applyOps ops A).val) := by
    intro s
    induction s with
    | zero =>
      refine ⟨[], Nat.zero_le _, ?_, fun h ↦ h⟩
      change ClearedPrefix (0 * m) A.val
      rw [Nat.zero_mul]
      exact clearedPrefix_zero A.val
    | succ s ih =>
      rcases ih with ⟨ops, hlen, hpref, htri⟩
      rcases reduceSection (c0 := s * m) (w := m) (applyOps ops A) hpref with
        ⟨ops1, hlen1, hpref1, htri1⟩
      refine ⟨ops ++ ops1, ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        omega
      · rw [applyOps_append, Nat.succ_mul]
        exact hpref1
      · intro h
        rw [applyOps_append]
        exact htri1 (htri h)
  let s := (n + m - 1) / m
  have hsm : n ≤ s * m := by
    dsimp only [s]
    rw [Nat.mul_comm]
    have hdiv : m * ((n + m - 1) / m) + (n + m - 1) % m = n + m - 1 :=
      Nat.div_add_mod (n + m - 1) m
    have hmod : (n + m - 1) % m < m := Nat.mod_lt (n + m - 1) (by omega)
    omega
  rcases haux s with ⟨ops, hlen, hpref, htri⟩
  refine ⟨ops, hlen, fun i j hj ↦ hpref i j (Nat.lt_of_lt_of_le hj hsm), htri⟩

/-! ### Phase 2 via index reversal (`Fin.rev`) -/

private def revGL {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  ⟨A.val.submatrix Fin.revPerm Fin.revPerm,
   A.inv.submatrix Fin.revPerm Fin.revPerm,
   by
     rw [Matrix.submatrix_mul_equiv, A.val_inv, Matrix.submatrix_one_equiv],
   by
     rw [Matrix.submatrix_mul_equiv, A.inv_val, Matrix.submatrix_one_equiv]⟩

private lemma revGL_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (i j : Fin n) :
    (revGL A).val i j = A.val i.rev j.rev := rfl

private lemma revGL_rowAddGL {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    revGL (rowAddGL c t h) = rowAddGL c.rev t.rev (fun heq ↦ h (Fin.rev_injective heq)) := by
  ext i j
  rw [revGL_apply]
  change rowAddMat c t i.rev j.rev = rowAddMat c.rev t.rev i j
  simp only [rowAddMat_apply, Fin.rev_eq_iff, Fin.rev_rev]

private lemma revGL_mul {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    revGL (A * B) = revGL A * revGL B := by
  ext i j
  change (A.val * B.val).submatrix Fin.revPerm Fin.revPerm i j =
    (A.val.submatrix Fin.revPerm Fin.revPerm * B.val.submatrix Fin.revPerm Fin.revPerm) i j
  rw [Matrix.submatrix_mul_equiv]

private lemma revGL_revGL {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    revGL (revGL A) = A := by
  ext i j
  simp [revGL_apply]

private def revOp {n : ℕ} (op : CnotOp n) : CnotOp n :=
  ⟨op.ctrl.rev, op.target.rev, fun heq ↦ op.ne (Fin.rev_injective heq)⟩

private lemma applyOps_map_revOp {n : ℕ} (ops : List (CnotOp n))
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    applyOps (ops.map revOp) (revGL A) = revGL (applyOps ops A) := by
  induction ops generalizing A with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, applyOps]
    rw [← ih]
    congr 1
    rw [revGL_mul, revGL_rowAddGL]
    rfl

private lemma eq_one_of_clearedPrefix_and_unitLowerTri {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (hup : ClearedPrefix n A.val)
    (hlo : IsUnitLowerTri A.val) : A = 1 := by
  ext i j
  change A.val i j = (1 : Matrix _ _ _) i j
  rw [Matrix.one_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, hlo.1 i j hij]
  · simp [hlo.2 i]
  · simp [ne_of_gt hji, (hup i j j.isLt).1 hji]

/-- **Explicit Patel–Markov–Hayes bound**: for any block width `m ≥ 1` and any invertible
`n × n` matrix `R` over `ZMod 2`, there exists a `CNOT`-only circuit computing `permOfGL R`
with at most `2 * ((n + m - 1) / m) * (n + m * 2 ^ m)` gates. -/
theorem cnot_synthesis_gl_explicit {n m : ℕ} (hm : 1 ≤ m)
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    ∃ C : Circuit n,
      C.IsOver {⟨2, Gate.cnot⟩} ∧
      C.length ≤ 2 * ((n + m - 1) / m) * (n + m * 2 ^ m) ∧
      ComputesPerm C (permOfGL R) := by
  rcases reduceToUpper hm R with ⟨ops1, hlen1, hup1, _⟩
  let U := applyOps ops1 R
  have hlo : IsUnitLowerTri (revGL U).val := by
    constructor
    · intro i j hij
      rw [revGL_apply]
      have hji : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      exact (hup1 i.rev j.rev j.rev.isLt).1 hji
    · intro i
      rw [revGL_apply]
      exact (hup1 i.rev i.rev i.rev.isLt).2
  rcases reduceToUpper hm (revGL U) with ⟨ops2, hlen2, hup2, htri2⟩
  have h1 : applyOps ops2 (revGL U) = 1 :=
    eq_one_of_clearedPrefix_and_unitLowerTri _ hup2 (htri2 hlo)
  have h2 : applyOps (ops2.map revOp) U = 1 := by
    have hrev := applyOps_map_revOp ops2 (revGL U)
    rw [revGL_revGL, h1] at hrev
    rw [hrev]
    ext i j
    change (revGL (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))).val i j = (1 : Matrix _ _ _) i j
    rw [revGL_apply]
    change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i.rev j.rev = (1 : Matrix _ _ _) i j
    simp [Matrix.one_apply]
  have htot : applyOps (ops1 ++ ops2.map revOp) R = 1 := by
    rw [applyOps_append]
    exact h2
  refine ⟨opsToCircuit (ops1 ++ ops2.map revOp), opsToCircuit_isOver _, ?_,
    computesPerm_opsToCircuit htot⟩
  rw [opsToCircuit_length, List.length_append, List.length_map]
  calc ops1.length + ops2.length
      ≤ ((n + m - 1) / m) * (n + m * 2 ^ m) + ((n + m - 1) / m) * (n + m * 2 ^ m) :=
        Nat.add_le_add hlen1 hlen2
    _ = 2 * ((n + m - 1) / m) * (n + m * 2 ^ m) := by ring

/-- For `n ≤ 1`, the only invertible `n × n` matrix over `ZMod 2` is `1` and needs `0` gates. -/
theorem cnot_synthesis_gl_le_one {n : ℕ} (hn : n ≤ 1)
    (R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    ∃ C : Circuit n, C.IsOver {⟨2, Gate.cnot⟩} ∧ C.length = 0 ∧ ComputesPerm C (permOfGL R) := by
  have hR : R = 1 := by
    ext i j
    have hij : i = j := by apply Fin.ext; omega
    subst hij
    change R.val i i = (1 : Matrix _ _ _) i i
    rw [Matrix.one_apply_eq]
    have hmul := congrFun (congrFun R.val_inv i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    have hsum : ∑ k : Fin n, R.val i k * R.inv k i = R.val i i * R.inv i i := by
      apply Finset.sum_eq_single i
      · intro k _ hki; exfalso; apply hki; apply Fin.ext; omega
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hmul
    by_contra hne
    have h0 : R.val i i = 0 := zmod2_eq_zero_of_ne_one hne
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  subst hR
  exact ⟨[], by intro g hg; simp at hg, rfl, by rw [permOfGL_one]; exact computesPerm_nil n⟩

/-! ### Asymptotic `O(n^2 / log n)` bound (Lemma 2) -/

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma log_le_mul_natLog {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
  have hk_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hltR : (n : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) := by
    exact_mod_cast Nat.le_of_lt hlt
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc Real.log (n : ℝ)
      ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_le_log hnpos hltR
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * (Nat.log 2 n : ℝ) := by
        have hkR : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hk_pos
        linarith

/-- **Patel–Markov–Hayes (2008) theorem for invertible matrices over `ZMod 2`**:
there exists an absolute constant `C > 0` (in fact `C = 120`) such that for all `n ≥ 2` and every
`R : GL (Fin n) (ZMod 2)`, `permOfGL R` is computed by a `CNOT`-only circuit of length at most
`C * (n ^ 2 / Real.log n)`. -/
theorem patel_markov_hayes_gl :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ R : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
        ∃ circ : Circuit n,
          circ.IsOver {⟨2, Gate.cnot⟩} ∧
          ComputesPerm circ (permOfGL R) ∧
          (circ.length : ℝ) ≤ C * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
  refine ⟨120, by norm_num, fun n hn R ↦ ?_⟩
  let k := Nat.log 2 n
  let m := max 1 (k / 3)
  have hm1 : 1 ≤ m := le_max_left 1 (k / 3)
  rcases cnot_synthesis_gl_explicit hm1 R with ⟨circ, hover, hlen, hcomp⟩
  refine ⟨circ, hover, hcomp, ?_⟩
  have hk_pos : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hm_pow_le : m * 2 ^ m ≤ 2 * n := by
    by_cases hk3 : k < 3
    · have hm_eq : m = 1 := by
        have : k / 3 = 0 := Nat.div_eq_of_lt hk3
        simp [m, this]
      rw [hm_eq]; omega
    · have hm_eq : m = k / 3 := max_eq_right (by omega)
      have h2m : 2 * m ≤ k := by rw [hm_eq]; omega
      calc m * 2 ^ m
          ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (nat_le_two_pow m)
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2m
        _ ≤ n := h2k_le
        _ ≤ 2 * n := by omega
  have hm_le_n : m ≤ n := by
    by_cases hk3 : k < 3
    · have hm_eq : m = 1 := by
        have : k / 3 = 0 := Nat.div_eq_of_lt hk3
        simp [m, this]
      omega
    · have hm_eq : m = k / 3 := max_eq_right (by omega)
      have h2m : 2 * m ≤ k := by rw [hm_eq]; omega
      have hkn : k ≤ 2 ^ k := nat_le_two_pow k
      omega
  have hceil : (((n + m - 1) / m : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [le_div_iff₀ hmpos]
    have hnat : ((n + m - 1) / m) * m ≤ n + m - 1 := Nat.div_mul_le_self (n + m - 1) m
    have hnat2 : ((n + m - 1) / m) * m ≤ 2 * n := by omega
    exact_mod_cast hnat2
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog_le_m : Real.log (n : ℝ) ≤ 10 * (m : ℝ) := by
    have hlogk := log_le_mul_natLog hn
    by_cases hk3 : k < 3
    · have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    · have hk_le : k ≤ 5 * m := by
        have hm_eq : m = k / 3 := max_eq_right (by omega)
        omega
      have hk_leR : (k : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast hk_le
      linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hinv : (1 : ℝ) / (m : ℝ) ≤ 10 / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ hmpos hlog_pos]
    linarith
  have hinner : ((n + m * 2 ^ m : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show n + m * 2 ^ m ≤ 3 * n by omega)
  have hlenR : (circ.length : ℝ) ≤
      2 * (((n + m - 1) / m : ℕ) : ℝ) * ((n + m * 2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hlen
  calc (circ.length : ℝ)
      ≤ 2 * (((n + m - 1) / m : ℕ) : ℝ) * ((n + m * 2 ^ m : ℕ) : ℝ) := hlenR
    _ ≤ 2 * (2 * (n : ℝ) / (m : ℝ)) * (3 * (n : ℝ)) := by gcongr
    _ = 12 * (n : ℝ) ^ 2 * (1 / (m : ℝ)) := by ring
    _ ≤ 12 * (n : ℝ) ^ 2 * (10 / Real.log (n : ℝ)) := by gcongr
    _ = 120 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by ring

/-- **Lemma 2 (`\label{thorem:res}`, `main.tex:187-189`)**: any `n`-bit linear reversible
function (`n ≥ 2`) can be constructed using only `CNOT` gates and at most `O(n^2 / log n)`
`CNOT` gates. -/
theorem linear_reversible_synthesis :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ f : Equiv.Perm (Fin n → Bool), IsLinearReversible f →
        ∃ circ : Circuit n,
          circ.IsOver {⟨2, Gate.cnot⟩} ∧
          ComputesPerm circ f ∧
          (circ.length : ℝ) ≤ C * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
  rcases patel_markov_hayes_gl with ⟨C, hCpos, hpmh⟩
  refine ⟨C, hCpos, fun n hn f hf ↦ ?_⟩
  rcases (isLinearReversible_iff_exists_gl f).mp hf with ⟨R, rfl⟩
  exact hpmh n hn R

end Papers.arxiv_2302_06074
