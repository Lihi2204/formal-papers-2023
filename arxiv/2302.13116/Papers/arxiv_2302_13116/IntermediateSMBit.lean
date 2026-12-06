module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.IntermediateSM
public import Papers.arxiv_2302_13116.Effectivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Mapping Circuits and Enumerators for $\mathsf{SM}_{k, l}$ Reductions

This module provides the constant-depth bit-mapping circuits and computable enumerators
supporting Proposition `prop SM lowerbound` (`IntermediateSMEff.lean`):

* `smMapOutBit`, `smMapOutBitBool`, and their exact depth, size, and semantic evaluation lemmas
  (`smMapOutBit_depth_le`, `smMapOutBit_size_le`, `smMapOutBit_eval`).
* Unique block-cover parsing (`smBlock_cover`, `smBlock_cover_unique`) on
  `(a c^{k-1} + a c^{l-1})*`.
* Computable well-matchedness test `isWellMatchedBool` and exact-length word enumeration
  `wordsOfExactLen`.

## Main definitions

* `smMapOutBitBool`, `smMapOutBit`, `isWellMatchedBool`, `wordsOfExactLen`

## Main results

* `smMapOutBit_depth_le`, `smMapOutBit_size_le`, `smMapOutBit_eval`
* `smBlock_cover`, `smBlock_cover_unique`
* `isWellMatchedBool_iff`, `mem_wordsOfExactLen`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean


/-! ### Constant-depth bit mapping for $\mathsf{SM}_{k, l} \le_{\mathrm{cd}} L_x$ -/

/-- Pure Boolean specification of the `idx`-th output bit of the marked-context mapping for
fixed split position `p ≤ w.length`. -/
def smMapOutBitBool {α : Type*}
    (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    (w : List SMAlphabet) (p : ℕ) (hpr : p ≤ w.length)
    (idx : Fin ((p + 1 + (w.length - p) * M) * Eopt.width)) : Bool :=
  let outLen : ℕ := p + 1 + (w.length - p) * M
  let q : Fin outLen := ⟨idx.val / Eopt.width,
    Nat.div_lt_of_lt_mul (Nat.mul_comm outLen Eopt.width ▸ idx.isLt)⟩
  let b : Fin Eopt.width := ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
  if hq1 : q.val < p then
    let okK (off : Fin k) : Bool :=
      if hle : off.val ≤ q.val ∧ q.val - off.val + k ≤ p then
        let i := q.val - off.val
        decide (w[i]'(by omega) = .a) &&
        decide (∀ s : Fin (k - 1), w[i + 1 + s.val]'(by omega) = .c) &&
        (if hltp : i + k < p then decide (w[i + k]'(by omega) = .a) else true) &&
        Eopt.encode (some (wL1[off.val]'(by omega))) b
      else false
    let okL (off : Fin l) : Bool :=
      if hle : off.val ≤ q.val ∧ q.val - off.val + l ≤ p then
        let i := q.val - off.val
        decide (w[i]'(by omega) = .a) &&
        decide (∀ s : Fin (l - 1), w[i + 1 + s.val]'(by omega) = .c) &&
        (if hltp : i + l < p then decide (w[i + l]'(by omega) = .a) else true) &&
        Eopt.encode (some (wL2[off.val]'(by omega))) b
      else false
    decide (∃ off : Fin k, okK off = true) || decide (∃ off : Fin l, okL off = true)
  else if hq2 : q.val = p then
    Eopt.encode none b
  else
    let off := q.val - (p + 1)
    let src : Fin w.length := ⟨p + off / M, by
      have hlt : off < (w.length - p) * M := by
        dsimp only [off]; have := q.isLt; dsimp only [outLen] at this; omega
      have hdiv : off / M < w.length - p :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega⟩
    let rem := off % M
    have hrem : rem < M := Nat.mod_lt off hMpos
    if w[src] = .b1 then Eopt.encode (some (wR1[rem]'(by omega))) b
    else if w[src] = .b2 then Eopt.encode (some (wR2[rem]'(by omega))) b
    else false

/-- Equation lemma for `smMapOutBitBool` in the left-half region `idx / Eopt.width < p`. -/
theorem smMapOutBitBool_lt {α : Type*}
    (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    (w : List SMAlphabet) (p : ℕ) (hpr : p ≤ w.length)
    (idx : Fin ((p + 1 + (w.length - p) * M) * Eopt.width))
    (hq1 : idx.val / Eopt.width < p) :
    let q := idx.val / Eopt.width
    let b : Fin Eopt.width := ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
    smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos w p hpr idx =
      (decide (∃ off : Fin k,
        (if hle : off.val ≤ q ∧ q - off.val + k ≤ p then
          decide (w[q - off.val]'(by omega) = .a) &&
          decide (∀ s : Fin (k - 1), w[q - off.val + 1 + s.val]'(by omega) = .c) &&
          (if hltp : q - off.val + k < p then decide (w[q - off.val + k]'(by omega) = .a)
            else true) &&
          Eopt.encode (some (wL1[off.val]'(by omega))) b
        else false) = true) ||
      decide (∃ off : Fin l,
        (if hle : off.val ≤ q ∧ q - off.val + l ≤ p then
          decide (w[q - off.val]'(by omega) = .a) &&
          decide (∀ s : Fin (l - 1), w[q - off.val + 1 + s.val]'(by omega) = .c) &&
          (if hltp : q - off.val + l < p then decide (w[q - off.val + l]'(by omega) = .a)
            else true) &&
          Eopt.encode (some (wL2[off.val]'(by omega))) b
        else false) = true)) := by
  unfold smMapOutBitBool; simp only [hq1, ↓reduceDIte]

/-- Equation lemma for `smMapOutBitBool` at the separator `idx / Eopt.width = p`. -/
theorem smMapOutBitBool_eq {α : Type*}
    (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    (w : List SMAlphabet) (p : ℕ) (hpr : p ≤ w.length)
    (idx : Fin ((p + 1 + (w.length - p) * M) * Eopt.width))
    (hq2 : idx.val / Eopt.width = p) :
    smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos w p hpr idx =
      Eopt.encode none ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩ := by
  have _ := Eopt.width
  unfold smMapOutBitBool; simp only [hq2, lt_irrefl, ↓reduceDIte]

/-- Equation lemma for `smMapOutBitBool` in the right-half region `p < idx / Eopt.width`. -/
theorem smMapOutBitBool_gt {α : Type*}
    (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    (w : List SMAlphabet) (p : ℕ) (hpr : p ≤ w.length)
    (idx : Fin ((p + 1 + (w.length - p) * M) * Eopt.width))
    (hq3 : p < idx.val / Eopt.width) :
    let off := idx.val / Eopt.width - (p + 1)
    have hoff : off < (w.length - p) * M := by
      have hq := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)
      omega
    have hsrc : p + off / M < w.length := by
      have hdiv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff)
      omega
    let b : Fin Eopt.width := ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
    smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos w p hpr idx =
      if w[p + off / M]'hsrc = .b1 then
        Eopt.encode (some (wR1[off % M]'(by rw [hR1]; exact Nat.mod_lt off hMpos))) b
      else if w[p + off / M]'hsrc = .b2 then
        Eopt.encode (some (wR2[off % M]'(by rw [hR2]; exact Nat.mod_lt off hMpos))) b
      else false := by
  have hq1 : ¬ idx.val / Eopt.width < p := by omega
  have hq2 : ¬ idx.val / Eopt.width = p := by omega
  unfold smMapOutBitBool; simp only [hq1, hq2, ↓reduceDIte, Fin.getElem_fin]

/-- Constant-depth circuit computing the `idx`-th bit of the mapped marked context `x' # y'`
for a fixed split position `p ≤ r`. -/
noncomputable def smMapOutBit {α : Type*}
    (Esm : AlphabetEncoding SMAlphabet) (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    {n r p : ℕ} (hmul : r * Esm.width = n) (hpr : p ≤ r)
    (idx : Fin ((p + 1 + (r - p) * M) * Eopt.width)) :
    Circuit Unbounded.signature n 1 := by
  classical
  let outLen : ℕ := p + 1 + (r - p) * M
  let q : Fin outLen := ⟨idx.val / Eopt.width,
    Nat.div_lt_of_lt_mul (Nat.mul_comm outLen Eopt.width ▸ idx.isLt)⟩
  let b : Fin Eopt.width := ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
  let eqLet (pos : Fin r) (ch : SMAlphabet) : Formula Unbounded.signature n :=
    unboundedDNF (fun v => decide (Esm.encode ch = v)) fun t =>
      ⟨pos.val * Esm.width + t.val, by
        have : pos.val * Esm.width + t.val < r * Esm.width := by
          calc pos.val * Esm.width + t.val < pos.val * Esm.width + Esm.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (pos.val + 1) * Esm.width := by ring
            _ ≤ r * Esm.width := Nat.mul_le_mul_right _ pos.isLt
        omega⟩
  exact
    if hq1 : q.val < p then
      let branchK : Fin k → Formula Unbounded.signature n := fun off =>
        if hle : off.val ≤ q.val ∧ q.val - off.val + k ≤ p then
          let i := q.val - off.val
          let isA := eqLet ⟨i, by omega⟩ .a
          let allC : Formula Unbounded.signature n :=
            Formula.gate (.and (k - 1)) fun s : Fin (k - 1) =>
              eqLet ⟨i + 1 + s.val, by omega⟩ .c
          let endOK : Formula Unbounded.signature n :=
            if hltp : i + k < p then eqLet ⟨i + k, by omega⟩ .a
            else Formula.gate (.and 0) Fin.elim0
          let bitOK : Formula Unbounded.signature n :=
            if Eopt.encode (some (wL1[off.val]'(by omega))) b then
              Formula.gate (.and 0) Fin.elim0
            else Formula.gate (.or 0) Fin.elim0
          Formula.gate (.and 4) ![isA, allC, endOK, bitOK]
        else Formula.gate (.or 0) Fin.elim0
      let branchL : Fin l → Formula Unbounded.signature n := fun off =>
        if hle : off.val ≤ q.val ∧ q.val - off.val + l ≤ p then
          let i := q.val - off.val
          let isA := eqLet ⟨i, by omega⟩ .a
          let allC : Formula Unbounded.signature n :=
            Formula.gate (.and (l - 1)) fun s : Fin (l - 1) =>
              eqLet ⟨i + 1 + s.val, by omega⟩ .c
          let endOK : Formula Unbounded.signature n :=
            if hltp : i + l < p then eqLet ⟨i + l, by omega⟩ .a
            else Formula.gate (.and 0) Fin.elim0
          let bitOK : Formula Unbounded.signature n :=
            if Eopt.encode (some (wL2[off.val]'(by omega))) b then
              Formula.gate (.and 0) Fin.elim0
            else Formula.gate (.or 0) Fin.elim0
          Formula.gate (.and 4) ![isA, allC, endOK, bitOK]
        else Formula.gate (.or 0) Fin.elim0
      (Formula.gate (σ := Unbounded.signature) (.or 2)
        ![Formula.gate (σ := Unbounded.signature) (.or k) branchK,
          Formula.gate (σ := Unbounded.signature) (.or l) branchL]).toCircuit
    else if hq2 : q.val = p then
      Unbounded.constCircuit (Signature.Hom.id _) (Eopt.encode none b)
    else
      let off := q.val - (p + 1)
      let src : Fin r := ⟨p + off / M, by
        have hlt : off < (r - p) * M := by
          dsimp only [off]; have := q.isLt; dsimp only [outLen] at this; omega
        have hdiv : off / M < r - p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
        omega⟩
      let rem := off % M
      have hrem : rem < M := Nat.mod_lt off hMpos
      let fn : BitString Esm.width → Bool := fun v =>
        if Esm.encode .b1 = v then Eopt.encode (some (wR1[rem]'(by omega))) b
        else if Esm.encode .b2 = v then Eopt.encode (some (wR2[rem]'(by omega))) b
        else false
      (unboundedDNF fn fun t => ⟨src.val * Esm.width + t.val, by
        have : src.val * Esm.width + t.val < r * Esm.width := by
          calc src.val * Esm.width + t.val < src.val * Esm.width + Esm.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (src.val + 1) * Esm.width := by ring
            _ ≤ r * Esm.width := Nat.mul_le_mul_right _ src.isLt
        omega⟩).toCircuit

/-- Depth bound `≤ 7` for `smMapOutBit`. -/
theorem smMapOutBit_depth_le {α : Type*}
    (Esm : AlphabetEncoding SMAlphabet) (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    {n r p : ℕ} (hmul : r * Esm.width = n) (hpr : p ≤ r)
    (idx : Fin ((p + 1 + (r - p) * M) * Eopt.width)) :
    (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos hmul hpr idx).depth ≤ 7 := by
  unfold smMapOutBit; dsimp only
  by_cases hq1 : idx.val / Eopt.width < p
  · simp only [hq1, ↓reduceDIte]
    refine (Formula.depth_toCircuit_le _).trans ?_
    rw [Formula.depth_gate]
    refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
    have hbr : ∀ {m' : ℕ} (f : Fin m' → Formula Unbounded.signature n),
        (∀ i, (f i).depth ≤ 5) →
          (Formula.gate (σ := Unbounded.signature) (.or m') f).depth ≤ 6 := fun f hf => by
      rw [Formula.depth_gate]; exact Nat.add_le_add_right (Finset.sup_le fun i _ => hf i) 1
    have h4 : ∀ (a b c d : Formula Unbounded.signature n),
        a.depth ≤ 4 → b.depth ≤ 4 → c.depth ≤ 4 → d.depth ≤ 4 →
        (Formula.gate (σ := Unbounded.signature) (.and 4) ![a, b, c, d]).depth ≤ 5 :=
      fun a b c d ha hb hc hd => by
        rw [Formula.depth_gate]
        refine Nat.add_le_add_right (Finset.sup_le fun s _ => ?_) 1
        rcases s with ⟨_ | _ | _ | _ | _, hs⟩
        · exact ha
        · exact hb
        · exact hc
        · exact hd
        · change _ < 4 at hs; omega
    fin_cases j
    · refine hbr _ fun off => ?_
      by_cases hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + k ≤ p
      · simp only [hle, and_self, ↓reduceDIte]
        refine h4 _ _ _ _ ((depth_unboundedDNF_le _ _).trans (by decide)) ?_ ?_ ?_
        · rw [Formula.depth_gate]
          exact Nat.add_le_add_right (Finset.sup_le fun t _ => depth_unboundedDNF_le _ _) 1
        · split_ifs
          · exact (depth_unboundedDNF_le _ _).trans (by decide)
          · simp [Formula.depth_gate]
        · split_ifs <;> simp [Formula.depth_gate]
      · simp only [hle, ↓reduceDIte, Formula.depth_gate]; simp
    · refine hbr _ fun off => ?_
      by_cases hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + l ≤ p
      · simp only [hle, and_self, ↓reduceDIte]
        refine h4 _ _ _ _ ((depth_unboundedDNF_le _ _).trans (by decide)) ?_ ?_ ?_
        · rw [Formula.depth_gate]
          exact Nat.add_le_add_right (Finset.sup_le fun t _ => depth_unboundedDNF_le _ _) 1
        · split_ifs
          · exact (depth_unboundedDNF_le _ _).trans (by decide)
          · simp [Formula.depth_gate]
        · split_ifs <;> simp [Formula.depth_gate]
      · simp only [hle, ↓reduceDIte, Formula.depth_gate]; simp
  · simp only [hq1, ↓reduceDIte]
    by_cases hq2 : idx.val / Eopt.width = p
    · simp only [hq2, ↓reduceDIte]
      exact (Unbounded.depth_constCircuit_le _).trans (by decide)
    · simp only [hq2, ↓reduceDIte]
      exact (Formula.depth_toCircuit_le _).trans ((depth_unboundedDNF_le _ _).trans (by decide))

/-- Constant-size bound for `smMapOutBit`. -/
theorem smMapOutBit_size_le {α : Type*}
    (Esm : AlphabetEncoding SMAlphabet) (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    {n r p : ℕ} (hmul : r * Esm.width = n) (hpr : p ≤ r)
    (idx : Fin ((p + 1 + (r - p) * M) * Eopt.width)) :
    (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos hmul hpr idx).size ≤
      (k + l + 1) * ((k + l + 3) * (2 ^ Esm.width * (Esm.width + 1) + 1) + 4) + 3 := by
  let K := 2 ^ Esm.width * (Esm.width + 1) + 1
  unfold smMapOutBit; dsimp only
  by_cases hq1 : idx.val / Eopt.width < p
  · simp only [hq1, ↓reduceDIte]
    rw [Formula.size_toCircuit]
    simp only [Formula.size_gate, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hadd : ∀ a b : ℕ, a ≤ k * ((k + l + 3) * K + 4) → b ≤ l * ((k + l + 3) * K + 4) →
        (a + 1) + (b + 1) + 1 ≤ (k + l + 1) * ((k + l + 3) * K + 4) + 3 := by
      intro a b ha hb; nlinarith
    have h4 : ∀ {m : ℕ}, m ≤ k + l → ∀ (a b c d : Formula Unbounded.signature n),
        a.size ≤ K → b.size ≤ m * K + 1 → c.size ≤ K → d.size ≤ 1 →
        (Formula.gate (σ := Unbounded.signature) (.and 4) ![a, b, c, d]).size ≤
          (k + l + 3) * K + 4 := by
      intro m hm a b c d ha hb hc hd
      rw [Formula.size_gate, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hmk : m * K ≤ (k + l) * K := Nat.mul_le_mul_right K hm
      have h3 : (k + l + 3) * K = (k + l) * K + 3 * K := by ring
      linarith
    refine hadd _ _ ?_ ?_
    · calc ∑ off : Fin k, _ ≤ ∑ _ : Fin k, ((k + l + 3) * K + 4) := by
            refine Finset.sum_le_sum fun off _ => ?_
            by_cases hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + k ≤ p
            · simp only [hle, and_self, ↓reduceDIte]
              refine h4 (m := k - 1) (by omega) _ _ _ _ (size_unboundedDNF_le _ _) ?_ ?_ ?_
              · rw [Formula.size_gate]
                refine Nat.add_le_add_right ?_ 1
                calc ∑ _ : Fin (k - 1), _ ≤ ∑ _ : Fin (k - 1), K :=
                      Finset.sum_le_sum fun _ _ => size_unboundedDNF_le _ _
                  _ = (k - 1) * K := by simp
              · split_ifs
                · exact size_unboundedDNF_le _ _
                · simp [Formula.size_gate, K]
              · split_ifs <;> simp [Formula.size_gate]
            · simp only [hle, ↓reduceDIte, Formula.size_gate]; simp
        _ = k * ((k + l + 3) * K + 4) := by simp
    · calc ∑ off : Fin l, _ ≤ ∑ _ : Fin l, ((k + l + 3) * K + 4) := by
            refine Finset.sum_le_sum fun off _ => ?_
            by_cases hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + l ≤ p
            · simp only [hle, and_self, ↓reduceDIte]
              refine h4 (m := l - 1) (by omega) _ _ _ _ (size_unboundedDNF_le _ _) ?_ ?_ ?_
              · rw [Formula.size_gate]
                refine Nat.add_le_add_right ?_ 1
                calc ∑ _ : Fin (l - 1), _ ≤ ∑ _ : Fin (l - 1), K :=
                      Finset.sum_le_sum fun _ _ => size_unboundedDNF_le _ _
                  _ = (l - 1) * K := by simp
              · split_ifs
                · exact size_unboundedDNF_le _ _
                · simp [Formula.size_gate, K]
              · split_ifs <;> simp [Formula.size_gate]
            · simp only [hle, ↓reduceDIte, Formula.size_gate]; simp
        _ = l * ((k + l + 3) * K + 4) := by simp
  · simp only [hq1, ↓reduceDIte]
    by_cases hq2 : idx.val / Eopt.width = p
    · simp only [hq2, ↓reduceDIte, Unbounded.size_constCircuit]; omega
    · simp only [hq2, ↓reduceDIte, Formula.size_toCircuit]
      have hK1 : K ≤ (k + l + 3) * K + 4 := by
        have h3 : 1 ≤ k + l + 3 := by omega
        nlinarith
      have hK2 : (k + l + 3) * K + 4 ≤ (k + l + 1) * ((k + l + 3) * K + 4) + 3 := by
        have h1 : 1 ≤ k + l + 1 := by omega
        nlinarith
      exact (size_unboundedDNF_le _ _).trans (hK1.trans hK2)

/-- Bit-exact evaluation of `smMapOutBit` against `smMapOutBitBool`. -/
theorem smMapOutBit_eval {α : Type*}
    (Esm : AlphabetEncoding SMAlphabet) (Eopt : AlphabetEncoding (Option α))
    (k l : ℕ) (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    {M : ℕ} (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hMpos : 0 < M)
    {n r p : ℕ} (hmul : r * Esm.width = n) (hpr : p ≤ r)
    (w : Fin r → SMAlphabet) (x : BitString n)
    (hw : List.ofFn x = encodeWord Esm (List.ofFn w))
    (idx : Fin ((p + 1 + (r - p) * M) * Eopt.width)) :
    (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos hmul hpr idx).eval
        Unbounded.interpretation x 0 =
      smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hMpos
        (List.ofFn w) p (by simpa using hpr) (Fin.cast (by simp) idx) := by
  have hblock : ∀ (pos : Fin r),
      (fun t : Fin Esm.width => x ⟨pos.val * Esm.width + t.val, by
        have : pos.val * Esm.width + t.val < r * Esm.width := by
          calc pos.val * Esm.width + t.val < pos.val * Esm.width + Esm.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (pos.val + 1) * Esm.width := by ring
            _ ≤ r * Esm.width := Nat.mul_le_mul_right _ pos.isLt
        omega⟩) = Esm.encode (w pos) := by
    intro pos; funext t
    have hlt : pos.val * Esm.width + t.val < n := by
      have : pos.val * Esm.width + t.val < r * Esm.width := by
        calc pos.val * Esm.width + t.val < pos.val * Esm.width + Esm.width :=
              Nat.add_lt_add_left t.isLt _
          _ = (pos.val + 1) * Esm.width := by ring
          _ ≤ r * Esm.width := Nat.mul_le_mul_right _ pos.isLt
      omega
    have h1 := congrArg (fun z : List Bool => z[pos.val * Esm.width + t.val]?) hw
    rw [List.getElem?_eq_getElem (by simp [hlt]),
      List.getElem?_eq_getElem (by simp [hmul, hlt]),
      List.getElem_ofFn, encodeWord_ofFn_getElem Esm w pos t (by simp [hmul, hlt])] at h1
    exact Option.some.inj h1
  have heqLet : ∀ (pos : ℕ) (hpos : pos < r) (ch : SMAlphabet),
      (unboundedDNF (fun v => decide (Esm.encode ch = v)) fun t : Fin Esm.width =>
        ⟨pos * Esm.width + t.val, by
          have : pos * Esm.width + t.val < r * Esm.width := by
            calc pos * Esm.width + t.val < pos * Esm.width + Esm.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (pos + 1) * Esm.width := by ring
              _ ≤ r * Esm.width := Nat.mul_le_mul_right _ hpos
          omega⟩).eval Unbounded.interpretation x = decide (w ⟨pos, hpos⟩ = ch) := by
    intro pos hpos ch
    rw [eval_unboundedDNF, hblock ⟨pos, hpos⟩, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => (Esm.injective h).symm, fun h => by rw [h]⟩
  unfold smMapOutBit smMapOutBitBool
  dsimp only [Fin.val_cast]
  by_cases hq1 : idx.val / Eopt.width < p
  · simp only [hq1, ↓reduceDIte]
    rw [Formula.eval_toCircuit, Formula.eval_gate, Unbounded.interpretation_or, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Formula.eval_gate, Unbounded.interpretation_or]
    let selPos (pos : Fin r) : Fin Esm.width → Fin n := fun t =>
      ⟨pos.val * Esm.width + t.val, by
        have : pos.val * Esm.width + t.val < r * Esm.width := by
          calc pos.val * Esm.width + t.val < pos.val * Esm.width + Esm.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (pos.val + 1) * Esm.width := by ring
            _ ≤ r * Esm.width := Nat.mul_le_mul_right _ pos.isLt
        omega⟩
    have hbr_iff : ∀ {len : ℕ} (wL : List α) (hL : wL.length = len) (off : Fin len),
        (if hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + len ≤ p then
          Formula.gate (σ := Unbounded.signature) (.and 4) ![
            unboundedDNF (fun v => decide (Esm.encode .a = v))
              (selPos ⟨idx.val / Eopt.width - off.val, by omega⟩),
            Formula.gate (σ := Unbounded.signature) (.and (len - 1)) fun s : Fin (len - 1) =>
              unboundedDNF (fun v => decide (Esm.encode .c = v))
                (selPos ⟨idx.val / Eopt.width - off.val + 1 + s.val, by omega⟩),
            if hltp : idx.val / Eopt.width - off.val + len < p then
              unboundedDNF (fun v => decide (Esm.encode .a = v))
                (selPos ⟨idx.val / Eopt.width - off.val + len, by omega⟩)
            else Formula.gate (σ := Unbounded.signature) (.and 0) Fin.elim0,
            if Eopt.encode (some (wL[off.val]'(by omega)))
                ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩ then
              Formula.gate (σ := Unbounded.signature) (.and 0) Fin.elim0
            else Formula.gate (σ := Unbounded.signature) (.or 0) Fin.elim0]
        else Formula.gate (σ := Unbounded.signature) (.or 0) Fin.elim0).eval
          Unbounded.interpretation x = true ↔
        (if hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + len ≤ p then
          decide ((List.ofFn w)[idx.val / Eopt.width - off.val]'(by simp; omega) = .a) &&
          decide (∀ s : Fin (len - 1),
            (List.ofFn w)[idx.val / Eopt.width - off.val + 1 + s.val]'(by simp; omega) = .c) &&
          (if hltp : idx.val / Eopt.width - off.val + len < p then
            decide ((List.ofFn w)[idx.val / Eopt.width - off.val + len]'(by simp; omega) = .a)
          else true) &&
          Eopt.encode (some (wL[off.val]'(by omega)))
            ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
        else false) = true := by
      intro len wL hL off
      by_cases hle : off.val ≤ idx.val / Eopt.width ∧ idx.val / Eopt.width - off.val + len ≤ p
      · simp only [hle, and_self, ↓reduceDIte]
        rw [Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff]
        have h4_iff : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P =>
          ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩
        rw [h4_iff]
        dsimp only [selPos]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Formula.eval_gate,
          Unbounded.interpretation_and, decide_eq_true_iff, Bool.and_eq_true, List.getElem_ofFn]
        rw [heqLet (idx.val / Eopt.width - off.val) (by omega) .a, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨⟨⟨h1, fun s => ?_⟩, ?_⟩, ?_⟩
          · have hs := h2 s
            rw [heqLet (idx.val / Eopt.width - off.val + 1 + s.val) (by omega) .c,
              decide_eq_true_eq] at hs
            exact hs
          · by_cases hltp : idx.val / Eopt.width - off.val + len < p
            · simp only [hltp, ↓reduceDIte] at h3 ⊢
              rw [heqLet (idx.val / Eopt.width - off.val + len) (by omega) .a] at h3
              exact h3
            · simp only [hltp, ↓reduceDIte]
          · cases hb : Eopt.encode (some (wL[off.val]'(by omega)))
                ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
            · simp [hb, Unbounded.interpretation_or] at h4
            · rfl
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          refine ⟨h1, fun s => ?_, ?_, ?_⟩
          · rw [heqLet (idx.val / Eopt.width - off.val + 1 + s.val) (by omega) .c,
              decide_eq_true_eq]
            exact h2 s
          · by_cases hltp : idx.val / Eopt.width - off.val + len < p
            · simp only [hltp, ↓reduceDIte] at h3 ⊢
              rw [heqLet (idx.val / Eopt.width - off.val + len) (by omega) .a]
              exact h3
            · simp only [hltp, ↓reduceDIte, Formula.eval_gate, Unbounded.interpretation_and,
                decide_eq_true_iff]
              exact fun i => i.elim0
          · simp [h4]
      · simp only [hle, ↓reduceDIte, Formula.eval_gate, Unbounded.interpretation_or,
          decide_eq_true_iff, Bool.false_eq_true, iff_false, not_exists]
        exact fun i => i.elim0
    constructor
    · rintro (⟨off, hoff⟩ | ⟨off, hoff⟩)
      · left; exact ⟨off, (hbr_iff wL1 hL1 off).mp hoff⟩
      · right; exact ⟨off, (hbr_iff wL2 hL2 off).mp hoff⟩
    · rintro (⟨off, hoff⟩ | ⟨off, hoff⟩)
      · left; exact ⟨off, (hbr_iff wL1 hL1 off).mpr hoff⟩
      · right; exact ⟨off, (hbr_iff wL2 hL2 off).mpr hoff⟩
  · simp only [hq1, ↓reduceDIte]
    by_cases hq2 : idx.val / Eopt.width = p
    · simp only [hq2, ↓reduceDIte, Unbounded.eval_constCircuit]
    · simp only [hq2, ↓reduceDIte]
      rw [Formula.eval_toCircuit, eval_unboundedDNF]
      have hoff_lt : idx.val / Eopt.width - (p + 1) < (r - p) * M := by
        have hq := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
        omega
      have hsrc_lt : p + (idx.val / Eopt.width - (p + 1)) / M < r := by
        have hdiv := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff_lt (Nat.mul_comm _ _))
        omega
      have hsrc := hblock ⟨p + (idx.val / Eopt.width - (p + 1)) / M, hsrc_lt⟩
      dsimp only at hsrc ⊢
      rw [hsrc]
      have h1 : (Esm.encode .b1 = Esm.encode (w ⟨p + (idx.val / Eopt.width - (p + 1)) / M,
          hsrc_lt⟩)) ↔ (w ⟨p + (idx.val / Eopt.width - (p + 1)) / M, hsrc_lt⟩ = .b1) :=
        ⟨fun h => (Esm.injective h).symm, fun h => by rw [h]⟩
      have h2 : (Esm.encode .b2 = Esm.encode (w ⟨p + (idx.val / Eopt.width - (p + 1)) / M,
          hsrc_lt⟩)) ↔ (w ⟨p + (idx.val / Eopt.width - (p + 1)) / M, hsrc_lt⟩ = .b2) :=
        ⟨fun h => (Esm.injective h).symm, fun h => by rw [h]⟩
      simp [h1, h2]

private theorem smBlock_map_length {α : Type*} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {wL1 wL2 : List α} (hL1 : wL1.length = k) (hL2 : wL2.length = l) (xs : List Bool) :
    (xs.flatMap fun b => if b then wL1 else wL2).length =
      (xs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.length_append, ih]
    cases b <;> simp [hL1, hL2, smLeftBlock_length hk, smLeftBlock_length hl]

/-- Unique block-cover lemma on `u = xs.flatMap (if · then smLeftBlock k else smLeftBlock l)`:
for `q < u.length`, there exists a unique `(flag, off)` covering `q`, matching
`(xs.flatMap (if · then wL1 else wL2))[q]`. -/
theorem smBlock_cover {α : Type*} {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (_hne : k ≠ l)
    {wL1 wL2 : List α} (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    (xs : List Bool) (q : ℕ)
    (hq : q < (xs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length) :
    let u := xs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l
    let u' := xs.flatMap fun b => if b then wL1 else wL2
    u'.length = u.length ∧
    ∃ (flag : Bool) (off : ℕ) (hoff : off < (if flag then k else l))
      (_h1 : off ≤ q) (h2 : q - off + (if flag then k else l) ≤ u.length),
      u[q - off]'(by cases flag <;> simp at hoff h2 ⊢ <;> omega) = .a ∧
      (∀ s, (hs : s < (if flag then k else l) - 1) →
        u[q - off + 1 + s]'(by cases flag <;> simp at hs h2 ⊢ <;> omega) = .c) ∧
      (q - off + (if flag then k else l) = u.length ∨
        ∃ hlt : q - off + (if flag then k else l) < u.length,
          u[q - off + (if flag then k else l)]'hlt = .a) ∧
      u'[q]'(by rw [smBlock_map_length hk hl hL1 hL2 xs]; exact hq) =
        (if flag then wL1 else wL2)[off]'(by cases flag <;> simp [hL1,
          hL2] at hoff ⊢ <;> omega) := by
  have hlen : (xs.flatMap fun b => if b then wL1 else wL2).length =
      (xs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length :=
    smBlock_map_length hk hl hL1 hL2 xs
  refine ⟨hlen, ?_⟩
  clear hlen
  induction xs generalizing q with
  | nil => simp at hq
  | cons b rest ih =>
    simp only [List.flatMap_cons] at hq ⊢
    have hblk_len : (if b then smLeftBlock k else smLeftBlock l).length = if b then k else l := by
      cases b <;> simp [smLeftBlock_length hk, smLeftBlock_length hl]
    have hblk'_len : (if b then wL1 else wL2).length = if b then k else l := by
      cases b <;> simp [hL1, hL2]
    have hd_pos : 0 < if b then k else l := by cases b <;> simpa
    by_cases hlt : q < (if b then smLeftBlock k else smLeftBlock l).length
    · refine ⟨b, q, by omega, le_rfl,
        by simp only [List.length_append, Nat.sub_self, zero_add]; omega,
        ?_, ?_, ?_, ?_⟩
      · simp only [Nat.sub_self]
        rw [List.getElem_append_left (by omega)]
        cases b <;> simp [smLeftBlock_eq]
      · intro s hs
        simp only [Nat.sub_self, zero_add]
        rw [List.getElem_append_left (by omega)]
        simp only [show 1 + s = s + 1 by omega]
        cases b <;> simp [smLeftBlock_eq]
      · cases rest with
        | nil =>
          left
          simp only [List.flatMap_nil, List.append_nil, Nat.sub_self, zero_add]
          exact hblk_len.symm
        | cons b' rest' =>
          right
          have hlt2 : q - q + (if b then k else l) <
              ((if b then smLeftBlock k else smLeftBlock l) ++
                (b' :: rest').flatMap fun b =>
                  if b then smLeftBlock k else smLeftBlock l).length := by
            simp only [Nat.sub_self, zero_add, List.length_append, List.flatMap_cons]
            have h1 : 0 < (if b' then smLeftBlock k else smLeftBlock l).length := by
              cases b' <;> simp [smLeftBlock_eq]
            omega
          refine ⟨hlt2, ?_⟩
          have hge_b : (if b then smLeftBlock k else smLeftBlock l).length ≤
              q - q + (if b then k else l) := by omega
          rw [List.getElem_append_right hge_b]
          have h0 : q - q + (if b then k else l) -
              (if b then smLeftBlock k else smLeftBlock l).length = 0 := by omega
          simp only [h0, List.flatMap_cons]
          cases b' <;> simp [smLeftBlock_eq]
      · rw [List.getElem_append_left (by omega)]
    · have hge : (if b then smLeftBlock k else smLeftBlock l).length ≤ q := Nat.le_of_not_lt hlt
      obtain ⟨flag, off, hoff, hle1, hle2, ha, hc, hend, hget⟩ :=
        ih (q - (if b then smLeftBlock k else smLeftBlock l).length)
          (by simp only [List.length_append] at hq; omega)
      have hsub_eq : q - off = (if b then smLeftBlock k else smLeftBlock l).length +
          (q - (if b then smLeftBlock k else smLeftBlock l).length - off) := by omega
      refine ⟨flag, off, hoff, by omega, by simp only [List.length_append]; omega, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simpa [show q - off - (if b then smLeftBlock k else smLeftBlock l).length =
            q - (if b then smLeftBlock k else smLeftBlock l).length - off by omega] using ha
      · intro s hs
        rw [List.getElem_append_right (by omega)]
        simpa [show q - off + 1 + s - (if b then smLeftBlock k else smLeftBlock l).length =
            q - (if b then smLeftBlock k else smLeftBlock l).length - off + 1 + s by omega] using
          hc s hs
      · rcases hend with heq | ⟨hlt2, ha2⟩
        · left; simp only [List.length_append]; omega
        · right
          refine ⟨by simp only [List.length_append]; omega, ?_⟩
          rw [List.getElem_append_right (by omega)]
          simpa [show q - off + (if flag then k else l) -
              (if b then smLeftBlock k else smLeftBlock l).length =
              q - (if b then smLeftBlock k else smLeftBlock l).length - off +
                (if flag then k else l) by omega] using ha2
      · rw [List.getElem_append_right (by omega)]
        simpa [show q - (if b then wL1 else wL2).length =
            q - (if b then smLeftBlock k else smLeftBlock l).length by omega] using hget

/-- Uniqueness of the block cover `(flag, off)` at position `q < p` in `smMapOutBitBool`. -/
theorem smBlock_cover_unique {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hne : k ≠ l)
    (u : List SMAlphabet) (q : ℕ)
    (f₁ f₂ : Bool) (o₁ o₂ : ℕ)
    (ho₁ : o₁ < if f₁ then k else l) (ho₂ : o₂ < if f₂ then k else l)
    (hq₁ : o₁ ≤ q) (hq₂ : o₂ ≤ q)
    (hb₁ : q - o₁ + (if f₁ then k else l) ≤ u.length)
    (hb₂ : q - o₂ + (if f₂ then k else l) ≤ u.length)
    (ha₁ : u[q - o₁]'(by cases f₁ <;> simp at ho₁ hb₁ ⊢ <;> omega) = .a)
    (ha₂ : u[q - o₂]'(by cases f₂ <;> simp at ho₂ hb₂ ⊢ <;> omega) = .a)
    (hc₁ : ∀ s, (hs : s < (if f₁ then k else l) - 1) →
      u[q - o₁ + 1 + s]'(by cases f₁ <;> simp at ho₁ hb₁ hs ⊢ <;> omega) = .c)
    (hc₂ : ∀ s, (hs : s < (if f₂ then k else l) - 1) →
      u[q - o₂ + 1 + s]'(by cases f₂ <;> simp at ho₂ hb₂ hs ⊢ <;> omega) = .c)
    (he₁ : q - o₁ + (if f₁ then k else l) = u.length ∨
      ∃ h : q - o₁ + (if f₁ then k else l) < u.length, u[q - o₁ + (if f₁ then k else l)]'h = .a)
    (he₂ : q - o₂ + (if f₂ then k else l) = u.length ∨
      ∃ h : q - o₂ + (if f₂ then k else l) < u.length, u[q - o₂ + (if f₂ then k else l)]'h = .a) :
    f₁ = f₂ ∧ o₁ = o₂ := by
  let len₁ := if f₁ then k else l
  let len₂ := if f₂ then k else l
  have hlen₁_pos : 0 < len₁ := by cases f₁ <;> simpa [len₁]
  have hlen₂_pos : 0 < len₂ := by cases f₂ <;> simpa [len₂]
  let i₁ := q - o₁
  let i₂ := q - o₂
  have hi_eq : i₁ = i₂ := by
    by_contra hne_i
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have h1 := hc₁ (i₂ - i₁ - 1) (by omega)
      have h1' : u[q - o₂]'(by omega) = .c := by
        convert h1 using 2; simp only [i₁, i₂]; omega
      rw [ha₂] at h1'; cases h1'
    · have h2 := hc₂ (i₁ - i₂ - 1) (by omega)
      have h2' : u[q - o₁]'(by omega) = .c := by
        convert h2 using 2; simp only [i₁, i₂]; omega
      rw [ha₁] at h2'; cases h2'
  have ho_eq : o₁ = o₂ := by dsimp only [i₁, i₂] at hi_eq; omega
  have hlen_eq : len₁ = len₂ := by
    by_contra hne_l
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · have hlt_u : i₁ + len₁ < u.length := by dsimp only [i₁, i₂] at hi_eq; omega
      have ha_end : u[i₁ + len₁]'hlt_u = .a := by
        rcases he₁ with h | ⟨_, h⟩
        · omega
        · exact h
      have hc_end := hc₂ (len₁ - 1) (by omega)
      have hc_end' : u[i₁ + len₁]'hlt_u = .c := by
        convert hc_end using 2; dsimp only [i₁, i₂] at hi_eq ⊢; omega
      rw [ha_end] at hc_end'; cases hc_end'
    · have hlt_u : i₂ + len₂ < u.length := by dsimp only [i₁, i₂] at hi_eq; omega
      have ha_end : u[i₂ + len₂]'hlt_u = .a := by
        rcases he₂ with h | ⟨_, h⟩
        · omega
        · exact h
      have hc_end := hc₁ (len₂ - 1) (by omega)
      have hc_end' : u[i₂ + len₂]'hlt_u = .c := by
        convert hc_end using 2; dsimp only [i₁, i₂] at hi_eq ⊢; omega
      rw [ha_end] at hc_end'; cases hc_end'
  refine ⟨?_, ho_eq⟩
  cases f₁ <;> cases f₂ <;> simp only [len₁, len₂, ↓reduceIte, Bool.false_eq_true] at hlen_eq
  · rfl
  · exact absurd hlen_eq.symm hne
  · exact absurd hlen_eq hne
  · rfl


/-- Computable Boolean checker for `WellMatched V w`. -/
def isWellMatchedBool {α : Type*} (V : VPAlphabet α) (w : List α) : Bool :=
  let rec go : List α → ℤ → Bool
    | [], h => decide (h = 0)
    | a :: rest, h =>
      let h' := h + V.letterDelta a
      if h' < 0 then false else go rest h'
  go w 0

theorem isWellMatchedBool_iff {α : Type*} (V : VPAlphabet α) (w : List α) :
    isWellMatchedBool V w = true ↔ WellMatched V w := by
  have hgo : ∀ (l : List α) (h : ℤ), 0 ≤ h →
      (isWellMatchedBool.go V l h = true ↔
        h + heightDelta V l = 0 ∧ ∀ p q, l = p ++ q → 0 ≤ h + heightDelta V p) := by
    intro l
    induction l with
    | nil =>
      intro h hh
      simp only [isWellMatchedBool.go, decide_eq_true_eq, WellMatched.nil.heightDelta_eq_zero,
        add_zero]
      constructor
      · rintro rfl; refine ⟨rfl, fun p q hpq => ?_⟩
        cases p with
        | nil => simp [WellMatched.nil.heightDelta_eq_zero]
        | cons _ _ => simp at hpq
      · exact fun ⟨h0, _⟩ => h0
    | cons a rest ih =>
      intro h hh
      unfold isWellMatchedBool.go
      dsimp only
      split_ifs with hneg
      · simp only [false_iff]
        rintro ⟨_, hpref⟩
        have := hpref [a] rest rfl
        rw [heightDelta_singleton] at this; omega
      · rw [ih (h + V.letterDelta a) (by omega)]
        rw [heightDelta_cons]
        constructor
        · rintro ⟨h0, hpref⟩
          refine ⟨by omega, fun p q hpq => ?_⟩
          cases p with
          | nil => simpa [WellMatched.nil.heightDelta_eq_zero] using hh
          | cons a' p' =>
            injection hpq with ha hp
            subst ha
            have := hpref p' q hp
            rw [heightDelta_cons]; omega
        · rintro ⟨h0, hpref⟩
          refine ⟨by omega, fun p' q' hpq => ?_⟩
          have := hpref (a :: p') q' (by rw [hpq]; rfl)
          rw [heightDelta_cons] at this; omega
  rw [isWellMatchedBool, hgo w 0 le_rfl, wellMatched_iff_heightDelta]
  simp

/-- Computable enumeration of all words of exact length `n` over a `FinEnum` alphabet `α`. -/
def wordsOfExactLen {α : Type} [FinEnum α] : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (FinEnum.toList α).flatMap fun a => (wordsOfExactLen n).map (a :: ·)

theorem mem_wordsOfExactLen {α : Type} [FinEnum α] (n : ℕ) (w : List α) :
    w ∈ wordsOfExactLen (α := α) n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfExactLen]
  | succ n ih =>
    simp only [wordsOfExactLen, List.mem_flatMap, List.mem_map, FinEnum.mem_toList, true_and]
    constructor
    · rintro ⟨a, w', hw', rfl⟩; simp [(ih w').mp hw']
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons a w' => exact ⟨a, w', (ih w').mpr (by simpa using hlen), rfl⟩

/-- Deterministic split-and-map language reduced in constant depth to `L_target`. -/
def smMapLangDet {α : Type} (Eopt : AlphabetEncoding (Option α))
    {k l M : ℕ} (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hM_pos : 0 < M)
    (L_target : Language (Option α)) : Language SMAlphabet :=
  { w | ∃ (p : ℕ) (hp1 : 1 ≤ p) (hpr : p ≤ w.length),
      (∀ j : Fin w.length,
        if j.val < p then w[j] = .a ∨ w[j] = .c else w[j] = .b1 ∨ w[j] = .b2) ∧
      (encodeLang Eopt L_target).slice ((p + 1 + (w.length - p) * M) * Eopt.width)
        (smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos w p hpr) = true }

/-- Membership characterization for `smMapLangDet`. -/
theorem mem_smMapLangDet {α : Type} (Eopt : AlphabetEncoding (Option α))
    {k l M : ℕ} (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hM_pos : 0 < M)
    (L_target : Language (Option α)) (w : List SMAlphabet) :
    w ∈ smMapLangDet Eopt wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos L_target ↔
      ∃ (p : ℕ) (_ : 1 ≤ p) (hpr : p ≤ w.length),
        (∀ j : Fin w.length,
          if j.val < p then w[j] = .a ∨ w[j] = .c else w[j] = .b1 ∨ w[j] = .b2) ∧
        (encodeLang Eopt L_target).slice ((p + 1 + (w.length - p) * M) * Eopt.width)
          (smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos w p hpr) = true := by
  have _ := Eopt.width; rfl

/-- Constant-depth reduction from `smMapLangDet` to `L_target` using `smMapOutBit`. -/
theorem smMapLangDet_cdReduces {α : Type}
    (Esm : AlphabetEncoding SMAlphabet) (Eopt : AlphabetEncoding (Option α))
    {k l M : ℕ} (wL1 wL2 wR1 wR2 : List α)
    (hL1 : wL1.length = k) (hL2 : wL2.length = l)
    (hR1 : wR1.length = M) (hR2 : wR2.length = M) (hM_pos : 0 < M)
    (L_target : Language (Option α)) :
    CDReduces Esm Eopt
      (smMapLangDet Eopt wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos L_target) L_target := by
  let K := 2 ^ Esm.width * (Esm.width + 1) + 1
  let Cbit := (k + l + 1) * ((k + l + 3) * K + 4) + 3
  let Cvalid := 2 ^ Esm.width * (Esm.width + 1) + 1
  refine ⟨11,
    fun n => n * Cvalid + (n + 1) * (n * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6) + 4,
    fun n => (n + 1 + n * M) * Eopt.width, by fun_prop, by fun_prop, fun n => ?_⟩
  by_cases hdiv : Esm.width ∣ n ∧ 1 ≤ n / Esm.width
  · obtain ⟨⟨r, hr⟩, hrpos⟩ := hdiv
    have hr_eq : n / Esm.width = r := by rw [hr, Nat.mul_div_cancel_left r Esm.pos]
    have hr1 : 1 ≤ r := hr_eq ▸ hrpos
    have hmul : r * Esm.width = n := by rw [hr, Nat.mul_comm]
    have hr_le : r ≤ n := by have := Esm.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    let validC : Circuit unboundedOracleSignature n 1 :=
      ((validEncodingCircuit Esm r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
    let pBranch : Fin r → Circuit unboundedOracleSignature n 1 := fun p0 =>
      let p : ℕ := p0.val + 1
      have hpr : p ≤ r := p0.isLt
      let splitCheck : Fin r → Formula Unbounded.signature n := fun j =>
        let fn : BitString Esm.width → Bool :=
          if j.val < p then fun v => decide (Esm.encode .a = v ∨ Esm.encode .c = v)
          else fun v => decide (Esm.encode .b1 = v ∨ Esm.encode .b2 = v)
        unboundedDNF fn fun t => ⟨j.val * Esm.width + t.val, by
          have : j.val * Esm.width + t.val < r * Esm.width := by
            calc j.val * Esm.width + t.val < j.val * Esm.width + Esm.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (j.val + 1) * Esm.width := by ring
              _ ≤ r * Esm.width := Nat.mul_le_mul_right _ j.isLt
          omega⟩
      let splitC : Circuit unboundedOracleSignature n 1 :=
        (Formula.gate (σ := Unbounded.signature) (.and r) splitCheck).toCircuit.mapOp
          toUnboundedOracle
      let outLen : ℕ := p + 1 + (r - p) * M
      let qC : Circuit unboundedOracleSignature n 1 :=
        (Circuit.oneGate (σ := unboundedOracleSignature) (.query (outLen * Eopt.width)) id).comp
          ((Circuit.pi (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
            hmul hpr)).mapOp toUnboundedOracle)
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl splitC qC
    let orC : Circuit unboundedOracleSignature n 1 :=
      ((Circuit.oneGate (σ := Unbounded.signature) (.or r) id).mapOp toUnboundedOracle).comp
        (Circuit.pi pBranch)
    let fullC : Circuit unboundedOracleSignature n 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC orC
    refine ⟨fullC, fun z => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
        Language.slice_eq_true_iff, mem_encodeLang_iff]
      have hvalid : validC.eval (unboundedOracleInterp (encodeLang Eopt L_target)) z 0 = true ↔
          ∃ w : Fin r → SMAlphabet, List.ofFn z = encodeWord Esm (List.ofFn w) := by
        simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp]
        rw [eval_validEncodingCircuit]
        constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩
        · refine List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_
          have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]),
            List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
        · refine List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_
          have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
      have hor : ∀ (w : Fin r → SMAlphabet), List.ofFn z = encodeWord Esm (List.ofFn w) →
          (orC.eval (unboundedOracleInterp (encodeLang Eopt L_target)) z 0 = true ↔
            List.ofFn w ∈ smMapLangDet Eopt wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos L_target) := by
        intro w hw
        have hblock : ∀ (j : Fin r),
            (fun t : Fin Esm.width => z ⟨j.val * Esm.width + t.val, by
              have : j.val * Esm.width + t.val < r * Esm.width := by
                calc j.val * Esm.width + t.val < j.val * Esm.width + Esm.width :=
                      Nat.add_lt_add_left t.isLt _
                  _ = (j.val + 1) * Esm.width := by ring
                  _ ≤ r * Esm.width := Nat.mul_le_mul_right _ j.isLt
              omega⟩) = Esm.encode (w j) := by
          intro j; funext t
          have hlt : j.val * Esm.width + t.val < n := by
            have : j.val * Esm.width + t.val < r * Esm.width := by
              calc j.val * Esm.width + t.val < j.val * Esm.width + Esm.width :=
                    Nat.add_lt_add_left t.isLt _
                _ = (j.val + 1) * Esm.width := by ring
                _ ≤ r * Esm.width := Nat.mul_le_mul_right _ j.isLt
            omega
          have h1 := congrArg (fun l : List Bool => l[j.val * Esm.width + t.val]?) hw
          rw [List.getElem?_eq_getElem (by simp [hlt]),
            List.getElem?_eq_getElem (by simp [hmul, hlt]),
            List.getElem_ofFn, encodeWord_ofFn_getElem Esm w j t (by simp [hmul, hlt])] at h1
          exact Option.some.inj h1
        simp only [orC, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
          Circuit.eval_oneGate, Unbounded.interpretation_or, decide_eq_true_iff, Circuit.eval_pi]
        have hbr : ∀ p0 : Fin r,
            (pBranch p0).eval (unboundedOracleInterp (encodeLang Eopt L_target)) z 0 = true ↔
            (∀ j : Fin (List.ofFn w).length,
              if j.val < p0.val + 1 then (List.ofFn w)[j] = .a ∨ (List.ofFn w)[j] = .c
              else (List.ofFn w)[j] = .b1 ∨ (List.ofFn w)[j] = .b2) ∧
            (encodeLang Eopt L_target).slice
              ((p0.val + 1 + 1 + ((List.ofFn w).length - (p0.val + 1)) * M) * Eopt.width)
              (smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
                (List.ofFn w) (p0.val + 1) (by rw [List.length_ofFn]; exact p0.isLt)) = true := by
          intro p0
          simp only [pBranch, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi]
          refine and_congr ?_ ?_
          · constructor
            · intro hall j
              have hj := hall ⟨j.val, by simpa using j.isLt⟩
              rw [hblock] at hj
              simp only [Fin.getElem_fin, List.getElem_ofFn]
              split_ifs at hj ⊢ <;> simp only [decide_eq_true_eq] at hj
              · rcases hj with h | h
                · exact Or.inl (Esm.injective h).symm
                · exact Or.inr (Esm.injective h).symm
              · rcases hj with h | h
                · exact Or.inl (Esm.injective h).symm
                · exact Or.inr (Esm.injective h).symm
            · intro hall j
              rw [hblock]
              have hj := hall ⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩
              simp only [Fin.getElem_fin, List.getElem_ofFn] at hj
              split_ifs at hj ⊢
              · rw [decide_eq_true_eq]; rcases hj with h | h <;> simp [h]
              · rw [decide_eq_true_eq]; rcases hj with h | h <;> simp [h]
          · simp only [id_eq, Language.slice_eq_true_iff]
            have hlist_eq :
                List.ofFn (fun idx : Fin ((p0.val + 1 + 1 + (r - (p0.val +
                  1)) * M) * Eopt.width) =>
                  (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos hmul p0.isLt
                    idx).eval Unbounded.interpretation z 0) =
                List.ofFn (smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
                  (List.ofFn w) (p0.val + 1) (by rw [List.length_ofFn]; exact p0.isLt)) := by
              refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
              rw [List.getElem_ofFn, List.getElem_ofFn]
              exact smMapOutBit_eval Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
                hmul p0.isLt w z hw ⟨t, by simpa using ht₁⟩
            rw [hlist_eq]
        simp_rw [hbr]
        constructor
        · rintro ⟨p0, hsp, hsl⟩
          exact ⟨p0.val + 1, by omega, by rw [List.length_ofFn]; exact p0.isLt, hsp, hsl⟩
        · rintro ⟨p, hp1, hpr, hsp, hsl⟩
          have hpr' : p ≤ r := by rwa [List.length_ofFn] at hpr
          let p0 : Fin r := ⟨p - 1, by omega⟩
          have hp0 : p0.val + 1 = p := Nat.sub_add_cancel hp1
          have htrans : ∀ p' (hp' : p' ≤ (List.ofFn w).length), p' = p →
              (encodeLang Eopt L_target).slice
                ((p' + 1 + ((List.ofFn w).length - p') * M) * Eopt.width)
                (smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
                  (List.ofFn w) p' hp') = true := by
            intro p' hp' heq; subst heq; exact hsl
          exact ⟨p0, by simpa [hp0] using hsp,
            htrans (p0.val + 1) (by rw [List.length_ofFn]; exact p0.isLt) hp0⟩
      constructor
      · rintro ⟨hv, ho⟩
        obtain ⟨w, hw⟩ := hvalid.mp hv
        exact ⟨List.ofFn w, (hor w hw).mp ho, hw.symm⟩
      · rintro ⟨u0, huL, huenc⟩
        have hulen : u0.length = r := by
          have := congrArg List.length huenc
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right Esm.pos this
        let wf : Fin r → SMAlphabet := fun i => u0[i.val]'(by omega)
        have hwf : List.ofFn wf = u0 :=
          List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [wf]
        have hw : List.ofFn z = encodeWord Esm (List.ofFn wf) := by rw [hwf, huenc]
        exact ⟨hvalid.mpr ⟨wf, hw⟩, (hor wf hw).mpr (hwf.symm ▸ huL)⟩
    · refine (Unbounded.depth_binCircuit_le _ rfl validC orC).trans ?_
      have hv : validC.depth ≤ 4 := by
        simp only [validC, Circuit.depth_mapOp]
        exact (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le Esm r)
      have ho : orC.depth ≤ 10 := by
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
        have hpi : (Circuit.pi pBranch).depth ≤ 9 := Circuit.depth_pi_le pBranch fun p0 => by
          dsimp only [pBranch]
          refine (Unbounded.depth_binCircuit_le _ rfl _ _).trans ?_
          refine Nat.add_le_add_right (max_le ?_ ?_) 1
          · rw [Circuit.depth_mapOp]
            refine (Formula.depth_toCircuit_le _).trans ?_
            rw [Formula.depth_gate]
            exact (Nat.add_le_add_right
              (Finset.sup_le fun _ _ => depth_unboundedDNF_le _ _) 1).trans (by decide)
          · refine (Circuit.depth_comp_le _ _).trans ?_
            rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
            have := Circuit.depth_pi_le (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2
              hM_pos hmul p0.isLt) fun idx => smMapOutBit_depth_le Esm Eopt k l wL1 wL2 wR1 wR2
              hL1 hL2 hR1 hR2 hM_pos hmul p0.isLt idx
            omega
        omega
      omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ r * Cvalid + 1 := by
        simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le Esm r
      have hbr_sz : ∀ p0 : Fin r,
          (pBranch p0).size ≤ r * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6 := by
        intro p0
        dsimp only [pBranch]
        rw [Unbounded.size_binCircuit]
        have hsp_sz : ∀ (f : Fin r → Formula Unbounded.signature n),
            (∀ j, (f j).size ≤ Cvalid) →
            ((Formula.gate (σ := Unbounded.signature) (.and r) f).toCircuit.mapOp
              toUnboundedOracle).size ≤ r * Cvalid + 1 := by
          intro f hf
          rw [Circuit.size_mapOp, Formula.size_toCircuit, Formula.size_gate]
          refine Nat.add_le_add_right ?_ 1
          calc ∑ j : Fin r, (f j).size ≤ ∑ _ : Fin r, Cvalid := Finset.sum_le_sum fun j _ => hf j
            _ = r * Cvalid := by simp
        have hq_sz : ((Circuit.oneGate (σ := unboundedOracleSignature) (.query _) id).comp
            ((Circuit.pi (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
              hmul p0.isLt)).mapOp toUnboundedOracle)).size ≤
            (n + 1 + n * M) * Eopt.width * Cbit + 1 := by
          rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
          refine Nat.add_le_add_right ?_ 1
          have hle_out : p0.val + 1 + 1 + (r - (p0.val + 1)) * M ≤ n + 1 + n * M := by
            have h1' : p0.val + 1 ≤ r := p0.isLt
            have h2' : (r - (p0.val + 1)) * M ≤ n * M := Nat.mul_le_mul_right M (by omega)
            omega
          calc ∑ idx : Fin ((p0.val + 1 + 1 + (r - (p0.val + 1)) * M) * Eopt.width),
                  (smMapOutBit Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos hmul p0.isLt
                    idx).size
              ≤ ∑ _ : Fin ((p0.val + 1 + 1 + (r - (p0.val + 1)) * M) * Eopt.width), Cbit :=
                Finset.sum_le_sum fun idx _ =>
                  smMapOutBit_size_le Esm Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
                    hmul p0.isLt idx
            _ = (p0.val + 1 + 1 + (r - (p0.val + 1)) * M) * Eopt.width * Cbit := by simp
            _ ≤ (n + 1 + n * M) * Eopt.width * Cbit :=
                Nat.mul_le_mul_right Cbit (Nat.mul_le_mul_right Eopt.width hle_out)
        refine (Nat.add_le_add_right
          (Nat.add_le_add (hsp_sz _ fun _ => size_unboundedDNF_le _ _) hq_sz) 1).trans ?_
        omega
      have hor_sz : orC.size ≤
        r * (r * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6) + 1 := by
        simp only [orC, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate,
          Circuit.size_pi]
        refine Nat.add_le_add_right ?_ 1
        calc ∑ p0 : Fin r, (pBranch p0).size
            ≤ ∑ _ : Fin r, (r * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6) :=
              Finset.sum_le_sum fun p0 _ => hbr_sz p0
          _ = r * (r * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6) := by simp
      have h1 : r * Cvalid ≤ n * Cvalid := Nat.mul_le_mul_right Cvalid hr_le
      have h2 : r * (r * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6) ≤
          (n + 1) * (n * Cvalid + (n + 1 + n * M) * Eopt.width * Cbit + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only; omega
    · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_pi fun p0 => ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_oneGate_query _ _ ?_)
        (oracleArityAtMost_mapOp _ _)
      have h1 : p0.val + 1 ≤ r := p0.isLt
      have h2 : (r - (p0.val + 1)) * M ≤ n * M := Nat.mul_le_mul_right M (by omega)
      exact Nat.mul_le_mul_right Eopt.width (by omega)
    · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
        (noOracleToOraclePath_pi fun p0 => ?_)
      refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
        (oracleFree_mapOp _)
  · refine ⟨Unbounded.constCircuit toUnboundedOracle false, fun z => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
      symm; rw [Bool.eq_false_iff]; intro hmem
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
      obtain ⟨w, ⟨p, hp1, hpr, _, _⟩, hwenc⟩ := hmem
      have hlen : w.length * Esm.width = n := by
        have := congrArg List.length hwenc; simpa [encodeWord_length] using this
      have hdvd : Esm.width ∣ n := ⟨w.length, by rw [← hlen, Nat.mul_comm]⟩
      have hdiv_eq : n / Esm.width = w.length := by
        rw [← hlen, Nat.mul_div_cancel _ Esm.pos]
      exact hdiv ⟨hdvd, hdiv_eq.symm ▸ le_trans hp1 hpr⟩
    · exact (Unbounded.depth_constCircuit_le false).trans (by decide)
    · rw [Unbounded.size_constCircuit]; exact Nat.le_add_left 1 _ |>.trans (Nat.le_add_right _ _)
    · exact oracleArityAtMost_mapOp _ _
    · exact noOracleToOraclePath_mapOp _


end Papers.arxiv_2302_13116
