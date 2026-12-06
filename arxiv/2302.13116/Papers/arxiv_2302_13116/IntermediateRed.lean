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


public import Papers.arxiv_2302_13116.IntermediateUncolor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma `L color`: $M_e \le_{\mathrm{cd}} N_e$ (Section 5.4)

This module proves Lemma `L color` (`longversion.tex:5997`) from Section 5.4 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`): whenever every positive-height stabilizer context of $e$ has hills bounded
by $n$, the marked stabilizer language $M_e$ constant-depth reduces to its colored counterpart
$N_e$.

## Main results

* `langMe_cdReduces_langNe`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Lemma `L color`: $M_e \le_{\mathrm{cd}} N_e$ (`longversion.tex:5997`) -/

private theorem mul_width_add_lt {w r len q b : ℕ} (hmul : r * w = len) (hq : q < r) (hb : b < w) :
    q * w + b < len := by
  calc q * w + b < q * w + w := Nat.add_lt_add_left hb _
    _ = (q + 1) * w := by ring
    _ ≤ r * w := Nat.mul_le_mul_right _ hq
    _ = len := hmul

/-- Constant-size circuit formula testing `IsLocalCallMatched V n u q` on a prefix `w[0..pos-1]`
of an encoded word `w : Fin r → Option α`. -/
private noncomputable def localCallMatchedForm {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (q : ℕ) : Formula Unbounded.signature len := by
  classical
  let cands : List (List α) :=
    (wmWords2ToN V n).filter fun x => decide (q + x.length ≤ pos.val)
  exact Formula.gate (.or cands.length) fun idx =>
    let x := cands[idx.val]
    Formula.gate (.and x.length) fun t =>
      unboundedDNF (fun v => decide (v = Eopt.encode (some x[t.val]))) fun b =>
        ⟨(q + t.val) * Eopt.width + b.val,
          mul_width_add_lt hmul (by
            have hmem : x ∈ cands := List.getElem_mem idx.isLt
            have hq : q + x.length ≤ pos.val := of_decide_eq_true (List.mem_filter.mp hmem).2
            have ht : t.val < x.length := t.isLt
            have hp : pos.val < r := pos.isLt
            omega) b.isLt⟩

/-- Constant-size circuit formula testing `IsLocalRetMatched V n v (src - pos - 1)` on a suffix
`w[pos+1..r-1]` of an encoded word `w : Fin r → Option α`. -/
private noncomputable def localRetMatchedForm {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (src : ℕ) (hsrc_lt : src < r) : Formula Unbounded.signature len := by
  classical
  let cands : List (List α) :=
    (wmWords2ToN V n).filter fun x => decide (pos.val + x.length ≤ src)
  exact Formula.gate (.or cands.length) fun idx =>
    let x := cands[idx.val]
    Formula.gate (.and x.length) fun t =>
      unboundedDNF (fun v => decide (v = Eopt.encode (some x[t.val]))) fun b =>
        ⟨(src + 1 - x.length + t.val) * Eopt.width + b.val,
          mul_width_add_lt hmul (by
            have hmem : x ∈ cands := List.getElem_mem idx.isLt
            have hx : pos.val + x.length ≤ src := of_decide_eq_true (List.mem_filter.mp hmem).2
            have ht : t.val < x.length := t.isLt
            omega) b.isLt⟩

private theorem localCallMatchedForm_depth_le {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (q : ℕ) :
    (localCallMatchedForm V n Eopt hmul pos q).depth ≤ 5 := by
  unfold localCallMatchedForm; dsimp only; rw [Formula.depth]
  refine Nat.add_le_add_right (Finset.sup_le fun idx _ => ?_) 1
  rw [Formula.depth]
  exact Nat.add_le_add_right (Finset.sup_le fun t _ => depth_unboundedDNF_le _ _) 1

private theorem localRetMatchedForm_depth_le {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (src : ℕ) (hsrc : src < r) :
    (localRetMatchedForm V n Eopt hmul pos src hsrc).depth ≤ 5 := by
  unfold localRetMatchedForm; dsimp only; rw [Formula.depth]
  refine Nat.add_le_add_right (Finset.sup_le fun idx _ => ?_) 1
  rw [Formula.depth]
  exact Nat.add_le_add_right (Finset.sup_le fun t _ => depth_unboundedDNF_le _ _) 1

private theorem localCallMatchedForm_size_le {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (q : ℕ) :
    (localCallMatchedForm V n Eopt hmul pos q).size ≤
      (wmWords2ToN V n).length * (n * (2 ^ Eopt.width * (Eopt.width + 1) + 1) + 1) + 1 := by
  unfold localCallMatchedForm; dsimp only; rw [Formula.size]
  let K := 2 ^ Eopt.width * (Eopt.width + 1) + 1
  have hclen : ((wmWords2ToN V n).filter fun x => decide (q + x.length ≤ pos.val)).length ≤
      (wmWords2ToN V n).length := List.length_filter_le _ _
  refine Nat.add_le_add_right ?_ 1
  calc ∑ idx : Fin ((wmWords2ToN V n).filter fun x => decide (q + x.length ≤ pos.val)).length, _
      ≤ ∑ _idx : Fin ((wmWords2ToN V n).filter fun x => decide (q + x.length ≤ pos.val)).length,
          (n * K + 1) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [Formula.size]
        have hx_le : (((wmWords2ToN V n).filter fun x =>
            decide (q + x.length ≤ pos.val))[idx.val]).length ≤ n :=
          ((mem_wmWords2ToN_iff V n _).mp (List.mem_filter.mp (List.getElem_mem idx.isLt)).1).2.1
        refine Nat.add_le_add_right ?_ 1
        calc ∑ t : Fin (((wmWords2ToN V n).filter fun x =>
                decide (q + x.length ≤ pos.val))[idx.val]).length, _
            ≤ ∑ _t : Fin (((wmWords2ToN V n).filter fun x =>
                decide (q + x.length ≤ pos.val))[idx.val]).length, K :=
              Finset.sum_le_sum fun t _ => size_unboundedDNF_le _ _
          _ = (((wmWords2ToN V n).filter fun x =>
                decide (q + x.length ≤ pos.val))[idx.val]).length * K := by simp
          _ ≤ n * K := Nat.mul_le_mul_right K hx_le
    _ = ((wmWords2ToN V n).filter fun x => decide (q + x.length ≤ pos.val)).length *
          (n * K + 1) := by simp
    _ ≤ (wmWords2ToN V n).length * (n * K + 1) := Nat.mul_le_mul_right _ hclen

private theorem localRetMatchedForm_size_le {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (src : ℕ) (hsrc : src < r) :
    (localRetMatchedForm V n Eopt hmul pos src hsrc).size ≤
      (wmWords2ToN V n).length * (n * (2 ^ Eopt.width * (Eopt.width + 1) + 1) + 1) + 1 := by
  unfold localRetMatchedForm; dsimp only; rw [Formula.size]
  let K := 2 ^ Eopt.width * (Eopt.width + 1) + 1
  have hclen : ((wmWords2ToN V n).filter fun x => decide (pos.val + x.length ≤ src)).length ≤
      (wmWords2ToN V n).length := List.length_filter_le _ _
  refine Nat.add_le_add_right ?_ 1
  calc ∑ idx : Fin ((wmWords2ToN V n).filter fun x => decide (pos.val + x.length ≤ src)).length, _
      ≤ ∑ _idx : Fin ((wmWords2ToN V n).filter fun x => decide (pos.val + x.length ≤ src)).length,
          (n * K + 1) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [Formula.size]
        have hx_le : (((wmWords2ToN V n).filter fun x =>
            decide (pos.val + x.length ≤ src))[idx.val]).length ≤ n :=
          ((mem_wmWords2ToN_iff V n _).mp (List.mem_filter.mp (List.getElem_mem idx.isLt)).1).2.1
        refine Nat.add_le_add_right ?_ 1
        calc ∑ t : Fin (((wmWords2ToN V n).filter fun x =>
                decide (pos.val + x.length ≤ src))[idx.val]).length, _
            ≤ ∑ _t : Fin (((wmWords2ToN V n).filter fun x =>
                decide (pos.val + x.length ≤ src))[idx.val]).length, K :=
              Finset.sum_le_sum fun t _ => size_unboundedDNF_le _ _
          _ = (((wmWords2ToN V n).filter fun x =>
                decide (pos.val + x.length ≤ src))[idx.val]).length * K := by simp
          _ ≤ n * K := Nat.mul_le_mul_right K hx_le
    _ = ((wmWords2ToN V n).filter fun x => decide (pos.val + x.length ≤ src)).length *
          (n * K + 1) := by simp
    _ ≤ (wmWords2ToN V n).length * (n * K + 1) := Nat.mul_le_mul_right _ hclen

private theorem eval_localCallMatchedForm {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (q : ℕ) (hq : q < pos.val) (x : BitString len) (u : List α)
    (hu_len : u.length = pos.val)
    (hblock_u : ∀ (j : ℕ) (hj : j < pos.val) (b : Fin Eopt.width)
      (hlt : j * Eopt.width + b.val < len),
      x ⟨j * Eopt.width + b.val, hlt⟩ = Eopt.encode (some (u[j]'(by omega))) b) :
    (localCallMatchedForm V n Eopt hmul pos q).eval Unbounded.interpretation x = true ↔
      IsLocalCallMatched V n u q := by
  unfold localCallMatchedForm; dsimp only
  simp only [Formula.eval_gate, Unbounded.interpretation_or, Unbounded.interpretation_and,
    decide_eq_true_iff, eval_unboundedDNF]
  let cands := (wmWords2ToN V n).filter fun z => decide (q + z.length ≤ pos.val)
  constructor
  · rintro ⟨idx, hall⟩
    let z := cands[idx.val]
    have hz_mem : z ∈ cands := List.getElem_mem idx.isLt
    have hz_wm := (mem_wmWords2ToN_iff V n z).mp (List.mem_filter.mp hz_mem).1
    have hz_le : q + z.length ≤ pos.val := of_decide_eq_true (List.mem_filter.mp hz_mem).2
    refine ⟨q + z.length - 1, by omega, by omega, by omega, ?_⟩
    have hslice : (u.drop q).take (q + z.length - 1 - q + 1) = z := by
      refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
      rw [List.getElem_take, List.getElem_drop]
      have ht := hall ⟨t, ht₂⟩
      have hqt_lt : q + t < r := by have := pos.isLt; omega
      have hfun : (fun b : Fin Eopt.width =>
          x ⟨(q + t) * Eopt.width + b.val, mul_width_add_lt hmul hqt_lt b.isLt⟩) =
          Eopt.encode (some (u[q + t]'(by omega))) :=
        funext fun b => hblock_u (q + t) (by omega) b (mul_width_add_lt hmul hqt_lt b.isLt)
      rw [hfun] at ht
      exact Option.some.inj (Eopt.injective ht)
    rw [hslice]; exact hz_wm.2.2
  · rintro ⟨j, hqj, hj_lt, hlen, hwm⟩
    let z := (u.drop q).take (j - q + 1)
    have hz_len : z.length = j - q + 1 := by simp [z]; omega
    have hz_mem : z ∈ cands :=
      List.mem_filter.mpr ⟨(mem_wmWords2ToN_iff V n z).mpr ⟨by omega, by omega, hwm⟩,
        decide_eq_true (by omega)⟩
    obtain ⟨idx, hidx, hzeq⟩ := List.getElem_of_mem hz_mem
    have hclen : (cands[idx]'hidx).length = z.length := congrArg List.length hzeq
    refine ⟨⟨idx, hidx⟩, fun t => ?_⟩
    have ht_z : t.val < z.length := hclen ▸ t.isLt
    have hqt_lt : q + t.val < r := by have := pos.isLt; omega
    have hfun : (fun b : Fin Eopt.width =>
        x ⟨(q + t.val) * Eopt.width + b.val, mul_width_add_lt hmul hqt_lt b.isLt⟩) =
        Eopt.encode (some (u[q + t.val]'(by omega))) :=
      funext fun b => hblock_u (q + t.val) (by omega) b (mul_width_add_lt hmul hqt_lt b.isLt)
    rw [hfun]
    congr 2
    have h1 : (cands[idx]'hidx)[t.val] = z[t.val]'ht_z := List.getElem_of_eq hzeq _
    rw [h1]; simp [z]

private theorem eval_localRetMatchedForm {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) {len r : ℕ} (hmul : r * Eopt.width = len)
    (pos : Fin r) (src : ℕ) (hsrc1 : pos.val < src) (hsrc2 : src < r)
    (x : BitString len) (v : List α) (hv_len : v.length = r - 1 - pos.val)
    (hblock_v : ∀ (j : ℕ) (hj1 : pos.val < j) (hj2 : j < r) (b : Fin Eopt.width)
      (hlt : j * Eopt.width + b.val < len),
      x ⟨j * Eopt.width + b.val, hlt⟩ = Eopt.encode (some (v[j - (pos.val + 1)]'(by omega))) b) :
    (localRetMatchedForm V n Eopt hmul pos src hsrc2).eval Unbounded.interpretation x = true ↔
      IsLocalRetMatched V n v (src - (pos.val + 1)) := by
  unfold localRetMatchedForm; dsimp only
  simp only [Formula.eval_gate, Unbounded.interpretation_or, Unbounded.interpretation_and,
    decide_eq_true_iff, eval_unboundedDNF]
  let cands := (wmWords2ToN V n).filter fun z => decide (pos.val + z.length ≤ src)
  constructor
  · rintro ⟨idx, hall⟩
    let z := cands[idx.val]
    have hz_mem : z ∈ cands := List.getElem_mem idx.isLt
    have hz_wm := (mem_wmWords2ToN_iff V n z).mp (List.mem_filter.mp hz_mem).1
    have hz_le : pos.val + z.length ≤ src := of_decide_eq_true (List.mem_filter.mp hz_mem).2
    refine ⟨src + 1 - z.length - (pos.val + 1), by omega, by omega, by omega, ?_⟩
    have hslice : (v.drop (src + 1 - z.length - (pos.val + 1))).take
        (src - (pos.val + 1) - (src + 1 - z.length - (pos.val + 1)) + 1) = z := by
      refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
      rw [List.getElem_take, List.getElem_drop]
      have ht := hall ⟨t, ht₂⟩
      have hst_lt : src + 1 - z.length + t < r := by omega
      have hfun : (fun b : Fin Eopt.width =>
          x ⟨(src + 1 - z.length + t) * Eopt.width + b.val,
            mul_width_add_lt hmul hst_lt b.isLt⟩) =
          Eopt.encode (some (v[src + 1 - z.length + t - (pos.val + 1)]'(by omega))) :=
        funext fun b => hblock_v (src + 1 - z.length + t) (by omega) hst_lt b
          (mul_width_add_lt hmul hst_lt b.isLt)
      rw [hfun] at ht
      have hEq := Option.some.inj (Eopt.injective ht)
      convert hEq using 2; omega
    rw [hslice]; exact hz_wm.2.2
  · rintro ⟨i, his, hs_lt, hlen, hwm⟩
    let z := (v.drop i).take (src - (pos.val + 1) - i + 1)
    have hz_len : z.length = src - (pos.val + 1) - i + 1 := by simp [z]; omega
    have hz_mem : z ∈ cands :=
      List.mem_filter.mpr ⟨(mem_wmWords2ToN_iff V n z).mpr ⟨by omega, by omega, hwm⟩,
        decide_eq_true (by omega)⟩
    obtain ⟨idx, hidx, hzeq⟩ := List.getElem_of_mem hz_mem
    have hclen : (cands[idx]'hidx).length = z.length := congrArg List.length hzeq
    refine ⟨⟨idx, hidx⟩, fun t => ?_⟩
    have ht_z : t.val < z.length := hclen ▸ t.isLt
    have hst_lt : src + 1 - (cands[idx]'hidx).length + t.val < r := by omega
    have hfun : (fun b : Fin Eopt.width =>
        x ⟨(src + 1 - (cands[idx]'hidx).length + t.val) * Eopt.width + b.val,
          mul_width_add_lt hmul hst_lt b.isLt⟩) =
        Eopt.encode (some (v[src + 1 - (cands[idx]'hidx).length + t.val - (pos.val + 1)]'
          (by omega))) :=
      funext fun b => hblock_v _ (by omega) hst_lt b (mul_width_add_lt hmul hst_lt b.isLt)
    rw [hfun]; congr 2
    have h1 : (cands[idx]'hidx)[t.val] = z[t.val]'ht_z := List.getElem_of_eq hzeq _
    rw [h1]; simp only [z, List.getElem_take, List.getElem_drop]
    congr 1; omega

/-- Helper formula computing output bit `idx` of the colored word `u' v'` for `pos : Fin r`. -/
private noncomputable def colorOutBit {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) (Eυ : AlphabetEncoding (UpsilonAlpha α))
    {len r : ℕ} (hmul : r * Eopt.width = len) (pos : Fin r)
    (idx : Fin ((r - 1) * Eυ.width)) : Circuit Unbounded.signature len 1 := by
  classical
  let q : Fin (r - 1) := ⟨idx.val / Eυ.width,
    Nat.div_lt_of_lt_mul (Nat.mul_comm (r - 1) Eυ.width ▸ idx.isLt)⟩
  let b : Fin Eυ.width := ⟨idx.val % Eυ.width, Nat.mod_lt idx.val Eυ.pos⟩
  exact
    if hq : q.val < pos.val then
      let src : Fin r := ⟨q.val, by omega⟩
      let bitOrig : Formula Unbounded.signature len :=
        unboundedDNF (fun v =>
          if h : ∃ a : α, V.IsCall a ∧ Eopt.encode (some a) = v then
            Eυ.encode (.orig (Classical.choose h)) b
          else false) fun t => ⟨src.val * Eopt.width + t.val, by
            calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (src.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
              _ = len := hmul⟩
      let bitTilde : Formula Unbounded.signature len :=
        unboundedDNF (fun v =>
          if h : ∃ a : α, Eopt.encode (some a) = v then
            Eυ.encode (.tilde (Classical.choose h)) b
          else false) fun t => ⟨src.val * Eopt.width + t.val, by
            calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (src.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
              _ = len := hmul⟩
      let isCall : Formula Unbounded.signature len :=
        unboundedDNF (fun v => decide (∃ a : α, V.IsCall a ∧ Eopt.encode (some a) = v))
          fun t => ⟨src.val * Eopt.width + t.val, by
            calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (src.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
              _ = len := hmul⟩
      let locM := localCallMatchedForm V n Eopt hmul pos q.val
      let isUnm : Formula Unbounded.signature len :=
        Formula.gate (.and 2) ![isCall, Formula.gate .not ![locM]]
      (Formula.gate (σ := Unbounded.signature) (.or 2)
        ![Formula.gate (σ := Unbounded.signature) (.and 2) ![bitOrig, isUnm],
          Formula.gate (σ := Unbounded.signature) (.and 2)
            ![bitTilde, Formula.gate (σ := Unbounded.signature) .not ![isUnm]]]).toCircuit
    else
      let src : Fin r := ⟨q.val + 1, by have := q.isLt; omega⟩
      let bitOrig : Formula Unbounded.signature len :=
        unboundedDNF (fun v =>
          if h : ∃ a : α, V.IsRet a ∧ Eopt.encode (some a) = v then
            Eυ.encode (.orig (Classical.choose h)) b
          else false) fun t => ⟨src.val * Eopt.width + t.val, by
            calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (src.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
              _ = len := hmul⟩
      let bitBar : Formula Unbounded.signature len :=
        unboundedDNF (fun v =>
          if h : ∃ a : α, Eopt.encode (some a) = v then
            Eυ.encode (.bar (Classical.choose h)) b
          else false) fun t => ⟨src.val * Eopt.width + t.val, by
            calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (src.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
              _ = len := hmul⟩
      let isRet : Formula Unbounded.signature len :=
        unboundedDNF (fun v => decide (∃ a : α, V.IsRet a ∧ Eopt.encode (some a) = v))
          fun t => ⟨src.val * Eopt.width + t.val, by
            calc src.val * Eopt.width + t.val < src.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (src.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ src.isLt
              _ = len := hmul⟩
      let locM := localRetMatchedForm V n Eopt hmul pos src.val src.isLt
      let isUnm : Formula Unbounded.signature len :=
        Formula.gate (.and 2) ![isRet, Formula.gate .not ![locM]]
      (Formula.gate (σ := Unbounded.signature) (.or 2)
        ![Formula.gate (σ := Unbounded.signature) (.and 2) ![bitOrig, isUnm],
          Formula.gate (σ := Unbounded.signature) (.and 2)
            ![bitBar, Formula.gate (σ := Unbounded.signature) .not ![isUnm]]]).toCircuit

private theorem colorOutBit_depth_le {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) (Eυ : AlphabetEncoding (UpsilonAlpha α))
    {len r : ℕ} (hmul : r * Eopt.width = len) (pos : Fin r)
    (idx : Fin ((r - 1) * Eυ.width)) :
    (colorOutBit V n Eopt Eυ hmul pos idx).depth ≤ 10 := by
  unfold colorOutBit; dsimp only
  split_ifs
  · refine (Formula.depth_toCircuit_le _).trans ?_
    rw [Formula.depth]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ => ?_) 1
    fin_cases i
    · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 9; rw [Formula.depth]
      refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
      fin_cases j
      · exact (depth_unboundedDNF_le _ _).trans (by decide)
      · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 8; rw [Formula.depth]
        refine Nat.add_le_add_right (Finset.sup_le fun k _ => ?_) 1
        fin_cases k
        · exact (depth_unboundedDNF_le _ _).trans (by decide)
        · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 7; rw [Formula.depth]
          refine Nat.add_le_add_right (Finset.sup_le fun l _ => ?_) 1
          fin_cases l
          exact (localCallMatchedForm_depth_le V n Eopt hmul pos (idx.val / Eυ.width)).trans
            (by decide)
    · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 9; rw [Formula.depth]
      refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
      fin_cases j
      · exact (depth_unboundedDNF_le _ _).trans (by decide)
      · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 8; rw [Formula.depth]
        refine Nat.add_le_add_right (Finset.sup_le fun k _ => ?_) 1
        fin_cases k
        change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 7; rw [Formula.depth]
        refine Nat.add_le_add_right (Finset.sup_le fun l _ => ?_) 1
        fin_cases l
        · exact (depth_unboundedDNF_le _ _).trans (by decide)
        · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 6; rw [Formula.depth]
          refine Nat.add_le_add_right (Finset.sup_le fun m _ => ?_) 1
          fin_cases m
          exact (localCallMatchedForm_depth_le V n Eopt hmul pos (idx.val / Eυ.width)).trans
            (by decide)
  · refine (Formula.depth_toCircuit_le _).trans ?_
    rw [Formula.depth]
    refine Nat.add_le_add_right (Finset.sup_le fun i _ => ?_) 1
    fin_cases i
    · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 9; rw [Formula.depth]
      refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
      fin_cases j
      · exact (depth_unboundedDNF_le _ _).trans (by decide)
      · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 8; rw [Formula.depth]
        refine Nat.add_le_add_right (Finset.sup_le fun k _ => ?_) 1
        fin_cases k
        · exact (depth_unboundedDNF_le _ _).trans (by decide)
        · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 7; rw [Formula.depth]
          refine Nat.add_le_add_right (Finset.sup_le fun l _ => ?_) 1
          fin_cases l
          exact (localRetMatchedForm_depth_le V n Eopt hmul pos (idx.val / Eυ.width + 1)
            (by have := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
                omega)).trans (by decide)
    · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 9; rw [Formula.depth]
      refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
      fin_cases j
      · exact (depth_unboundedDNF_le _ _).trans (by decide)
      · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 8; rw [Formula.depth]
        refine Nat.add_le_add_right (Finset.sup_le fun k _ => ?_) 1
        fin_cases k
        change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 7; rw [Formula.depth]
        refine Nat.add_le_add_right (Finset.sup_le fun l _ => ?_) 1
        fin_cases l
        · exact (depth_unboundedDNF_le _ _).trans (by decide)
        · change (Formula.gate (σ := Unbounded.signature) _ _).depth ≤ 6; rw [Formula.depth]
          refine Nat.add_le_add_right (Finset.sup_le fun m _ => ?_) 1
          fin_cases m
          exact (localRetMatchedForm_depth_le V n Eopt hmul pos (idx.val / Eυ.width + 1)
            (by have := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
                omega)).trans (by decide)

private theorem colorOutBit_size_le {α : Type*} [Fintype α] (V : VPAlphabet α) (n : ℕ)
    (Eopt : AlphabetEncoding (Option α)) (Eυ : AlphabetEncoding (UpsilonAlpha α))
    {len r : ℕ} (hmul : r * Eopt.width = len) (pos : Fin r)
    (idx : Fin ((r - 1) * Eυ.width)) :
    (colorOutBit V n Eopt Eυ hmul pos idx).size ≤
      4 * (2 ^ Eopt.width * (Eopt.width + 1) + 1) +
        2 * ((wmWords2ToN V n).length * (n * (2 ^ Eopt.width * (Eopt.width + 1) + 1) + 1) + 1) +
        8 := by
  have hq_lt : idx.val / Eυ.width < r - 1 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
  unfold colorOutBit; dsimp only
  split_ifs with hq
  · rw [Formula.size_toCircuit]
    simp only [Formula.size_gate, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hq_r : idx.val / Eυ.width < r := by have := pos.isLt; omega
    let sel : Fin Eopt.width → Fin len :=
      fun t => ⟨(idx.val / Eυ.width) * Eopt.width + t.val, mul_width_add_lt hmul hq_r t.isLt⟩
    have ha := size_unboundedDNF_le (fun v => if h : ∃ a : α, V.IsCall a ∧ Eopt.encode (some a) = v
      then Eυ.encode (.orig (Classical.choose h)) ⟨idx.val % Eυ.width, Nat.mod_lt _ Eυ.pos⟩
      else false) sel
    have hb := size_unboundedDNF_le (fun v => if h : ∃ a : α, Eopt.encode (some a) = v then
      Eυ.encode (.tilde (Classical.choose h)) ⟨idx.val % Eυ.width, Nat.mod_lt _ Eυ.pos⟩
      else false) sel
    have hc := size_unboundedDNF_le (fun v => decide (∃ a : α, V.IsCall a ∧
      Eopt.encode (some a) = v)) sel
    have hd := localCallMatchedForm_size_le V n Eopt hmul pos (idx.val / Eυ.width)
    dsimp only [sel] at ha hb hc
    omega
  · rw [Formula.size_toCircuit]
    simp only [Formula.size_gate, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hq1_r : idx.val / Eυ.width + 1 < r := by omega
    let sel : Fin Eopt.width → Fin len :=
      fun t => ⟨(idx.val / Eυ.width + 1) * Eopt.width + t.val, mul_width_add_lt hmul hq1_r t.isLt⟩
    have ha := size_unboundedDNF_le (fun v => if h : ∃ a : α, V.IsRet a ∧ Eopt.encode (some a) = v
      then Eυ.encode (.orig (Classical.choose h)) ⟨idx.val % Eυ.width, Nat.mod_lt _ Eυ.pos⟩
      else false) sel
    have hb := size_unboundedDNF_le (fun v => if h : ∃ a : α, Eopt.encode (some a) = v then
      Eυ.encode (.bar (Classical.choose h)) ⟨idx.val % Eυ.width, Nat.mod_lt _ Eυ.pos⟩
      else false) sel
    have hc := size_unboundedDNF_le (fun v => decide (∃ a : α, V.IsRet a ∧
      Eopt.encode (some a) = v)) sel
    have hd := localRetMatchedForm_size_le V n Eopt hmul pos (idx.val / Eυ.width + 1) hq1_r
    dsimp only [sel] at ha hb hc
    omega

/-- **Lemma `L color`** (`longversion.tex:5997`): if all positive-height stabilizer contexts of `e`
have hills bounded by `n`, then $M_e \le_{\mathrm{cd}} N_e$. -/
theorem langMe_cdReduces_langNe {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (Eopt : AlphabetEncoding (Option α)) (Eυ : AlphabetEncoding (UpsilonAlpha α))
    {e : (syntacticExtAlgebra V L).O} {n : ℕ}
    (hn : ∀ c : Context V, c ∈ stabCtx (syntacticHom V L) e → 0 < c.delta →
      (stairFactor c).hillsBoundedBy n) :
    CDReduces Eopt Eυ (langMe V L e) (langNe V L e) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- Semantic colored word for `(u, v)`
  let colL (u : List α) : List (UpsilonAlpha α) :=
    List.ofFn fun i : Fin u.length =>
      if IsHillUnmatchedCall V n u i.val then .orig u[i] else .tilde u[i]
  let colR (v : List α) : List (UpsilonAlpha α) :=
    List.ofFn fun j : Fin v.length =>
      if IsHillUnmatchedRet V n v j.val then .orig v[j] else .bar v[j]
  let colorQueryLang : Language (Option α) :=
    { w | ∃ u v : List α,
        w = u.map some ++ [none] ++ v.map some ∧ u ≠ [] ∧ v ≠ [] ∧
        colL u ++ colR v ∈ langNe V L e }
  have hMe_eq : langMe V L e = hillBoundedContextLang V n ⊓ colorQueryLang := by
    ext w
    simp only [Language.mem_inf]
    constructor
    · rintro ⟨c, rfl, hd, hstab⟩
      have hbd := hn c hstab hd
      have hH := hillBounded_of_stair hd hbd
      have hcol := hillBounded_and_color_of_stair (stairFactor c) hbd
      have hSL : (stairFactor c).toContext.left = c.left :=
        congrArg Context.left (stairFactor_toContext c)
      have hSR : (stairFactor c).toContext.right = c.right :=
        congrArg Context.right (stairFactor_toContext c)
      have hcolL : colL c.left = (colorContext c).left := by
        refine List.ext_getElem (by simp [colL, (colorContext_lengths c).1]) fun i hi₁ hi₂ => ?_
        simp only [colL, List.getElem_ofFn]
        have hiS : i < (stairFactor c).toContext.left.length := by rw [hSL]; simpa [colL] using hi₁
        have hstep := hcol.2.2.1 i hiS
        change (colorContext c).left[i]'hi₂ = _ at hstep
        generalize (stairFactor c).toContext.left = uL at hSL hiS hstep
        subst hSL; exact hstep.symm
      have hcolR : colR c.right = (colorContext c).right := by
        refine List.ext_getElem (by simp [colR, (colorContext_lengths c).2]) fun j hj₁ hj₂ => ?_
        simp only [colR, List.getElem_ofFn]
        have hjS : j < (stairFactor c).toContext.right.length := by rw [hSR]; simpa [colR] using hj₁
        have hstep := hcol.2.2.2 j hjS
        change (colorContext c).right[j]'hj₂ = _ at hstep
        generalize (stairFactor c).toContext.right = vR at hSR hjS hstep
        subst hSR; exact hstep.symm
      exact ⟨⟨c.left, c.right, rfl, hH.1, hH.2⟩,
        ⟨c.left, c.right, rfl, hH.1.1, hH.2.1, Or.inr ⟨c, hd, hstab, by rw [daggerWord_eq, hcolL,
          hcolR]⟩⟩⟩
    · rintro ⟨⟨u, v, rfl, hu, hv⟩, ⟨u₁, v₁, huv₁, hu₁, hv₁, hNe⟩⟩
      have hlen_u : u₁.length = u.length := by
        by_contra hne
        wlog hlt : u₁.length < u.length generalizing u₁ v₁ u v
        · have hget := congrArg (fun l => l[u.length]?) huv₁
          rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, List.append_assoc,
            List.getElem?_append_left (by simp; omega), List.getElem?_map,
            List.getElem?_eq_getElem (by omega)] at hget
          cases hget
        have hget := congrArg (fun l => l[u₁.length]?) huv₁
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt, List.append_assoc,
          List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero] at hget
        cases hget
      rw [List.append_assoc, List.append_assoc] at huv₁
      have ⟨h1, h2⟩ := List.append_inj huv₁ (by simp [hlen_u])
      have hu_eq : u₁ = u := (List.map_injective_iff.mpr (Option.some_injective α) h1).symm
      have hv_eq : v₁ = v :=
        (List.map_injective_iff.mpr (Option.some_injective α) (List.cons.inj h2).2).symm
      subst u₁; subst v₁
      rcases hNe with hnil | ⟨c, hd, hstab, hdag⟩
      · exfalso
        have := congrArg List.length hnil
        simp only [List.length_append, List.length_nil, colL, List.length_ofFn] at this
        have := List.length_pos_of_ne_nil hu₁; omega
      · -- `colL u` has only `IsLeftU` and `colR v` only `IsRightU`, so
        -- `colL u = (colorContext c).left`.
        have hL_chars : ∀ x ∈ colL u, (∃ a, x = .tilde a) ∨ (∃ a, x = .orig a ∧ V.IsCall a) := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          simp only [colL, List.length_ofFn] at hi
          simp only [colL, List.getElem_ofFn]
          split_ifs with hunm
          · exact Or.inr ⟨u[i], rfl, hunm.2.1⟩
          · exact Or.inl ⟨u[i], rfl⟩
        have hR_chars : ∀ y ∈ colR v, (∃ b, y = .bar b) ∨ (∃ b, y = .orig b ∧ V.IsRet b) := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          simp only [colR, List.length_ofFn] at hj
          simp only [colR, List.getElem_ofFn]
          split_ifs with hunm
          · exact Or.inr ⟨v[j], rfl, hunm.2.1⟩
          · exact Or.inl ⟨v[j], rfl⟩
        have hc_chars := colorContext_chars c
        have hlen_L : (colL u).length = (colorContext c).left.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l => l[(colL u).length]?) hdag
            rw [List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_eq_getElem (by simpa [colR] using List.length_pos_of_ne_nil hv₁),
              daggerWord_eq, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
            injection hget with hEq
            exact left_right_upsilon_disjoint (hc_chars.1 _ (List.getElem_mem hlt))
              (hEq ▸ hR_chars _ (List.getElem_mem _))
          · have hget := congrArg (fun l => l[(colorContext c).left.length]?) hdag
            have hr_pos : 0 < (colorContext c).right.length := by
              rw [(colorContext_lengths c).2]; exact (c.lengths_pos_of_delta_pos hd).2
            rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt, daggerWord_eq,
              List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_eq_getElem hr_pos] at hget
            injection hget with hEq
            exact left_right_upsilon_disjoint (hL_chars _ (List.getElem_mem hgt))
              (hEq ▸ hc_chars.2 _ (List.getElem_mem hr_pos))
        have ⟨hL_eq, hR_eq⟩ := List.append_inj hdag hlen_L
        have huncL : (colL u).map uncolorLeftLetter = u.map some := by
          refine List.ext_getElem (by simp [colL]) fun i hi₁ hi₂ => ?_
          simp only [List.getElem_map, colL, List.getElem_ofFn]
          split_ifs <;> rfl
        have huncR : (colR v).map uncolorRightLetter = v.map some := by
          refine List.ext_getElem (by simp [colR]) fun j hj₁ hj₂ => ?_
          simp only [List.getElem_map, colR, List.getElem_ofFn]
          split_ifs <;> rfl
        have hu_c : u = c.left := List.map_injective_iff.mpr (Option.some_injective α)
          (huncL.symm.trans (by rw [hL_eq, (colorContext_uncolor c).1]))
        have hv_c : v = c.right := List.map_injective_iff.mpr (Option.some_injective α)
          (huncR.symm.trans (by rw [hR_eq, (colorContext_uncolor c).2]))
        exact ⟨c, by rw [hu_c, hv_c], hd, hstab⟩
  rw [hMe_eq]
  refine CDReduces.inter (CDReducesBool.of_mem_AC0 (hillBoundedContextLang_inAC0 V n Eopt)) ?_
  -- Build the constant-depth circuit reducing `colorQueryLang` to `langNe V L e`!
  let Kopt := 2 ^ Eopt.width * (Eopt.width + 1) + 1
  let Mbit := 4 * Kopt + 2 * ((wmWords2ToN V n).length * (n * Kopt + 1) + 1) + 8
  refine ⟨14, fun len => len * Kopt + (len + 1) * (len * Kopt + len * Eυ.width * Mbit + 6) + 4,
    fun len => len * Eυ.width, by fun_prop, by fun_prop, fun len => ?_⟩
  by_cases hdiv : Eopt.width ∣ len ∧ 3 ≤ len / Eopt.width
  · obtain ⟨⟨r, hr⟩, hrpos⟩ := hdiv
    have hr_eq : len / Eopt.width = r := by rw [hr, Nat.mul_div_cancel_left r Eopt.pos]
    have hr3 : 3 ≤ r := hr_eq ▸ hrpos
    have hmul : r * Eopt.width = len := by rw [hr, Nat.mul_comm]
    have hr_le : r ≤ len := by have := Eopt.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    let validC : Circuit unboundedOracleSignature len 1 :=
      ((validEncodingCircuit Eopt r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
    let posBranch : Fin r → Circuit unboundedOracleSignature len 1 := fun pos =>
      if hpos : 0 < pos.val ∧ pos.val + 1 < r then
        let letterCheck : Fin r → Formula Unbounded.signature len := fun j =>
          let fn : BitString Eopt.width → Bool :=
            if j = pos then fun v => decide (Eopt.encode none = v)
            else fun v => decide (∃ a : α, Eopt.encode (some a) = v)
          unboundedDNF fn fun t => ⟨j.val * Eopt.width + t.val, by
            calc j.val * Eopt.width + t.val < j.val * Eopt.width + Eopt.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (j.val + 1) * Eopt.width := by ring
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ j.isLt
              _ = len := hmul⟩
        let posC : Circuit unboundedOracleSignature len 1 :=
          (Formula.gate (σ := Unbounded.signature) (.and r) letterCheck).toCircuit.mapOp
            toUnboundedOracle
        let qC : Circuit unboundedOracleSignature len 1 :=
          (Circuit.oneGate (σ := unboundedOracleSignature) (.query ((r - 1) * Eυ.width)) id).comp
            ((Circuit.pi (colorOutBit V n Eopt Eυ hmul pos)).mapOp toUnboundedOracle)
        Unbounded.binCircuit toUnboundedOracle (.and 2) rfl posC qC
      else
        (Unbounded.constCircuit (Signature.Hom.id _) false).mapOp toUnboundedOracle
    let orC : Circuit unboundedOracleSignature len 1 :=
      ((Circuit.oneGate (σ := Unbounded.signature) (.or r) id).mapOp toUnboundedOracle).comp
        (Circuit.pi posBranch)
    let fullC : Circuit unboundedOracleSignature len 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC orC
    have hbit_eval : ∀ (pos : Fin r) (x : BitString len) (u v : List α)
        (hu_len : u.length = pos.val) (hv_len : v.length = r - 1 - pos.val)
        (hbu : ∀ (j : ℕ) (hj : j < pos.val) (b : Fin Eopt.width)
          (hlt : j * Eopt.width + b.val < len),
          x ⟨j * Eopt.width + b.val, hlt⟩ = Eopt.encode (some (u[j]'(by omega))) b)
        (hbv : ∀ (j : ℕ) (hj1 : pos.val < j) (hj2 : j < r) (b : Fin Eopt.width)
          (hlt : j * Eopt.width + b.val < len),
          x ⟨j * Eopt.width + b.val, hlt⟩ = Eopt.encode (some (v[j - (pos.val + 1)]'(by omega))) b),
        List.ofFn (fun idx : Fin ((r - 1) * Eυ.width) =>
          (colorOutBit V n Eopt Eυ hmul pos idx).eval Unbounded.interpretation x 0) =
        encodeWord Eυ (colL u ++ colR v) := by
      intro pos x u v hu_len hv_len hbu hbv
      have htot : (colL u ++ colR v).length = r - 1 := by simp [colL, colR, hu_len, hv_len]; omega
      refine List.ext_getElem (by rw [List.length_ofFn, encodeWord_length, htot])
        fun t ht₁ ht₂ => ?_
      simp only [List.length_ofFn] at ht₁
      let q : Fin (r - 1) := ⟨t / Eυ.width,
        Nat.div_lt_of_lt_mul (Nat.mul_comm (r - 1) Eυ.width ▸ ht₁)⟩
      let b : Fin Eυ.width := ⟨t % Eυ.width, Nat.mod_lt t Eυ.pos⟩
      have ht_eq : q.val * Eυ.width + b.val = t := by
        simpa [q, b, Nat.mul_comm] using Nat.div_add_mod t Eυ.width
      rw [List.getElem_ofFn]
      have hget := encodeWord_ofFn_getElem Eυ
        (fun j : Fin (r - 1) => (colL u ++ colR v)[j.val]'(by omega)) q b
        (by rw [encodeWord_length, List.length_ofFn, ht_eq]; exact ht₁)
      have hlist_eq : List.ofFn (fun j : Fin (r - 1) => (colL u ++ colR v)[j.val]'(by omega)) =
          colL u ++ colR v := List.ext_getElem (by simp [htot]) fun k _ _ => by simp
      have hrhs : (encodeWord Eυ (colL u ++ colR v))[t]'ht₂ =
          Eυ.encode ((colL u ++ colR v)[q.val]'(by omega)) b := by
        have hget' : (encodeWord Eυ (List.ofFn fun j : Fin (r - 1) =>
            (colL u ++ colR v)[j.val]'(by omega)))[t]'(by rw [hlist_eq]; exact ht₂) =
            Eυ.encode ((colL u ++ colR v)[q.val]'(by omega)) b := by simpa only [ht_eq] using hget
        convert hget' using 1; simp only [hlist_eq]
      rw [hrhs]
      unfold colorOutBit; dsimp only
      by_cases hq : q.val < pos.val
      · have hq' : t / Eυ.width < pos.val := hq
        simp only [hq', ↓reduceDIte]
        rw [Formula.eval_toCircuit]
        simp only [Formula.eval_gate, Unbounded.interpretation_or, Unbounded.interpretation_and,
          Unbounded.interpretation_not, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.exists_fin_two, Fin.forall_fin_two, eval_unboundedDNF,
          decide_eq_true_eq]
        dsimp only [q, b] at hq ⊢
        have hq_r : t / Eυ.width < r := by have := pos.isLt; omega
        have hbl : (fun t' : Fin Eopt.width =>
            x ⟨(t / Eυ.width) * Eopt.width + t'.val, mul_width_add_lt hmul hq_r t'.isLt⟩) =
            Eopt.encode (some (u[t / Eυ.width]'(by omega))) :=
          funext fun t' => hbu (t / Eυ.width) hq t' (mul_width_add_lt hmul hq_r t'.isLt)
        have hloc : (localCallMatchedForm V n Eopt hmul pos (t / Eυ.width)).eval
            Unbounded.interpretation x = true ↔ IsLocalCallMatched V n u (t / Eυ.width) :=
          eval_localCallMatchedForm V n Eopt hmul pos (t / Eυ.width) hq x u hu_len hbu
        have hget_col : (colL u ++ colR v)[t / Eυ.width]'(by omega) =
            if IsHillUnmatchedCall V n u (t / Eυ.width) then .orig (u[t / Eυ.width]'(by omega))
            else .tilde (u[t / Eυ.width]'(by omega)) := by
          rw [List.getElem_append_left (by simp [colL, hu_len, hq])]
          simp [colL]
        rw [hget_col]
        have hex_some : ∃ a : α, Eopt.encode (some a) =
            (fun t' : Fin Eopt.width =>
              x ⟨(t / Eυ.width) * Eopt.width + t'.val, mul_width_add_lt hmul hq_r t'.isLt⟩) :=
          ⟨u[t / Eυ.width]'(by omega), hbl.symm⟩
        have hch_some : Classical.choose hex_some = u[t / Eυ.width]'(by omega) :=
          Option.some.inj (Eopt.injective ((Classical.choose_spec hex_some).trans hbl))
        by_cases hunm : IsHillUnmatchedCall V n u (t / Eυ.width)
        · have hc : V.IsCall (u[t / Eυ.width]'(by omega)) := hunm.2.1
          have hnm : ¬ IsLocalCallMatched V n u (t / Eυ.width) := hunm.2.2
          have hex_c : ∃ a : α, V.IsCall a ∧ Eopt.encode (some a) =
              (fun t' : Fin Eopt.width =>
                x ⟨(t / Eυ.width) * Eopt.width + t'.val, mul_width_add_lt hmul hq_r t'.isLt⟩) :=
            ⟨u[t / Eυ.width]'(by omega), hc, hbl.symm⟩
          have hch_c : Classical.choose hex_c = u[t / Eυ.width]'(by omega) :=
            Option.some.inj (Eopt.injective ((Classical.choose_spec hex_c).2.trans hbl))
          have hloc_f : (localCallMatchedForm V n Eopt hmul pos (t / Eυ.width)).eval
              Unbounded.interpretation x = false :=
            Bool.eq_false_iff.mpr fun h => hnm (hloc.mp h)
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          simp [hunm, hex_c, hch_c, hloc_f]
        · have h_not_unm : ¬ (V.IsCall (u[t / Eυ.width]'(by omega)) ∧
              ¬ IsLocalCallMatched V n u (t / Eυ.width)) :=
            fun h => hunm ⟨by omega, h.1, h.2⟩
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          cases hloc_v : (localCallMatchedForm V n Eopt hmul pos (t / Eυ.width)).eval
              Unbounded.interpretation x with
          | false =>
            have hnc : ∀ a : α, V.IsCall a → Eopt.encode (some a) ≠
                fun t' : Fin Eopt.width =>
                  x ⟨(t / Eυ.width) * Eopt.width + t'.val,
                    mul_width_add_lt hmul hq_r t'.isLt⟩ := by
              intro a ha hae
              have ha_eq : a = u[t / Eυ.width]'(by omega) :=
                Option.some.inj (Eopt.injective (hae.trans hbl))
              exact h_not_unm ⟨ha_eq ▸ ha, fun hm => by rw [hloc.mpr hm] at hloc_v; cases hloc_v⟩
            have hno : ¬ ∃ a : α, V.IsCall a ∧ Eopt.encode (some a) =
                fun t' : Fin Eopt.width =>
                  x ⟨(t / Eυ.width) * Eopt.width + t'.val,
                    mul_width_add_lt hmul hq_r t'.isLt⟩ := by
              rintro ⟨a, ha, hae⟩; exact hnc a ha hae
            simp [hunm, hex_some, hch_some, hno]
          | true =>
            simp [hunm, hex_some, hch_some]
      · have hq' : ¬ t / Eυ.width < pos.val := hq
        simp only [hq', ↓reduceDIte]
        rw [Formula.eval_toCircuit]
        simp only [Formula.eval_gate, Unbounded.interpretation_or, Unbounded.interpretation_and,
          Unbounded.interpretation_not, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.exists_fin_two, Fin.forall_fin_two, eval_unboundedDNF,
          decide_eq_true_eq]
        have hq_lt : t / Eυ.width < r - 1 := q.isLt
        dsimp only [q, b] at hq ⊢
        have hq1_lt : t / Eυ.width + 1 < r := by omega
        have hbl : (fun t' : Fin Eopt.width =>
            x ⟨(t / Eυ.width + 1) * Eopt.width + t'.val, mul_width_add_lt hmul hq1_lt t'.isLt⟩) =
            Eopt.encode (some (v[t / Eυ.width - pos.val]'(by omega))) := funext fun t' => by
          have := hbv (t / Eυ.width + 1) (by omega) hq1_lt t'
            (mul_width_add_lt hmul hq1_lt t'.isLt)
          simpa [show t / Eυ.width + 1 - (pos.val + 1) = t / Eυ.width - pos.val by omega] using this
        have hloc : (localRetMatchedForm V n Eopt hmul pos (t / Eυ.width + 1) hq1_lt).eval
            Unbounded.interpretation x = true ↔
            IsLocalRetMatched V n v (t / Eυ.width - pos.val) := by
          have := eval_localRetMatchedForm V n Eopt hmul pos (t / Eυ.width + 1) (by omega)
            hq1_lt x v hv_len hbv
          simpa [show t / Eυ.width + 1 - (pos.val + 1) = t / Eυ.width - pos.val by omega] using this
        have hget_col : (colL u ++ colR v)[t / Eυ.width]'(by omega) =
            if IsHillUnmatchedRet V n v (t / Eυ.width - pos.val) then
              .orig (v[t / Eυ.width - pos.val]'(by omega))
            else .bar (v[t / Eυ.width - pos.val]'(by omega)) := by
          rw [List.getElem_append_right (by simp [colL, hu_len]; omega)]
          simp [colL, colR, hu_len]
        rw [hget_col]
        have hex_some : ∃ a : α, Eopt.encode (some a) =
            (fun t' : Fin Eopt.width =>
              x ⟨(t / Eυ.width + 1) * Eopt.width + t'.val,
                mul_width_add_lt hmul hq1_lt t'.isLt⟩) :=
          ⟨v[t / Eυ.width - pos.val]'(by omega), hbl.symm⟩
        have hch_some : Classical.choose hex_some = v[t / Eυ.width - pos.val]'(by omega) :=
          Option.some.inj (Eopt.injective ((Classical.choose_spec hex_some).trans hbl))
        by_cases hunm : IsHillUnmatchedRet V n v (t / Eυ.width - pos.val)
        · have hr' : V.IsRet (v[t / Eυ.width - pos.val]'(by omega)) := hunm.2.1
          have hnm : ¬ IsLocalRetMatched V n v (t / Eυ.width - pos.val) := hunm.2.2
          have hex_r : ∃ a : α, V.IsRet a ∧ Eopt.encode (some a) =
              (fun t' : Fin Eopt.width =>
                x ⟨(t / Eυ.width + 1) * Eopt.width + t'.val,
                  mul_width_add_lt hmul hq1_lt t'.isLt⟩) :=
            ⟨v[t / Eυ.width - pos.val]'(by omega), hr', hbl.symm⟩
          have hch_r : Classical.choose hex_r = v[t / Eυ.width - pos.val]'(by omega) :=
            Option.some.inj (Eopt.injective ((Classical.choose_spec hex_r).2.trans hbl))
          have hloc_f : (localRetMatchedForm V n Eopt hmul pos (t / Eυ.width + 1) hq1_lt).eval
              Unbounded.interpretation x = false :=
            Bool.eq_false_iff.mpr fun h => hnm (hloc.mp h)
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          simp [hunm, hex_r, hch_r, hloc_f]
        · have h_not_unm : ¬ (V.IsRet (v[t / Eυ.width - pos.val]'(by omega)) ∧
              ¬ IsLocalRetMatched V n v (t / Eυ.width - pos.val)) :=
            fun h => hunm ⟨by omega, h.1, h.2⟩
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          cases hloc_v : (localRetMatchedForm V n Eopt hmul pos (t / Eυ.width + 1) hq1_lt).eval
              Unbounded.interpretation x with
          | false =>
            have hnr : ∀ a : α, V.IsRet a → Eopt.encode (some a) ≠
                fun t' : Fin Eopt.width =>
                  x ⟨(t / Eυ.width + 1) * Eopt.width + t'.val,
                    mul_width_add_lt hmul hq1_lt t'.isLt⟩ := by
              intro a ha hae
              have ha_eq : a = v[t / Eυ.width - pos.val]'(by omega) :=
                Option.some.inj (Eopt.injective (hae.trans hbl))
              exact h_not_unm ⟨ha_eq ▸ ha, fun hm => by rw [hloc.mpr hm] at hloc_v; cases hloc_v⟩
            have hno : ¬ ∃ a : α, V.IsRet a ∧ Eopt.encode (some a) =
                fun t' : Fin Eopt.width =>
                  x ⟨(t / Eυ.width + 1) * Eopt.width + t'.val,
                    mul_width_add_lt hmul hq1_lt t'.isLt⟩ := by
              rintro ⟨a, ha, hae⟩; exact hnr a ha hae
            simp [hunm, hex_some, hch_some, hno]
          | true =>
            simp [hunm, hex_some, hch_some]
    refine ⟨fullC, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, Language.slice_eq_true_iff]
      have hvalid : validC.eval (unboundedOracleInterp (encodeLang Eυ (langNe V L e))) x 0 = true ↔
          ∃ w : Fin r → Option α, List.ofFn x = encodeWord Eopt (List.ofFn w) := by
        simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp,
          eval_validEncodingCircuit]
        constructor <;> rintro ⟨w, hw⟩ <;>
          refine ⟨w, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]), List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
      have hblock : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          ∀ (j : Fin r) (t : Fin Eopt.width) (hlt : j.val * Eopt.width + t.val < len),
            x ⟨j.val * Eopt.width + t.val, hlt⟩ = Eopt.encode (w j) t := by
        intro w hw j t hlt
        have h1 := congrArg (fun l : List Bool => l[j.val * Eopt.width + t.val]?) hw
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem (by simp [hmul,
          hlt]),
          List.getElem_ofFn, encodeWord_ofFn_getElem Eopt w j t (by simp [hmul, hlt])] at h1
        exact Option.some.inj h1
      have hor : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          (orC.eval (unboundedOracleInterp (encodeLang Eυ (langNe V L e))) x 0 = true ↔
            ∃ u v : List α,
              List.ofFn w = u.map some ++ [none] ++ v.map some ∧ u ≠ [] ∧ v ≠ [] ∧
              colL u ++ colR v ∈ langNe V L e) := by
        intro w hw
        simp only [orC, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
          Circuit.eval_oneGate, Unbounded.interpretation_or, decide_eq_true_iff, Circuit.eval_pi,
          id_eq]
        constructor
        · rintro ⟨pos, hpos⟩
          dsimp only [posBranch] at hpos
          split_ifs at hpos with hbounds
          swap
          · simp [Circuit.eval_mapOp (I :=
            Unbounded.interpretation), Unbounded.eval_constCircuit] at hpos
          simp only [Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi, id_eq, Language.slice_eq_true_iff] at hpos
          obtain ⟨hchk, hq⟩ := hpos
          have hw_pos : w pos = none := by
            have h0 := hchk pos; simp only [↓reduceIte, decide_eq_true_eq] at h0
            exact Eopt.injective ((funext fun t => (hblock w hw pos t _).symm).trans h0.symm)
          have hw_ne : ∀ j : Fin r, j ≠ pos → ∃ a : α, w j = some a := fun j hj => by
            have h0 := hchk j; simp only [hj, ↓reduceIte, decide_eq_true_eq] at h0
            obtain ⟨a, ha⟩ := h0
            exact ⟨a, Eopt.injective ((funext fun t => (hblock w hw j t _).symm).trans ha.symm)⟩
          let uf : Fin pos.val → α := fun i =>
            Classical.choose (hw_ne ⟨i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          let vf : Fin (r - 1 - pos.val) → α := fun j =>
            Classical.choose (hw_ne ⟨pos.val + 1 + j.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have huf : ∀ i : Fin pos.val, w ⟨i.val, by omega⟩ = some (uf i) := fun i =>
            Classical.choose_spec (hw_ne ⟨i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have hvf : ∀ j : Fin (r - 1 - pos.val), w ⟨pos.val + 1 + j.val, by omega⟩ = some (vf j) :=
            fun j => Classical.choose_spec (hw_ne ⟨pos.val + 1 + j.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have hw_eq : List.ofFn w =
              (List.ofFn uf).map some ++ [none] ++ (List.ofFn vf).map some := by
            refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
            rw [List.getElem_ofFn]
            by_cases hlt : t < pos.val
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
              exact huf ⟨t, hlt⟩
            · by_cases heq : t = pos.val
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_ofFn, heq, Nat.sub_self,
                  List.getElem_singleton]
                exact hw_pos
              · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_ofFn]
                have := hvf ⟨t - (pos.val + 1), by simp at ht₁; omega⟩
                simpa [show pos.val + 1 + (t - (pos.val + 1)) = t by omega] using this
          have hbits := hbit_eval pos x (List.ofFn uf) (List.ofFn vf) (by simp) (by simp)
            (fun j hj b hlt => by
              rw [hblock w hw ⟨j, by omega⟩ b hlt, huf ⟨j, hj⟩, List.getElem_ofFn])
            (fun j hj1 hj2 b hlt => by
              have hjeq : (⟨j, hj2⟩ : Fin r) =
                  ⟨pos.val + 1 + (j - (pos.val + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hblock w hw ⟨j, hj2⟩ b hlt, hjeq, hvf ⟨j - (pos.val + 1), by omega⟩,
                List.getElem_ofFn])
          rw [hbits, encodeWord_mem_encodeLang] at hq
          exact ⟨List.ofFn uf, List.ofFn vf, hw_eq,
            List.ne_nil_of_length_pos (by simp; omega),
            List.ne_nil_of_length_pos (by simp; omega), hq⟩
        · rintro ⟨u, v, huv, hu_ne, hv_ne, hNe⟩
          have hlen_uv : u.length + 1 + v.length = r := by
            have := congrArg List.length huv; simp at this; omega
          have hu_pos := List.length_pos_of_ne_nil hu_ne
          have hv_pos := List.length_pos_of_ne_nil hv_ne
          let pos : Fin r := ⟨u.length, by omega⟩
          have hbounds : 0 < pos.val ∧ pos.val + 1 < r := ⟨hu_pos, by dsimp only [pos]; omega⟩
          refine ⟨pos, ?_⟩
          simp only [posBranch, hbounds, and_self, ↓reduceDIte, Unbounded.eval_binCircuit_and,
            Bool.and_eq_true, Circuit.eval_mapOp (I := Unbounded.interpretation),
            Formula.eval_toCircuit, Formula.eval_gate, Unbounded.interpretation_and,
            decide_eq_true_iff, eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi, id_eq, Language.slice_eq_true_iff]
          have hw_at : ∀ j : Fin r,
              ((h1 : j.val < u.length) → w j = some (u[j.val]'h1)) ∧
              (j.val = u.length → w j = none) ∧
              ((h3 : u.length < j.val) →
                w j = some (v[j.val - (u.length + 1)]'(by have := j.isLt; omega))) := by
            intro j
            have hget := congrArg (fun l : List (Option α) => l[j.val]?) huv
            rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hget
            refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
            · rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp [h1]), List.getElem_map] at hget
              exact Option.some.inj hget
            · rw [Fin.eta] at hget
              rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)] at hget
              simp only [List.length_map, h2, Nat.sub_self, List.getElem_singleton] at hget
              exact Option.some.inj hget
            · rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_map] at hget
              simpa using Option.some.inj hget
          refine ⟨fun j => ?_, ?_⟩
          · split_ifs with hj
            · rw [decide_eq_true_eq]
              funext t; rw [hblock w hw j t _, (hw_at j).2.1 (by rw [hj])]
            · rw [decide_eq_true_eq]
              have hne : j.val ≠ u.length := fun h => hj (Fin.ext h)
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · exact ⟨u[j.val]'hlt, funext fun t => by rw [hblock w hw j t _, (hw_at j).1 hlt]⟩
              · exact ⟨v[j.val - (u.length + 1)]'(by have := j.isLt; omega),
                  funext fun t => by rw [hblock w hw j t _, (hw_at j).2.2 hgt]⟩
          · have hbits := hbit_eval pos x u v rfl (by dsimp only [pos]; omega)
              (fun j hj b hlt => by rw [hblock w hw ⟨j, by omega⟩ b hlt, (hw_at ⟨j,
                by omega⟩).1 hj])
              (fun j hj1 hj2 b hlt => by rw [hblock w hw ⟨j, hj2⟩ b hlt, (hw_at ⟨j, hj2⟩).2.2 hj1])
            rw [hbits, encodeWord_mem_encodeLang]; exact hNe
      constructor
      · rintro ⟨hv, ho⟩
        obtain ⟨w, hw⟩ := hvalid.mp hv
        exact ⟨List.ofFn w, (hor w hw).mp ho, hw.symm⟩
      · rintro ⟨u, hu, huenc⟩
        have hulen : u.length = r := by
          have := congrArg List.length huenc
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right Eopt.pos this
        let w : Fin r → Option α := fun i => u[i.val]'(by omega)
        have huw : List.ofFn w = u := List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [w]
        have hw : List.ofFn x = encodeWord Eopt (List.ofFn w) := by rw [huw, huenc]
        exact ⟨hvalid.mpr ⟨w, hw⟩, (hor w hw).mpr (huw.symm ▸ hu)⟩
    · refine (Unbounded.depth_binCircuit_le _ rfl validC orC).trans ?_
      have hv : validC.depth ≤ 4 := by
        simp only [validC, Circuit.depth_mapOp]
        exact (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le Eopt r)
      have hbit_d : ∀ (pos : Fin r) (idx : Fin ((r - 1) * Eυ.width)),
          (colorOutBit V n Eopt Eυ hmul pos idx).depth ≤ 10 :=
        colorOutBit_depth_le V n Eopt Eυ hmul
      have ho : orC.depth ≤ 13 := by
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
        have hpi : (Circuit.pi posBranch).depth ≤ 12 := Circuit.depth_pi_le posBranch fun pos => by
          dsimp only [posBranch]; split_ifs
          · refine (Unbounded.depth_binCircuit_le _ rfl _ _).trans ?_
            refine Nat.add_le_add_right (max_le ?_ ?_) 1
            · rw [Circuit.depth_mapOp]
              refine (Formula.depth_toCircuit_le _).trans ?_
              rw [Formula.depth]
              exact Nat.add_le_add_right
                (Finset.sup_le fun j _ => (depth_unboundedDNF_le _ _).trans (by decide)) 1
            · refine (Circuit.depth_comp_le _ _).trans ?_
              rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
              have := Circuit.depth_pi_le _ (hbit_d pos); omega
          · rw [Circuit.depth_mapOp]; exact (Unbounded.depth_constCircuit_le _).trans (by decide)
        omega
      omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ r * Kopt + 1 := by
        simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le Eopt r
      have hbit_sz : ∀ (pos : Fin r) (idx : Fin ((r - 1) * Eυ.width)),
          (colorOutBit V n Eopt Eυ hmul pos idx).size ≤ Mbit :=
        colorOutBit_size_le V n Eopt Eυ hmul
      have hpos_sz : ∀ pos : Fin r, (posBranch pos).size ≤
          r * Kopt + (r - 1) * Eυ.width * Mbit + 5 := fun pos => by
        dsimp only [posBranch]; split_ifs
        · rw [Unbounded.size_binCircuit]
          have hadd : ∀ a b : ℕ, a ≤ r * Kopt + 1 → b ≤ (r - 1) * Eυ.width * Mbit + 1 →
              a + b + 1 ≤ r * Kopt + (r - 1) * Eυ.width * Mbit + 5 := fun _ _ _ _ => by omega
          refine hadd _ _ ?_ ?_
          · rw [Circuit.size_mapOp, Formula.size_toCircuit, Formula.size]
            refine Nat.add_le_add_right ?_ 1
            calc ∑ j : Fin r, _ ≤ ∑ _j : Fin r, Kopt :=
                  Finset.sum_le_sum fun j _ => size_unboundedDNF_le _ _
              _ = r * Kopt := by simp
          · rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
            have hsum : ∑ idx : Fin ((r - 1) * Eυ.width),
                (colorOutBit V n Eopt Eυ hmul pos idx).size ≤ (r - 1) * Eυ.width * Mbit := by
              calc _ ≤ ∑ _idx : Fin ((r - 1) * Eυ.width), Mbit :=
                    Finset.sum_le_sum fun idx _ => hbit_sz pos idx
                _ = (r - 1) * Eυ.width * Mbit := by simp
            exact Nat.add_le_add_right hsum 1
        · rw [Circuit.size_mapOp, Unbounded.size_constCircuit]; omega
      have ho : orC.size ≤ r * (r * Kopt + (r - 1) * Eυ.width * Mbit + 5) + 1 := by
        simp only [orC, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate,
          Circuit.size_pi]
        have hsum := Finset.sum_le_sum fun pos (_ : pos ∈ Finset.univ) => hpos_sz pos
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        exact Nat.add_le_add_right hsum 1
      have hle1 : r * Kopt ≤ len * Kopt := Nat.mul_le_mul_right Kopt hr_le
      have hle2 : (r - 1) * Eυ.width * Mbit ≤ len * Eυ.width * Mbit :=
        Nat.mul_le_mul_right Mbit (Nat.mul_le_mul_right Eυ.width (by omega))
      have hle3 : r * (r * Kopt + (r - 1) * Eυ.width * Mbit + 5) ≤
          (len + 1) * (len * Kopt + len * Eυ.width * Mbit + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      linarith [hv, ho, hle1, hle3]
    · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_pi fun pos => ?_)
      dsimp only [posBranch]; split_ifs
      · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
          (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
        refine oracleArityAtMost_comp ?_ (oracleArityAtMost_mapOp _ _)
        exact oracleArityAtMost_oneGate_query _ _ (Nat.mul_le_mul_right Eυ.width (by omega))
      · exact oracleArityAtMost_mapOp _ _
    · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
        (noOracleToOraclePath_pi fun pos => ?_)
      dsimp only [posBranch]; split_ifs
      · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
        exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
          (oracleFree_mapOp _)
      · exact noOracleToOraclePath_mapOp _
  · refine ⟨(Unbounded.constCircuit (Signature.Hom.id _) false).mapOp toUnboundedOracle,
      fun x => ?_,
      by rw [Circuit.depth_mapOp]; exact (Unbounded.depth_constCircuit_le _).trans (by decide),
      by rw [Circuit.size_mapOp, Unbounded.size_constCircuit]
         exact Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_add_left _ _),
      oracleArityAtMost_mapOp _ _, noOracleToOraclePath_mapOp _⟩
    funext o; rw [Subsingleton.elim o 0, single_apply,
      Circuit.eval_mapOp (I := Unbounded.interpretation), Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
    obtain ⟨w, ⟨u, v, rfl, hu, hv, _⟩, henc⟩ := hmem
    have hlen : (u.length + 1 + v.length) * Eopt.width = len := by
      have := congrArg List.length henc; simp [encodeWord_length] at this; linarith
    have hdvd : Eopt.width ∣ len := ⟨u.length + 1 + v.length, by rw [← hlen, Nat.mul_comm]⟩
    have hdiv_eq : len / Eopt.width = u.length + 1 + v.length := by
      rw [← hlen, Nat.mul_div_cancel _ Eopt.pos]
    have h1 := List.length_pos_of_ne_nil hu
    have h2 := List.length_pos_of_ne_nil hv
    exact hdiv ⟨hdvd, by omega⟩


end Papers.arxiv_2302_13116
