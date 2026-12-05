module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.CaiProbability
public import Papers.arxiv_2310_17762.CircuitLowerBound
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cai's Theorem (`S_2P ⊆ ZPP^{NP}`), Corollary 3 (`ZPE^{NP}` Lower Bounds), and Theorem 5

Combines `CaiProbability.lean` and `CircuitLowerBound.lean` to establish:

* `S2POracle_subset_ZPPNPOracle`, `S2P_subset_ZPPNP`: Cai's theorem `[Cai07]`.
* `S2EOracle_subset_ZPENPOracle`, `S2E_subset_ZPENP`: exponential-time scaling
  `S_2E^A ⊆ ZPE^{NP^A}`.
* `ZPENPOracle_not_subset_ioSIZEOracle`, `ZPENP_not_subset_ioSIZE`: **Corollary 3**
  (`ECCC_4_4_2024.tex:94-96`).
* `SingleValuedFS2POracle.toFZPPNPOracle`, `SingleValuedFS2P.toFZPPNP`: single-valued search
  analogue `FS_2P^A → FZPP^{NP^A}`.
* `singleValuedFZPPNPOracle_avoid`, `singleValuedFZPPNP_avoid`,
  `singleValuedFZPPNPOracle_avoid_succ`, `singleValuedFZPPNP_avoid_succ`: **Theorem 5**
  (`ECCC_4_4_2024.tex:105-107`).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Probability Finset Turing.MultiTapeTM

/-! ### Cai's Theorem (`S_2P ⊆ ZPP^{NP}`, `S_2E ⊆ ZPE^{NP}`) and Corollary 3 -/

/-- **Cai's Theorem (relativized, polynomial time)** (`[Cai07]`):
for every oracle `A`, `S_2P^A ⊆ ZPP^{NP^A}`. -/
theorem S2POracle_subset_ZPPNPOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    S2POracle A enc ⊆ ZPPNPOracle A enc := by
  rintro L ⟨p, V, hV, hS2⟩
  obtain ⟨O, hO_NP, hO_eq⟩ :=
    exists_NPWithOracle_bits_extension (caiQueryLang_mem_NPWithOracle hV)
  let q : Polynomial ℕ :=
    (p + 1) * ((p + 1) * (Polynomial.C 11 * (2 * p + 2)) * ((p + 1) * p + (p + 1)))
  have hqEval : ∀ n : ℕ, q.eval n = caiTotalLen (p.eval n) 0 := by
    intro n
    simp [q, caiTotalLen_eq, caiRoundLen_eq, caiTrials_eq, caiSlotWidth_eq]
  let Vzpp : α × List Bool → Option Bool := fun x =>
    caiDecider O enc x.1 (p.eval (enc x.1).length) 0 x.2
  have hVzpp : ComputableInPolyTimeWithOracle O Vzpp
      (encPair enc encBits) (encOption encBool) := by
    have ha := ComputableInPolyTime.fst enc encBits
    have hr := ComputableInPolyTime.snd enc encBits
    have hm := (ComputableInPolyTime.unary_eval p).comp
      (ComputableInPolyTime.length_bits_comp ha.encoding_comp)
    have hres := (computableInPolyTimeWithOracle_caiDecider O enc).preprocess
      ((ha.prod (hm.prod (.const 0))).prod hr)
    exact hres
  refine Set.mem_iUnion₂.mpr ⟨O, hO_NP, q, Vzpp, hVzpp, fun a => ?_⟩
  constructor
  · intro r b hrb
    exact caiDecider_sound hO_eq (hS2 a) (List.ofFn r) b hrb
  · have hfail := caiDecider_fail_count_le hO_eq a (p.eval (enc a).length) 0
    rw [← hqEval (enc a).length] at hfail
    have hsum : #{r : BitString (q.eval (enc a).length) | (Vzpp (a, List.ofFn r)).isSome} +
        #{r : BitString (q.eval (enc a).length) | Vzpp (a, List.ofFn r) = none} =
        2 ^ q.eval (enc a).length := by
      have heq : (univ.filter fun r : BitString (q.eval (enc a).length) =>
            ¬(Vzpp (a, List.ofFn r)).isSome) =
          univ.filter fun r : BitString (q.eval (enc a).length) =>
            Vzpp (a, List.ofFn r) = none := by
        ext r; simp
      rw [← heq, card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    change 2 ^ q.eval (enc a).length ≤
      2 * #{r : BitString (q.eval (enc a).length) | (Vzpp (a, List.ofFn r)).isSome}
    have h4 : 4 * #{r : BitString (q.eval (enc a).length) | Vzpp (a, List.ofFn r) = none} ≤
        2 ^ q.eval (enc a).length := by simpa using hfail
    omega

/-- **Cai's Theorem (unrelativized, polynomial time)** (`[Cai07]`): `S_2P ⊆ ZPP^{NP}`. -/
theorem S2P_subset_ZPPNP {α : Type} (enc : α ↪ List Bool) :
    S2P enc ⊆ ZPPNP enc := by
  rw [← S2POracle_empty_eq_S2P, ← ZPPNPOracle_empty_eq_ZPPNP]
  exact S2POracle_subset_ZPPNPOracle ∅ enc

private theorem caiTotalLen_zero_le_pow (m : ℕ) :
    caiTotalLen m 0 ≤ 2 ^ 6 * (m + 1) ^ 5 := by
  rw [caiTotalLen_eq, caiRoundLen_eq, caiTrials_eq, caiSlotWidth_eq]
  have h1 : 11 * (2 * m + 0 + 2) ≤ 32 * (m + 1) := by omega
  have h2 : (m + 1) * m + (m + 1) ≤ (m + 1) * (m + 1) := by
    have : m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
    nlinarith
  have h3 : (m + 1) * (11 * (2 * m + 0 + 2)) * ((m + 1) * m + (m + 1)) ≤
      (m + 1) * (32 * (m + 1)) * ((m + 1) * (m + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have h4 := Nat.mul_le_mul_left (m + 1) h3
  have h5 : (m + 1) * ((m + 1) * (32 * (m + 1)) * ((m + 1) * (m + 1))) ≤
      2 ^ 6 * (m + 1) ^ 5 := by
    have : (m + 1) * ((m + 1) * (32 * (m + 1)) * ((m + 1) * (m + 1))) = 32 * (m + 1) ^ 5 := by
      ring
    rw [this]; exact Nat.mul_le_mul_right _ (by decide)
  exact h4.trans h5

/-- **Cai's Theorem (relativized, exponential time)** (`[Cai07]`):
for every oracle `A`, `S_2E^A ⊆ ZPE^{NP^A}`. -/
theorem S2EOracle_subset_ZPENPOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    S2EOracle A enc ⊆ ZPENPOracle A enc := by
  classical
  rintro L ⟨k, V, hV, hS2⟩
  obtain ⟨O, hO_NP, hO_eq⟩ :=
    exists_NPWithOracle_bits_extension (caiQueryLang_mem_NPWithOracle hV)
  let b0 : Bool := decide (∃ a₀ : α, enc a₀ = [] ∧ a₀ ∈ L)
  let k' : ℕ := 5 * k + 11
  let Vzpe : α × List Bool → Option Bool := fun x =>
    if (enc x.1).length = 0 then some b0
    else
      let m := cappedTwoPow (k * (enc x.1).length) x.2.length
      caiDecider O enc x.1 m 0 x.2
  have hVzpe : ComputableInPolyTimeWithOracle O Vzpe
      (encPair enc encBits) (encOption encBool) := by
    have ha := ComputableInPolyTime.fst enc encBits
    have hr := ComputableInPolyTime.snd enc encBits
    have hlenA := ComputableInPolyTime.length_bits_comp ha.encoding_comp
    have hlenR := ComputableInPolyTime.length_bits_comp hr
    have hm := computableInPolyTime_cappedTwoPow
      (ComputableInPolyTime.unary_mul' (.const k) hlenA) hlenR
    have hmain := (computableInPolyTimeWithOracle_caiDecider O enc).preprocess
      ((ha.prod (hm.prod (.const 0))).prod hr)
    have hmap := hmain.map_with (output := encOption encBool) (g := fun x res =>
        if (enc x.1).length = 0 then some b0 else res) (by
      have hf := ComputableInPolyTime.fst (encPair enc encBits) (encOption encBool)
      have hs := ComputableInPolyTime.snd (encPair enc encBits) (encOption encBool)
      have hcond := ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.length_bits_comp hf.fst'.encoding_comp) (.const 0)
      have hite := ComputableInPolyTime.ite hcond
        (ComputableInPolyTime.const (encOut := encOption encBool) (some b0)) hs
      refine hite.of_enc_eq (encD := encOption encBool) fun p => ?_
      by_cases h0 : (enc p.1.1).length = 0 <;> simp [h0])
    exact hmap
  refine Set.mem_iUnion₂.mpr ⟨O, hO_NP, k', Vzpe, hVzpe, fun a => ?_⟩
  by_cases hn0 : (enc a).length = 0
  · constructor
    · intro r b hrb
      simp only [Vzpe, hn0, ↓reduceIte] at hrb
      have hbeq : b = b0 := (Option.some.inj hrb).symm
      subst hbeq
      simp only [b0, decide_eq_true_eq]
      constructor
      · rintro ⟨a₀, ha₀, ha₀L⟩
        have hnil : enc a = [] := List.eq_nil_of_length_eq_zero hn0
        have : a = a₀ := enc.injective (hnil.trans ha₀.symm)
        rwa [this]
      · intro haL
        exact ⟨a, List.eq_nil_of_length_eq_zero hn0, haL⟩
    · have hall : acceptCount (fun x => (Vzpe x).isSome) a (2 ^ (k' * (enc a).length)) =
          2 ^ (2 ^ (k' * (enc a).length)) := by
        simp only [acceptCount, Vzpe, hn0, ↓reduceIte, Option.isSome_some, Finset.filter_true,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      dsimp only
      rw [hall]; omega
  · have hn1 : 1 ≤ (enc a).length := by omega
    set n := (enc a).length with hnEq
    set m := 2 ^ (k * n)
    have hTge : caiTotalLen m 0 ≤ 2 ^ (k' * n) := by
      have hm1 : m + 1 ≤ 2 ^ (k * n + 1) := by
        rw [pow_succ']; have : 1 ≤ m := Nat.two_pow_pos _; omega
      have h5 : (m + 1) ^ 5 ≤ 2 ^ (5 * (k * n + 1)) := by
        calc (m + 1) ^ 5 ≤ (2 ^ (k * n + 1)) ^ 5 := Nat.pow_le_pow_left hm1 5
          _ = 2 ^ (5 * (k * n + 1)) := by rw [← pow_mul, Nat.mul_comm]
      calc caiTotalLen m 0
          ≤ 2 ^ 6 * (m + 1) ^ 5 := caiTotalLen_zero_le_pow m
        _ ≤ 2 ^ 6 * 2 ^ (5 * (k * n + 1)) := Nat.mul_le_mul_left _ h5
        _ = 2 ^ (6 + 5 * (k * n + 1)) := by rw [← pow_add]
        _ ≤ 2 ^ (k' * n) := Nat.pow_le_pow_right (by decide) (by dsimp only [k']; nlinarith)
    have hmLeT : m ≤ 2 ^ (k' * n) := by
      have : m ≤ caiTotalLen m 0 := by
        rw [caiTotalLen_eq, caiRoundLen_eq, caiTrials_eq, caiSlotWidth_eq]
        have hpos : 1 ≤ (m + 1) * (11 * (2 * m + 0 + 2)) * ((m + 1) * m + (m + 1)) :=
          Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (by omega))
            (Nat.add_pos_right _ (Nat.succ_pos m))
        have := Nat.le_mul_of_pos_right (m + 1) hpos
        omega
      exact this.trans hTge
    have hcapEq : ∀ r : BitString (2 ^ (k' * n)),
        cappedTwoPow (k * n) (List.ofFn r).length = m := by
      intro r
      rw [cappedTwoPow_eq, List.length_ofFn]
      exact Nat.min_eq_left hmLeT
    have hdecTake : ∀ r : BitString (2 ^ (k' * n)),
        caiDecider O enc a m 0 (List.ofFn r) =
          caiDecider O enc a m 0 ((List.ofFn r).take (caiTotalLen m 0)) := by
      intro r
      have hrowEq : ∀ sIdx < m + 1,
          listRow (caiRoundLen m 0) sIdx (List.ofFn r) =
            listRow (caiRoundLen m 0) sIdx ((List.ofFn r).take (caiTotalLen m 0)) := by
        intro sIdx hsIdx
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        have hiR : i < caiRoundLen m 0 := by simpa using hi₁
        rw [getElem_listRow hiR, getElem_listRow hiR, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_take_of_lt]
        have h1 : (sIdx + 1) * caiRoundLen m 0 ≤ (m + 1) * caiRoundLen m 0 :=
          Nat.mul_le_mul_right _ hsIdx
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [caiTotalLen_eq]; omega
      let stepF (bits : List Bool) :
          ℕ × (Option Bool × List (List Bool)) → ℕ × (Option Bool × List (List Bool)) := fun st =>
        let stepIdx := st.1; let res := st.2.1; let X := st.2.2
        let hasUncov := decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O)
        let roundBits := listRow (caiRoundLen m 0) stepIdx bits
        let Y := caiCollectY O enc a m 0 X roundBits
        let hasCover := decide (encCaiQuery enc (.inr (.inr ((a, m), (Y, [])))) ∈ O)
        let xCand := extractBitsOracle O (caiQ2Enc enc) ((a, m), Y) m
        if res.isSome then (stepIdx + 1, (res, X))
        else if !hasUncov then (stepIdx + 1, (some true, X))
        else if !hasCover then (stepIdx + 1, (some false, X))
        else (stepIdx + 1, (none, xCand.take m :: X))
      have hiterEq : ∀ t (ht : t ≤ m + 1),
          (stepF (List.ofFn r))^[t] (0, (none, [])) =
            (stepF ((List.ofFn r).take (caiTotalLen m 0)))^[t] (0, (none, [])) ∧
          ((stepF (List.ofFn r))^[t] (0, (none, []))).1 = t := by
        intro t
        induction t with
        | zero =>
          intro _
          simp only [Function.iterate_zero, id_eq, and_self]
        | succ t ih =>
          intro ht
          obtain ⟨heq, hfst⟩ := ih (by omega)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          set st := (stepF (List.ofFn r))^[t] (0, (none, []))
          rw [← heq]
          have hst1 : st.1 = t := hfst
          have hstEq : stepF (List.ofFn r) st =
              stepF ((List.ofFn r).take (caiTotalLen m 0)) st := by
            dsimp only [stepF]
            rw [hst1, hrowEq t (by omega)]
          have hfstNext : (stepF (List.ofFn r) st).1 = t + 1 := by
            dsimp only [stepF]
            rw [hst1]
            split_ifs <;> rfl
          exact ⟨hstEq, hfstNext⟩
      rw [caiDecider_eq, caiDecider_eq]
      change (let finalSt := (stepF (List.ofFn r))^[m + 1] (0, (none, []))
        let res := finalSt.2.1; let X := finalSt.2.2
        if res.isSome then res
        else if !decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O) then some true
        else none) =
        (let finalSt := (stepF ((List.ofFn r).take (caiTotalLen m 0)))^[m + 1] (0, (none, []))
        let res := finalSt.2.1; let X := finalSt.2.2
        if res.isSome then res
        else if !decide (encCaiQuery enc (.inl ((a, m), (X, ((0, []), [])))) ∈ O) then some true
        else none)
      rw [(hiterEq (m + 1) le_rfl).1]
    constructor
    · intro r b hrb
      simp only [Vzpe, hn0, ↓reduceIte, ← hnEq, hcapEq r] at hrb
      exact caiDecider_sound hO_eq (hS2 a) (List.ofFn r) b hrb
    · have hcountTake :
          #{r : BitString (2 ^ (k' * n)) | (Vzpe (a, List.ofFn r)).isSome} =
            2 ^ (2 ^ (k' * n) - caiTotalLen m 0) *
              #{w : BitString (caiTotalLen m 0) | (caiDecider O enc a m 0 (List.ofFn w)).isSome}
                := by
        have hrew : (univ.filter fun r : BitString (2 ^ (k' * n)) =>
              (Vzpe (a, List.ofFn r)).isSome) =
            univ.filter fun r : BitString (2 ^ (k' * n)) =>
              (caiDecider O enc a m 0 ((List.ofFn r).take (caiTotalLen m 0))).isSome := by
          ext r
          simp only [mem_filter, mem_univ, true_and, Vzpe, hn0, ↓reduceIte, ← hnEq,
            hcapEq r, hdecTake r]
        rw [hrew]
        exact card_filter_take hTge (fun u => (caiDecider O enc a m 0 u).isSome = true)
      have hfail := caiDecider_fail_count_le hO_eq a m 0
      have hsum : #{w : BitString (caiTotalLen m 0) |
            (caiDecider O enc a m 0 (List.ofFn w)).isSome} +
          #{w : BitString (caiTotalLen m 0) | caiDecider O enc a m 0 (List.ofFn w) = none} =
          2 ^ (caiTotalLen m 0) := by
        have heq : (univ.filter fun w : BitString (caiTotalLen m 0) =>
              ¬(caiDecider O enc a m 0 (List.ofFn w)).isSome) =
            univ.filter fun w : BitString (caiTotalLen m 0) =>
              caiDecider O enc a m 0 (List.ofFn w) = none := by
          ext w; simp
        rw [← heq, card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      have hhalf : 2 ^ (caiTotalLen m 0) ≤
          2 * #{w : BitString (caiTotalLen m 0) | (caiDecider O enc a m 0 (List.ofFn w)).isSome}
            := by
        have h4 : 4 * #{w : BitString (caiTotalLen m 0) |
            caiDecider O enc a m 0 (List.ofFn w) = none} ≤ 2 ^ (caiTotalLen m 0) := by
          simpa using hfail
        omega
      change 2 ^ (2 ^ (k' * n)) ≤
        2 * #{r : BitString (2 ^ (k' * n)) | (Vzpe (a, List.ofFn r)).isSome}
      rw [hcountTake, show 2 ^ (2 ^ (k' * n)) =
        2 ^ (2 ^ (k' * n) - caiTotalLen m 0) * 2 ^ (caiTotalLen m 0) by
          rw [← pow_add, Nat.sub_add_cancel hTge]]
      calc 2 ^ (2 ^ (k' * n) - caiTotalLen m 0) * 2 ^ (caiTotalLen m 0)
          ≤ 2 ^ (2 ^ (k' * n) - caiTotalLen m 0) *
            (2 * #{w : BitString (caiTotalLen m 0) |
              (caiDecider O enc a m 0 (List.ofFn w)).isSome}) := Nat.mul_le_mul_left _ hhalf
        _ = 2 * (2 ^ (2 ^ (k' * n) - caiTotalLen m 0) *
            #{w : BitString (caiTotalLen m 0) |
              (caiDecider O enc a m 0 (List.ofFn w)).isSome}) := by ring

/-- **Cai's Theorem (unrelativized, exponential time)** (`[Cai07]`): `S_2E ⊆ ZPE^{NP}`. -/
theorem S2E_subset_ZPENP {α : Type} (enc : α ↪ List Bool) :
    S2E enc ⊆ ZPENP enc := by
  rw [← S2EOracle_empty_eq_S2E, ← ZPENPOracle_empty_eq_ZPENP]
  exact S2EOracle_subset_ZPENPOracle ∅ enc

/-- **Corollary 3 (relativized)** (`ECCC_4_4_2024.tex:94-96`):
for every oracle `A`, `ZPE^{NP^A} ⊄ i.o.-SIZE^A[2 ^ n / n]`. -/
theorem ZPENPOracle_not_subset_ioSIZEOracle (A : Language Bool) :
    ¬ (ZPENPOracle (A : Set (List Bool)) encBits ⊆ IoSIZEOracle A (fun n => 2 ^ n / n)) :=
  fun hsub =>
    S2EOracle_not_subset_ioSIZEOracle A
      ((S2EOracle_subset_ZPENPOracle (A : Set (List Bool)) encBits).trans hsub)

/-- **Corollary 3 (unrelativized)** (`ECCC_4_4_2024.tex:94-96`):
`ZPE^{NP} ⊄ i.o.-SIZE[2 ^ n / n]`. -/
theorem ZPENP_not_subset_ioSIZE :
    ¬ (ZPENP encBits ⊆ IoSIZE (fun n => 2 ^ n / n)) :=
  fun hsub => S2E_not_subset_ioSIZE ((S2E_subset_ZPENP encBits).trans hsub)

/-! ### Single-Valued `FS_2P → FZPP^{NP}` and Theorem 5 -/

/-- Every relativized single-valued `FS_2P^A` search algorithm yields a relativized single-valued
`FZPP^{NP^A}` search algorithm (`[Cai07]`, Section 1.1.3). -/
theorem SingleValuedFS2POracle.toFZPPNPOracle {α : Type} {A : Set (List Bool)}
    {enc : α ↪ List Bool} {R : α → List Bool → Prop}
    (h : SingleValuedFS2POracle A enc R) :
    SingleValuedFZPPNPOracle A enc R := by
  classical
  obtain ⟨ℓ, V, hV, hspec⟩ := h
  obtain ⟨qOut, hqOut⟩ := hV.polyBounded_length.exists_polynomial
  let M : Polynomial ℕ := qOut.comp (2 * Polynomial.X + 3 * ℓ + 2)
  have hMbound : ∀ (a : α) (π₁ π₂ : List Bool),
      π₁.length = ℓ.eval (enc a).length → π₂.length = ℓ.eval (enc a).length →
      (V (a, (π₁, π₂))).length ≤ M.eval (enc a).length := by
    intro a π₁ π₂ h1 h2
    have hle := hqOut (a, (π₁, π₂))
    simp only [encBits, Function.Embedding.refl_apply, length_encPair, h1, h2] at hle
    have heq : 2 * (enc a).length + 1 + (2 * ℓ.eval (enc a).length + 1 + ℓ.eval (enc a).length) =
        (2 * Polynomial.X + 3 * ℓ + 2).eval (enc a).length := by
      simp; ring
    rw [heq] at hle
    simpa only [M, Polynomial.eval_comp] using hle
  -- Single `S_2P^A` verifier for length queries `(false, i)` and bit queries `(true, i)`.
  let encFS : (α × (Bool × ℕ)) ↪ List Bool := encPair enc (encPair encBool encUnary)
  let Vfs : (α × (Bool × ℕ)) × (List Bool × List Bool) → Bool := fun p =>
    let y := V (p.1.1, p.2)
    if p.1.2.1 then y.getD p.1.2.2 false else decide (p.1.2.2 < y.length)
  have hVfs : ComputableInPolyTimeWithOracle A Vfs
      (encPair encFS (encPair encBits encBits)) encBool := by
    have hVpre : ComputableInPolyTimeWithOracle A
        (fun p : (α × (Bool × ℕ)) × (List Bool × List Bool) => V (p.1.1, p.2))
        (encPair encFS (encPair encBits encBits)) encBits :=
      hV.preprocess ((ComputableInPolyTime.fst _ _).fst'.prod (ComputableInPolyTime.snd _ _))
    exact hVpre.map_with (g := fun p y =>
        if p.1.2.1 then y.getD p.1.2.2 false else decide (p.1.2.2 < y.length)) (by
      have hf := ComputableInPolyTime.fst (encPair encFS (encPair encBits encBits)) encBits
      have hy := ComputableInPolyTime.snd (encPair encFS (encPair encBits encBits)) encBits
      have hflag := hf.fst'.snd'.fst'
      have hi := hf.fst'.snd'.snd'
      have hget := ComputableInPolyTime.bitsGetDWithInput hy hi false
      have hlt : ComputableInPolyTime
          (fun t : ((α × (Bool × ℕ)) × (List Bool × List Bool)) × List Bool =>
            decide (t.1.1.2.2 < t.2.length))
          (encPair (encPair encFS (encPair encBits encBits)) encBits) encBool :=
        (ComputableInPolyTime.unary_lt.comp
          (hi.prod (ComputableInPolyTime.length_bits_comp hy))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.ite hflag hget hlt)
  obtain ⟨O, hO_NP, hO_eq⟩ :=
    exists_NPWithOracle_bits_extension (caiQueryLang_mem_NPWithOracle hVfs)
  -- Random bits per single-bit query and total polynomial random length.
  let qBlock : Polynomial ℕ :=
    (ℓ + 1) * ((ℓ + 1) * (Polynomial.C 11 * (2 * ℓ + (M + 1) + 2)) * ((ℓ + 1) * ℓ + (ℓ + 1)))
  let qTot : Polynomial ℕ := 2 * M * qBlock
  have hqBlock : ∀ n : ℕ, qBlock.eval n = caiTotalLen (ℓ.eval n) (M.eval n + 1) := by
    intro n
    simp [qBlock, caiTotalLen_eq, caiRoundLen_eq, caiTrials_eq, caiSlotWidth_eq]
  have hqTot : ∀ n : ℕ, qTot.eval n = 2 * M.eval n * caiTotalLen (ℓ.eval n) (M.eval n + 1) := by
    intro n
    simp [qTot, hqBlock]
  -- Bit-by-bit `FZPP^{NP^A}` extractor using `2 * M(|enc a|)` independent `caiDecider` blocks.
  let stepRec : (α × List Bool) → (ℕ × Option (List Bool)) → ℕ × Option (List Bool) :=
    fun p st =>
      let a := p.1; let rBits := p.2; let i := st.1; let acc := st.2
      let n := (enc a).length
      let m := ℓ.eval n; let c := M.eval n + 1; let B := caiTotalLen m c
      let bLen := caiDecider O encFS (a, (false, i)) m c (listRow B (2 * i) rBits)
      let bVal := caiDecider O encFS (a, (true, i)) m c (listRow B (2 * i + 1) rBits)
      let nextAcc :=
        match acc, bLen, bVal with
        | some pref, some true, some bit => some (pref ++ [bit])
        | some pref, some false, some _ => some pref
        | _, _, _ => none
      (i + 1, nextAcc)
  let Vfzpp : α × List Bool → Option (List Bool) := fun p =>
    ((stepRec p)^[M.eval (enc p.1).length] (0, some [])).2
  have hVfzpp : ComputableInPolyTimeWithOracle O Vfzpp
      (encPair enc encBits) (encOption encBits) := by
    let encIn := encPair enc encBits
    let encSt := encPair encUnary (encOption encBits)
    let encObs := encPair (encOption encBool) (encOption encBool)
    let count : α × List Bool → ℕ := fun p => M.eval (enc p.1).length
    let obs : (α × List Bool) × (ℕ × Option (List Bool)) → Option Bool × Option Bool := fun t =>
      let a := t.1.1; let rBits := t.1.2; let i := t.2.1
      let n := (enc a).length
      let m := ℓ.eval n; let c := M.eval n + 1; let B := caiTotalLen m c
      (caiDecider O encFS (a, (false, i)) m c (listRow B (2 * i) rBits),
       caiDecider O encFS (a, (true, i)) m c (listRow B (2 * i + 1) rBits))
    let trans : ((α × List Bool) × (ℕ × Option (List Bool))) × (Option Bool × Option Bool) →
        ℕ × Option (List Bool) := fun t =>
      let i := t.1.2.1; let acc := t.1.2.2; let bLen := t.2.1; let bVal := t.2.2
      let nextAcc :=
        match acc, bLen, bVal with
        | some pref, some true, some bit => some (pref ++ [bit])
        | some pref, some false, some _ => some pref
        | _, _, _ => none
      (i + 1, nextAcc)
    have hcount : ComputableInPolyTime count encIn encUnary :=
      (ComputableInPolyTime.unary_eval M).comp
        (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.fst enc encBits).encoding_comp)
    have hinit : ComputableInPolyTime (fun _ : α × List Bool => (0, some ([] : List Bool)))
        encIn encSt :=
      ComputableInPolyTime.const (0, some [])
    have hobs : ComputableInPolyTimeWithOracle O obs (encPair encIn encSt) encObs := by
      have hf := ComputableInPolyTime.fst encIn encSt
      have hs := ComputableInPolyTime.snd encIn encSt
      have ha := hf.fst'
      have hrBits := hf.snd'
      have hi := hs.fst'
      have hn := ComputableInPolyTime.length_bits_comp ha.encoding_comp
      have hm := (ComputableInPolyTime.unary_eval ℓ).comp hn
      have hc := ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_eval M).comp hn)
        (.const 1)
      have hB : ComputableInPolyTime
          (fun t : (α × List Bool) × (ℕ × Option (List Bool)) =>
            caiTotalLen (ℓ.eval (enc t.1.1).length) (M.eval (enc t.1.1).length + 1))
          (encPair encIn encSt) encUnary :=
        ((ComputableInPolyTime.unary_eval qBlock).comp hn).of_enc_eq fun t => by
          dsimp only [Function.comp_apply]
          rw [hqBlock]
      have h2i := ComputableInPolyTime.unary_mul' (.const 2) hi
      have h2i1 := ComputableInPolyTime.unary_add' h2i (.const 1)
      have hrow0 := ComputableInPolyTime.bitsRowWithInput hB h2i hrBits
      have hrow1 := ComputableInPolyTime.bitsRowWithInput hB h2i1 hrBits
      have hdec0 := (computableInPolyTimeWithOracle_caiDecider O encFS).preprocess
        (((ha.prod ((ComputableInPolyTime.const false).prod hi)).prod (hm.prod hc)).prod hrow0)
      have hdec1 := (computableInPolyTimeWithOracle_caiDecider O encFS).preprocess
        (((ha.prod ((ComputableInPolyTime.const true).prod hi)).prod (hm.prod hc)).prod hrow1)
      exact hdec0.prod hdec1
    have htrans : ComputableInPolyTime trans (encPair (encPair encIn encSt) encObs) encSt := by
      have hf := ComputableInPolyTime.fst (encPair encIn encSt) encObs
      have hs := ComputableInPolyTime.snd (encPair encIn encSt) encObs
      have hi1 := ComputableInPolyTime.unary_add' hf.snd'.fst' (.const 1)
      have hacc := hf.snd'.snd'
      have hbLen := hs.fst'
      have hbVal := hs.snd'
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
        (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq fun _ => rfl
      have hnextAcc : ComputableInPolyTime
          (fun t : ((α × List Bool) × (ℕ × Option (List Bool))) × (Option Bool × Option Bool) =>
            match t.1.2.2, t.2.1, t.2.2 with
            | some pref, some true, some bit => some (pref ++ [bit])
            | some pref, some false, some _ => some pref
            | _, _, _ => none)
          (encPair (encPair encIn encSt) encObs) (encOption encBits) := by
        have hok := ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.optionIsSome hacc).prod
            (ComputableInPolyTime.bool_and.comp
              ((ComputableInPolyTime.optionIsSome hbLen).prod
                (ComputableInPolyTime.optionIsSome hbVal))))
        have hpref := ComputableInPolyTime.optionGetDWithInput hacc (.const [])
        have hlenB := ComputableInPolyTime.optionGetDWithInput hbLen (.const false)
        have hvalB := ComputableInPolyTime.optionGetDWithInput hbVal (.const false)
        have happ := ComputableInPolyTime.bitsAppend hpref (hsing.comp hvalB)
        have hbody := (ComputableInPolyTime.optionSome encBits).comp
          (ComputableInPolyTime.ite hlenB happ hpref)
        refine (ComputableInPolyTime.ite hok hbody (.const none)).of_enc_eq fun t => ?_
        rcases t with ⟨⟨⟨a, r⟩, ⟨i, acc⟩⟩, ⟨bL, bV⟩⟩
        rcases acc with _ | pref <;> rcases bL with _ | bl <;> rcases bV with _ | bv <;>
          simp
        cases bl <;> simp
      exact hi1.prod hnextAcc
    have hbound : ∀ p st r, (encSt (trans ((p, st), r))).length ≤ (encSt st).length + 3 := by
      intro p ⟨i, acc⟩ ⟨bL, bV⟩
      simp only [encSt, trans, length_encPair, encUnary_apply, List.length_replicate]
      rcases acc with _ | pref <;> rcases bL with _ | bl <;> rcases bV with _ | bv <;>
        try (simp [encOption_none, encOption_some]; omega)
      cases bl <;> (simp [encOption_some, encBits]; omega)
    have hiter := computableInPolyTimeWithOracle_iterate_map hcount hinit hobs htrans
      (growth := fun _ => 3) (ComputableInPolyTime.const 3).polyBounded hbound
    exact hiter.map (ComputableInPolyTime.snd encUnary (encOption encBits))
  refine ⟨O, hO_NP, qTot, Vfzpp, hVfzpp, fun a => ?_⟩
  obtain ⟨y, hyOut, hyR⟩ := hspec a
  set n := (enc a).length
  set m := ℓ.eval n
  set Mv := M.eval n
  set c := Mv + 1
  set B := caiTotalLen m c
  have hyLenLe : y.length ≤ Mv := by
    obtain ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, _⟩⟩ := hyOut
    rw [← hall₁ π₂ hπ₂]
    exact hMbound a π₁ π₂ hπ₁ hπ₂
  have hS2_len : ∀ i,
      ((i < y.length → ∃ π₁ : List Bool, π₁.length = m ∧
          ∀ π₂ : List Bool, π₂.length = m → Vfs ((a, (false, i)), (π₁, π₂)) = true) ∧
       (¬(i < y.length) → ∃ π₂ : List Bool, π₂.length = m ∧
          ∀ π₁ : List Bool, π₁.length = m → Vfs ((a, (false, i)), (π₁, π₂)) = false)) := by
    intro i
    obtain ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩ := hyOut
    exact ⟨fun hi => ⟨π₁, hπ₁, fun q hq => by simp [Vfs, hall₁ q hq, hi]⟩,
      fun hi => ⟨π₂, hπ₂, fun q hq => by simp [Vfs, hall₂ q hq, hi]⟩⟩
  have hS2_val : ∀ i,
      ((y.getD i false = true → ∃ π₁ : List Bool, π₁.length = m ∧
          ∀ π₂ : List Bool, π₂.length = m → Vfs ((a, (true, i)), (π₁, π₂)) = true) ∧
       (¬(y.getD i false = true) → ∃ π₂ : List Bool, π₂.length = m ∧
          ∀ π₁ : List Bool, π₁.length = m → Vfs ((a, (true, i)), (π₁, π₂)) = false)) := by
    intro i
    obtain ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩ := hyOut
    exact ⟨fun hi => ⟨π₁, hπ₁, fun q hq => by simp only [Vfs, ↓reduceIte, hall₁ q hq]; exact hi⟩,
      fun hi => ⟨π₂, hπ₂, fun q hq => by
        simp only [Vfs, ↓reduceIte, hall₂ q hq]; exact Bool.eq_false_iff.mpr hi⟩⟩
  -- Invariant of `stepRec`: after `k ≤ Mv` steps, state is `(k, none)` or `(k, some (y.take k))`,
  -- and it is `some (y.take k)` iff all `2 * k` calls succeeded.
  have hinv : ∀ (rBits : List Bool) (k : ℕ),
      ((stepRec (a, rBits))^[k] (0, some [])).1 = k ∧
      (((stepRec (a, rBits))^[k] (0, some [])).2 = some (y.take k) ∨
        ((stepRec (a, rBits))^[k] (0, some [])).2 = none) ∧
      ((∀ i < k,
          (caiDecider O encFS (a, (false, i)) m c (listRow B (2 * i) rBits)).isSome ∧
          (caiDecider O encFS (a, (true, i)) m c (listRow B (2 * i + 1) rBits)).isSome) →
        ((stepRec (a, rBits))^[k] (0, some [])).2 = some (y.take k)) := by
    intro rBits k
    induction k with
    | zero => exact ⟨rfl, Or.inl rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨hfst, hor, hgood⟩ := ih
      rw [Function.iterate_succ_apply']
      dsimp only [stepRec]
      rw [hfst]
      refine ⟨rfl, ?_, ?_⟩
      · rcases hor with hsome | hnone
        · rw [hsome]
          cases hL : caiDecider O encFS (a, (false, k)) m c (listRow B (2 * k) rBits) with
          | none => exact Or.inr rfl
          | some bl =>
            cases hV' : caiDecider O encFS (a, (true, k)) m c (listRow B (2 * k + 1) rBits) with
            | none => cases bl <;> exact Or.inr rfl
            | some bv =>
              have hbl := caiDecider_sound hO_eq (hS2_len k) _ bl hL
              have hbv := caiDecider_sound hO_eq (hS2_val k) _ bv hV'
              cases bl with
              | true =>
                have hkLt : k < y.length := hbl.mp rfl
                have hbit : bv = y[k]'hkLt := by
                  have h1 : y.getD k false = y[k]'hkLt := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]
                  cases bv <;> cases hyk : y[k]'hkLt
                  · rfl
                  · exfalso; exact Bool.noConfusion (hbv.mpr (h1.trans hyk))
                  · exfalso; have := hbv.mp rfl; rw [h1, hyk] at this; exact Bool.noConfusion this
                  · rfl
                left
                dsimp only
                rw [hbit, List.take_add_one, List.getElem?_eq_getElem hkLt]
                simp
              | false =>
                have hkGe : y.length ≤ k := by
                  by_contra hlt; exact Bool.noConfusion (hbl.mpr (by omega))
                left
                dsimp only
                rw [List.take_of_length_le hkGe, List.take_of_length_le (by omega)]
        · rw [hnone]; exact Or.inr rfl
      · intro hall
        have hprev := hgood (fun i hi => hall i (by omega))
        rw [hprev]
        obtain ⟨hsL, hsV⟩ := hall k (by omega)
        obtain ⟨bl, hL⟩ := Option.isSome_iff_exists.mp hsL
        obtain ⟨bv, hV'⟩ := Option.isSome_iff_exists.mp hsV
        rw [hL, hV']
        have hbl := caiDecider_sound hO_eq (hS2_len k) _ bl hL
        have hbv := caiDecider_sound hO_eq (hS2_val k) _ bv hV'
        cases bl with
        | true =>
          have hkLt : k < y.length := hbl.mp rfl
          have hbit : bv = y[k]'hkLt := by
            have h1 : y.getD k false = y[k]'hkLt := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]
            cases bv <;> cases hyk : y[k]'hkLt
            · rfl
            · exfalso; exact Bool.noConfusion (hbv.mpr (h1.trans hyk))
            · exfalso; have := hbv.mp rfl; rw [h1, hyk] at this; exact Bool.noConfusion this
            · rfl
          dsimp only
          rw [hbit, List.take_add_one, List.getElem?_eq_getElem hkLt]
          simp
        | false =>
          have hkGe : y.length ≤ k := by
            by_contra hlt; exact Bool.noConfusion (hbl.mpr (by omega))
          dsimp only
          rw [List.take_of_length_le hkGe, List.take_of_length_le (by omega)]
  refine ⟨y, ⟨?_, ?_⟩, hyR⟩
  · intro r z hz
    rcases (hinv (List.ofFn r) Mv).2.1 with hsome | hnone
    · change ((stepRec (a, List.ofFn r))^[Mv] (0, some [])).2 = some z at hz
      rw [hsome, List.take_of_length_le hyLenLe] at hz
      exact (Option.some.inj hz).symm
    · change ((stepRec (a, List.ofFn r))^[Mv] (0, some [])).2 = some z at hz
      rw [hnone] at hz
      exact nomatch hz
  · -- Union bound over the `2 * Mv` independent blocks of size `B`.
    change 2 * 2 ^ qTot.eval n ≤
      3 * #{r : BitString (qTot.eval n) | (Vfzpp (a, List.ofFn r)).isSome}
    apply two_mul_two_pow_le_of_four_mul_card_filter_not_le
    -- Cast `qTot.eval n = (2 * Mv) * B`.
    have hcast : qTot.eval n = (2 * Mv) * B := hqTot n
    have hcardNot : #{r : BitString (qTot.eval n) | ¬(Vfzpp (a, List.ofFn r)).isSome} ≤
        ∑ t : Fin (2 * Mv),
          #{w : BitString ((2 * Mv) * B) |
            caiDecider O encFS (a, (decide (t.val % 2 = 1), t.val / 2)) m c
              (List.ofFn (block w t)) = none} := by
      have hcastEq : #{r : BitString (qTot.eval n) | ¬(Vfzpp (a, List.ofFn r)).isSome} =
          #{w : BitString ((2 * Mv) * B) | ¬(Vfzpp (a, List.ofFn w)).isSome} := by
        refine card_equiv (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hcast)) fun r => ?_
        simp only [mem_filter, mem_univ, true_and]
        have hof : List.ofFn (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hcast) r) =
            List.ofFn r := by
          refine List.ext_getElem (by simp [hcast]) fun i hi₁ hi₂ => ?_
          simp [Equiv.piCongrLeft'_apply]
        rw [hof]
      rw [hcastEq]
      have hcov : (univ.filter fun w : BitString ((2 * Mv) * B) =>
            ¬(Vfzpp (a, List.ofFn w)).isSome) ⊆
          univ.biUnion fun t : Fin (2 * Mv) =>
            univ.filter fun w : BitString ((2 * Mv) * B) =>
              caiDecider O encFS (a, (decide (t.val % 2 = 1), t.val / 2)) m c
                (List.ofFn (block w t)) = none := by
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        have hnotAll : ¬∀ i < Mv,
            (caiDecider O encFS (a, (false, i)) m c (listRow B (2 * i) (List.ofFn w))).isSome ∧
            (caiDecider O encFS (a, (true, i)) m c (listRow B (2 * i +
              1) (List.ofFn w))).isSome := by
          intro hall
          have hsome := (hinv (List.ofFn w) Mv).2.2 hall
          apply hw
          change (((stepRec (a, List.ofFn w))^[Mv] (0, some [])).2).isSome
          rw [hsome]; rfl
        push Not at hnotAll
        obtain ⟨i, hi, hbad⟩ := hnotAll
        by_cases h0 : (caiDecider O encFS (a, (false, i)) m c
            (listRow B (2 * i) (List.ofFn w))).isSome
        · have h1 := Option.not_isSome_iff_eq_none.mp (hbad h0)
          refine mem_biUnion.mpr ⟨⟨2 * i + 1, by omega⟩, mem_univ _, ?_⟩
          simp only [mem_filter, mem_univ, true_and]
          have hrow := listRow_eq_ofFn (count := 2 * Mv) B ⟨2 * i + 1, by omega⟩ (List.ofFn w)
          rw [ofList_ofFn] at hrow
          have hmod : (2 * i + 1) % 2 = 1 := by omega
          have hdiv : (2 * i + 1) / 2 = i := by omega
          simpa only [hmod, hdiv, decide_true, ← hrow] using h1
        · have h1 := Option.not_isSome_iff_eq_none.mp h0
          refine mem_biUnion.mpr ⟨⟨2 * i, by omega⟩, mem_univ _, ?_⟩
          simp only [mem_filter, mem_univ, true_and]
          have hrow := listRow_eq_ofFn (count := 2 * Mv) B ⟨2 * i, by omega⟩ (List.ofFn w)
          rw [ofList_ofFn] at hrow
          have hmod : (2 * i) % 2 = 0 := by omega
          have hdiv : (2 * i) / 2 = i := by omega
          simpa only [hmod, hdiv, show decide (0 = 1) = false by decide, ← hrow] using h1
      exact (card_le_card hcov).trans card_biUnion_le
    -- Bound each term `t : Fin (2 * Mv)` via `caiDecider_fail_count_le`.
    have hterm : ∀ t : Fin (2 * Mv),
        2 ^ (c + 2) *
          #{w : BitString ((2 * Mv) * B) |
            caiDecider O encFS (a, (decide (t.val % 2 = 1), t.val / 2)) m c
              (List.ofFn (block w t)) = none} ≤ 2 ^ ((2 * Mv) * B) := by
      intro t
      let qA := (a, (decide (t.val % 2 = 1), t.val / 2))
      have hsplit : #{w : BitString ((2 * Mv) * B) |
            caiDecider O encFS qA m c (List.ofFn (block w t)) = none} =
          2 ^ ((2 * Mv - 1) * B) *
            #{u : BitString B | caiDecider O encFS qA m c (List.ofFn u) = none} := by
        rw [card_equiv (blocksEquiv (m := 2 * Mv) (k := B))
          (t := univ.filter fun f : Fin (2 * Mv) → BitString B =>
            caiDecider O encFS qA m c (List.ofFn (f t)) = none)
          (fun _ => by simp)]
        let eS := Equiv.piSplitAt t (fun _ : Fin (2 * Mv) => BitString B)
        rw [card_equiv eS
          (t := (univ.filter fun u : BitString B => caiDecider O encFS qA m c (List.ofFn u) =
            none) ×ˢ
            (univ : Finset ({j : Fin (2 * Mv) // j ≠ t} → BitString B)))
          (fun f => by simp [eS])]
        rw [card_product, card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          show Fintype.card {x : Fin (2 * Mv) // x = t} = 1 from Fintype.card_unique,
          ← pow_mul, Nat.mul_comm B, Nat.mul_comm]
      rw [hsplit]
      have hfail := caiDecider_fail_count_le hO_eq qA m c
      have hpos : 1 ≤ 2 * Mv := by have := t.isLt; omega
      calc 2 ^ (c + 2) * (2 ^ ((2 * Mv - 1) * B) *
            #{u : BitString B | caiDecider O encFS qA m c (List.ofFn u) = none})
          = 2 ^ ((2 * Mv - 1) * B) *
            (2 ^ (c + 2) * #{u : BitString B | caiDecider O encFS qA m c (List.ofFn u) =
              none}) := by
            ring
        _ ≤ 2 ^ ((2 * Mv - 1) * B) * 2 ^ B := Nat.mul_le_mul_left _ hfail
        _ = 2 ^ ((2 * Mv) * B) := by
            rw [← pow_add]
            congr 1
            have : (2 * Mv - 1) * B + B = (2 * Mv - 1 + 1) * B := by ring
            rw [this, Nat.sub_add_cancel hpos]
    have h2M : 2 * Mv ≤ 2 ^ (Mv + 1) := by
      have : Mv ≤ 2 ^ Mv := le_of_lt Nat.lt_two_pow_self
      rw [pow_succ']; omega
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (Mv + 1))
    calc 2 ^ (Mv + 1) * (4 * #{r : BitString (qTot.eval n) | ¬(Vfzpp (a, List.ofFn r)).isSome})
        = 2 ^ (c + 2) * #{r : BitString (qTot.eval n) | ¬(Vfzpp (a, List.ofFn r)).isSome} := by
          have : 2 ^ (c + 2) = 2 ^ (Mv + 1) * 4 := by
            dsimp only [c]; rw [show Mv + 1 + 2 = (Mv + 1) + 2 by omega, pow_add]; norm_num
          rw [this, mul_assoc]
      _ ≤ 2 ^ (c + 2) * ∑ t : Fin (2 * Mv),
            #{w : BitString ((2 * Mv) * B) |
              caiDecider O encFS (a, (decide (t.val % 2 = 1), t.val / 2)) m c
                (List.ofFn (block w t)) = none} := Nat.mul_le_mul_left _ hcardNot
      _ = ∑ t : Fin (2 * Mv), 2 ^ (c + 2) *
            #{w : BitString ((2 * Mv) * B) |
              caiDecider O encFS (a, (decide (t.val % 2 = 1), t.val / 2)) m c
                (List.ofFn (block w t)) = none} := Finset.mul_sum _ _ _
      _ ≤ ∑ _t : Fin (2 * Mv), 2 ^ ((2 * Mv) * B) := Finset.sum_le_sum fun t _ => hterm t
      _ = (2 * Mv) * 2 ^ ((2 * Mv) * B) := by simp
      _ ≤ 2 ^ (Mv + 1) * 2 ^ (qTot.eval n) := by rw [hcast]; exact Nat.mul_le_mul_right _ h2M

/-- Every unrelativized single-valued `FS_2P` search algorithm yields a single-valued `FZPP^{NP}`
search algorithm. -/
theorem SingleValuedFS2P.toFZPPNP {α : Type} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (h : SingleValuedFS2P enc R) :
    SingleValuedFZPPNP enc R := by
  obtain ⟨O, hO, hFZ⟩ := (singleValuedFS2POracle_empty_iff.mpr h).toFZPPNPOracle
  rw [NPWithOracle_eq_NP empty_mem_P] at hO
  exact ⟨O, hO, hFZ⟩

/-- **Theorem 5 (relativized, general `n < m`)** (`ECCC_4_4_2024.tex:105-107`):
relative to any oracle `A`, there is a single-valued `FZPP^{NP^A}` algorithm solving
`Avoid` for all expanding oracle circuits `C : {0,1}^n → {0,1}^m` (`n < m`). -/
theorem singleValuedFZPPNPOracle_avoid (A : Language Bool) :
    SingleValuedFZPPNPOracle (A : Set (List Bool)) encOracleCircuitInst (avoidOracleSearch A) :=
  (singleValuedFS2POracle_avoid A).toFZPPNPOracle

/-- **Theorem 5 (unrelativized, general `n < m`)** (`ECCC_4_4_2024.tex:105-107`):
there is a single-valued `FZPP^{NP}` algorithm solving `Avoid` for all expanding De Morgan
circuits `C : {0,1}^n → {0,1}^m` (`n < m`). -/
theorem singleValuedFZPPNP_avoid :
    SingleValuedFZPPNP encCircuitInst avoidSearch :=
  singleValuedFS2P_avoid.toFZPPNP

/-- **Theorem 5 (relativized, `n → n + 1` specialization)** (`ECCC_4_4_2024.tex:105-107`). -/
theorem singleValuedFZPPNPOracle_avoid_succ (A : Language Bool) :
    SingleValuedFZPPNPOracle (A : Set (List Bool)) encOracleCircuitInst
      (fun c y => c.1.2 = c.1.1 + 1 → IsOracleNonImage A c.2 y) :=
  (singleValuedFS2POracle_avoid_succ A).toFZPPNPOracle

/-- **Theorem 5 (unrelativized, `n → n + 1` specialization)** (`ECCC_4_4_2024.tex:105-107`). -/
theorem singleValuedFZPPNP_avoid_succ :
    SingleValuedFZPPNP encCircuitInst
      (fun c y => c.1.2 = c.1.1 + 1 → IsNonImage c.2 y) :=
  singleValuedFS2P_avoid_succ.toFZPPNP

end Papers.arxiv_2310_17762
