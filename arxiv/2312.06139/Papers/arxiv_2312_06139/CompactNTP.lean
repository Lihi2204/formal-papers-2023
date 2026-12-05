module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Gawas, Antoine Legrain,
   Louis-Martin Rousseau, "Notification Timing for On-Demand Personnel Scheduling",
   arXiv:2312.06139, https://arxiv.org/abs/2312.06139. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06139.SubsetSumReduction
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit `NTP` Membership in $\mathrm{NP}$, Exponential Blowup, and Compact Block Representation

This module formalizes the binary-encoded complexity foundations for the offline Notification
Timing Problem (`NTP`) under `Computability.encodeBinaryNatList`: unconditional `InNP` membership
for the explicit per-employee decision language (`ntpDecisionLanguage`), the super-polynomial
binary bit-length blowup of the explicit per-employee Subset-Sum delay list
(`explicitReducedNTPList`), the compact `(count, delay)` block representation
(`CompactNTPInstance`), block-uniform schedule optimality (`compactBlockUniform_exists_opt`), and
the compact embeddings of explicit `NTP` and positive Subset-Sum instances, from Gawas, Legrain,
and Rousseau, *Notification Timing for On-Demand Personnel Scheduling* (arXiv:2312.06139), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06139.listToNTPInstance`, `ntpDecisionLanguage`, `ntpDecisionLanguage_inNP`:
  explicit binary-encoded decision version of `NTP` (`H :: Bstar :: rs`) and unconditional `InNP`
  membership.
* `Papers.arxiv_2312_06139.explicitReducedNTPList`,
  `two_pow_sub_one_le_length_explicitReducedNTPList`, `explicit_reduction_blowup_superpolynomial`:
  explicit per-employee binary reduction encoding and exponential blowup lower bound.
* `Papers.arxiv_2312_06139.CompactNTPInstance`, `CompactNTPInstance.toNTPInstance`,
  `CompactNTPInstance.expandSchedule`, `CompactNTPInstance.BlockFeasible`,
  `CompactNTPInstance.blockPotentialBumps`, `CompactNTPInstance.totalPotentialBumps_expand`:
  compact block-delay representation of `NTP` instances and block-weighted potential-bump formula.
* `Papers.arxiv_2312_06139.compactBlockUniform_exists_opt`,
  `exists_isFeasibleSchedule_compactNTP_bumps_le_iff`,
  `minPotentialBumps_compactNTP_eq_minBlockBumps`: every feasible compact-block `NTP` schedule can
  be flattened block-by-block without increasing potential bumps, yielding exact block-level
  optimization in polynomial witness size.
* `Papers.arxiv_2312_06139.CompactNTPInstance.ofExplicitNTP`,
  `Papers.arxiv_2312_06139.CompactNTPInstance.ofSubsetSum`,
  `exists_isFeasibleSchedule_ofSubsetSum_bumps_le_iff_hasSolution`: compact embeddings of explicit
  `NTP` instances and positive-delay shifted Subset-Sum instances.

## Source correspondence

* Decision versions of `NTP` and `Subset-Sum`: `pdes.tex`, Section 2.6.
* $\mathrm{NP}$-completeness analysis of `NTP(I)`: `pdes.tex`, Section 2.8 and
  `appendix.tex`, Proof of Theorem 3.

## Formalization Notes

* In `pdes.tex` Section 2.6 and Section 2.8, the paper writes
  `NTP` with an explicit per-employee delay list `[r_1, ..., r_M]` (`M = N + ∑ a_j + 1`) and states
  that the reduction from `Subset-Sum` runs in polynomial time. Because `Subset-Sum` inputs
  `(W, a_1, ..., a_N)` are encoded in binary (`Ω(log a_j)` bits) whereas an explicit list of
  `∑ a_j` entries has size `Ω(∑ a_j)`, the explicit per-employee map has exponential blowup in
  binary input length (`two_pow_sub_one_le_length_explicitReducedNTPList`,
  `explicit_reduction_blowup_superpolynomial`). Grouping identical consecutive delays into compact
  `(count, delay)` blocks (`CompactNTPInstance.ofSubsetSum`) yields a genuine polynomial-time
  reduction, and block-uniform optimality (`compactBlockUniform_exists_opt`) preserves `InNP`
  membership (completed in `Papers.arxiv_2312_06139.Complexity`).
-/

public section

namespace Papers.arxiv_2312_06139

open Computability

section PolyTimeShortcuts
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

end PolyTimeShortcuts

/-! ### 1. Explicit `NTP` Decision Problem and Unconditional `InNP` Membership -/

/-- Build an explicit `NTPInstance` from horizon `H` and delay list `rs`. -/
@[expose, reducible] def listToNTPInstance (H : ℕ) (rs : List ℕ) : NTPInstance :=
  ⟨rs.length, H, fun i ↦ rs[i]⟩

/-- Definitional expansion of `listToNTPInstance`. -/
theorem listToNTPInstance_def (H : ℕ) (rs : List ℕ) :
    listToNTPInstance H rs = ⟨rs.length, H, fun i ↦ rs[i]⟩ := by rfl

private lemma listToNTPInstance_eq_mk {M : ℕ} (H : ℕ) (r : Fin M → ℕ) (rs : List ℕ)
    (hlen : rs.length = M) (hr : ∀ i : Fin M, rs[i.1]'(hlen ▸ i.isLt) = r i) :
    listToNTPInstance H rs = ⟨M, H, r⟩ := by
  subst hlen; exact congrArg (NTPInstance.mk rs.length H) (funext fun i ↦ hr i)

/-- Reconstructing an `NTPInstance` from its horizon and `List.ofFn I.r` recovers `I`. -/
@[simp] theorem listToNTPInstance_ofFn (I : NTPInstance) :
    listToNTPInstance I.H (List.ofFn I.r) = I := by
  rcases I with ⟨M, H, r⟩
  exact listToNTPInstance_eq_mk H r (List.ofFn r) List.length_ofFn fun i ↦ by simp

/-- Explicit binary-encoded decision version of `NTP` (`H :: Bstar :: rs`): `rs` is nonempty with
positive delays (`∀ r ∈ rs, 1 ≤ r`), and `listToNTPInstance H rs` admits a feasible schedule `s`
with `totalPotentialBumps (listToNTPInstance H rs) s ≤ Bstar`. -/
def ntpDecisionLanguage : Set (List ℕ) :=
  {xs : List ℕ | ∃ H Bstar rs, xs = H :: Bstar :: rs ∧ 1 ≤ rs.length ∧ (∀ r ∈ rs, 1 ≤ r) ∧
    ∃ s : Fin rs.length → ℕ, IsFeasibleSchedule (listToNTPInstance H rs) s ∧
      totalPotentialBumps (listToNTPInstance H rs) s ≤ Bstar}

/-- Definitional expansion of `ntpDecisionLanguage`. -/
theorem ntpDecisionLanguage_def :
    ntpDecisionLanguage =
      {xs : List ℕ | ∃ H Bstar rs, xs = H :: Bstar :: rs ∧ 1 ≤ rs.length ∧ (∀ r ∈ rs, 1 ≤ r) ∧
        ∃ s : Fin rs.length → ℕ, IsFeasibleSchedule (listToNTPInstance H rs) s ∧
          totalPotentialBumps (listToNTPInstance H rs) s ≤ Bstar} := by rfl

/-- Membership characterization for `ntpDecisionLanguage`. -/
@[simp, grind =] theorem mem_ntpDecisionLanguage_iff (xs : List ℕ) :
    xs ∈ ntpDecisionLanguage ↔
      ∃ H Bstar rs, xs = H :: Bstar :: rs ∧ 1 ≤ rs.length ∧ (∀ r ∈ rs, 1 ≤ r) ∧
        ∃ s : Fin rs.length → ℕ, IsFeasibleSchedule (listToNTPInstance H rs) s ∧
          totalPotentialBumps (listToNTPInstance H rs) s ≤ Bstar := by rfl

private lemma totalPotentialBumps_listToNTPInstance_eq_sum_range (H : ℕ) (rs : List ℕ)
    (s : Fin rs.length → ℕ) :
    totalPotentialBumps (listToNTPInstance H rs) s =
      ∑ i ∈ Finset.range rs.length, ∑ j ∈ Finset.range rs.length,
        if i < j ∧ (List.ofFn s).getD j 0 + rs.getD j 0 <
            (List.ofFn s).getD i 0 + rs.getD i 0 then 1 else 0 := by
  rw [totalPotentialBumps_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [potentialBumpsBy_apply, potentialBumpSet_def, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [listToNTPInstance, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

private lemma length_encodeBinaryNatList_witness_le {M : ℕ} (ss : List ℕ) (H : ℕ)
    (hH : ∀ x ∈ ss, x ≤ H) (hlen : ss.length ≤ M) :
    (encodeBinaryNatList ss).length ≤ M * (2 * (encodeBinaryNat H).length + 2) :=
  (length_encodeBinaryNatList_le_of_forall_le ss H hH).trans (Nat.mul_le_mul_right _ hlen)

/-- Unconditional `InNP encodeBinaryNatList` membership of `ntpDecisionLanguage` using explicit
binary notification schedule witnesses `decodeBinaryNatList w`. -/
theorem ntpDecisionLanguage_inNP : InNP encodeBinaryNatList ntpDecisionLanguage := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  have hxs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hH := hxs.comp computableInPolyTime_headD_binNatList
  have ht1 := hxs.comp computableInPolyTime_tail_binNatList
  have hB := ht1.comp computableInPolyTime_headD_binNatList
  have hrs := ht1.comp computableInPolyTime_tail_binNatList
  have hM := hrs.comp computableInPolyTime_length_binNatList
  have hs := hw.comp computableInPolyTime_decodeBinaryNatList
  have hlen3 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (3 ≤ p.1.length)) :=
    ((pconst 3).prodMk (hxs.comp computableInPolyTime_length_binNatList)).comp
      computableInPolyTime_le_unary
  have hallPos : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.tail.tail.length).all fun j ↦
        decide (1 ≤ p.1.tail.tail.getD j 0)) :=
    hM.forall_lt (((pconst 1).prodMk
      (((pfst.comp hrs).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  have hsLen : ComputableInPolyTime enc encodeBool
      (fun p ↦ decide ((decodeBinaryNatList p.2).length = p.1.tail.tail.length)) :=
    ((hs.comp computableInPolyTime_length_binNatList).prodMk hM).comp computableInPolyTime_eq_unary
  let enc1 := encodeProdList enc unaryUnit
  have hsAt1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ (decodeBinaryNatList q.1.2).getD q.2 0) :=
    ((pfst.comp hs).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hrAt1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.1.tail.tail.getD q.2 0) :=
    ((pfst.comp hrs).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hsNext1 : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (List ℕ × List Bool) × ℕ ↦ (decodeBinaryNatList q.1.2).getD (q.2 + 1) 0) :=
    ((pfst.comp hs).prodMk (psnd.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_getD_binNatList
  have hMsub1 := (hM.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
  have hsen : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (p.1.tail.tail.length - 1)).all fun i ↦
        decide ((decodeBinaryNatList p.2).getD i 0 ≤ (decodeBinaryNatList p.2).getD (i + 1) 0)) :=
    hMsub1.forall_lt ((hsAt1.prodMk hsNext1).comp computableInPolyTime_le_binNat)
  have hhor : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.tail.tail.length).all fun i ↦
        decide ((decodeBinaryNatList p.2).getD i 0 + p.1.tail.tail.getD i 0 ≤ p.1.headD 0)) :=
    hM.forall_lt ((((hsAt1.prodMk hrAt1).comp computableInPolyTime_add_binNat).prodMk
      (pfst.comp hH)).comp computableInPolyTime_le_binNat)
  let enc2 := encodeProdList enc1 unaryUnit
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.2) := psnd
  have hsi2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ (decodeBinaryNatList r.1.1.2).getD r.1.2 0) :=
    pfst.comp hsAt1
  have hri2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1.tail.tail.getD r.1.2 0) :=
    pfst.comp hrAt1
  have hsj2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ (decodeBinaryNatList r.1.1.2).getD r.2 0) :=
    (((pfst.comp pfst).comp hs).prodMk hj2).comp computableInPolyTime_getD_binNatList
  have hrj2 : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r : ((List ℕ × List Bool) × ℕ) × ℕ ↦ r.1.1.1.tail.tail.getD r.2 0) :=
    (((pfst.comp pfst).comp hrs).prodMk hj2).comp computableInPolyTime_getD_binNatList
  have hltij := (hi2.prodMk hj2).comp computableInPolyTime_lt_unary
  have hrespLt := (((hsj2.prodMk hrj2).comp computableInPolyTime_add_binNat).prodMk
    ((hsi2.prodMk hri2).comp computableInPolyTime_add_binNat)).comp computableInPolyTime_lt_binNat
  have hterm2 := ComputableInPolyTime.ite (hltij.and hrespLt)
    (pconst (eb := encodeBinaryNat) 1) (pconst 0)
  have hinnerSum := computableInPolyTime_sum_range_binNat (pfst.comp hM) hterm2
  have htotSum := computableInPolyTime_sum_range_binNat hM hinnerSum
  have hbumpsLe := (htotSum.prodMk hB).comp computableInPolyTime_le_binNat
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X, _,
    ((((hlen3.and hallPos).and hsLen).and hsen).and hhor).and hbumpsLe, fun xs ↦ ?_⟩
  refine ⟨fun hmem ↦ ?_, fun ⟨w, _, hV⟩ ↦ ?_⟩
  · rcases hmem with ⟨H, Bstar, rs, rfl, hlen, hpos, s, hfeas_s, hbumps⟩
    obtain ⟨hsen_s, hhor_s⟩ := (isFeasibleSchedule_iff (listToNTPInstance H rs) s).mp hfeas_s
    let ss : List ℕ := List.ofFn s
    let w : List Bool := encodeBinaryNatList ss
    have hss_le : ∀ x ∈ ss, x ≤ H := fun x hx ↦ by
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      have hi := (withinHorizon_iff (listToNTPInstance H rs) s).mp hhor_s i
      dsimp only [listToNTPInstance] at hi; omega
    have hw_len : w.length ≤
        (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X).eval
          (encodeBinaryNatList (H :: Bstar :: rs)).length := by
      let n := (encodeBinaryNatList (H :: Bstar :: rs)).length
      have hH_le_n : (encodeBinaryNat H).length ≤ n := by
        have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
          intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
        change (encodeBinaryNat H).length ≤ (encodeBinaryNatList (H :: Bstar :: rs)).length
        rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
      have hrs_le_n : rs.length ≤ n := by
        have := length_le_length_encodeBinaryNatList (H :: Bstar :: rs)
        simp only [List.length_cons] at this; change rs.length ≤ n; omega
      have h1 := length_encodeBinaryNatList_witness_le ss H hss_le (M := rs.length) (by simp [ss])
      change w.length ≤ (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X).eval n
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      nlinarith
    have hs_dec : decodeBinaryNatList w = ss := decodeBinaryNatList_encodeBinaryNatList ss
    have hsen_check : ((List.range (rs.length - 1)).all fun i ↦
        decide (ss.getD i 0 ≤ ss.getD (i + 1) 0)) = true := by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]; intro i hi
      simp only [ss, List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i < rs.length by omega,
        show i + 1 < rs.length by omega, ↓reduceDIte, Option.getD_some]
      exact (respectsSeniority_iff s).mp hsen_s ⟨i, by omega⟩ ⟨i + 1, by omega⟩
        (Fin.le_def.mpr (Nat.le_succ i))
    have hhor_check : ((List.range rs.length).all fun i ↦
        decide (ss.getD i 0 + rs.getD i 0 ≤ H)) = true := by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]; intro i hi
      simpa [ss, listToNTPInstance, List.getD_eq_getElem?_getD, hi] using
        (withinHorizon_iff (listToNTPInstance H rs) s).mp hhor_s ⟨i, hi⟩
    have hsum_eq : (∑ i ∈ Finset.range rs.length, ∑ j ∈ Finset.range rs.length,
        if i < j ∧ ss.getD j 0 + rs.getD j 0 < ss.getD i 0 + rs.getD i 0
        then 1 else 0) = totalPotentialBumps (listToNTPInstance H rs) s :=
      (totalPotentialBumps_listToNTPInstance_eq_sum_range H rs s).symm
    refine ⟨w, hw_len, ?_⟩
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
      List.headD_cons, List.tail_cons, hs_dec]
    exact ⟨⟨⟨⟨⟨by omega, (forall_mem_one_le_iff_all_range rs).mp hpos⟩,
      by simp [ss]⟩, hsen_check⟩, hhor_check⟩, hsum_eq.trans_le hbumps⟩
  · simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨⟨⟨hlen3', hallPos'⟩, hsLen'⟩, hsen'⟩, hhor'⟩, hbumps'⟩ := hV
    rcases xs with _ | ⟨H, _ | ⟨Bstar, rs⟩⟩ <;> simp at hlen3'
    simp only [List.headD_cons, List.tail_cons] at hallPos' hsLen' hsen' hhor' hbumps'
    let ss := decodeBinaryNatList w
    have hss_len : ss.length = rs.length := hsLen'
    let s : Fin rs.length → ℕ := fun i ↦ ss[i.1]'(by omega)
    have hs_get : ∀ i : Fin rs.length, ss.getD i.1 0 = s i := fun i ↦ by
      simp [s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < ss.length)]
    have hsen_s : RespectsSeniority s := by
      rw [respectsSeniority_iff]
      have hstep : ∀ k (hk : k + 1 < rs.length),
          s ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ s ⟨k + 1, hk⟩ := fun k hk ↦ by
        have hall :=
          decide_eq_true_eq.mp (List.all_eq_true.mp hsen' k (List.mem_range.mpr (by omega)))
        rwa [hs_get ⟨k, Nat.lt_of_succ_lt hk⟩, hs_get ⟨k + 1, hk⟩] at hall
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
      have haux : ∀ m (hm : i.val + m < rs.length), s i ≤ s ⟨i.val + m, hm⟩ := fun m ↦ by
        induction m with
        | zero => intro _; exact le_of_eq (congrArg s (Fin.ext (Nat.add_zero i.val).symm))
        | succ m ihm => intro hm; exact (ihm (by omega)).trans (hstep (i.val + m) hm)
      have hjeq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
      exact hjeq ▸ haux d (hd ▸ j.isLt)
    have hhor_s : WithinHorizon (listToNTPInstance H rs) s := by
      rw [withinHorizon_iff]; intro i
      have hi := decide_eq_true_eq.mp (List.all_eq_true.mp hhor' i.1 (List.mem_range.mpr i.isLt))
      rw [← hs_get i]; simpa [listToNTPInstance, List.getD_eq_getElem?_getD, i.isLt] using hi
    have hbumps_s : totalPotentialBumps (listToNTPInstance H rs) s ≤ Bstar := by
      rw [totalPotentialBumps_listToNTPInstance_eq_sum_range]
      refine le_trans (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_) hbumps'
      have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
      have hsi : (List.ofFn s).getD i 0 = ss.getD i 0 := by
        rw [hs_get ⟨i, hi'⟩]; simp [List.getD_eq_getElem?_getD, hi']
      have hsj : (List.ofFn s).getD j 0 = ss.getD j 0 := by
        rw [hs_get ⟨j, hj'⟩]; simp [List.getD_eq_getElem?_getD, hj']
      rw [hsi, hsj]; exact le_rfl
    exact ⟨H, Bstar, rs, rfl, by omega, (forall_mem_one_le_iff_all_range rs).mpr hallPos',
      s, (isFeasibleSchedule_iff (listToNTPInstance H rs) s).mpr ⟨hsen_s, hhor_s⟩, hbumps_s⟩

/-! ### 2. Exponential Blowup of Explicit Per-Employee Reduction -/

/-- Explicit per-employee binary list encoding `[H, B*, r_0, ..., r_{M-1}]` of `reducedNTP S` for
a `SubsetSumInstance` encoded as `W :: as`. -/
def explicitReducedNTPList (S : SubsetSumInstance) : List ℕ :=
  (reducedNTP S).H :: S.W :: List.ofFn (reducedNTP S).r

/-- Definitional expansion of `explicitReducedNTPList`. -/
theorem explicitReducedNTPList_def (S : SubsetSumInstance) :
    explicitReducedNTPList S = (reducedNTP S).H :: S.W :: List.ofFn (reducedNTP S).r := by rfl

/-- Lower bound showing the explicit per-employee delay list `[H, W, r_0, ..., r_{M-1}]` has
binary length at least `2^m + 2`, whereas the singleton Subset-Sum input `[1, 2^m]` (`k = 1`,
`W = 1`, `a_0 = 2^m`) has binary encoding length at most `2 * m + 12`. -/
theorem two_pow_sub_one_le_length_explicitReducedNTPList (m : ℕ) :
    let S : SubsetSumInstance :=
      ⟨1, ![2 ^ m], 1, fun j ↦ Fin.eq_zero j ▸ Nat.two_pow_pos m, by decide⟩
    2 ^ m + 2 ≤ (encodeBinaryNatList (explicitReducedNTPList S)).length ∧
    (encodeBinaryNatList [1, 2 ^ m]).length ≤ 2 * m + 12 := by
  intro S
  have hM : (reducedNTP S).M = 2 ^ m + 2 := by
    rw [reducedNTP_M, S.numEmployees_def, S.totalSum_def]
    simp only [S, Fin.sum_univ_one, Matrix.cons_val_zero]; omega
  have hlow := length_le_length_encodeBinaryNatList (explicitReducedNTPList S)
  have hlen_exp : (explicitReducedNTPList S).length = (reducedNTP S).M + 2 := by
    rw [explicitReducedNTPList_def, List.length_cons, List.length_cons, List.length_ofFn]
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
  have h1 : (encodeBinaryNat 1).length = 1 := by simp [encodeBinaryNat_def, Nat.one_bits]
  have h2m : (encodeBinaryNat (2 ^ m)).length ≤ m + 1 :=
    length_encodeBinaryNat_le_of_lt_two_pow (2 ^ m) (m + 1)
      (by rw [pow_succ']; exact lt_two_mul_self (Nat.two_pow_pos m))
  refine ⟨by omega, ?_⟩
  simp only [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.length_append, hfm, h1,
    List.length_cons, List.length_nil]
  omega

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.eval_add]; exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- Super-polynomial blowup theorem: no polynomial `p` can bound the bit-length of
`encodeBinaryNatList (explicitReducedNTPList S)` in terms of `|(encodeBinaryNatList [1, a_0])|`
across all single-item instances `a_0 = 2^m`. -/
theorem explicit_reduction_blowup_superpolynomial (p : Polynomial ℕ) :
    ∃ m : ℕ,
      let S : SubsetSumInstance :=
        ⟨1, ![2 ^ m], 1, fun j ↦ Fin.eq_zero j ▸ Nat.two_pow_pos m, by decide⟩
      p.eval (encodeBinaryNatList [1, 2 ^ m]).length <
        (encodeBinaryNatList (explicitReducedNTPList S)).length := by
  let q : Polynomial ℕ := p.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 12)
  obtain ⟨m, hm_pow⟩ := exists_poly_lt_two_pow q
  have hm : q.eval m < 2 ^ m + 2 := lt_trans (hm_pow m le_rfl) (by omega)
  obtain ⟨hlow, hup⟩ := two_pow_sub_one_le_length_explicitReducedNTPList m
  have hmono : p.eval (encodeBinaryNatList [1, 2 ^ m]).length ≤ p.eval (2 * m + 12) :=
    eval_mono_nat p hup
  have hq : q.eval m = p.eval (2 * m + 12) := by simp [q]
  exact ⟨m, by dsimp only at hlow ⊢; omega⟩

/-! ### 3. Compact Block-Delay `NTP` Representation and Block-Uniform Optimality -/

/-- A compact block-encoded `NTP` instance specifying horizon `H`, target bump bound `Bstar`, and a
nonempty list of `(count, delay)` blocks `blocks : List (ℕ × ℕ)` with `1 ≤ count` and `1 ≤ delay`
for every block. -/
@[ext]
structure CompactNTPInstance where
  /-- Planning horizon `H`. -/
  H : ℕ
  /-- Target number of potential bumps `Bstar`. -/
  Bstar : ℕ
  /-- Nonempty list of `(count, delay)` blocks. -/
  blocks : List (ℕ × ℕ)
  /-- Nonempty block list. -/
  blocks_nonempty : 1 ≤ blocks.length
  /-- Every block has positive multiplicity `count ≥ 1` and positive response delay `delay ≥ 1`. -/
  blocks_pos : ∀ blk ∈ blocks, 1 ≤ blk.1 ∧ 1 ≤ blk.2

/-- Total number of employees in a compact block instance `C`. -/
def CompactNTPInstance.numEmployees (C : CompactNTPInstance) : ℕ :=
  (C.blocks.map Prod.fst).sum

/-- Definitional expansion of `CompactNTPInstance.numEmployees`. -/
theorem CompactNTPInstance.numEmployees_def (C : CompactNTPInstance) :
    C.numEmployees = (C.blocks.map Prod.fst).sum := by rfl

/-- Expanded delay list of a compact block instance `C`, repeating `blk.2` exactly `blk.1` times
for each block `blk ∈ C.blocks`. -/
def CompactNTPInstance.expandedDelays (C : CompactNTPInstance) : List ℕ :=
  C.blocks.flatMap fun blk ↦ List.replicate blk.1 blk.2

/-- Definitional expansion of `CompactNTPInstance.expandedDelays`. -/
theorem CompactNTPInstance.expandedDelays_def (C : CompactNTPInstance) :
    C.expandedDelays = C.blocks.flatMap fun blk ↦ List.replicate blk.1 blk.2 := by rfl

/-- Length of `C.expandedDelays` equals `C.numEmployees`. -/
@[simp] theorem CompactNTPInstance.length_expandedDelays (C : CompactNTPInstance) :
    C.expandedDelays.length = C.numEmployees := by
  simp only [expandedDelays, numEmployees]
  induction C.blocks with | nil => simp | cons _ _ ih => simp [ih]

/-- Underlying explicit `NTPInstance` of a `CompactNTPInstance`. -/
def CompactNTPInstance.toNTPInstance (C : CompactNTPInstance) : NTPInstance :=
  listToNTPInstance C.H C.expandedDelays

/-- Definitional expansion of `CompactNTPInstance.toNTPInstance`. -/
theorem CompactNTPInstance.toNTPInstance_def (C : CompactNTPInstance) :
    C.toNTPInstance = listToNTPInstance C.H C.expandedDelays := by rfl

/-- Employee count of `C.toNTPInstance` equals `C.numEmployees`. -/
@[simp] theorem CompactNTPInstance.toNTPInstance_M (C : CompactNTPInstance) :
    C.toNTPInstance.M = C.numEmployees := C.length_expandedDelays

/-- Planning horizon of `C.toNTPInstance` equals `C.H`. -/
@[simp] theorem CompactNTPInstance.toNTPInstance_H (C : CompactNTPInstance) :
    C.toNTPInstance.H = C.H := by rfl

/-- Starting employee offset `offset k` before block `k : Fin C.blocks.length`. -/
def CompactNTPInstance.blockOffset (C : CompactNTPInstance) (k : ℕ) : ℕ :=
  ((C.blocks.take k).map Prod.fst).sum

/-- Definitional expansion of `CompactNTPInstance.blockOffset`. -/
theorem CompactNTPInstance.blockOffset_def (C : CompactNTPInstance) (k : ℕ) :
    C.blockOffset k = ((C.blocks.take k).map Prod.fst).sum := by rfl

/-- Block-end index `blockEnd k = blockOffset k + (C.blocks[k]).1`. -/
def CompactNTPInstance.blockEnd (C : CompactNTPInstance) (k : ℕ) : ℕ := C.blockOffset (k + 1)

/-- Definitional expansion of `CompactNTPInstance.blockEnd`. -/
theorem CompactNTPInstance.blockEnd_def (C : CompactNTPInstance) (k : ℕ) :
    C.blockEnd k = C.blockOffset (k + 1) := by rfl

private lemma CompactNTPInstance.blockOffset_succ (C : CompactNTPInstance) {k : ℕ}
    (hk : k < C.blocks.length) : C.blockOffset (k + 1) = C.blockOffset k + C.blocks[k].1 := by
  simp only [blockOffset, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_singleton]

private lemma CompactNTPInstance.blockOffset_mono (C : CompactNTPInstance) {a b : ℕ}
    (hab : a ≤ b) : C.blockOffset a ≤ C.blockOffset b := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (by omega)).trans ?_
      by_cases hb : b < C.blocks.length
      · rw [C.blockOffset_succ hb]; omega
      · simp [blockOffset, List.take_of_length_le (by omega : C.blocks.length ≤ b),
          List.take_of_length_le (by omega : C.blocks.length ≤ b + 1)]

private lemma CompactNTPInstance.lt_numEmployees_of_lt_blockOffset (C : CompactNTPInstance)
    {k : Fin C.blocks.length} {i : ℕ} (hi : i < C.blockOffset (k.1 + 1)) :
    i < C.numEmployees := by
  calc i < C.blockOffset (k.1 + 1) := hi
    _ ≤ C.blockOffset C.blocks.length := C.blockOffset_mono (by omega : k.1 + 1 ≤ C.blocks.length)
    _ = C.numEmployees := by simp [blockOffset, numEmployees]

private lemma CompactNTPInstance.blockOffset_lt_numEmployees (C : CompactNTPInstance)
    (k : Fin C.blocks.length) : C.blockOffset k.1 < C.numEmployees := by
  have hk_pos : 0 < C.blocks[k.1].1 := (C.blocks_pos C.blocks[k.1] (List.getElem_mem k.isLt)).1
  have hsucc := C.blockOffset_succ k.isLt
  exact C.lt_numEmployees_of_lt_blockOffset (k := k) (by omega)

private lemma CompactNTPInstance.expandedDelays_getElem_of_block (C : CompactNTPInstance)
    {k : Fin C.blocks.length} {i : ℕ} (hi1 : C.blockOffset k.1 ≤ i)
    (hi2 : i < C.blockOffset (k.1 + 1)) :
    C.expandedDelays[i]'(C.length_expandedDelays.symm ▸ C.lt_numEmployees_of_lt_blockOffset hi2) =
      C.blocks[k].2 := by
  have hsplit : C.blocks = C.blocks.take k.1 ++ C.blocks[k.1] :: C.blocks.drop (k.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop k.1 C.blocks, List.drop_eq_getElem_cons k.isLt]
  have hpre_len : (C.blocks.take k.1 |>.flatMap fun b ↦ List.replicate b.1 b.2).length =
      C.blockOffset k.1 := by
    simp only [blockOffset]
    induction C.blocks.take k.1 with | nil => simp | cons _ _ ih => simp [ih]
  have hk_succ := C.blockOffset_succ k.isLt
  have hidx_lt : i - C.blockOffset k.1 <
      (List.replicate C.blocks[k.1].1 C.blocks[k.1].2).length := by
    rw [List.length_replicate]; omega
  have hflat : C.expandedDelays =
      ((C.blocks.take k.1).flatMap fun b ↦ List.replicate b.1 b.2) ++
      List.replicate C.blocks[k.1].1 C.blocks[k.1].2 ++
      ((C.blocks.drop (k.1 + 1)).flatMap fun b ↦ List.replicate b.1 b.2) := by
    rw [CompactNTPInstance.expandedDelays]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hget : C.expandedDelays[i]'(C.length_expandedDelays.symm ▸
        C.lt_numEmployees_of_lt_blockOffset hi2) =
      (List.replicate C.blocks[k.1].1 C.blocks[k.1].2)[i - C.blockOffset k.1]'hidx_lt := by
    simp only [hflat]
    rw [List.getElem_append_left (by simp [hpre_len]; omega),
      List.getElem_append_right (by omega)]
    simp [hpre_len]
  rw [hget, List.getElem_replicate]; rfl

private lemma CompactNTPInstance.exists_block_of_lt (C : CompactNTPInstance) {i : ℕ}
    (hi : i < C.numEmployees) :
    ∃ k : Fin C.blocks.length, C.blockOffset k.1 ≤ i ∧ i < C.blockOffset (k.1 + 1) := by
  have hmem : ∀ n ≤ C.blocks.length, i < C.blockOffset n →
      ∃ k : Fin C.blocks.length, C.blockOffset k.1 ≤ i ∧ i < C.blockOffset (k.1 + 1) := fun n ↦ by
    induction n with
    | zero => intro _ h0; simp [blockOffset] at h0
    | succ n ih =>
      intro hn hlt
      by_cases hprev : i < C.blockOffset n
      · exact ih (by omega) hprev
      · exact ⟨⟨n, by omega⟩, by dsimp only; omega, hlt⟩
  exact hmem C.blocks.length le_rfl (by simpa [blockOffset, numEmployees] using hi)

/-- Block-uniform notification schedule `σ : Fin C.blocks.length → ℕ` expanded onto all
`C.toNTPInstance.M` employees by assigning `σ k` to every employee in block `k`. -/
def CompactNTPInstance.expandSchedule (C : CompactNTPInstance) (σ : Fin C.blocks.length → ℕ)
    (i : Fin C.toNTPInstance.M) : ℕ :=
  ∑ k : Fin C.blocks.length,
    if C.blockOffset k.1 ≤ i.1 ∧ i.1 < C.blockOffset (k.1 + 1) then σ k else 0

/-- Evaluation of `CompactNTPInstance.expandSchedule`. -/
theorem CompactNTPInstance.expandSchedule_apply (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) (i : Fin C.toNTPInstance.M) :
    C.expandSchedule σ i =
      ∑ k : Fin C.blocks.length,
        if C.blockOffset k.1 ≤ i.1 ∧ i.1 < C.blockOffset (k.1 + 1) then σ k else 0 := by rfl

private lemma CompactNTPInstance.unique_block_of_lt (C : CompactNTPInstance) {i : ℕ}
    {k₁ k₂ : Fin C.blocks.length}
    (h1 : C.blockOffset k₁.1 ≤ i ∧ i < C.blockOffset (k₁.1 + 1))
    (h2 : C.blockOffset k₂.1 ≤ i ∧ i < C.blockOffset (k₂.1 + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := C.blockOffset_mono (by omega : k₁.1 + 1 ≤ k₂.1); omega
  · have := C.blockOffset_mono (by omega : k₂.1 + 1 ≤ k₁.1); omega

/-- Value of `C.expandSchedule σ i` when `i` lies in block `k`. -/
theorem CompactNTPInstance.expandSchedule_eq_of_mem (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) {i : Fin C.toNTPInstance.M} {k : Fin C.blocks.length}
    (h1 : C.blockOffset k.1 ≤ i.1) (h2 : i.1 < C.blockOffset (k.1 + 1)) :
    C.expandSchedule σ i = σ k := by
  rw [CompactNTPInstance.expandSchedule, Finset.sum_eq_single k]
  · simp [h1, h2]
  · exact fun l _ hlk ↦ ite_eq_right_iff.mpr fun hl ↦ absurd (C.unique_block_of_lt hl ⟨h1, h2⟩) hlk
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Delay of employee `i` inside block `k` equals `C.blocks[k].2`. -/
theorem CompactNTPInstance.toNTPInstance_r_of_mem (C : CompactNTPInstance)
    {i : Fin C.toNTPInstance.M} {k : Fin C.blocks.length}
    (h1 : C.blockOffset k.1 ≤ i.1) (h2 : i.1 < C.blockOffset (k.1 + 1)) :
    C.toNTPInstance.r i = C.blocks[k].2 :=
  C.expandedDelays_getElem_of_block h1 h2

/-- Block-level seniority feasibility for a block schedule `σ : Fin C.blocks.length → ℕ`. -/
def CompactNTPInstance.BlockRespectsSeniority (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) : Prop := Monotone σ

/-- Characterization of `CompactNTPInstance.BlockRespectsSeniority` as monotonicity. -/
@[simp, grind =] theorem CompactNTPInstance.blockRespectsSeniority_iff (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) : C.BlockRespectsSeniority σ ↔ Monotone σ := by rfl

/-- Block-level horizon feasibility for a block schedule `σ : Fin C.blocks.length → ℕ`. -/
def CompactNTPInstance.BlockWithinHorizon (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) : Prop := ∀ k : Fin C.blocks.length, σ k + C.blocks[k].2 ≤ C.H

/-- Characterization of `CompactNTPInstance.BlockWithinHorizon`. -/
@[simp, grind =] theorem CompactNTPInstance.blockWithinHorizon_iff (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) :
    C.BlockWithinHorizon σ ↔ ∀ k : Fin C.blocks.length, σ k + C.blocks[k].2 ≤ C.H := by rfl

/-- Block-level feasibility for a block schedule `σ : Fin C.blocks.length → ℕ`. -/
def CompactNTPInstance.BlockFeasible (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) : Prop := C.BlockRespectsSeniority σ ∧ C.BlockWithinHorizon σ

/-- Characterization of `CompactNTPInstance.BlockFeasible`. -/
@[simp, grind =] theorem CompactNTPInstance.blockFeasible_iff (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) :
    C.BlockFeasible σ ↔ C.BlockRespectsSeniority σ ∧ C.BlockWithinHorizon σ := by rfl

/-- Block-weighted total potential bumps of a block schedule `σ : Fin C.blocks.length → ℕ`. -/
def CompactNTPInstance.blockPotentialBumps (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) : ℕ :=
  ∑ k₁ : Fin C.blocks.length, ∑ k₂ : Fin C.blocks.length,
    if k₁ < k₂ ∧ σ k₂ + C.blocks[k₂].2 < σ k₁ + C.blocks[k₁].2 then
      C.blocks[k₁].1 * C.blocks[k₂].1 else 0

/-- Definitional expansion of `CompactNTPInstance.blockPotentialBumps`. -/
theorem CompactNTPInstance.blockPotentialBumps_def (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) :
    C.blockPotentialBumps σ =
      ∑ k₁ : Fin C.blocks.length, ∑ k₂ : Fin C.blocks.length,
        if k₁ < k₂ ∧ σ k₂ + C.blocks[k₂].2 < σ k₁ + C.blocks[k₁].2 then
          C.blocks[k₁].1 * C.blocks[k₂].1 else 0 := by rfl

/-- Expanding a block schedule `σ` preserves feasibility: `IsFeasibleSchedule C.toNTPInstance
(C.expandSchedule σ)` holds if and only if `C.BlockFeasible σ`. -/
theorem CompactNTPInstance.isFeasibleSchedule_expandSchedule_iff (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) :
    IsFeasibleSchedule C.toNTPInstance (C.expandSchedule σ) ↔ C.BlockFeasible σ := by
  rw [isFeasibleSchedule_iff, respectsSeniority_iff, withinHorizon_iff]
  have hrep : ∀ k : Fin C.blocks.length,
      ∃ i : Fin C.toNTPInstance.M, i.1 = C.blockOffset k.1 ∧
        C.blockOffset k.1 ≤ i.1 ∧ i.1 < C.blockOffset (k.1 + 1) := fun k ↦ by
    have hk_pos := (C.blocks_pos _ (List.getElem_mem k.isLt)).1
    have hsucc := C.blockOffset_succ k.isLt
    exact ⟨⟨C.blockOffset k.1, C.toNTPInstance_M.symm ▸ C.blockOffset_lt_numEmployees k⟩,
      rfl, le_rfl, by dsimp only; omega⟩
  constructor
  · intro ⟨hsen, hhor⟩
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨i₁, heq₁, h1a, h1b⟩ := hrep k₁
      obtain ⟨i₂, heq₂, h2a, h2b⟩ := hrep k₂
      rw [← C.expandSchedule_eq_of_mem σ h1a h1b, ← C.expandSchedule_eq_of_mem σ h2a h2b]
      exact hsen i₁ i₂ (Fin.le_def.mpr (heq₁.symm ▸ heq₂.symm ▸
        C.blockOffset_mono (Fin.le_def.mp hk)))
    · obtain ⟨i, _, ha, hb⟩ := hrep k
      rw [← C.expandSchedule_eq_of_mem σ ha hb, ← C.toNTPInstance_r_of_mem ha hb]
      exact hhor i
  · intro ⟨hmono, hhor⟩
    refine ⟨fun i₁ i₂ hij ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨k₁, h1a, h1b⟩ := C.exists_block_of_lt (by simpa [C.toNTPInstance_M] using i₁.isLt)
      obtain ⟨k₂, h2a, h2b⟩ := C.exists_block_of_lt (by simpa [C.toNTPInstance_M] using i₂.isLt)
      rw [C.expandSchedule_eq_of_mem σ h1a h1b, C.expandSchedule_eq_of_mem σ h2a h2b]
      apply hmono; by_contra! hlt
      have hlt' : k₂.1 < k₁.1 := Fin.lt_def.mp hlt
      have := C.blockOffset_mono (by omega : k₂.1 + 1 ≤ k₁.1)
      have := Fin.le_def.mp hij; omega
    · obtain ⟨k, ha, hb⟩ := C.exists_block_of_lt (by simpa [C.toNTPInstance_M] using i.isLt)
      rw [C.expandSchedule_eq_of_mem σ ha hb, C.toNTPInstance_r_of_mem ha hb]; exact hhor k

/-- Total potential bumps of an expanded block schedule `C.expandSchedule σ` equals
`C.blockPotentialBumps σ`, as all employees within any single block share identical notification
times and response delays and therefore incur zero intra-block potential bumps. -/
theorem CompactNTPInstance.totalPotentialBumps_expand (C : CompactNTPInstance)
    (σ : Fin C.blocks.length → ℕ) :
    totalPotentialBumps C.toNTPInstance (C.expandSchedule σ) = C.blockPotentialBumps σ := by
  let blkOf : Fin C.toNTPInstance.M → Fin C.blocks.length := fun i ↦
    (C.exists_block_of_lt (by simpa [C.toNTPInstance_M] using i.isLt)).choose
  have hblkOf : ∀ i, C.blockOffset (blkOf i).1 ≤ i.1 ∧
      i.1 < C.blockOffset ((blkOf i).1 + 1) := fun i ↦
    (C.exists_block_of_lt (by simpa [C.toNTPInstance_M] using i.isLt)).choose_spec
  have hcard : ∀ k : Fin C.blocks.length,
      (Finset.univ.filter fun i : Fin C.toNTPInstance.M ↦ blkOf i = k).card = C.blocks[k].1 := by
    intro k
    have hsucc := C.blockOffset_succ k.isLt
    have hmono := C.blockOffset_mono (by omega : k.1 + 1 ≤ C.blocks.length)
    have hnum : C.blockOffset C.blocks.length = C.numEmployees := by
      simp [blockOffset, numEmployees]
    refine (Finset.card_bij (fun (i : Fin C.toNTPInstance.M) _ ↦ i.1 - C.blockOffset k.1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ _ ↦ ?_) (fun m hm ↦ ?_)).trans
      (Finset.card_range C.blocks[k.1].1)
    · obtain ⟨ha, hb⟩ := hblkOf i; rw [(Finset.mem_filter.mp hi).2] at ha hb
      rw [Finset.mem_range]; omega
    · obtain ⟨ha₁, _⟩ := hblkOf i₁; obtain ⟨ha₂, _⟩ := hblkOf i₂
      rw [(Finset.mem_filter.mp hi₁).2] at ha₁; rw [(Finset.mem_filter.mp hi₂).2] at ha₂
      ext; omega
    · rw [Finset.mem_range] at hm
      let idx : Fin C.toNTPInstance.M := ⟨C.blockOffset k.1 + m, by rw [C.toNTPInstance_M]; omega⟩
      have hidx_k : blkOf idx = k :=
        C.unique_block_of_lt (k₂ := k) (hblkOf idx)
          ⟨by dsimp only [idx]; omega, by dsimp only [idx]; omega⟩
      exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_k⟩, by dsimp only [idx]; omega⟩
  rw [totalPotentialBumps_apply]
  simp_rw [potentialBumpsBy_apply, potentialBumpSet_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  let g : Fin C.toNTPInstance.M → Fin C.toNTPInstance.M → ℕ := fun i j ↦
    if i < j ∧ responseTime C.toNTPInstance (C.expandSchedule σ) j <
        responseTime C.toNTPInstance (C.expandSchedule σ) i then 1 else 0
  have hg_eq : ∀ i j, g i j =
      if blkOf i < blkOf j ∧
          σ (blkOf j) + C.blocks[blkOf j].2 < σ (blkOf i) + C.blocks[blkOf i].2 then
        1 else 0 := fun i j ↦ by
    obtain ⟨hia, hib⟩ := hblkOf i; obtain ⟨hja, hjb⟩ := hblkOf j; dsimp only [g]
    rw [responseTime_apply, responseTime_apply, C.expandSchedule_eq_of_mem σ hia hib,
      C.expandSchedule_eq_of_mem σ hja hjb, C.toNTPInstance_r_of_mem hia hib,
      C.toNTPInstance_r_of_mem hja hjb]
    by_cases hlt : blkOf i < blkOf j
    · have hlt' := Fin.lt_def.mp hlt
      have hm := C.blockOffset_mono (by omega : (blkOf i).1 + 1 ≤ (blkOf j).1)
      simp [hlt, show i < j from Fin.lt_def.mpr (by omega)]
    · rcases eq_or_lt_of_le (le_of_not_gt hlt) with heq | hgt
      · simp only [heq, lt_irrefl, and_false, ↓reduceIte]
      · have hgt' := Fin.lt_def.mp hgt
        have hm := C.blockOffset_mono (by omega : (blkOf j).1 + 1 ≤ (blkOf i).1)
        simp [hlt, show ¬ i < j by rw [Fin.lt_def]; omega]
  calc (∑ i : Fin C.toNTPInstance.M, ∑ j : Fin C.toNTPInstance.M, g i j)
      = ∑ i : Fin C.toNTPInstance.M, ∑ k₂ : Fin C.blocks.length,
          ∑ j ∈ Finset.univ.filter (fun j ↦ blkOf j = k₂), g i j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_fiberwise Finset.univ blkOf (g i)).symm
    _ = ∑ k₁ : Fin C.blocks.length, ∑ i ∈ Finset.univ.filter (fun i ↦ blkOf i = k₁),
          ∑ k₂ : Fin C.blocks.length, ∑ j ∈ Finset.univ.filter (fun j ↦ blkOf j = k₂), g i j :=
          (Finset.sum_fiberwise Finset.univ blkOf _).symm
    _ = C.blockPotentialBumps σ := by
          rw [CompactNTPInstance.blockPotentialBumps]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          have hconst : ∀ i ∈ Finset.univ.filter (fun i ↦ blkOf i = k₁),
              (∑ j ∈ Finset.univ.filter (fun j ↦ blkOf j = k₂), g i j) =
              if k₁ < k₂ ∧ σ k₂ + C.blocks[k₂].2 < σ k₁ + C.blocks[k₁].2 then
                C.blocks[k₂].1 else 0 := fun i hi ↦ by
            have hki := (Finset.mem_filter.mp hi).2
            trans ∑ _j ∈ Finset.univ.filter (fun j ↦ blkOf j = k₂),
                if k₁ < k₂ ∧ σ k₂ + C.blocks[k₂].2 < σ k₁ + C.blocks[k₁].2 then 1 else 0
            · exact Finset.sum_congr rfl fun j hj ↦ by
                simp only [hg_eq i j, hki, (Finset.mem_filter.mp hj).2]
            · simp [hcard k₂]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard k₁, smul_eq_mul]
          split_ifs <;> simp [mul_comm]

private lemma totalPotentialBumps_eq_sum_pairs (I : NTPInstance) (s : Fin I.M → ℕ) :
    totalPotentialBumps I s =
      ∑ i : Fin I.M, ∑ j : Fin I.M,
        if i < j ∧ responseTime I s j < responseTime I s i then 1 else 0 := by
  rw [totalPotentialBumps_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [potentialBumpsBy_apply, potentialBumpSet_def, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Single-block flattening lemma: given any feasible schedule `s` on `C.toNTPInstance` and block
`k`, there exists a schedule `s'` equal to `s` outside block `k` and constant on block `k` that is
still feasible and has `totalPotentialBumps C.toNTPInstance s' ≤
totalPotentialBumps C.toNTPInstance s`. -/
private lemma flatten_one_block (C : CompactNTPInstance) (k : Fin C.blocks.length)
    (s : Fin C.toNTPInstance.M → ℕ) (hs : IsFeasibleSchedule C.toNTPInstance s) :
    ∃ v : ℕ,
      let s' : Fin C.toNTPInstance.M → ℕ := fun i ↦
        if C.blockOffset k.1 ≤ i.1 ∧ i.1 < C.blockOffset (k.1 + 1) then v else s i
      IsFeasibleSchedule C.toNTPInstance s' ∧
      totalPotentialBumps C.toNTPInstance s' ≤ totalPotentialBumps C.toNTPInstance s := by
  obtain ⟨hsen, hhor⟩ := (isFeasibleSchedule_iff C.toNTPInstance s).mp hs
  have hk_pos : 0 < C.blocks[k.1].1 := (C.blocks_pos _ (List.getElem_mem k.isLt)).1
  have hsucc := C.blockOffset_succ k.isLt
  let blk : Finset (Fin C.toNTPInstance.M) := Finset.univ.filter fun i ↦
    C.blockOffset k.1 ≤ i.1 ∧ i.1 < C.blockOffset (k.1 + 1)
  have hblk_ne : blk.Nonempty :=
    ⟨⟨C.blockOffset k.1, C.toNTPInstance_M.symm ▸ C.blockOffset_lt_numEmployees k⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp only; omega⟩⟩
  let pre := Finset.univ.filter fun u : Fin C.toNTPInstance.M ↦ u.1 < C.blockOffset k.1
  let post := Finset.univ.filter fun w : Fin C.toNTPInstance.M ↦ C.blockOffset (k.1 + 1) ≤ w.1
  let cost : Fin C.toNTPInstance.M → ℕ := fun i ↦
    (∑ u ∈ pre,
      if responseTime C.toNTPInstance s i < responseTime C.toNTPInstance s u then 1 else 0) +
    (∑ w ∈ post,
      if responseTime C.toNTPInstance s w < responseTime C.toNTPInstance s i then 1 else 0)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image blk cost hblk_ne
  refine ⟨s i₀, ?_⟩
  let s' : Fin C.toNTPInstance.M → ℕ := fun i ↦
    if C.blockOffset k.1 ≤ i.1 ∧ i.1 < C.blockOffset (k.1 + 1) then s i₀ else s i
  change IsFeasibleSchedule C.toNTPInstance s' ∧
    totalPotentialBumps C.toNTPInstance s' ≤ totalPotentialBumps C.toNTPInstance s
  have hi₀_bounds := (Finset.mem_filter.mp hi₀_mem).2
  have hs'_blk : ∀ i ∈ blk, s' i = s i₀ := fun i hi ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h
  have hs'_out : ∀ u, u ∉ blk → s' u = s u := fun u hu ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩) hu
  have hsen' : RespectsSeniority s' := by
    rw [respectsSeniority_iff]; intro i j hij
    have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
    dsimp only [s']; split_ifs with hi hj hj
    · exact le_rfl
    · exact (respectsSeniority_iff s).mp hsen i₀ j (Fin.le_def.mpr (by omega))
    · exact (respectsSeniority_iff s).mp hsen i i₀ (Fin.le_def.mpr (by omega))
    · exact (respectsSeniority_iff s).mp hsen i j hij
  have hhor' : WithinHorizon C.toNTPInstance s' := by
    rw [withinHorizon_iff]; intro i; dsimp only [s']; split_ifs with hi
    · rw [C.toNTPInstance_r_of_mem hi.1 hi.2,
        ← C.toNTPInstance_r_of_mem hi₀_bounds.1 hi₀_bounds.2]
      exact (withinHorizon_iff C.toNTPInstance s).mp hhor i₀
    · exact (withinHorizon_iff C.toNTPInstance s).mp hhor i
  refine ⟨(isFeasibleSchedule_iff C.toNTPInstance s').mpr ⟨hsen', hhor'⟩, ?_⟩
  have hpart : ∀ (P : Fin C.toNTPInstance.M → ℕ),
      (∑ i : Fin C.toNTPInstance.M, P i) =
        (∑ i ∈ pre, P i) + (∑ i ∈ blk, P i) + (∑ i ∈ post, P i) := fun P ↦ by
    have hdisj1 : Disjoint pre blk := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (pre ∪ blk) post := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      dsimp only [pre, blk, post] at h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : pre ∪ blk ∪ post = Finset.univ := by
      ext i
      dsimp only [pre, blk, post]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  let bump (sch : Fin C.toNTPInstance.M → ℕ) (i j : Fin C.toNTPInstance.M) : ℕ :=
    if i < j ∧ responseTime C.toNTPInstance sch j < responseTime C.toNTPInstance sch i then 1 else 0
  have hzero_blk_s : ∀ i ∈ blk, ∀ j ∈ blk, bump s i j = 0 := fun i hi j hj ↦ by
    have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
    refine ite_eq_right_iff.mpr fun ⟨hij, hrt⟩ ↦ absurd hrt ?_
    have hsij := (respectsSeniority_iff s).mp hsen i j (le_of_lt hij)
    rw [responseTime_apply, responseTime_apply, C.toNTPInstance_r_of_mem hi'.1 hi'.2,
      C.toNTPInstance_r_of_mem hj'.1 hj'.2]; omega
  have hzero_blk_s' : ∀ i ∈ blk, ∀ j ∈ blk, bump s' i j = 0 := fun i hi j hj ↦ by
    have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
    refine ite_eq_right_iff.mpr fun ⟨_, hrt⟩ ↦ absurd hrt ?_
    rw [responseTime_apply, responseTime_apply, hs'_blk i hi, hs'_blk j hj,
      C.toNTPInstance_r_of_mem hi'.1 hi'.2, C.toNTPInstance_r_of_mem hj'.1 hj'.2]; omega
  have hresp'_out : ∀ u, u ∉ blk →
      responseTime C.toNTPInstance s' u = responseTime C.toNTPInstance s u := fun u hu ↦ by
    rw [responseTime_apply, responseTime_apply, hs'_out u hu]
  have hresp'_blk : ∀ i ∈ blk,
      responseTime C.toNTPInstance s' i = responseTime C.toNTPInstance s i₀ := fun i hi ↦ by
    have hi' := (Finset.mem_filter.mp hi).2
    rw [responseTime_apply, responseTime_apply, hs'_blk i hi,
      C.toNTPInstance_r_of_mem hi'.1 hi'.2, C.toNTPInstance_r_of_mem hi₀_bounds.1 hi₀_bounds.2]
  have hpre_not : ∀ u ∈ pre, u ∉ blk := fun u hu hmem ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pre, blk] at hu hmem; omega
  have hpost_not : ∀ w ∈ post, w ∉ blk := fun w hw hmem ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, post, blk] at hw hmem; omega
  have hsplit_sum : ∀ (sch : Fin C.toNTPInstance.M → ℕ),
      totalPotentialBumps C.toNTPInstance sch =
        (∑ u ∈ pre, ∑ v ∈ pre, bump sch u v) + (∑ u ∈ pre, ∑ w ∈ post, bump sch u w) +
        (∑ w ∈ post, ∑ v ∈ post, bump sch w v) +
        ((∑ u ∈ pre, ∑ i ∈ blk, bump sch u i) + (∑ i ∈ blk, ∑ w ∈ post, bump sch i w)) +
        (∑ i ∈ blk, ∑ u ∈ pre, bump sch i u) + (∑ i ∈ blk, ∑ j ∈ blk, bump sch i j) +
        (∑ w ∈ post, ∑ u ∈ pre, bump sch w u) +
        (∑ w ∈ post, ∑ i ∈ blk, bump sch w i) := fun sch ↦ by
    rw [totalPotentialBumps_eq_sum_pairs, hpart (fun i ↦ ∑ j : Fin C.toNTPInstance.M, bump sch i j)]
    simp_rw [hpart (fun j ↦ bump sch _ j)]; simp only [Finset.sum_add_distrib]; ring
  have hout_eq : ∀ (A B : Finset (Fin C.toNTPInstance.M)),
      (∀ a ∈ A, a ∉ blk) → (∀ b ∈ B, b ∉ blk) →
      (∑ a ∈ A, ∑ b ∈ B, bump s' a b) = ∑ a ∈ A, ∑ b ∈ B, bump s a b :=
    fun A B hA hB ↦ Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      dsimp only [bump]; rw [hresp'_out a (hA a ha), hresp'_out b (hB b hb)]
  have hzero_ge : ∀ (sch : Fin C.toNTPInstance.M → ℕ) (A B : Finset (Fin C.toNTPInstance.M)),
      (∀ a ∈ A, ∀ b ∈ B, ¬ a < b) → (∑ a ∈ A, ∑ b ∈ B, bump sch a b) = 0 :=
    fun sch A B hge ↦ Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
      simp [bump, hge a ha b hb]
  have hge_blk_pre : ∀ i ∈ blk, ∀ u ∈ pre, ¬ i < u := fun i hi u hu ↦ by
    have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hu).2; rw [Fin.lt_def]; omega
  have hge_post_pre : ∀ w ∈ post, ∀ u ∈ pre, ¬ w < u := fun w hw u hu ↦ by
    have := (Finset.mem_filter.mp hw).2; have := (Finset.mem_filter.mp hu).2; rw [Fin.lt_def]; omega
  have hge_post_blk : ∀ w ∈ post, ∀ i ∈ blk, ¬ w < i := fun w hw i hi ↦ by
    have := (Finset.mem_filter.mp hw).2; have := (Finset.mem_filter.mp hi).2; rw [Fin.lt_def]; omega
  have hblk_sum_s : (∑ i ∈ blk, ∑ j ∈ blk, bump s i j) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hzero_blk_s i hi j hj
  have hblk_sum_s' : (∑ i ∈ blk, ∑ j ∈ blk, bump s' i j) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hzero_blk_s' i hi j hj
  have hcross_s : (∑ u ∈ pre, ∑ i ∈ blk, bump s u i) + (∑ i ∈ blk, ∑ w ∈ post, bump s i w) =
      ∑ i ∈ blk, cost i := by
    rw [Finset.sum_comm (s := pre) (t := blk), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2; dsimp only [cost, bump]; congr 1
    · exact Finset.sum_congr rfl fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; simp [show u < i from Fin.lt_def.mpr (by omega)]
    · exact Finset.sum_congr rfl fun w hw ↦ by
        have := (Finset.mem_filter.mp hw).2; simp [show i < w from Fin.lt_def.mpr (by omega)]
  have hcross_s' : (∑ u ∈ pre, ∑ i ∈ blk, bump s' u i) + (∑ i ∈ blk, ∑ w ∈ post, bump s' i w) =
      ∑ _i ∈ blk, cost i₀ := by
    rw [Finset.sum_comm (s := pre) (t := blk), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2; dsimp only [cost, bump]; congr 1
    · exact Finset.sum_congr rfl fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; rw [hresp'_blk i hi, hresp'_out u (hpre_not u hu)]
        simp [show u < i from Fin.lt_def.mpr (by omega)]
    · exact Finset.sum_congr rfl fun w hw ↦ by
        have := (Finset.mem_filter.mp hw).2; rw [hresp'_blk i hi, hresp'_out w (hpost_not w hw)]
        simp [show i < w from Fin.lt_def.mpr (by omega)]
  have hcross_le : (∑ _i ∈ blk, cost i₀) ≤ ∑ i ∈ blk, cost i :=
    Finset.sum_le_sum fun i hi ↦ hi₀_min i hi
  rw [hsplit_sum s', hsplit_sum s, hout_eq pre pre hpre_not hpre_not,
    hout_eq pre post hpre_not hpost_not, hout_eq post post hpost_not hpost_not,
    hcross_s', hcross_s, hzero_ge s' blk pre hge_blk_pre, hzero_ge s blk pre hge_blk_pre,
    hblk_sum_s', hblk_sum_s, hzero_ge s' post pre hge_post_pre, hzero_ge s post pre hge_post_pre,
    hzero_ge s' post blk hge_post_blk, hzero_ge s post blk hge_post_blk]
  omega

private lemma flatten_prefix_blocks (C : CompactNTPInstance)
    (s : Fin C.toNTPInstance.M → ℕ) (hs : IsFeasibleSchedule C.toNTPInstance s) :
    ∀ m ≤ C.blocks.length,
      ∃ (s_m : Fin C.toNTPInstance.M → ℕ) (σ_m : Fin C.blocks.length → ℕ),
        IsFeasibleSchedule C.toNTPInstance s_m ∧
        totalPotentialBumps C.toNTPInstance s_m ≤ totalPotentialBumps C.toNTPInstance s ∧
        ∀ (k : Fin C.blocks.length) (i : Fin C.toNTPInstance.M),
          k.1 < m → C.blockOffset k.1 ≤ i.1 → i.1 < C.blockOffset (k.1 + 1) → s_m i = σ_m k := by
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨s, fun _ ↦ 0, hs, le_rfl, fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm1
    obtain ⟨s_m, σ_m, hfeas_m, hbumps_m, hflat_m⟩ := ih (le_of_lt hm1)
    let k_m : Fin C.blocks.length := ⟨m, hm1⟩
    obtain ⟨v, hfeas_next, hbumps_next⟩ := flatten_one_block C k_m s_m hfeas_m
    refine ⟨fun i ↦ if C.blockOffset m ≤ i.1 ∧ i.1 < C.blockOffset (m + 1) then v else s_m i,
      fun k ↦ if k = k_m then v else σ_m k, hfeas_next, hbumps_next.trans hbumps_m, ?_⟩
    intro k i hk hi1 hi2
    by_cases hkeq : k = k_m
    · subst hkeq; simp [k_m, hi1, hi2]
    · have hk_lt_m : k.1 < m := by have hne : k.1 ≠ m := fun h ↦ hkeq (Fin.ext h); omega
      have hmono := C.blockOffset_mono (by omega : k.1 + 1 ≤ m)
      simp [hkeq, show ¬ (C.blockOffset m ≤ i.1 ∧ i.1 < C.blockOffset (m + 1)) by omega,
        hflat_m k i hk_lt_m hi1 hi2]

/-- Block-uniform optimality: for every compact block instance `C` and every feasible schedule `s`
on `C.toNTPInstance`, there exists a block-feasible schedule `σ : Fin C.blocks.length → ℕ` whose
expanded schedule `C.expandSchedule σ` is feasible and incurs at most `totalPotentialBumps
C.toNTPInstance s` potential bumps. -/
theorem compactBlockUniform_exists_opt (C : CompactNTPInstance)
    {s : Fin C.toNTPInstance.M → ℕ} (hs : IsFeasibleSchedule C.toNTPInstance s) :
    ∃ σ : Fin C.blocks.length → ℕ,
      C.BlockFeasible σ ∧ C.blockPotentialBumps σ ≤ totalPotentialBumps C.toNTPInstance s := by
  obtain ⟨s_f, σ, hfeas_f, hbumps_f, hflat_f⟩ := flatten_prefix_blocks C s hs C.blocks.length le_rfl
  have heq : s_f = C.expandSchedule σ := funext fun i ↦ by
    obtain ⟨k, ha, hb⟩ := C.exists_block_of_lt (by simpa [C.toNTPInstance_M] using i.isLt)
    rw [hflat_f k i k.isLt ha hb, C.expandSchedule_eq_of_mem σ ha hb]
  rw [heq] at hfeas_f hbumps_f
  exact ⟨σ, (C.isFeasibleSchedule_expandSchedule_iff σ).mp hfeas_f,
    (C.totalPotentialBumps_expand σ).symm.trans_le hbumps_f⟩

/-- Equivalence between per-employee schedule feasibility within bump budget `B` and block-uniform
schedule feasibility within block-weighted bump budget `B`. -/
theorem exists_isFeasibleSchedule_compactNTP_bumps_le_iff (C : CompactNTPInstance) (B : ℕ) :
    (∃ s, IsFeasibleSchedule C.toNTPInstance s ∧ totalPotentialBumps C.toNTPInstance s ≤ B) ↔
      ∃ σ, C.BlockFeasible σ ∧ C.blockPotentialBumps σ ≤ B := by
  refine ⟨fun ⟨s, hs, hle⟩ ↦ ?_, fun ⟨σ, hbf, hble⟩ ↦ ?_⟩
  · obtain ⟨σ, hbf, hble⟩ := compactBlockUniform_exists_opt C hs
    exact ⟨σ, hbf, hble.trans hle⟩
  · exact ⟨C.expandSchedule σ, (C.isFeasibleSchedule_expandSchedule_iff σ).mpr hbf,
      (C.totalPotentialBumps_expand σ).trans_le hble⟩

/-- Minimum block-weighted potential bumps over all block-feasible schedules of `C`. -/
noncomputable def CompactNTPInstance.minBlockBumps (C : CompactNTPInstance) : ℕ :=
  sInf (C.blockPotentialBumps '' {σ | C.BlockFeasible σ})

/-- Definitional expansion of `CompactNTPInstance.minBlockBumps`. -/
theorem CompactNTPInstance.minBlockBumps_def (C : CompactNTPInstance) :
    C.minBlockBumps = sInf (C.blockPotentialBumps '' {σ | C.BlockFeasible σ}) := by rfl

/-- The minimum potential bumps of `C.toNTPInstance` equals `C.minBlockBumps`. -/
theorem minPotentialBumps_compactNTP_eq_minBlockBumps (C : CompactNTPInstance) :
    minPotentialBumps C.toNTPInstance = C.minBlockBumps := by
  by_cases hfeas : ∃ s, IsFeasibleSchedule C.toNTPInstance s
  · obtain ⟨s₀, hs₀⟩ := hfeas
    obtain ⟨σ₀, hbf₀, -⟩ := compactBlockUniform_exists_opt C hs₀
    apply le_antisymm
    · obtain ⟨σ, hbf, hval⟩ := Nat.sInf_mem (s := C.blockPotentialBumps '' {σ | C.BlockFeasible σ})
        ⟨C.blockPotentialBumps σ₀, σ₀, hbf₀, rfl⟩
      rw [← C.minBlockBumps_def] at hval
      rw [← hval, ← C.totalPotentialBumps_expand σ]
      exact minPotentialBumps_le_of_feasible C.toNTPInstance
        ((C.isFeasibleSchedule_expandSchedule_iff σ).mpr hbf)
    · obtain ⟨s, hs, hval⟩ := Nat.sInf_mem
        (s := totalPotentialBumps C.toNTPInstance '' {s | IsFeasibleSchedule C.toNTPInstance s})
        ⟨totalPotentialBumps C.toNTPInstance s₀, s₀, hs₀, rfl⟩
      rw [← minPotentialBumps_def] at hval
      obtain ⟨σ, hbf, hle⟩ := compactBlockUniform_exists_opt C hs
      rw [← hval, C.minBlockBumps_def]
      exact (Nat.sInf_le (s := C.blockPotentialBumps '' {σ | C.BlockFeasible σ})
        ⟨σ, hbf, rfl⟩).trans hle
  · have hemp1 : {s | IsFeasibleSchedule C.toNTPInstance s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs ↦ hfeas ⟨s, hs⟩
    have hemp2 : {σ | C.BlockFeasible σ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun σ hbf ↦
        hfeas ⟨C.expandSchedule σ, (C.isFeasibleSchedule_expandSchedule_iff σ).mpr hbf⟩
    rw [minPotentialBumps_def, C.minBlockBumps_def, hemp1, hemp2, Set.image_empty, Set.image_empty]

/-! ### 4. Compact Embeddings of Explicit `NTP` and Positive Subset-Sum Instances -/

/-- Embed an explicit `NTP` instance `(H, Bstar, rs)` with nonempty positive delays into
`CompactNTPInstance` by assigning multiplicity `1` to each delay `r ∈ rs`. -/
def CompactNTPInstance.ofExplicitNTP (H Bstar : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) : CompactNTPInstance where
  H := H
  Bstar := Bstar
  blocks := rs.map fun r ↦ (1, r)
  blocks_nonempty := by simpa using hlen
  blocks_pos := fun blk hblk ↦ by
    rcases List.mem_map.mp hblk with ⟨r, hr, rfl⟩; exact ⟨le_rfl, hpos r hr⟩

/-- Planning horizon of `CompactNTPInstance.ofExplicitNTP`. -/
@[simp] theorem CompactNTPInstance.ofExplicitNTP_H (H Bstar : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (CompactNTPInstance.ofExplicitNTP H Bstar rs hlen hpos).H = H := by rfl

/-- Target bump bound of `CompactNTPInstance.ofExplicitNTP`. -/
@[simp] theorem CompactNTPInstance.ofExplicitNTP_Bstar (H Bstar : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (CompactNTPInstance.ofExplicitNTP H Bstar rs hlen hpos).Bstar = Bstar := by rfl

/-- Block list of `CompactNTPInstance.ofExplicitNTP`. -/
@[simp] theorem CompactNTPInstance.ofExplicitNTP_blocks (H Bstar : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (CompactNTPInstance.ofExplicitNTP H Bstar rs hlen hpos).blocks = rs.map (fun r ↦ (1, r)) := by
  rfl

/-- Expanded delay list of `CompactNTPInstance.ofExplicitNTP` recovers `rs`. -/
@[simp] theorem CompactNTPInstance.expandedDelays_ofExplicitNTP (H Bstar : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (CompactNTPInstance.ofExplicitNTP H Bstar rs hlen hpos).expandedDelays = rs := by
  rw [CompactNTPInstance.expandedDelays_def, CompactNTPInstance.ofExplicitNTP_blocks]
  clear hlen hpos
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.replicate_one, List.singleton_append]
    exact congrArg (r :: ·) ih

/-- Underlying `NTPInstance` of `CompactNTPInstance.ofExplicitNTP` equals
`listToNTPInstance H rs`. -/
@[simp] theorem CompactNTPInstance.toNTPInstance_ofExplicitNTP (H Bstar : ℕ) (rs : List ℕ)
    (hlen : 1 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) :
    (CompactNTPInstance.ofExplicitNTP H Bstar rs hlen hpos).toNTPInstance =
      listToNTPInstance H rs := by
  rw [CompactNTPInstance.toNTPInstance_def, CompactNTPInstance.ofExplicitNTP_H,
    CompactNTPInstance.expandedDelays_ofExplicitNTP]

/-- Compact block-encoded `NTP` reduction instance associated with a positive Subset-Sum instance
`S`, shifting all reduced delays and the horizon by `+ 1` so every block has strictly positive
multiplicity and strictly positive response delay. -/
def CompactNTPInstance.ofSubsetSum (S : SubsetSumInstance) : CompactNTPInstance where
  H := 2 * S.totalSum - S.W + 1
  Bstar := S.W
  blocks :=
    ((List.finRange S.N).flatMap fun k ↦
      [(1, S.prefixSum (k.1 + 1) + 1), (S.a k, S.prefixSum k.1 + 1)]) ++
      [(1, S.totalSum + 1)]
  blocks_nonempty := by simp
  blocks_pos := fun blk hblk ↦ by
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hblk
    rcases hblk with ⟨k, rfl | rfl⟩ | rfl
    · exact ⟨le_rfl, by omega⟩
    · exact ⟨S.a_pos k, by omega⟩
    · exact ⟨le_rfl, by omega⟩

/-- Planning horizon of `CompactNTPInstance.ofSubsetSum S`. -/
@[simp] theorem CompactNTPInstance.ofSubsetSum_H (S : SubsetSumInstance) :
    (CompactNTPInstance.ofSubsetSum S).H = 2 * S.totalSum - S.W + 1 := by rfl

/-- Target bump bound of `CompactNTPInstance.ofSubsetSum S`. -/
@[simp] theorem CompactNTPInstance.ofSubsetSum_Bstar (S : SubsetSumInstance) :
    (CompactNTPInstance.ofSubsetSum S).Bstar = S.W := by rfl

/-- Block list of `CompactNTPInstance.ofSubsetSum S`. -/
theorem CompactNTPInstance.ofSubsetSum_blocks (S : SubsetSumInstance) :
    (CompactNTPInstance.ofSubsetSum S).blocks =
      ((List.finRange S.N).flatMap fun k ↦
        [(1, S.prefixSum (k.1 + 1) + 1), (S.a k, S.prefixSum k.1 + 1)]) ++
        [(1, S.totalSum + 1)] := by rfl

/-- `CompactNTPInstance.ofSubsetSum S` has `2 * S.N + 1` blocks. -/
@[simp] theorem CompactNTPInstance.length_blocks_ofSubsetSum (S : SubsetSumInstance) :
    (CompactNTPInstance.ofSubsetSum S).blocks.length = 2 * S.N + 1 := by
  have htwo : ∀ (L : List (Fin S.N)),
      (L.flatMap fun k ↦
        [(1, S.prefixSum (k.1 + 1) + 1), (S.a k, S.prefixSum k.1 + 1)]).length = 2 * L.length := by
    intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [CompactNTPInstance.ofSubsetSum_blocks, List.length_append, htwo, List.length_finRange,
    List.length_singleton]

private def takeShiftedExpanded (S : SubsetSumInstance) (m : ℕ) : List ℕ :=
  (((List.finRange S.N).take m).flatMap fun k ↦
    [(1, S.prefixSum (k.1 + 1) + 1), (S.a k, S.prefixSum k.1 + 1)]).flatMap
      fun blk ↦ List.replicate blk.1 blk.2

private lemma takeShiftedExpanded_succ (S : SubsetSumInstance) {m : ℕ} (hm : m < S.N) :
    takeShiftedExpanded S (m + 1) = takeShiftedExpanded S m ++
      ((S.prefixSum (m + 1) + 1) :: List.replicate (S.a ⟨m, hm⟩) (S.prefixSum m + 1)) := by
  have htake : (List.finRange S.N).take (m + 1) = (List.finRange S.N).take m ++ [⟨m, hm⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hm), List.getElem_finRange]; rfl
  simp [takeShiftedExpanded, htake, List.flatMap_append]

private lemma length_takeShiftedExpanded (S : SubsetSumInstance) :
    ∀ m ≤ S.N, (takeShiftedExpanded S m).length = m + S.prefixSum m
  | 0, _ => by simp [takeShiftedExpanded]
  | m + 1, hm => by
    have hm_lt : m < S.N := Nat.lt_of_succ_le hm
    rw [takeShiftedExpanded_succ S hm_lt, List.length_append,
      length_takeShiftedExpanded S m (le_of_lt hm_lt), List.length_cons, List.length_replicate,
      S.prefixSum_succ hm_lt]
    omega

private lemma getElem_takeShiftedExpanded (S : SubsetSumInstance) :
    ∀ (m : ℕ) (hm : m ≤ S.N) (idx : ℕ) (hidx : idx < (takeShiftedExpanded S m).length),
      (takeShiftedExpanded S m)[idx] = (reducedNTP S).r ⟨idx, by
        have hlen := length_takeShiftedExpanded S m hm
        have htot := S.prefixSum_le_totalSum m
        rw [reducedNTP_M, S.numEmployees_def]; omega⟩ + 1
  | 0, _, _, hidx => absurd hidx (by simp [takeShiftedExpanded])
  | m + 1, hm, idx, hidx => by
    have hm_lt : m < S.N := Nat.lt_of_succ_le hm
    have hlen_m := length_takeShiftedExpanded S m (le_of_lt hm_lt)
    have hlen_m1 := length_takeShiftedExpanded S (m + 1) hm
    have hidx_emp : idx < S.numEmployees := by
      have htot := S.prefixSum_le_totalSum (m + 1); rw [S.numEmployees_def]; omega
    simp only [takeShiftedExpanded_succ S hm_lt]
    by_cases hlt : idx < (takeShiftedExpanded S m).length
    · rw [List.getElem_append_left hlt]
      exact getElem_takeShiftedExpanded S m (le_of_lt hm_lt) idx hlt
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
      rcases Nat.eq_zero_or_pos (idx - (takeShiftedExpanded S m).length) with h0 | hpos
      · have heq : idx = m + S.prefixSum m := by omega
        subst heq
        have hcrit : (⟨m + S.prefixSum m, hidx_emp⟩ : Fin (reducedNTP S).M) =
            critIdx S ⟨m, hm_lt⟩ := by ext; simp
        simp only [h0, List.getElem_cons_zero]
        exact congrArg (· + 1) (hcrit ▸ reducedNTP_r_critIdx S ⟨m, hm_lt⟩).symm
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        simp only [ht, List.getElem_cons_succ, List.getElem_replicate]
        have hmem : (⟨idx, hidx_emp⟩ : Fin S.numEmployees) ∈ stableBlock S ⟨m, hm_lt⟩ := by
          rw [mem_stableBlock, val_critIdx]
          simp only [S.prefixSum_succ hm_lt] at hlen_m1; dsimp only; omega
        exact congrArg (· + 1) (reducedNTP_r_stableBlock S hmem).symm

/-- Expanded delay list of `CompactNTPInstance.ofSubsetSum S` equals `(reducedDelayList S).map
(· + 1)`. -/
@[simp] theorem CompactNTPInstance.expandedDelays_ofSubsetSum (S : SubsetSumInstance) :
    (CompactNTPInstance.ofSubsetSum S).expandedDelays = (reducedDelayList S).map (· + 1) := by
  rw [← ofFn_reducedNTP_r]
  have htake : takeShiftedExpanded S S.N =
      (((List.finRange S.N).flatMap fun k ↦
        [(1, S.prefixSum (k.1 + 1) + 1), (S.a k, S.prefixSum k.1 + 1)]).flatMap
          fun blk ↦ List.replicate blk.1 blk.2) := by
    simp [takeShiftedExpanded, List.take_of_length_le]
  have hfull : (CompactNTPInstance.ofSubsetSum S).expandedDelays =
      takeShiftedExpanded S S.N ++ [S.totalSum + 1] := by
    rw [CompactNTPInstance.expandedDelays_def, CompactNTPInstance.ofSubsetSum_blocks,
      List.flatMap_append, htake]; simp
  have hlen := length_takeShiftedExpanded S S.N le_rfl
  rw [S.prefixSum_N] at hlen
  have hlen_full : (CompactNTPInstance.ofSubsetSum S).expandedDelays.length = S.numEmployees := by
    rw [hfull, List.length_append, hlen, List.length_singleton, S.numEmployees_def]
  refine List.ext_getElem (by simp [hlen_full]) fun idx h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_ofFn]; simp only [hfull]
  by_cases hlt : idx < (takeShiftedExpanded S S.N).length
  · rw [List.getElem_append_left hlt]; exact getElem_takeShiftedExpanded S S.N le_rfl idx hlt
  · have heq : idx = S.N + S.totalSum := by simp only [hlen_full, S.numEmployees_def] at h1; omega
    subst heq
    rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
    simp only [hlen, Nat.sub_self, List.getElem_singleton]
    have hlast_lt : S.N + S.totalSum < (reducedNTP S).M := by
      rw [reducedNTP_M, S.numEmployees_def]; omega
    have hlast : (⟨S.N + S.totalSum, hlast_lt⟩ : Fin (reducedNTP S).M) = lastEmp S := by ext; simp
    exact congrArg (· + 1) (hlast ▸ reducedNTP_r_lastEmp S).symm

/-- Underlying `NTPInstance` of `CompactNTPInstance.ofSubsetSum S` equals `(reducedNTP S).shiftDelay
1`. -/
@[simp] theorem CompactNTPInstance.toNTPInstance_ofSubsetSum (S : SubsetSumInstance) :
    (CompactNTPInstance.ofSubsetSum S).toNTPInstance = (reducedNTP S).shiftDelay 1 := by
  have hexp : (CompactNTPInstance.ofSubsetSum S).expandedDelays =
      List.ofFn ((reducedNTP S).shiftDelay 1).r := by
    rw [CompactNTPInstance.expandedDelays_ofSubsetSum, ← ofFn_reducedNTP_r]
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp only [List.getElem_map, List.getElem_ofFn]
  have hH : (CompactNTPInstance.ofSubsetSum S).H = ((reducedNTP S).shiftDelay 1).H := by simp
  rw [CompactNTPInstance.toNTPInstance_def, hH, hexp, listToNTPInstance_ofFn]

/-- For `S.W ≤ S.totalSum`, `(CompactNTPInstance.ofSubsetSum S).toNTPInstance` admits a feasible
schedule within bump bound `(CompactNTPInstance.ofSubsetSum S).Bstar` if and only if `S` admits a
Subset-Sum solution. -/
theorem exists_isFeasibleSchedule_ofSubsetSum_bumps_le_iff_hasSolution (S : SubsetSumInstance)
    (hW : S.W ≤ S.totalSum) :
    (∃ s, IsFeasibleSchedule (CompactNTPInstance.ofSubsetSum S).toNTPInstance s ∧
      totalPotentialBumps (CompactNTPInstance.ofSubsetSum S).toNTPInstance s ≤
        (CompactNTPInstance.ofSubsetSum S).Bstar) ↔
      S.HasSolution := by
  rw [CompactNTPInstance.toNTPInstance_ofSubsetSum, CompactNTPInstance.ofSubsetSum_Bstar]
  simp only [isFeasibleSchedule_shiftDelay_iff, totalPotentialBumps_shiftDelay]
  exact exists_isFeasibleSchedule_bumps_le_iff_hasSolution S hW

end Papers.arxiv_2312_06139
