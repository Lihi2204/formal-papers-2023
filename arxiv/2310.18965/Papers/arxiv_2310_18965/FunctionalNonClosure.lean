module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_18965.AutomataNormalForms
import Papers.arxiv_2310_18965.CountingClasses
import Papers.arxiv_2310_18965.CountingFunctions
import Papers.arxiv_2310_18965.GapAndProbabilistic
import Papers.arxiv_2310_18965.ParityAndProbabilistic
import Papers.arxiv_2310_18965.UniqueDisjointnessSep

/-!
# Section 6: Non-Closure of `1#` under Functional Operations and Non-Vacuity Witnesses

This module formalizes Section 6 of `arXiv:2310.18965v1`:

* **Theorem 6.1 (`theorem_6_1_functional_operation`)**: `1#` is not closed under any of the six
  functional operations: minimum (`minFamily`), maximum (`maxFamily`), proper subtraction
  (`properSubFamily`), integer division (`intDivFamily`), proper decrement (`properDecFamily`),
  and integer division by two (`intDivTwoFamily`).
* Concrete unconditional non-degenerate joint-hypothesis non-vacuity witnesses for custom machine
  predicates (`IsOneDFA`, `InBranchingNormalForm`, `OneNPDA.IsDeterministic`, `OneNPDA.IsOneTurn`,
  `IsNonErasing`, `IsPrefixFree`).
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. `(B ^ (|x| + 2) - 1)` 1NFA Construction for the `max` Non-Closure Proof -/

private inductive PowMinusOneState (B : ℕ) where
  | leader
  | branch (i : Fin B)
  | acc (i : Fin B)
  deriving DecidableEq

private def powMinusOneStateEquiv (B : ℕ) :
    PowMinusOneState B ≃ Unit ⊕ Fin B ⊕ Fin B where
  toFun := fun
    | .leader => Sum.inl ()
    | .branch i => Sum.inr (Sum.inl i)
    | .acc i => Sum.inr (Sum.inr i)
  invFun := fun
    | Sum.inl () => .leader
    | Sum.inr (Sum.inl i) => .branch i
    | Sum.inr (Sum.inr i) => .acc i
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

private instance instFintypePowMinusOneState (B : ℕ) : Fintype (PowMinusOneState B) :=
  Fintype.ofEquiv _ (powMinusOneStateEquiv B).symm

/-- A `(2 * B + 1)`-state 1nfa accepting every input `x` along exactly `B ^ (|x| + 2) - 1` paths
(for `B ≥ 1`). -/
private noncomputable def powMinusOneNFA (Sym : Type*) (B : ℕ) : OneNFA Sym :=
  let accS : Finset (PowMinusOneState B) := Finset.univ.image PowMinusOneState.acc
  let deltaS : PowMinusOneState B → Endmarked Sym → Finset (PowMinusOneState B) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .leader =>
      match a with
      | .right => (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).image .acc
      | _ => {.leader} ∪ (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).image .branch
    | .branch _ =>
      match a with
      | .right => Finset.univ.image .acc
      | _ => Finset.univ.image .branch
  OneNFA.ofFintype PowMinusOneState.leader accS ∅ (Finset.disjoint_empty_right _) deltaS

private lemma powMinusOneNFA_sc (Sym : Type*) (B : ℕ) :
    (powMinusOneNFA Sym B).sc = 2 * B + 1 := by
  rw [powMinusOneNFA, OneNFA.sc_ofFintype, Fintype.card_congr (powMinusOneStateEquiv B)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  ring

private lemma powMinusOneNFA_acceptCount {Sym : Type*} {B : ℕ} (hB : 1 ≤ B) (x : List Sym) :
    (powMinusOneNFA Sym B).acceptCount x = B ^ (x.length + 2) - 1 := by
  let accS : Finset (PowMinusOneState B) := Finset.univ.image PowMinusOneState.acc
  let deltaS : PowMinusOneState B → Endmarked Sym → Finset (PowMinusOneState B) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .leader =>
      match a with
      | .right => (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).image .acc
      | _ => {.leader} ∪ (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).image .branch
    | .branch _ =>
      match a with
      | .right => Finset.univ.image .acc
      | _ => Finset.univ.image .branch
  have hcard_lt : (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).card = B - 1 := by
    conv_rhs => rw [← Finset.card_range (B - 1)]
    refine Finset.card_bij (fun (i : Fin B) _ ↦ i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro k hk
      have hkm : k < B - 1 := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  have hacc1 : ∀ i : Fin B, nfaCountFrom accS ∅ deltaS accS (.acc i) [] = 1 := by
    intro i
    have hm : PowMinusOneState.acc i ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [nfaCountFrom_of_mem_acc hm]; simp [hm]
  have hstep : ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
      (hlast : w.getLast hw = Endmarked.right) →
      (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
      (∀ i : Fin B, nfaCountFrom accS ∅ deltaS accS (.branch i) w = B ^ w.length) ∧
      nfaCountFrom accS ∅ deltaS accS .leader w = B ^ w.length - 1 := by
    intro w
    induction w with
    | nil => intro h; exact absurd rfl h
    | cons a ws ih =>
      intro _ hlast hinit
      have hnh_l : (PowMinusOneState.leader : PowMinusOneState B) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; cases hj
      have hnh_b : ∀ i : Fin B, (PowMinusOneState.branch i) ∉ accS := by
        intro i
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; cases hj
      cases ws with
      | nil =>
        have ha : a = Endmarked.right := by simpa using hlast
        subst ha
        constructor
        · intro i
          rw [nfaCountFrom_cons_of_not_halt (hnh_b i) (Finset.notMem_empty _)]
          have hds : deltaS (.branch i) .right = Finset.univ.image .acc := rfl
          rw [hds, Finset.sum_image (by intro u _ v _ h; exact PowMinusOneState.acc.inj h)]
          simp [hacc1]
        · rw [nfaCountFrom_cons_of_not_halt hnh_l (Finset.notMem_empty _)]
          have hds : deltaS .leader .right =
              (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).image .acc := rfl
          rw [hds, Finset.sum_image (by intro u _ v _ h; exact PowMinusOneState.acc.inj h)]
          simp [hacc1, hcard_lt]
      | cons d ds =>
        have ha : a ≠ Endmarked.right := hinit a (by simp)
        have hne' : d :: ds ≠ [] := List.cons_ne_nil _ _
        have hlast' : (d :: ds).getLast hne' = Endmarked.right := by
          simpa [List.getLast_cons hne'] using hlast
        have hinit' : ∀ y ∈ (d :: ds).dropLast, y ≠ Endmarked.right := fun y hy ↦
          hinit y (by simp [hy])
        rcases ih hne' hlast' hinit' with ⟨ih_b, ih_l⟩
        constructor
        · intro i
          rw [nfaCountFrom_cons_of_not_halt (hnh_b i) (Finset.notMem_empty _)]
          have hds : deltaS (.branch i) a = Finset.univ.image .branch := by
            cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
          rw [hds, Finset.sum_image (by intro u _ v _ h; exact PowMinusOneState.branch.inj h)]
          simp [ih_b, pow_succ']
        · rw [nfaCountFrom_cons_of_not_halt hnh_l (Finset.notMem_empty _)]
          have hds : deltaS .leader a =
              {.leader} ∪ (Finset.univ.filter fun i : Fin B ↦ i.val < B - 1).image .branch := by
            cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
          rw [hds, Finset.sum_union (by
            rw [Finset.disjoint_singleton_left]
            simp only [Finset.mem_image, not_exists, not_and]
            intro _ _ h; cases h)]
          rw [Finset.sum_singleton,
            Finset.sum_image (by intro u _ v _ h; exact PowMinusOneState.branch.inj h), ih_l]
          have hsum_b : ∑ _i ∈ Finset.univ.filter (fun i : Fin B ↦ i.val < B - 1),
              B ^ (d :: ds).length = (B - 1) * B ^ (d :: ds).length := by
            simp [hcard_lt]
          have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin B ↦ i.val < B - 1),
              nfaCountFrom accS ∅ deltaS accS (.branch i) (d :: ds) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin B ↦ i.val < B - 1),
                B ^ (d :: ds).length := Finset.sum_congr rfl fun i _ ↦ ih_b i
          rw [hcongr, hsum_b]
          have hpow_pos : 1 ≤ B ^ (d :: ds).length := Nat.one_le_pow _ _ hB
          have hpow_succ : B ^ (a :: d :: ds).length = B * B ^ (d :: ds).length := by
            rw [List.length_cons, pow_succ']
          have hmul : (B - 1) * B ^ (d :: ds).length + B ^ (d :: ds).length =
              B * B ^ (d :: ds).length := by
            cases B with
            | zero => omega
            | succ m => simp [Nat.succ_mul, Nat.add_comm]
          omega
  rw [powMinusOneNFA, OneNFA.acceptCount_ofFintype]
  change nfaCountFrom accS ∅ deltaS accS .leader (endmarked x) = B ^ (x.length + 2) - 1
  rw [(hstep (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
      (fun _ ha ↦ endmarked_dropLast_ne_right x ha)).2,
    length_endmarked]

/-! ### 2. Theorem 6.1: Non-Closure of `1#` under Six Functional Operations -/

/-- **Theorem 6.1 (`counting-nfa-2023-web-posting-ver01.tex:1312`)**:
`1#` is not closed under any of the six functional operations: minimum, maximum, proper
subtraction, integer division, proper decrement, and integer division by two. -/
theorem theorem_6_1_functional_operation :
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, minFamily F G ∈ OneSharp Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, maxFamily F G ∈ OneSharp Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, properSubFamily F G ∈ OneSharp Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, intDivFamily F G ∈ OneSharp Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, properDecFamily F ∈ OneSharp Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, intDivTwoFamily F ∈ OneSharp Sym) := by
  -- First prove the four core non-closures: properDec, intDivTwo, max, min;
  -- properSub and intDiv follow immediately from properDec and intDivTwo.
  have hdec : ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, properDecFamily F ∈ OneSharp Sym := by
    rcases theorem_4_6_N_vs_cequal.2.2 with ⟨Sym, hF, hN, hnot⟩
    refine ⟨Sym, hF, hN, fun hcl ↦ hnot ?_⟩
    intro L hL
    have hL_SP : L ∈ Class1SP Sym := by
      rcases hL with ⟨F, hF_mem, hLF⟩
      have hH : properDecFamily F ∈ OneSharp Sym := hcl F hF_mem
      have hG : subFamily F (properDecFamily F) ∈ OneGap Sym := by
        rw [oneGap_eq_sub_oneSharp]; exact ⟨F, hF_mem, properDecFamily F, hH, rfl⟩
      refine ⟨subFamily F (properDecFamily F), hG, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
      · rcases (hLF n).1 x hx with ⟨v, hv, hpos⟩
        simp only [subFamily_apply, properDecFamily_apply, unaryOpFamily_apply, binOpFamily_apply,
          hv, Option.map_some, properDec_eq_max, Option.some.injEq]
        omega
      · have h0 := (hLF n).2 x hx
        simp [subFamily_apply, properDecFamily_apply, unaryOpFamily_apply, binOpFamily_apply,
          h0, properDec_eq_max]
    exact Class1SP_subset_Class1CEqual hL_SP
  have hdiv2 : ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, intDivTwoFamily F ∈ OneSharp Sym := by
    rcases proposition_4_12_onesp_vs_oneparity.2 with ⟨Sym, hF, hN, hne⟩
    refine ⟨Sym, hF, hN, fun hcl ↦ hne ?_⟩
    apply Set.Subset.antisymm Class1SP_subset_Class1Parity
    intro L hL
    rcases hL with ⟨F, hF_mem, hLF⟩
    have hH : mulFamily (fun _ _ ↦ some 2) (intDivTwoFamily F) ∈ OneSharp Sym :=
      (lemma_3_5_closure_onesharp_add_mul (Sym := Sym)).2 _ (constNatFamily_mem_OneSharp 2) _
        (hcl F hF_mem)
    have hG : subFamily F (mulFamily (fun _ _ ↦ some 2) (intDivTwoFamily F)) ∈ OneGap Sym := by
      rw [oneGap_eq_sub_oneSharp]; exact ⟨F, hF_mem, _, hH, rfl⟩
    refine ⟨_, hG, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hLF n).1 x hx with ⟨v, hv, hodd⟩
      simp only [subFamily_apply, mulFamily_apply, intDivTwoFamily_apply, unaryOpFamily_apply,
        binOpFamily_apply, hv, Option.map_some, intDivTwo_eq_div, Option.some.injEq]
      rcases hodd with ⟨k, rfl⟩
      omega
    · rcases (hLF n).2 x hx with ⟨v, hv, hev⟩
      simp only [subFamily_apply, mulFamily_apply, intDivTwoFamily_apply, unaryOpFamily_apply,
        binOpFamily_apply, hv, Option.map_some, intDivTwo_eq_div, Option.some.injEq]
      rcases hev with ⟨k, rfl⟩
      omega
  have hmax : ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, maxFamily F G ∈ OneSharp Sym := by
    rcases proposition_4_8_onesp_vs_onecequal.2 with ⟨Sym, hF, hN, _, hne⟩
    refine ⟨Sym, hF, hN, fun hcl ↦ hne ?_⟩
    apply Set.Subset.antisymm Class1SP_subset_Class1CEqual
    intro L hL
    rw [mem_Class1CEqual_iff_oneNFA] at hL
    rcases hL with ⟨p, M₀, hsc₀, hM₀⟩
    classical
    let M : ℕ → OneNFA Sym := fun n ↦ (M₀ n).gapSquare
    have hbnf := fun n ↦ (M n).exists_counting_pow2_bnf
    choose N k hNbnf hNacc hk_le hNsc using hbnf
    let F : PartialIntFamily Sym := fun n x ↦
      if x ∈ (L n).yes ∪ (L n).no then
        some (((M n).rejectCount x + (N n).rejectCount x : ℕ) : ℤ)
      else none
    let G : PartialIntFamily Sym := fun n x ↦
      if x ∈ (L n).yes ∪ (L n).no then
        some ((((2 ^ k n) ^ (x.length + 2) - 1 : ℕ) : ℤ))
      else none
    have hF_mem : F ∈ OneSharp Sym := by
      refine ⟨Polynomial.C 1 + Polynomial.C 2 * (p * p) + Polynomial.C 14 * (p * p),
        fun n ↦ (M n).flip.sum (N n).flip, ?_, ?_⟩
      · intro n
        rw [OneNFA.sc_sum, OneNFA.sc_flip, OneNFA.sc_flip]
        have hMsc : (M n).sc ≤ p.eval n * p.eval n := by
          rw [OneNFA.sc_gapSquare, sq]; exact Nat.mul_le_mul (hsc₀ n) (hsc₀ n)
        have hNsc' := hNsc n
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      · intro n x v hv
        simp only [F] at hv
        split_ifs at hv with hx
        · rw [(Option.some.inj hv).symm, OneNFA.acceptCount_sum, OneNFA.acceptCount_flip,
            OneNFA.acceptCount_flip]
    have hG_mem : G ∈ OneSharp Sym := by
      refine ⟨Polynomial.C 4 * (p * p) + Polynomial.C 1,
        fun n ↦ powMinusOneNFA Sym (2 ^ k n), ?_, ?_⟩
      · intro n
        rw [powMinusOneNFA_sc]
        have hMsc : (M n).sc ≤ p.eval n * p.eval n := by
          rw [OneNFA.sc_gapSquare, sq]; exact Nat.mul_le_mul (hsc₀ n) (hsc₀ n)
        have hk' := hk_le n
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      · intro n x v hv
        simp only [G] at hv
        split_ifs at hv with hx
        · rw [(Option.some.inj hv).symm, powMinusOneNFA_acceptCount Nat.one_le_two_pow]
    have hMax : maxFamily F G ∈ OneSharp Sym := hcl F hF_mem G hG_mem
    have hDiff : subFamily (maxFamily F G) G ∈ OneGap Sym := by
      rw [oneGap_eq_sub_oneSharp]; exact ⟨_, hMax, _, hG_mem, rfl⟩
    refine ⟨_, hDiff, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · have hgap0 : (M n).gap x = 0 := by
        rw [OneNFA.gap_gapSquare, (hM₀ n).1 x hx]; norm_num
      have htot := (hNbnf n).2.2 x
      have hacc := hNacc n x
      have hpow_pos : 1 ≤ (2 ^ k n) ^ (x.length + 2) := Nat.one_le_pow _ _ Nat.one_le_two_pow
      have hFeq : (M n).rejectCount x + (N n).rejectCount x = (2 ^ k n) ^ (x.length + 2) := by
        simp only [OneNFA.gap_eq_sub] at hgap0; omega
      simp only [subFamily_apply, maxFamily_apply, binOpFamily_apply, F, G, Set.mem_union, hx,
        true_or, ↓reduceIte, hFeq, Option.some.injEq]
      omega
    · have hgap_pos : 0 < (M n).gap x := by
        rw [OneNFA.gap_gapSquare]; exact sq_pos_of_ne_zero ((hM₀ n).2 x hx)
      have htot := (hNbnf n).2.2 x
      have hacc := hNacc n x
      have hpow_pos : 1 ≤ (2 ^ k n) ^ (x.length + 2) := Nat.one_le_pow _ _ Nat.one_le_two_pow
      have hFle : (M n).rejectCount x + (N n).rejectCount x ≤ (2 ^ k n) ^ (x.length + 2) - 1 := by
        simp only [OneNFA.gap_eq_sub] at hgap_pos; omega
      simp only [subFamily_apply, maxFamily_apply, binOpFamily_apply, F, G, Set.mem_union, hx,
        or_true, ↓reduceIte, Option.some.injEq]
      omega
  have hmin : ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, minFamily F G ∈ OneSharp Sym := by
    rcases theorem_4_6_N_vs_cequal.2.2 with ⟨Sym, hF, hN, hnot⟩
    refine ⟨Sym, hF, hN, fun hcl ↦ hnot ?_⟩
    intro L hL
    have hL_U : L ∈ Class1U Sym := by
      rcases hL with ⟨F, hF_mem, hLF⟩
      have hH : minFamily F (fun _ _ ↦ some 1) ∈ OneSharp Sym :=
        hcl F hF_mem _ (constNatFamily_mem_OneSharp 1)
      refine ⟨minFamily F (fun _ _ ↦ some 1), hH, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
      · rcases (hLF n).1 x hx with ⟨v, hv, hpos⟩
        simp only [minFamily_apply, binOpFamily_apply, hv, Option.some.injEq]
        omega
      · simp [minFamily_apply, binOpFamily_apply, (hLF n).2 x hx]
    exact (Class1U_subset_Class1SP.trans Class1SP_subset_Class1CEqual) hL_U
  have hsub : ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, properSubFamily F G ∈ OneSharp Sym := by
    rcases hdec with ⟨Sym, hF, hN, hnot⟩
    refine ⟨Sym, hF, hN, fun hcl ↦ hnot fun F hF_mem ↦ ?_⟩
    have heq : properDecFamily F = properSubFamily F (fun _ _ ↦ some 1) := by
      funext n x
      simp only [properDecFamily_apply, properSubFamily_apply, unaryOpFamily_apply,
        binOpFamily_apply]
      cases F n x <;> simp [properDec_eq_max, properSub_eq_max]
    rw [heq]
    exact hcl F hF_mem _ (constNatFamily_mem_OneSharp 1)
  have hdiv : ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ ∀ F ∈ OneSharp Sym, ∀ G ∈ OneSharp Sym, intDivFamily F G ∈ OneSharp Sym := by
    rcases hdiv2 with ⟨Sym, hF, hN, hnot⟩
    refine ⟨Sym, hF, hN, fun hcl ↦ hnot fun F hF_mem ↦ ?_⟩
    have heq : intDivTwoFamily F = intDivFamily F (fun _ _ ↦ some 2) := by
      funext n x; simp only [intDivTwoFamily_apply, intDivFamily_apply, unaryOpFamily_apply]
      cases F n x <;> simp [intDivTwo_eq_fdiv, intDiv_eq_fdiv]
    rw [heq]
    exact hcl F hF_mem _ (constNatFamily_mem_OneSharp 2)
  exact ⟨hmin, hmax, hsub, hdiv, hdec, hdiv2⟩

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `OneNFA.IsOneDFA`, `OneNFA.SolvesDet`, and
`OneNFA.InBranchingNormalForm` on a concrete non-trivial 4-state 1dfa over `Bool` recognizing
strings containing `true`. -/
theorem witness_nonvacuous_oneDFA_and_bnf :
    ∃ (M : OneNFA Bool) (Q : Cslib.Complexity.PromiseProblem (List Bool)),
      1 < M.sc ∧ M.IsOneDFA ∧ M.InBranchingNormalForm 1 ∧ M.SolvesDet Q ∧
      ([true] ∈ Q.yes) ∧ ([false, false] ∈ Q.no) := by
  let M3 : OneNFA Bool :=
    { numStates := 4
      start := 0
      acc := {2}
      rej := {3}
      disjoint_acc_rej := by decide
      delta := fun q a ↦
        match q.val, a with
        | 0, .sym true => {1}
        | 0, .right => {3}
        | 0, _ => {0}
        | 1, .right => {2}
        | 1, _ => {1}
        | _, _ => ∅ }
  have hdet : M3.IsOneDFA := by
    intro q hqa hqr a
    fin_cases q
    · cases a with
      | left => decide
      | right => decide
      | sym b => cases b <;> decide
    · cases a with
      | left => decide
      | right => decide
      | sym b => cases b <;> decide
    · exact absurd (by decide : (2 : Fin 4) ∈ M3.acc) hqa
    · exact absurd (by decide : (3 : Fin 4) ∈ M3.rej) hqr
  have hcnt : ∀ (w : List (Endmarked Bool)) (hw : w ≠ []),
      w.getLast hw = Endmarked.right → (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
      (nfaCountFrom M3.acc M3.rej M3.delta M3.acc 1 w = 1 ∧
       nfaCountFrom M3.acc M3.rej M3.delta M3.rej 1 w = 0) ∧
      (nfaCountFrom M3.acc M3.rej M3.delta M3.acc 0 w =
        (if Endmarked.sym true ∈ w then 1 else 0) ∧
       nfaCountFrom M3.acc M3.rej M3.delta M3.rej 0 w =
        (if Endmarked.sym true ∈ w then 0 else 1)) := by
    intro w
    induction w with
    | nil => intro h; exact absurd rfl h
    | cons a ws ih =>
      intro _ hlast hinit
      have h0a : (0 : Fin 4) ∉ M3.acc := by decide
      have h0r : (0 : Fin 4) ∉ M3.rej := by decide
      have h1a : (1 : Fin 4) ∉ M3.acc := by decide
      have h1r : (1 : Fin 4) ∉ M3.rej := by decide
      cases ws with
      | nil =>
        have ha : a = Endmarked.right := by simpa using hlast
        subst ha
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [nfaCountFrom_cons_of_not_halt h1a h1r]; simp [M3, nfaCountFrom_nil_eq]
        · rw [nfaCountFrom_cons_of_not_halt h1a h1r]; simp [M3, nfaCountFrom_nil_eq]
        · rw [nfaCountFrom_cons_of_not_halt h0a h0r]; simp [M3, nfaCountFrom_nil_eq]
        · rw [nfaCountFrom_cons_of_not_halt h0a h0r]; simp [M3, nfaCountFrom_nil_eq]
      | cons d ds =>
        have ha : a ≠ Endmarked.right := hinit a (by simp)
        have hne' : d :: ds ≠ [] := List.cons_ne_nil _ _
        have hlast' : (d :: ds).getLast hne' = Endmarked.right := by
          simpa [List.getLast_cons hne'] using hlast
        have hinit' : ∀ y ∈ (d :: ds).dropLast, y ≠ Endmarked.right := fun y hy ↦
          hinit y (by simp [hy])
        rcases ih hne' hlast' hinit' with ⟨⟨ih1a, ih1r⟩, ⟨ih0a, ih0r⟩⟩
        rw [nfaCountFrom_cons_of_not_halt h1a h1r, nfaCountFrom_cons_of_not_halt h1a h1r,
          nfaCountFrom_cons_of_not_halt h0a h0r, nfaCountFrom_cons_of_not_halt h0a h0r]
        cases a with
        | right => exact absurd rfl ha
        | left =>
          simp only [M3, Fin.val_zero, Fin.val_one, Finset.sum_singleton, ih1a, ih1r, ih0a, ih0r]
          exact ⟨⟨trivial, trivial⟩, ⟨by simp, by simp⟩⟩
        | sym b =>
          cases b
          · simp only [M3, Fin.val_zero, Fin.val_one, Finset.sum_singleton, ih1a, ih1r, ih0a, ih0r]
            exact ⟨⟨trivial, trivial⟩, ⟨by simp, by simp⟩⟩
          · simp only [M3, Fin.val_zero, Fin.val_one, Finset.sum_singleton, ih1a, ih1r]
            exact ⟨⟨trivial, trivial⟩, ⟨by simp, by simp⟩⟩
  have hbnf : M3.InBranchingNormalForm 1 := by
    refine ⟨Nat.one_pos, hdet, fun x ↦ ?_⟩
    have hr := (hcnt (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
      (fun _ ha ↦ endmarked_dropLast_ne_right x ha)).2
    rw [OneNFA.acceptCount_eq_nfaCountFrom, OneNFA.rejectCount_eq_nfaCountFrom,
      hr.1, hr.2, one_pow]
    split_ifs <;> omega
  let Q : Cslib.Complexity.PromiseProblem (List Bool) :=
    { yes := { w | true ∈ w }
      no := { w | true ∉ w }
      disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1 }
  have hmem_iff : ∀ x : List Bool, Endmarked.sym true ∈ endmarked x ↔ true ∈ x := by
    intro x; simp [endmarked_eq_cons]
  have hsol : M3.SolvesDet Q := by
    refine ⟨hdet, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hr := (hcnt (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
        (fun _ ha ↦ endmarked_dropLast_ne_right x ha)).2.1
      rw [OneNFA.acceptCount_eq_nfaCountFrom, hr]
      simp only [(hmem_iff x).mpr hx, ↓reduceIte]
    · have hr := (hcnt (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
        (fun _ ha ↦ endmarked_dropLast_ne_right x ha)).2.2
      rw [OneNFA.rejectCount_eq_nfaCountFrom, hr]
      have hnot : Endmarked.sym true ∉ endmarked x := mt (hmem_iff x).mp hx
      simp only [hnot, ↓reduceIte]
  exact ⟨M3, Q, by rw [OneNFA.sc_eq_numStates]; decide, hdet, hbnf, hsol, by simp [Q], by simp [Q]⟩

/-- Non-vacuity witness for `IsNonErasing` and `IsPrefixFree` on a non-trivial 2-symbol prefix code
`h : Bool → List Bool` (`false ↦ [false]`, `true ↦ [true, false]`). -/
theorem witness_nonvacuous_prefixFree_hom :
    ∃ h : Bool → List Bool, IsNonErasing h ∧ IsPrefixFree h ∧ h false ≠ h true := by
  refine ⟨fun b ↦ if b then [true, false] else [false], ?_, ?_, by decide⟩
  · intro b; cases b <;> decide
  · intro a b hab hp
    cases a <;> cases b
    · exact hab rfl
    · rcases hp with ⟨t, ht⟩; simp at ht
    · rcases hp with ⟨t, ht⟩; simp at ht
    · exact hab rfl

end Papers.arxiv_2310_18965
