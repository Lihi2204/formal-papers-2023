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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_18965.CountingFunctions
import Papers.arxiv_2310_18965.GapAndProbabilistic
import Papers.arxiv_2310_18965.UniqueDisjointnessSep

/-!
# Section 4 (Part 1): Counting Complexity Classes `1U`, `1SP`, `1C_=`, and `1P`

This module formalizes Sections 4.1–4.3 of `arXiv:2310.18965v1`:

* Basic containments and `1P = co-1P`.
* **Lemma 4.1 (`lemma_4_1_parity_complement`)**: `1⊕ = co-1⊕` and `1SP = co-1SP`.
* **Lemma 4.2 (`lemma_4_2_cequal_closure`)**: `1C_=` is closed under intersection and `co-1C_=`
  is closed under union.
* **Proposition 4.3 (`proposition_4_3_oneu_vs_onesp`)**: `1U ⊊ 1SP`, together with the compiling
  formalization-note witness `lspFamily_mem_Class1D` for the paper's `L_sp`.
* **Corollary 4.5 (`corollary_4_5_1N_vs_1SP`)**: `1SP ⊈ 1N`.
* **Lemma 4.10 (`lemma_4_10_property_1cequal_counterexample`,
  `lemma_4_10_property_1cequal_repaired`)**: counterexample to the literal unguarded statement and
  sharp promise-guarded repair via elementary Gaussian elimination over `ℚ`.
* **Theorem 4.6 (`theorem_4_6_N_vs_cequal`)**: `(1) 1N ⊊ co-1C_= ∧ co-1N ⊊ 1C_=` and
  `(2) 1N ⊈ 1C_=`.
* **Corollary 4.7 (`corollary_4_7_cequal_complement`)**: `1C_= ≠ co-1C_=`.
* **Proposition 4.8 (`proposition_4_8_onesp_vs_onecequal`)**: `1SP ⊊ co-1C_=` and `1SP ⊊ 1C_=`.
* **Proposition 4.9 (`proposition_4_9_onecequal_vs_onep`)**: `1C_= ⊊ 1P`.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Basic Containments and Complementation of `1P` -/

/-- Constant integer function family `fun _ _ ↦ some c` belongs to `1Gap`. -/
lemma constIntFamily_mem_OneGap {Sym : Type*} (c : ℤ) :
    (fun _ _ ↦ some c : PartialIntFamily Sym) ∈ OneGap Sym := by
  by_cases hc : 0 ≤ c
  · refine ⟨Polynomial.C (c.natAbs + 1), fun _ ↦ (OneNFA.constNat Sym c.natAbs).dropReject,
      fun _ ↦ by simp [OneNFA.sc_dropReject, OneNFA.sc_constNat], fun _ x v hv ↦ ?_⟩
    have hv' := (Option.some.inj hv).symm
    rw [hv', OneNFA.gap_dropReject, OneNFA.acceptCount_constNat]
    omega
  · refine ⟨Polynomial.C (c.natAbs + 1), fun _ ↦ (OneNFA.constNat Sym c.natAbs).dropReject.flip,
      fun _ ↦ by simp [OneNFA.sc_flip, OneNFA.sc_dropReject, OneNFA.sc_constNat],
      fun _ x v hv ↦ ?_⟩
    have hv' := (Option.some.inj hv).symm
    rw [hv', OneNFA.gap_flip, OneNFA.gap_dropReject, OneNFA.acceptCount_constNat]
    omega

/-- Constant natural number function family `fun _ _ ↦ some c` belongs to `1#`. -/
lemma constNatFamily_mem_OneSharp {Sym : Type*} (c : ℕ) :
    (fun _ _ ↦ some (c : ℤ) : PartialIntFamily Sym) ∈ OneSharp Sym :=
  ⟨Polynomial.C (c + 1), fun _ ↦ OneNFA.constNat Sym c,
    fun _ ↦ by simp [OneNFA.sc_constNat],
    fun _ x v hv ↦ by rw [(Option.some.inj hv).symm, OneNFA.acceptCount_constNat]⟩

/-- `1# ⊆ 1Gap`. -/
lemma OneSharp_subset_OneGap {Sym : Type*} : OneSharp Sym ⊆ OneGap Sym := by
  rintro F ⟨p, M, hsc, hFM⟩
  refine ⟨p, fun n ↦ (M n).dropReject, fun n ↦ by simpa [OneNFA.sc_dropReject] using hsc n,
    fun n x v hv ↦ ?_⟩
  rw [OneNFA.gap_dropReject]
  exact hFM n x v hv

/-- `1P = co-1P` (Yamakami [Yam22a], cited in Section 4.1). -/
theorem Class1P_eq_coClass_Class1P {Sym : Type*} : Class1P Sym = coClass (Class1P Sym) := by
  have hsub : ∀ {L : PromiseFamily Sym}, L ∈ Class1P Sym → coFamily L ∈ Class1P Sym := by
    rintro L ⟨F, hF, hL⟩
    have h1 := constIntFamily_mem_OneGap (Sym := Sym) 1
    have h2 := constIntFamily_mem_OneGap (Sym := Sym) 2
    have hmul := (lemma_3_5_closure_onegap_add_mul (Sym := Sym)).2 _ h2 _ hF
    have hsub_gap : OneGap Sym = subClass (OneGap Sym) (OneGap Sym) := by
      ext F
      constructor
      · intro hF'
        refine ⟨F, hF', fun _ _ ↦ some 0, constIntFamily_mem_OneGap 0, ?_⟩
        funext n x; simp only [subFamily_apply, binOpFamily_apply]; cases F n x <;> simp
      · rintro ⟨G, hG, H, hH, rfl⟩
        rw [oneGap_eq_sub_oneSharp] at hG hH ⊢
        rcases hG with ⟨G1, hG1, G2, hG2, rfl⟩
        rcases hH with ⟨H1, hH1, H2, hH2, rfl⟩
        have hadd := (lemma_3_5_closure_onesharp_add_mul (Sym := Sym)).1
        refine ⟨addFamily G1 H2, hadd _ hG1 _ hH2, addFamily G2 H1, hadd _ hG2 _ hH1, ?_⟩
        funext n x
        simp only [subFamily_apply, addFamily_apply, binOpFamily_apply]
        cases G1 n x <;> cases G2 n x <;> cases H1 n x <;> cases H2 n x <;>
          first | rfl | (simp only [Option.some.injEq]; ring)
    have hsubG : subFamily (fun _ _ ↦ some (1 : ℤ))
      (mulFamily (fun _ _ ↦ some 2) F) ∈ OneGap Sym := by
      rw [hsub_gap]
      exact ⟨_, h1, _, hmul, rfl⟩
    refine ⟨_, hsubG, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hL n).2 x hx with ⟨v, hv, hle⟩
      exact ⟨1 - 2 * v, by simp [subFamily_apply, mulFamily_apply, binOpFamily_apply, hv], by omega⟩
    · rcases (hL n).1 x hx with ⟨v, hv, hpos⟩
      exact ⟨1 - 2 * v, by simp [subFamily_apply, mulFamily_apply, binOpFamily_apply, hv], by omega⟩
  ext L
  exact ⟨fun h ↦ hsub h, fun h ↦ by simpa [mem_coClass_iff] using hsub h⟩

/-- `1U ⊆ 1SP`. -/
lemma Class1U_subset_Class1SP {Sym : Type*} : Class1U Sym ⊆ Class1SP Sym := by
  rintro L ⟨F, hF, hL⟩
  exact ⟨F, OneSharp_subset_OneGap hF, hL⟩

/-- `1N ⊆ co-1C_=`. -/
lemma Class1N_subset_coClass_Class1CEqual {Sym : Type*} :
    Class1N Sym ⊆ coClass (Class1CEqual Sym) := by
  rintro L ⟨F, hF, hL⟩
  refine ⟨F, OneSharp_subset_OneGap hF, fun n ↦ ⟨(hL n).2, fun x hx ↦ ?_⟩⟩
  rcases (hL n).1 x hx with ⟨v, hv, hpos⟩
  exact ⟨v, hv, by omega⟩

/-- `co-1N ⊆ 1C_=`. -/
lemma coClass_Class1N_subset_Class1CEqual {Sym : Type*} :
    coClass (Class1N Sym) ⊆ Class1CEqual Sym := by
  intro L hL
  have := Class1N_subset_coClass_Class1CEqual hL
  simpa [mem_coClass_iff] using this

/-- `1SP ⊆ co-1C_=`. -/
lemma Class1SP_subset_coClass_Class1CEqual {Sym : Type*} :
    Class1SP Sym ⊆ coClass (Class1CEqual Sym) := by
  rintro L ⟨F, hF, hL⟩
  exact ⟨F, hF, fun n ↦ ⟨(hL n).2, fun x hx ↦ ⟨1, (hL n).1 x hx, by decide⟩⟩⟩

/-- `1N ⊆ 1P`. -/
lemma Class1N_subset_Class1P {Sym : Type*} : Class1N Sym ⊆ Class1P Sym := by
  rintro L ⟨F, hF, hL⟩
  exact ⟨F, OneSharp_subset_OneGap hF, fun n ↦ ⟨(hL n).1, fun x hx ↦ ⟨0, (hL n).2 x hx, le_refl 0⟩⟩⟩

/-- `1SP ⊆ 1⊕`. -/
lemma Class1SP_subset_Class1Parity {Sym : Type*} : Class1SP Sym ⊆ Class1Parity Sym := by
  intro L hL
  rw [mem_Class1SP_iff_oneNFA] at hL
  rw [mem_Class1Parity_iff_oneNFA]
  rcases hL with ⟨p, M, hsc, hM⟩
  refine ⟨Polynomial.C 1 + Polynomial.C 2 * p + Polynomial.C 2 * p,
    fun n ↦ (M n).sum (M n).flip, ?_, ?_⟩
  · intro n
    rw [OneNFA.sc_sum, OneNFA.sc_flip]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have := hsc n; omega
  · intro n
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [OneNFA.acceptCount_sum, OneNFA.acceptCount_flip]
      have hg := (hM n).1 x hx
      simp only [OneNFA.gap_eq_sub] at hg
      refine ⟨(M n).rejectCount x, by omega⟩
    · rw [OneNFA.acceptCount_sum, OneNFA.acceptCount_flip]
      have hg := (hM n).2 x hx
      simp only [OneNFA.gap_eq_sub] at hg
      refine ⟨(M n).rejectCount x, by omega⟩

/-! ### 2. Lemma 4.1 (`1⊕ = co-1⊕`, `1SP = co-1SP`) and Lemma 4.2 (`1C_=` closure) -/

/-- **Lemma 4.1 (`counting-nfa-2023-web-posting-ver01.tex:863`)**:
`1⊕ = co-1⊕` and `1SP = co-1SP`. -/
theorem lemma_4_1_parity_complement {Sym : Type*} :
    Class1Parity Sym = coClass (Class1Parity Sym) ∧
    Class1SP Sym = coClass (Class1SP Sym) := by
  have hPar : ∀ {L : PromiseFamily Sym}, L ∈ Class1Parity Sym → coFamily L ∈ Class1Parity Sym := by
    rintro L ⟨F, hF, hL⟩
    have hadd := (lemma_3_5_closure_onesharp_add_mul (Sym := Sym)).1
    refine ⟨addFamily F (fun _ _ ↦ some 1), hadd _ hF _ (constNatFamily_mem_OneSharp 1),
      fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hL n).2 x hx with ⟨v, hv, hev⟩
      refine ⟨v + 1, by simp [addFamily_apply, binOpFamily_apply, hv], ?_⟩
      rcases hev with ⟨k, rfl⟩; exact ⟨k, by ring⟩
    · rcases (hL n).1 x hx with ⟨v, hv, hodd⟩
      refine ⟨v + 1, by simp [addFamily_apply, binOpFamily_apply, hv], ?_⟩
      rcases hodd with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
  have hSP : ∀ {L : PromiseFamily Sym}, L ∈ Class1SP Sym → coFamily L ∈ Class1SP Sym := by
    rintro L ⟨F, hF, hL⟩
    have h1 := constIntFamily_mem_OneGap (Sym := Sym) 1
    have hsub : subFamily (fun _ _ ↦ some (1 : ℤ)) F ∈ OneGap Sym := by
      rw [oneGap_eq_sub_oneSharp] at h1 hF ⊢
      rcases h1 with ⟨A1, hA1, A2, hA2, hAeq⟩
      rcases hF with ⟨F1, hF1, F2, hF2, rfl⟩
      have hadd := (lemma_3_5_closure_onesharp_add_mul (Sym := Sym)).1
      refine ⟨addFamily A1 F2, hadd _ hA1 _ hF2, addFamily A2 F1, hadd _ hA2 _ hF1, ?_⟩
      rw [hAeq]
      funext n x
      simp only [subFamily_apply, addFamily_apply, binOpFamily_apply]
      cases A1 n x <;> cases A2 n x <;> cases F1 n x <;> cases F2 n x <;>
        first | rfl | (simp only [Option.some.injEq]; ring)
    refine ⟨_, hsub, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · simp [subFamily_apply, binOpFamily_apply, (hL n).2 x hx]
    · simp [subFamily_apply, binOpFamily_apply, (hL n).1 x hx]
  constructor
  · ext L; exact ⟨fun h ↦ hPar h, fun h ↦ by simpa [mem_coClass_iff] using hPar h⟩
  · ext L; exact ⟨fun h ↦ hSP h, fun h ↦ by simpa [mem_coClass_iff] using hSP h⟩

/-- `co-1U ⊆ 1SP`. -/
lemma coClass_Class1U_subset_Class1SP {Sym : Type*} :
    coClass (Class1U Sym) ⊆ Class1SP Sym := by
  intro L hL
  have hsp : coFamily L ∈ Class1SP Sym := Class1U_subset_Class1SP hL
  rw [lemma_4_1_parity_complement.2]
  exact hsp

/-- `1SP ⊆ 1C_=`. -/
lemma Class1SP_subset_Class1CEqual {Sym : Type*} : Class1SP Sym ⊆ Class1CEqual Sym := by
  intro L hL
  have h1 : coFamily L ∈ Class1SP Sym := by
    have hsp := (lemma_4_1_parity_complement (Sym := Sym)).2
    rw [hsp] at hL
    exact hL
  have h2 := Class1SP_subset_coClass_Class1CEqual h1
  simpa [mem_coClass_iff] using h2

/-- **Lemma 4.2 (`counting-nfa-2023-web-posting-ver01.tex:877`)**: `1C_=` is closed under
intersection and `co-1C_=` is closed under union. -/
theorem lemma_4_2_cequal_closure {Sym : Type*} :
    (∀ L ∈ Class1CEqual Sym, ∀ K ∈ Class1CEqual Sym, interFamily L K ∈ Class1CEqual Sym) ∧
    (∀ L ∈ coClass (Class1CEqual Sym), ∀ K ∈ coClass (Class1CEqual Sym),
      unionFamily L K ∈ coClass (Class1CEqual Sym)) := by
  have hinter : ∀ L ∈ Class1CEqual Sym, ∀ K ∈ Class1CEqual Sym,
      interFamily L K ∈ Class1CEqual Sym := by
    intro L hL K hK
    rw [mem_Class1CEqual_iff_oneNFA] at hL hK ⊢
    rcases hL with ⟨p, M, hscM, hM⟩
    rcases hK with ⟨q, N, hscN, hN⟩
    refine ⟨Polynomial.C 1 + Polynomial.C 2 * (p * p) + Polynomial.C 2 * (q * q),
      fun n ↦ (M n).gapSquare.sum (N n).gapSquare, ?_, ?_⟩
    · intro n
      rw [OneNFA.sc_sum, OneNFA.sc_gapSquare, OneNFA.sc_gapSquare]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 : (M n).sc ^ 2 ≤ p.eval n * p.eval n := by
        rw [sq]; exact Nat.mul_le_mul (hscM n) (hscM n)
      have h2 : (N n).sc ^ 2 ≤ q.eval n * q.eval n := by
        rw [sq]; exact Nat.mul_le_mul (hscN n) (hscN n)
      omega
    · intro n
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [OneNFA.gap_sum, OneNFA.gap_gapSquare, OneNFA.gap_gapSquare,
          (hM n).1 x hx.1, (hN n).1 x hx.2]
        norm_num
      · rw [OneNFA.gap_sum, OneNFA.gap_gapSquare, OneNFA.gap_gapSquare]
        rcases hx with hLx | hKx
        · have hm := sq_pos_of_ne_zero ((hM n).2 x hLx)
          have hn : 0 ≤ ((N n).gap x) ^ 2 := sq_nonneg _
          omega
        · have hn := sq_pos_of_ne_zero ((hN n).2 x hKx)
          have hm : 0 ≤ ((M n).gap x) ^ 2 := sq_nonneg _
          omega
  refine ⟨hinter, fun L hL K hK ↦ ?_⟩
  change coFamily (unionFamily L K) ∈ Class1CEqual Sym
  rw [coFamily_unionFamily]
  exact hinter _ hL _ hK

/-! ### 3. Proposition 4.3 (`1U ⊊ 1SP`), Corollary 4.5, and `L_sp` Formalization Note -/

/-- **Proposition 4.3 (`counting-nfa-2023-web-posting-ver01.tex:903`)**: `1U ⊊ 1SP`. -/
theorem proposition_4_3_oneu_vs_onesp :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], Class1U Sym ⊆ Class1SP Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), Class1U Sym ≠ Class1SP Sym) := by
  refine ⟨fun Sym _ _ ↦ Class1U_subset_Class1SP, ?_⟩
  rcases theorem_4_4_separate_co_oneu with ⟨Sym, hF, hN, hnot⟩
  refine ⟨Sym, hF, hN, fun heq ↦ hnot ?_⟩
  calc coClass (Class1U Sym) ⊆ Class1SP Sym := coClass_Class1U_subset_Class1SP
    _ = Class1U Sym := heq.symm
    _ ⊆ Class1N Sym := Class1U_subset_Class1N

/-- **Corollary 4.5 (`counting-nfa-2023-web-posting-ver01.tex:960`)**: `1SP ⊈ 1N`. -/
theorem corollary_4_5_1N_vs_1SP :
    ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), ¬ (Class1SP Sym ⊆ Class1N Sym) := by
  rcases theorem_4_4_separate_co_oneu with ⟨Sym, hF, hN, hnot⟩
  exact ⟨Sym, hF, hN, fun hsub ↦ hnot (coClass_Class1U_subset_Class1SP.trans hsub)⟩

/-- The promise family `L_sp` defined in the proof of Proposition 4.3 (lines 912–914):
yes-instances are `x # y` with `#_0(x) = #_0(y) + 1`, no-instances have `#_0(x) = #_0(y)`. -/
def lspFamily : PromiseFamily (Fin 3) := fun _ ↦
  { yes := { w | ∃ x y : List (Fin 3), 2 ∉ x ∧ 2 ∉ y ∧ w = x ++ [2] ++ y ∧
        x.count 0 = y.count 0 + 1 }
    no := { w | ∃ x y : List (Fin 3), 2 ∉ x ∧ 2 ∉ y ∧ w = x ++ [2] ++ y ∧
        x.count 0 = y.count 0 }
    disjoint := by
      rw [Set.disjoint_left]
      rintro w ⟨x₁, y₁, hx1, hy1, hw1, hc1⟩ ⟨x₂, y₂, hx2, hy2, hw2, hc2⟩
      have hlen : x₁.length = x₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (x₁ ++ (2 :: y₁))[x₁.length]? = some (2 : Fin 3) := by simp
          have h2 : (x₂ ++ (2 :: y₂))[x₁.length]? = some (x₂[x₁.length]'hlt) := by
            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
          simp only [List.append_assoc, List.singleton_append] at hw1 hw2
          rw [hw1.symm.trans hw2, h2] at h1
          exact hx2 (Option.some.inj h1 ▸ List.getElem_mem hlt)
        · have h1 : (x₂ ++ (2 :: y₂))[x₂.length]? = some (2 : Fin 3) := by simp
          have h2 : (x₁ ++ (2 :: y₁))[x₂.length]? = some (x₁[x₂.length]'hgt) := by
            rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
          simp only [List.append_assoc, List.singleton_append] at hw1 hw2
          rw [hw2.symm.trans hw1, h2] at h1
          exact hx1 (Option.some.inj h1 ▸ List.getElem_mem hgt)
      simp only [List.append_assoc, List.singleton_append] at hw1 hw2
      have hp := List.append_inj (hw1.symm.trans hw2) hlen
      have hx := hp.1
      have hy := (List.cons.inj hp.2).2
      subst hx hy
      omega }

/-- Formalization-note witness for Proposition 4.3 (lines 912–925): `lspFamily` is actually solved
by a constant-size (6-state) 1dfa tracking `#_0(x) + #_0(y) mod 2`, hence lies in `1D ⊆ 1U`. -/
theorem lspFamily_mem_Class1D : lspFamily ∈ Class1D (Fin 3) := by
  let Q := Bool ⊕ Bool ⊕ Bool
  -- Sum.inl b : phase 1 (before #), parity of #_0(x) is b
  -- Sum.inr (Sum.inl b) : phase 2 (after #), parity of #_0(x) + #_0(y) is b
  -- Sum.inr (Sum.inr b) : halting (true = acc, false = rej)
  let deltaS : Q → Endmarked (Fin 3) → Finset Q := fun s a ↦
    match s with
    | Sum.inr (Sum.inr _) => ∅
    | Sum.inl b =>
      match a with
      | .left => {Sum.inl b}
      | .sym (0 : Fin 3) => {Sum.inl (!b)}
      | .sym (1 : Fin 3) => {Sum.inl b}
      | .sym (2 : Fin 3) => {Sum.inr (Sum.inl b)}
      | .right => {Sum.inr (Sum.inr false)}
    | Sum.inr (Sum.inl b) =>
      match a with
      | .sym (0 : Fin 3) => {Sum.inr (Sum.inl (!b))}
      | .sym (1 : Fin 3) => {Sum.inr (Sum.inl b)}
      | .right => {Sum.inr (Sum.inr b)}
      | _ => {Sum.inr (Sum.inr false)}
  let M : OneNFA (Fin 3) :=
    OneNFA.ofFintype (Sum.inl false) {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)}
      (by simp) deltaS
  have hdet : M.IsOneDFA := by
    intro q hqa hqr a
    refine OneNFA.card_delta_ofFintype_eq (Sum.inl false)
      {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} _ deltaS 1 ?_ q hqa hqr a
    intro s hsa hsr a'
    rcases s with b | (b | b)
    · cases a' with
      | left => simp [deltaS]
      | right => simp [deltaS]
      | sym c => fin_cases c <;> simp [deltaS]
    · cases a' with
      | left => simp [deltaS]
      | right => simp [deltaS]
      | sym c => fin_cases c <;> simp [deltaS]
    · cases b
      · exact absurd rfl (Finset.mem_singleton.not.mp hsr)
      · exact absurd rfl (Finset.mem_singleton.not.mp hsa)
  have hph2 : ∀ (y : List (Fin 3)), (2 : Fin 3) ∉ y → ∀ (b target : Bool),
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        {Sum.inr (Sum.inr target)} (Sum.inr (Sum.inl b)) (y.map Endmarked.sym ++ [.right]) =
      if (if Odd (y.count 0) then !b else b) = target then 1 else 0 := by
    intro y
    induction y with
    | nil =>
      intro _ b target
      have hnh1 : (Sum.inr (Sum.inl b) : Q) ∉ ({Sum.inr (Sum.inr true)} : Finset Q) := by simp
      have hnh2 : (Sum.inr (Sum.inl b) : Q) ∉ ({Sum.inr (Sum.inr false)} : Finset Q) := by simp
      simp only [List.map_nil, List.nil_append, List.count_nil, Nat.not_odd_zero, ↓reduceIte]
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS (Sum.inr (Sum.inl b)) .right = {Sum.inr (Sum.inr b)} := rfl
      rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
      cases b <;> cases target <;> simp
    | cons c cs ih =>
      intro h2 b target
      have hc2 : c ≠ 2 := fun h ↦ h2 (by simp [h])
      have hcs2 : (2 : Fin 3) ∉ cs := fun h ↦ h2 (by simp [h])
      have hnh1 : (Sum.inr (Sum.inl b) : Q) ∉ ({Sum.inr (Sum.inr true)} : Finset Q) := by simp
      have hnh2 : (Sum.inr (Sum.inl b) : Q) ∉ ({Sum.inr (Sum.inr false)} : Finset Q) := by simp
      simp only [List.map_cons, List.cons_append]
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      rcases c with ⟨cv, hcv⟩
      match cv, hcv with
      | 0, hcv' =>
        have h0 : (⟨0, hcv'⟩ : Fin 3) = 0 := rfl
        rw [h0]
        have hds : deltaS (Sum.inr (Sum.inl b)) (.sym 0) = {Sum.inr (Sum.inl (!b))} := rfl
        rw [hds, Finset.sum_singleton, ih hcs2 (!b) target]
        have hcnt : ((0 : Fin 3) :: cs).count 0 = cs.count 0 + 1 := by simp
        simp only [hcnt, Nat.odd_add_one]
        by_cases ho : Odd (cs.count 0) <;> simp [ho]
      | 1, hcv' =>
        have h1 : (⟨1, hcv'⟩ : Fin 3) = 1 := rfl
        rw [h1]
        have hds : deltaS (Sum.inr (Sum.inl b)) (.sym 1) = {Sum.inr (Sum.inl b)} := rfl
        rw [hds, Finset.sum_singleton, ih hcs2 b target]
        have hcnt : ((1 : Fin 3) :: cs).count 0 = cs.count 0 := by simp
        simp only [hcnt]
      | 2, _ => exact absurd rfl hc2
  have hph1 : ∀ (x : List (Fin 3)), (2 : Fin 3) ∉ x → ∀ (b : Bool) (rest : List (Endmarked (Fin 3)))
      (targ : Finset Q),
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        targ (Sum.inl b) (x.map Endmarked.sym ++ rest) =
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        targ (Sum.inl (if Odd (x.count 0) then !b else b)) rest := by
    intro x
    induction x with
    | nil => intro _ b rest targ; simp
    | cons c cs ih =>
      intro h2 b rest targ
      have hc2 : c ≠ 2 := fun h ↦ h2 (by simp [h])
      have hcs2 : (2 : Fin 3) ∉ cs := fun h ↦ h2 (by simp [h])
      have hnh1 : (Sum.inl b : Q) ∉ ({Sum.inr (Sum.inr true)} : Finset Q) := by simp
      have hnh2 : (Sum.inl b : Q) ∉ ({Sum.inr (Sum.inr false)} : Finset Q) := by simp
      simp only [List.map_cons, List.cons_append]
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      rcases c with ⟨cv, hcv⟩
      match cv, hcv with
      | 0, hcv' =>
        have h0 : (⟨0, hcv'⟩ : Fin 3) = 0 := rfl
        rw [h0]
        have hds : deltaS (Sum.inl b) (.sym 0) = {Sum.inl (!b)} := rfl
        rw [hds, Finset.sum_singleton, ih hcs2 (!b) rest targ]
        have hcnt : ((0 : Fin 3) :: cs).count 0 = cs.count 0 + 1 := by simp
        simp only [hcnt, Nat.odd_add_one]
        by_cases ho : Odd (cs.count 0) <;> simp [ho]
      | 1, hcv' =>
        have h1 : (⟨1, hcv'⟩ : Fin 3) = 1 := rfl
        rw [h1]
        have hds : deltaS (Sum.inl b) (.sym 1) = {Sum.inl b} := rfl
        rw [hds, Finset.sum_singleton, ih hcs2 b rest targ]
        have hcnt : ((1 : Fin 3) :: cs).count 0 = cs.count 0 := by simp
        simp only [hcnt]
      | 2, _ => exact absurd rfl hc2
  have hrun : ∀ (x y : List (Fin 3)), (2 : Fin 3) ∉ x → (2 : Fin 3) ∉ y → ∀ target : Bool,
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        {Sum.inr (Sum.inr target)} (Sum.inl false) (endmarked (x ++ [2] ++ y)) =
      if (decide (Odd (x.count 0 + y.count 0)) = target) then 1 else 0 := by
    intro x y hx hy target
    have hend : endmarked (x ++ [2] ++ y) =
        Endmarked.left ::
          (x.map Endmarked.sym ++ (Endmarked.sym 2 :: (y.map Endmarked.sym ++ [.right]))) := by
      simp [endmarked_eq_cons, List.map_append, List.append_assoc]
    rw [hend]
    have hnh1 : (Sum.inl false : Q) ∉ ({Sum.inr (Sum.inr true)} : Finset Q) := by simp
    have hnh2 : (Sum.inl false : Q) ∉ ({Sum.inr (Sum.inr false)} : Finset Q) := by simp
    rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
    have hds1 : deltaS (Sum.inl false) .left = {Sum.inl false} := rfl
    rw [hds1, Finset.sum_singleton, hph1 x hx false]
    have hnh1' : (Sum.inl (if Odd (x.count 0) then !false else false) : Q) ∉
        ({Sum.inr (Sum.inr true)} : Finset Q) := by simp
    have hnh2' : (Sum.inl (if Odd (x.count 0) then !false else false) : Q) ∉
        ({Sum.inr (Sum.inr false)} : Finset Q) := by simp
    rw [nfaCountFrom_cons_of_not_halt hnh1' hnh2']
    have hds2 : deltaS (Sum.inl (if Odd (x.count 0) then !false else false)) (.sym 2) =
        {Sum.inr (Sum.inl (if Odd (x.count 0) then !false else false))} := rfl
    rw [hds2, Finset.sum_singleton, hph2 y hy _ target]
    have hodd : decide (Odd (x.count 0 + y.count 0)) =
        (if Odd (y.count 0) then !(if Odd (x.count 0) then !false else false)
         else (if Odd (x.count 0) then !false else false)) := by
      simp only [Nat.odd_add, ← Nat.not_odd_iff_even]
      by_cases h1 : Odd (x.count 0) <;> by_cases h2 : Odd (y.count 0) <;> simp [h1, h2]
    rw [hodd]
  refine ⟨Polynomial.C 6, fun _ ↦ M, fun _ ↦ by
      simp [M, Q, OneNFA.sc_ofFintype, Fintype.card_sum, Fintype.card_bool],
    fun _ ↦ ⟨hdet, ?_, ?_⟩⟩
  · rintro w ⟨x, y, hx, hy, rfl, hcnt⟩
    rw [OneNFA.acceptCount_ofFintype, hrun x y hx hy true, hcnt]
    have ho : Odd (y.count 0 + 1 + y.count 0) := ⟨y.count 0, by ring⟩
    simp [ho]
  · rintro w ⟨x, y, hx, hy, rfl, hcnt⟩
    rw [OneNFA.rejectCount_ofFintype, hrun x y hx hy false, hcnt]
    have hev : ¬ Odd (y.count 0 + y.count 0) := by
      rw [Nat.not_odd_iff_even]; exact ⟨y.count 0, by ring⟩
    simp [hev]

/-! ### 4. Elementary Gaussian Elimination over `ℚ` and Lemma 4.10 -/

/-- Elementary finite-dimensional spanning subset lemma over `ℚ`: every finite set `F` of vectors
in `Fin d → ℚ` contains a subset `S ⊆ F` of size `≤ d` whose `ℚ`-linear span contains `v '' F`. -/
lemma exists_span_subset_le_card {α : Type*} {d : ℕ}
    (F : Finset α) (v : α → Fin d → ℚ) :
    ∃ S ⊆ F, S.card ≤ d ∧
      ∀ x ∈ F, ∃ c : α → ℚ, ∀ r : Fin d, v x r = ∑ w ∈ S, c w * v w r := by
  classical
  induction d generalizing F with
  | zero =>
    refine ⟨∅, Finset.empty_subset F, le_refl 0, fun x _ ↦ ⟨fun _ ↦ 0, fun r ↦ Fin.elim0 r⟩⟩
  | succ d ih =>
    by_cases hall : ∀ x ∈ F, v x (Fin.last d) = 0
    · rcases ih F (fun x r ↦ v x r.castSucc) with ⟨S, hSF, hcard, hspan⟩
      refine ⟨S, hSF, hcard.trans (Nat.le_succ d), fun x hx ↦ ?_⟩
      rcases hspan x hx with ⟨c, hc⟩
      refine ⟨c, fun r ↦ ?_⟩
      refine Fin.lastCases ?_ (fun r0 ↦ hc r0) r
      rw [hall x hx]
      exact (Finset.sum_eq_zero fun w hw ↦ by rw [hall w (hSF hw), mul_zero]).symm
    · push Not at hall
      rcases hall with ⟨w₀, hw₀, hnz⟩
      let t : ℚ := v w₀ (Fin.last d)
      let v' : α → Fin d → ℚ := fun x r ↦
        v x r.castSucc - (v x (Fin.last d) / t) * v w₀ r.castSucc
      rcases ih (F.erase w₀) v' with ⟨S', hS'F, hcard', hspan'⟩
      have hw₀_not : w₀ ∉ S' := fun h ↦ (Finset.mem_erase.mp (hS'F h)).1 rfl
      refine ⟨insert w₀ S', Finset.insert_subset_iff.mpr ⟨hw₀,
        hS'F.trans (Finset.erase_subset _ _)⟩,
        ?_, fun x hx ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hw₀_not]; omega
      · by_cases hxw : x = w₀
        · subst hxw
          refine ⟨fun w ↦ if w = x then 1 else 0, fun r ↦ ?_⟩
          rw [Finset.sum_eq_single x]
          · simp
          · intro w _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_insert_self _ _) h
        · have hx' : x ∈ F.erase w₀ := Finset.mem_erase.mpr ⟨hxw, hx⟩
          rcases hspan' x hx' with ⟨c', hc'⟩
          let c0 : ℚ := v x (Fin.last d) / t - ∑ w ∈ S', c' w * (v w (Fin.last d) / t)
          refine ⟨fun w ↦ if w = w₀ then c0 else c' w, fun r ↦ ?_⟩
          rw [Finset.sum_insert hw₀_not]
          simp only [↓reduceIte]
          have hsum_eq : ∑ w ∈ S', (if w = w₀ then c0 else c' w) * v w r =
              ∑ w ∈ S', c' w * v w r :=
            Finset.sum_congr rfl fun w hw ↦ by
              have hne : w ≠ w₀ := fun he ↦ hw₀_not (he ▸ hw)
              simp [hne]
          rw [hsum_eq]
          refine Fin.lastCases ?_ (fun r0 ↦ ?_) r
          · simp only [c0, t]
            rw [sub_mul, Finset.sum_mul]
            have hcancel : ∀ w ∈ S', c' w * (v w (Fin.last d) / v w₀ (Fin.last d)) *
                v w₀ (Fin.last d) = c' w * v w (Fin.last d) := fun w _ ↦ by
              field_simp [hnz]
            rw [Finset.sum_congr rfl hcancel]
            have h1 : v x (Fin.last d) / v w₀ (Fin.last d) * v w₀ (Fin.last d) =
                v x (Fin.last d) := div_mul_cancel₀ _ hnz
            linarith
          · have hr0 := hc' r0
            simp only [v', mul_sub, Finset.sum_sub_distrib] at hr0
            have hsum2 : ∑ w ∈ S', c' w * (v w (Fin.last d) / t * v w₀ r0.castSucc) =
                (∑ w ∈ S', c' w * (v w (Fin.last d) / t)) * v w₀ r0.castSucc := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun w _ ↦ by ring
            rw [hsum2] at hr0
            simp only [c0]
            linarith

/-- **Lemma 4.10 (`counting-nfa-2023-web-posting-ver01.tex:1028`) — Counterexample to literal
unguarded statement**: omitting the promise hypothesis `x ++ y ∈ (L n).yes ∪ (L n).no` makes the
literal statement false even for a 1-state zero-gap family `L ∈ 1C_=` with `no = ∅`. -/
theorem lemma_4_10_property_1cequal_counterexample :
    ∃ L : PromiseFamily Bool, L ∈ Class1CEqual Bool ∧
      ∀ p : Polynomial ℕ, ∃ (n m l : ℕ) (_ : l ≤ m - 1) (z : List Bool),
        z.length = l ∧
        ∀ S : Finset (List Bool),
          (∀ w ∈ S, w.length = m - l ∧ w ++ z ∈ (L n).yes) →
          S.card ≤ p.eval n →
          ∃ y : List Bool, y.length = l ∧
            (∀ w ∈ S, w ++ y ∈ (L n).yes) ∧
            ∃ x : List Bool, x.length = m - l ∧ x ++ z ∈ (L n).yes ∧ x ++ y ∉ (L n).yes := by
  let L : PromiseFamily Bool := fun _ ↦
    { yes := { w | ∃ u v : List Bool, w = u ++ v ∧ u.length = v.length ∧
          (v = List.replicate v.length false ∨ u ≠ v) }
      no := ∅
      disjoint := Set.disjoint_empty _ }
  have hmem : L ∈ Class1CEqual Bool :=
    ⟨fun _ _ ↦ some 0, constIntFamily_mem_OneGap 0, fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ h ↦ h.elim⟩⟩
  refine ⟨L, hmem, fun p ↦ ?_⟩
  let l := p.eval 0 + 2
  let m := 2 * l
  let z := List.replicate l false
  refine ⟨0, m, l, by omega, z, List.length_replicate, fun S hS hScard ↦ ?_⟩
  -- Count strings of length l over Bool: 2^l > p.eval 0 + 1
  let allL : Finset (List Bool) :=
    (Finset.univ : Finset (Fin l → Bool)).image (fun f ↦ List.ofFn f)
  have hallL_len : ∀ u ∈ allL, u.length = l := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨f, _, rfl⟩
    simp only [List.length_ofFn]
  have hallL_card : allL.card = 2 ^ l := by
    rw [Finset.card_image_of_injective _ (fun f g h ↦ by
      funext i
      have := congrArg (fun w : List Bool ↦ w[i.val]?) h
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at this
      exact this), Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : p.eval 0 + 1 < 2 ^ l := by
    have hlt : l < 2 ^ l := Nat.lt_two_pow_self
    omega
  have hsub_lt : (insert z S).card < allL.card := by
    calc (insert z S).card ≤ S.card + 1 := Finset.card_insert_le z S
      _ ≤ p.eval 0 + 1 := by omega
      _ < 2 ^ l := hpow
      _ = allL.card := hallL_card.symm
  obtain ⟨y, hy_mem, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub_lt
  have hy_len : y.length = l := hallL_len y hy_mem
  have hy_ne_z : y ≠ z := fun h ↦ hy_not (by simp [h])
  have hy_not_S : y ∉ S := fun h ↦ hy_not (Finset.mem_insert_of_mem h)
  refine ⟨y, hy_len, fun w hw ↦ ?_, y, by omega, ?_, ?_⟩
  · have hw_len : w.length = l := by have := (hS w hw).1; omega
    refine ⟨w, y, rfl, by rw [hw_len, hy_len], Or.inr (fun heq ↦ hy_not_S (heq ▸ hw))⟩
  · refine ⟨y, z, rfl, by rw [hy_len, List.length_replicate], Or.inl (by simp [z])⟩
  · rintro ⟨u, v, huv, hlen, hcond⟩
    have hu_len : u.length = y.length := by
      have htot := congrArg List.length huv
      simp only [List.length_append] at htot
      omega
    have hp := List.append_inj huv hu_len.symm
    have hu : u = y := hp.1.symm
    have hv : v = y := hp.2.symm
    subst hu hv
    rcases hcond with hrep | hne
    · exact hy_ne_z (by simpa [z, hy_len] using hrep)
    · exact hne rfl

/-- **Lemma 4.10 (`counting-nfa-2023-web-posting-ver01.tex:1028`) — Sharp repaired statement**:
for every `L ∈ 1C_=` over `[Finite Σ]`, there is a polynomial `p` such that for all `n, m, l` with
`l ≤ m` and `z : List Σ`, there is a subset `S ⊆ A = { x ∈ Σ^{m-l} | x ++ z ∈ L_n^(+) }` of size
`|S| ≤ p(n)` such that for any `y : List Σ` with `∀ w ∈ S, w ++ y ∈ L_n^(+)`, we have
`∀ x ∈ A, x ++ y ∉ L_n^(-)` (and hence `x ++ y ∈ L_n^(+)` whenever `x ++ y` is promised). -/
theorem lemma_4_10_property_1cequal_repaired {Sym : Type*} [Finite Sym]
    {L : PromiseFamily Sym} (hL : L ∈ Class1CEqual Sym) :
    ∃ p : Polynomial ℕ, ∀ (n m l : ℕ) (_ : l ≤ m) (z : List Sym),
      let A : Set (List Sym) := { x | x.length = m - l ∧ x ++ z ∈ (L n).yes }
      ∃ S : Finset (List Sym), (↑S : Set (List Sym)) ⊆ A ∧ S.card ≤ p.eval n ∧
        ∀ y : List Sym, (∀ w ∈ S, w ++ y ∈ (L n).yes) →
          (∀ x ∈ A, x ++ y ∉ (L n).no) ∧
          ((∀ x ∈ A, x ++ y ∈ (L n).yes ∪ (L n).no) → ∀ x ∈ A, x ++ y ∈ (L n).yes) := by
  classical
  have : Fintype Sym := (nonempty_fintype Sym).some
  rw [mem_Class1CEqual_iff_oneNFA] at hL
  rcases hL with ⟨p, M, hsc, hM⟩
  refine ⟨p, fun n m l _ z ↦ ?_⟩
  let Aset : Set (List Sym) := { x | x.length = m - l ∧ x ++ z ∈ (L n).yes }
  let allML : Finset (List Sym) :=
    (Finset.univ : Finset (Fin (m - l) → Sym)).image (fun f ↦ List.ofFn f)
  let Afin : Finset (List Sym) := allML.filter fun x ↦ x ++ z ∈ (L n).yes
  have hAfin_mem : ∀ x : List Sym, x ∈ Afin ↔ x ∈ Aset := by
    intro x
    simp only [Afin, Finset.mem_filter, allML, Finset.mem_image, Finset.mem_univ, true_and,
      Aset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨f, rfl⟩, hx⟩; exact ⟨by simp, hx⟩
    · rintro ⟨hlen, hx⟩
      refine ⟨⟨fun i ↦ x[i.val]'(by omega), ?_⟩, hx⟩
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp
  rcases exists_span_subset_le_card Afin (fun x r ↦ ((M n).prefixVec x r : ℚ)) with
    ⟨S, hSA, hScard, hspan⟩
  refine ⟨S, fun x hx ↦ (hAfin_mem x).mp (hSA hx),
    hScard.trans (OneNFA.sc_eq_numStates (M n) ▸ hsc n), fun y hy ↦ ?_⟩
  have hzero : ∀ x ∈ Aset, (M n).gap (x ++ y) = 0 := by
    intro x hx
    rcases hspan x ((hAfin_mem x).mpr hx) with ⟨c, hc⟩
    have hq : ((M n).gap (x ++ y) : ℚ) = 0 := by
      rw [(M n).gap_append_eq_dot x y]
      push_cast
      have h1 : ∀ r : Fin (M n).numStates,
          ((M n).prefixVec x r : ℚ) * ((M n).suffixVec r y : ℚ) =
          (∑ w ∈ S, c w * ((M n).prefixVec w r : ℚ)) * ((M n).suffixVec r y : ℚ) := fun r ↦ by
        rw [hc r]
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hmul : ∑ r : Fin (M n).numStates,
          c w * ((M n).prefixVec w r : ℚ) * ((M n).suffixVec r y : ℚ) =
          c w * ∑ r : Fin (M n).numStates,
            ((M n).prefixVec w r : ℚ) * ((M n).suffixVec r y : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hmul]
      have hwy : ((M n).gap (w ++ y) : ℚ) = 0 := by
        exact_mod_cast (hM n).1 (w ++ y) (hy w hw)
      rw [(M n).gap_append_eq_dot w y] at hwy
      push_cast at hwy
      rw [hwy, mul_zero]
    exact_mod_cast hq
  have hnotno : ∀ x ∈ Aset, x ++ y ∉ (L n).no := fun x hx hno ↦
    (hM n).2 (x ++ y) hno (hzero x hx)
  refine ⟨hnotno, fun hprom x hx ↦ ?_⟩
  rcases hprom x hx with hyes | hno
  · exact hyes
  · exact absurd hno (hnotno x hx)

/-! ### 5. Theorem 4.6, Corollary 4.7, Proposition 4.8, and Proposition 4.9 -/

/-- Bit-string inequality promise family `L_NEQ` over `Fin 3`:
yes-instances are `u # v` with `u ≠ v`, no-instances are `u # u`. -/
def neqFamily : PromiseFamily (Fin 3) := fun n ↦
  { yes := { w | ∃ a b : Finset (Fin n), w = subsetToBits a ++ [2] ++ subsetToBits b ∧ a ≠ b }
    no := { w | ∃ a : Finset (Fin n), w = subsetToBits a ++ [2] ++ subsetToBits a }
    disjoint := by
      rw [Set.disjoint_left]
      rintro w ⟨a₁, b₁, hw1, hne⟩ ⟨a₂, hw2⟩
      have hlen : (subsetToBits a₁).length = (subsetToBits a₂).length := by
        rw [length_subsetToBits, length_subsetToBits]
      have h := hw1.symm.trans hw2
      rw [List.append_assoc, List.append_assoc] at h
      have hp := List.append_inj h hlen
      have ha : a₁ = a₂ := by
        ext i
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) hp.1
        have hi1 : i.val < (subsetToBits a₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits a₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ a₁ <;> by_cases h2 : i ∈ a₂ <;> simp_all
      have hb : b₁ = a₂ := by
        ext i
        have h2eq : subsetToBits b₁ = subsetToBits a₂ := by
          simpa using (List.cons.inj hp.2).2
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) h2eq
        have hi1 : i.val < (subsetToBits b₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits a₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ b₁ <;> by_cases h2 : i ∈ a₂ <;> simp_all
      exact hne (ha.trans hb.symm) }

private inductive NEQState (n : ℕ) where
  | init
  | leftScan (pos : Fin n) (guess : Fin n) (bit : Bool)
  | waitHash (guess : Fin n) (bit : Bool)
  | rightScan (pos : Fin n) (guess : Fin n) (bit : Bool)
  | acc
  deriving DecidableEq

private def neqStateEquiv (n : ℕ) :
    NEQState n ≃
      Unit ⊕ (Fin n × Fin n × Bool) ⊕ (Fin n × Bool) ⊕ (Fin n × Fin n × Bool) ⊕ Unit where
  toFun := fun
    | .init => Sum.inl ()
    | .leftScan p g b => Sum.inr (Sum.inl (p, g, b))
    | .waitHash g b => Sum.inr (Sum.inr (Sum.inl (g, b)))
    | .rightScan p g b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, g, b))))
    | .acc => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun := fun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl (p, g, b)) => .leftScan p g b
    | Sum.inr (Sum.inr (Sum.inl (g, b))) => .waitHash g b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, g, b)))) => .rightScan p g b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .acc
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | _) <;> rfl

private instance instFintypeNEQState (n : ℕ) : Fintype (NEQState n) :=
  Fintype.ofEquiv _ (neqStateEquiv n).symm

private noncomputable def neqNFA (n : ℕ) : OneNFA (Fin 3) :=
  let deltaS : NEQState n → Endmarked (Fin 3) → Finset (NEQState n) := fun s a ↦
    match s with
    | .acc => ∅
    | .init =>
      match a with
      | .left =>
        if h : 0 < n then
          (Finset.univ : Finset (Fin n × Bool)).image fun p ↦ .leftScan ⟨0, h⟩ p.1 p.2
        else ∅
      | _ => ∅
    | .leftScan pos g bit =>
      let ok : Bool :=
        match a with
        | .sym (0 : Fin 3) => if pos = g then !bit else true
        | .sym (1 : Fin 3) => if pos = g then bit else true
        | _ => false
      if ok then
        if h : pos.val + 1 < n then {.leftScan ⟨pos.val + 1, h⟩ g bit}
        else {.waitHash g bit}
      else ∅
    | .waitHash g bit =>
      match a with
      | .sym (2 : Fin 3) => if h : 0 < n then {.rightScan ⟨0, h⟩ g bit} else ∅
      | _ => ∅
    | .rightScan pos g bit =>
      let ok : Bool :=
        match a with
        | .sym (0 : Fin 3) => if pos = g then bit else true
        | .sym (1 : Fin 3) => if pos = g then !bit else true
        | _ => false
      if ok then
        if h : pos.val + 1 < n then {.rightScan ⟨pos.val + 1, h⟩ g bit}
        else {.acc}
      else ∅
  OneNFA.ofFintype NEQState.init {NEQState.acc} ∅ (Finset.disjoint_empty_right _) deltaS

private lemma neqNFA_sc (n : ℕ) : (neqNFA n).sc = 4 * n ^ 2 + 2 * n + 2 := by
  rw [neqNFA, OneNFA.sc_ofFintype, Fintype.card_congr (neqStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

private lemma neqNFA_acceptCount_pos_iff (n : ℕ) (a b : Finset (Fin n)) :
    0 < (neqNFA n).acceptCount (subsetToBits a ++ [2] ++ subsetToBits b) ↔ a ≠ b := by
  rw [neqNFA, OneNFA.acceptCount_ofFintype]
  let deltaS : NEQState n → Endmarked (Fin 3) → Finset (NEQState n) := fun s ch ↦
    match s with
    | .acc => ∅
    | .init =>
      match ch with
      | .left =>
        if h : 0 < n then
          (Finset.univ : Finset (Fin n × Bool)).image fun p ↦ .leftScan ⟨0, h⟩ p.1 p.2
        else ∅
      | _ => ∅
    | .leftScan pos g bit =>
      let ok : Bool :=
        match ch with
        | .sym (0 : Fin 3) => if pos = g then !bit else true
        | .sym (1 : Fin 3) => if pos = g then bit else true
        | _ => false
      if ok then
        if h : pos.val + 1 < n then {.leftScan ⟨pos.val + 1, h⟩ g bit}
        else {.waitHash g bit}
      else ∅
    | .waitHash g bit =>
      match ch with
      | .sym (2 : Fin 3) => if h : 0 < n then {.rightScan ⟨0, h⟩ g bit} else ∅
      | _ => ∅
    | .rightScan pos g bit =>
      let ok : Bool :=
        match ch with
        | .sym (0 : Fin 3) => if pos = g then bit else true
        | .sym (1 : Fin 3) => if pos = g then !bit else true
        | _ => false
      if ok then
        if h : pos.val + 1 < n then {.rightScan ⟨pos.val + 1, h⟩ g bit}
        else {.acc}
      else ∅
  have hright : ∀ (g : Fin n) (bit : Bool) (k : ℕ) (hk : k ≤ n) (hpos : k < n)
      (rest : List (Endmarked (Fin 3))),
      nfaCountFrom {NEQState.acc} ∅ deltaS {NEQState.acc} (.rightScan ⟨k, hpos⟩ g bit)
        (((List.finRange n).drop k).map (fun i ↦ Endmarked.sym (if i ∈ b then 1 else 0)) ++ rest) =
      if g.val < k ∨ decide (g ∈ b) = !bit then 1 else 0 := by
    intro g bit k hk
    obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨n - k, rfl⟩
    induction m generalizing k with
    | zero => intro hpos; omega
    | succ m ih =>
      intro hpos rest
      have hdrop : (List.finRange n).drop k = ⟨k, hpos⟩ :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hpos])]; simp
      rw [hdrop, List.map_cons, List.cons_append]
      have hnh : (NEQState.rightScan ⟨k, hpos⟩ g bit) ∉ ({NEQState.acc} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      by_cases hkg : (⟨k, hpos⟩ : Fin n) = g
      · subst hkg
        by_cases hgb : (⟨k, hpos⟩ : Fin n) ∈ b <;> cases bit
        · have hds : deltaS (.rightScan ⟨k, hpos⟩ ⟨k, hpos⟩ false)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b then 1 else 0)) =
              if h : k + 1 < n then {.rightScan ⟨k + 1, h⟩ ⟨k, hpos⟩ false} else {.acc} := by
            simp [deltaS, hgb]
          rw [hds]
          by_cases hlt : k + 1 < n
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [ih (k + 1) (by omega) (by omega) hlt]
            simp [hgb]
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [nfaCountFrom_of_mem_acc (Finset.mem_singleton_self _)]
            simp [hgb]
        · have hds : deltaS (.rightScan ⟨k, hpos⟩ ⟨k, hpos⟩ true)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b then 1 else 0)) = ∅ := by
            simp [deltaS, hgb]
          rw [hds, Finset.sum_empty]; simp [hgb]
        · have hds : deltaS (.rightScan ⟨k, hpos⟩ ⟨k, hpos⟩ false)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b then 1 else 0)) = ∅ := by
            simp [deltaS, hgb]
          rw [hds, Finset.sum_empty]; simp [hgb]
        · have hds : deltaS (.rightScan ⟨k, hpos⟩ ⟨k, hpos⟩ true)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b then 1 else 0)) =
              if h : k + 1 < n then {.rightScan ⟨k + 1, h⟩ ⟨k, hpos⟩ true} else {.acc} := by
            simp [deltaS, hgb]
          rw [hds]
          by_cases hlt : k + 1 < n
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [ih (k + 1) (by omega) (by omega) hlt]
            simp [hgb]
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [nfaCountFrom_of_mem_acc (Finset.mem_singleton_self _)]
            simp [hgb]
      · have hne_val : k ≠ g.val := fun h ↦ hkg (Fin.ext h)
        have hds : deltaS (.rightScan ⟨k, hpos⟩ g bit)
            (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b then 1 else 0)) =
            if h : k + 1 < n then {.rightScan ⟨k + 1, h⟩ g bit} else {.acc} := by
          by_cases hkb : (⟨k, hpos⟩ : Fin n) ∈ b <;> simp [deltaS, hkb, hkg]
        rw [hds]
        by_cases hlt : k + 1 < n
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          rw [ih (k + 1) (by omega) (by omega) hlt]
          have h1 : (g.val < k + 1) ↔ (g.val < k) := by omega
          simp [h1]
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          rw [nfaCountFrom_of_mem_acc (Finset.mem_singleton_self _)]
          have hlt_gk : g.val < k := by omega
          simp [hlt_gk]
  have hwait : ∀ (g : Fin n) (bit : Bool),
      nfaCountFrom {NEQState.acc} ∅ deltaS {NEQState.acc} (.waitHash g bit)
        (Endmarked.sym 2 :: (subsetToBits b).map Endmarked.sym ++ [.right]) =
      if decide (g ∈ b) = !bit then 1 else 0 := by
    intro g bit
    have hnh : (NEQState.waitHash g bit) ∉ ({NEQState.acc} : Finset _) := by simp
    rw [List.cons_append, nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
    have hpos : 0 < n := Fin.pos g
    have hds : deltaS (.waitHash g bit) (.sym 2) = {.rightScan ⟨0, hpos⟩ g bit} := by
      simp [deltaS, hpos]
    rw [hds, Finset.sum_singleton]
    have hsub : (subsetToBits b).map Endmarked.sym ++ [.right] =
        ((List.finRange n).drop 0).map (fun i ↦ Endmarked.sym (if i ∈ b then 1 else 0)) ++
          [.right] := by simp [subsetToBits_eq_map]
    rw [hsub, hright g bit 0 (Nat.zero_le n) hpos [.right]]
    simp
  have hleft : ∀ (g : Fin n) (bit : Bool) (k : ℕ) (hk : k ≤ n) (hpos : k < n),
      nfaCountFrom {NEQState.acc} ∅ deltaS {NEQState.acc} (.leftScan ⟨k, hpos⟩ g bit)
        (((List.finRange n).drop k).map (fun i ↦ Endmarked.sym (if i ∈ a then 1 else 0)) ++
          (Endmarked.sym 2 :: (subsetToBits b).map Endmarked.sym ++ [.right])) =
      if (g.val < k ∨ decide (g ∈ a) = bit) ∧ decide (g ∈ b) = !bit then 1 else 0 := by
    intro g bit k hk
    obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨n - k, rfl⟩
    induction m generalizing k with
    | zero => intro hpos; omega
    | succ m ih =>
      intro hpos
      have hdrop : (List.finRange n).drop k = ⟨k, hpos⟩ :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hpos])]; simp
      rw [hdrop, List.map_cons, List.cons_append]
      have hnh : (NEQState.leftScan ⟨k, hpos⟩ g bit) ∉ ({NEQState.acc} : Finset _) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      by_cases hkg : (⟨k, hpos⟩ : Fin n) = g
      · subst hkg
        by_cases hga : (⟨k, hpos⟩ : Fin n) ∈ a <;> cases bit
        · have hds : deltaS (.leftScan ⟨k, hpos⟩ ⟨k, hpos⟩ false)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a then 1 else 0)) = ∅ := by
            simp [deltaS, hga]
          rw [hds, Finset.sum_empty]; simp [hga]
        · have hds : deltaS (.leftScan ⟨k, hpos⟩ ⟨k, hpos⟩ true)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a then 1 else 0)) =
              if h : k + 1 < n then {.leftScan ⟨k + 1, h⟩ ⟨k, hpos⟩ true}
              else {.waitHash ⟨k, hpos⟩ true} := by
            simp [deltaS, hga]
          rw [hds]
          by_cases hlt : k + 1 < n
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [ih (k + 1) (by omega) (by omega) hlt]
            simp [hga]
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [List.drop_of_length_le (by rw [List.length_finRange]; omega), List.map_nil,
              List.nil_append, hwait]
            simp [hga]
        · have hds : deltaS (.leftScan ⟨k, hpos⟩ ⟨k, hpos⟩ false)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a then 1 else 0)) =
              if h : k + 1 < n then {.leftScan ⟨k + 1, h⟩ ⟨k, hpos⟩ false}
              else {.waitHash ⟨k, hpos⟩ false} := by
            simp [deltaS, hga]
          rw [hds]
          by_cases hlt : k + 1 < n
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [ih (k + 1) (by omega) (by omega) hlt]
            simp [hga]
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [List.drop_of_length_le (by rw [List.length_finRange]; omega), List.map_nil,
              List.nil_append, hwait]
            simp [hga]
        · have hds : deltaS (.leftScan ⟨k, hpos⟩ ⟨k, hpos⟩ true)
              (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a then 1 else 0)) = ∅ := by
            simp [deltaS, hga]
          rw [hds, Finset.sum_empty]; simp [hga]
      · have hne_val : k ≠ g.val := fun h ↦ hkg (Fin.ext h)
        have hds : deltaS (.leftScan ⟨k, hpos⟩ g bit)
            (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a then 1 else 0)) =
            if h : k + 1 < n then {.leftScan ⟨k + 1, h⟩ g bit} else {.waitHash g bit} := by
          by_cases hka : (⟨k, hpos⟩ : Fin n) ∈ a <;> simp [deltaS, hka, hkg]
        rw [hds]
        by_cases hlt : k + 1 < n
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          rw [ih (k + 1) (by omega) (by omega) hlt]
          have h1 : (g.val < k + 1) ↔ (g.val < k) := by omega
          simp [h1]
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          rw [List.drop_of_length_le (by rw [List.length_finRange]; omega), List.map_nil,
            List.nil_append, hwait]
          have hlt_gk : g.val < k := by omega
          simp [hlt_gk]
  have hend : endmarked (subsetToBits a ++ [2] ++ subsetToBits b) =
      Endmarked.left ::
        (((List.finRange n).drop 0).map (fun i ↦ Endmarked.sym (if i ∈ a then 1 else 0)) ++
          (Endmarked.sym 2 :: (subsetToBits b).map Endmarked.sym ++ [.right])) := by
    simp [endmarked_eq_cons, subsetToBits_eq_map, List.append_assoc]
  rw [hend]
  have hinit_nh : (NEQState.init : NEQState n) ∉ ({NEQState.acc} : Finset _) := by simp
  rw [nfaCountFrom_cons_of_not_halt hinit_nh (Finset.notMem_empty _)]
  change 0 < ∑ q' ∈ deltaS .init .left,
    nfaCountFrom {NEQState.acc} ∅ deltaS {NEQState.acc} q' _ ↔ _
  by_cases h0 : 0 < n
  · have hds : deltaS .init .left =
        (Finset.univ : Finset (Fin n × Bool)).image fun p ↦ .leftScan ⟨0, h0⟩ p.1 p.2 := by
      simp [deltaS, h0]
    rw [hds, Finset.sum_image (by
      intro x _ y _ h; exact Prod.ext (NEQState.leftScan.inj h).2.1 (NEQState.leftScan.inj h).2.2)]
    have hsum : ∑ p : Fin n × Bool,
        nfaCountFrom {NEQState.acc} ∅ deltaS {NEQState.acc} (.leftScan ⟨0, h0⟩ p.1 p.2)
          (((List.finRange n).drop 0).map (fun i ↦ Endmarked.sym (if i ∈ a then 1 else 0)) ++
            (Endmarked.sym 2 :: (subsetToBits b).map Endmarked.sym ++ [.right])) =
        ∑ p : Fin n × Bool, if decide (p.1 ∈ a) = p.2 ∧ decide (p.1 ∈ b) = !p.2 then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hleft p.1 p.2 0 (Nat.zero_le n) h0]; simp
    rw [hsum, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> omega)]
    constructor
    · rintro ⟨⟨g, bit⟩, _, hpos1⟩ heq
      subst heq
      split_ifs at hpos1 with hcond
      · cases bit <;> simp at hcond
      · omega
    · intro hne
      have hex : ∃ g : Fin n, ¬ (g ∈ a ↔ g ∈ b) := by
        by_contra hall
        push Not at hall
        exact hne (Finset.ext hall)
      rcases hex with ⟨g, hg⟩
      refine ⟨(g, decide (g ∈ a)), Finset.mem_univ _, ?_⟩
      by_cases hga : g ∈ a <;> by_cases hgb : g ∈ b <;> simp_all
  · have hn0 : n = 0 := by omega
    subst hn0
    have hds : deltaS .init .left = ∅ := by simp [deltaS]
    rw [hds, Finset.sum_empty]
    simp only [lt_self_iff_false, false_iff, not_not]
    ext i; exact Fin.elim0 i

private lemma neqFamily_mem_Class1N : neqFamily ∈ Class1N (Fin 3) := by
  rw [mem_Class1N_iff_oneNFA]
  refine ⟨Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2,
    neqNFA, ?_, ?_⟩
  · intro n
    rw [neqNFA_sc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, le_refl]
  · intro n
    refine ⟨?_, ?_⟩
    · rintro w ⟨a, b, rfl, hne⟩
      exact (neqNFA_acceptCount_pos_iff n a b).mpr hne
    · rintro w ⟨a, rfl⟩
      by_contra hnz
      exact (neqNFA_acceptCount_pos_iff n a a).mp (Nat.pos_of_ne_zero hnz) rfl

/-- Every `ℕ`-polynomial `p` satisfies `p.eval n + 1 < 2 ^ n` for some `n`. -/
lemma exists_poly_add_one_lt_two_pow (p : Polynomial ℕ) :
    ∃ n : ℕ, p.eval n + 1 < 2 ^ n := by
  have hpoly : ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ d := by
    let d := p.natDegree
    refine ⟨(Finset.range (d + 1)).sum (fun i ↦ p.coeff i), d, fun n ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (d + 1), p.coeff i * (n + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
          have hlt : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) hlt)
      _ = (∑ i ∈ Finset.range (d + 1), p.coeff i) * (n + 1) ^ d :=
          (Finset.sum_mul _ _ _).symm
  have hpow2 : ∀ (e K : ℕ), ∃ k : ℕ, K * (k + 1) ^ e + 1 < 2 ^ k := by
    intro e
    induction e with
    | zero =>
      intro K
      refine ⟨K + 2, ?_⟩
      have := Nat.lt_two_pow_self (n := K + 2)
      simp only [pow_zero, mul_one]; omega
    | succ e ih =>
      intro K
      obtain ⟨m, hm⟩ := ih (K * 4 ^ (e + 1) + 1)
      refine ⟨2 * m + 2, ?_⟩
      have hlin : 2 * m + 3 ≤ 2 ^ (m + 2) := by
        clear hm
        induction m with
        | zero => norm_num
        | succ t iht =>
          have : 2 ^ (t + 1 + 2) = 2 * 2 ^ (t + 2) := by
            rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ']
          omega
      have hpow_le : (2 * m + 3) ^ e ≤ (4 * (m + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
      have hstep : K * (2 * m + 3) ^ (e + 1) ≤ (K * 4 ^ (e + 1)) * (m + 1) ^ e * 2 ^ (m + 2) := by
        calc K * (2 * m + 3) ^ (e + 1)
            = K * (2 * m + 3) ^ e * (2 * m + 3) := by ring
          _ ≤ K * (4 * (m + 1)) ^ e * 2 ^ (m + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left K hpow_le) hlin
          _ = (K * 4 ^ e) * (m + 1) ^ e * 2 ^ (m + 2) := by rw [mul_pow]; ring
          _ ≤ (K * 4 ^ (e + 1)) * (m + 1) ^ e * 2 ^ (m + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e))))
      have hlt2 : (K * 4 ^ (e + 1) + 1) * (m + 1) ^ e * 2 ^ (m + 2) < 2 ^ m * 2 ^ (m + 2) := by
        have hm' : (K * 4 ^ (e + 1) + 1) * (m + 1) ^ e < 2 ^ m := by omega
        exact Nat.mul_lt_mul_of_pos_right hm' (pow_pos (by norm_num) _)
      have h1 : (K * 4 ^ (e + 1)) * (m + 1) ^ e * 2 ^ (m + 2) + 1 ≤
          (K * 4 ^ (e + 1) + 1) * (m + 1) ^ e * 2 ^ (m + 2) := by
        have hpos1 : 1 ≤ (m + 1) ^ e * 2 ^ (m + 2) :=
          Nat.mul_pos (pow_pos (Nat.succ_pos m) e) (pow_pos (by norm_num) _)
        nlinarith
      have h2 : 2 ^ m * 2 ^ (m + 2) = 2 ^ (2 * m + 2) := by rw [← pow_add]; congr 1; ring
      have h23 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
      rw [h23]
      omega
  rcases hpoly with ⟨C, d, hCd⟩
  obtain ⟨n, hn⟩ := hpow2 d C
  exact ⟨n, lt_of_le_of_lt (Nat.add_le_add_right (hCd n) 1) hn⟩

/-- **Theorem 4.6 (`counting-nfa-2023-web-posting-ver01.tex:975`)**:
`(1) 1N ⊊ co-1C_= ∧ co-1N ⊊ 1C_=` and `(2) 1N ⊈ 1C_=`. -/
theorem theorem_4_6_N_vs_cequal :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym],
      Class1N Sym ⊆ coClass (Class1CEqual Sym) ∧ coClass (Class1N Sym) ⊆ Class1CEqual Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      Class1N Sym ≠ coClass (Class1CEqual Sym) ∧ coClass (Class1N Sym) ≠ Class1CEqual Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), ¬ (Class1N Sym ⊆ Class1CEqual Sym)) := by
  have hnot_sub : ¬ (Class1N (Fin 3) ⊆ Class1CEqual (Fin 3)) := by
    intro hsub
    have hmem : neqFamily ∈ Class1CEqual (Fin 3) := hsub neqFamily_mem_Class1N
    rcases lemma_4_10_property_1cequal_repaired hmem with ⟨p, hp⟩
    obtain ⟨n, hn⟩ := exists_poly_add_one_lt_two_pow p
    let z := subsetToBits (∅ : Finset (Fin n))
    rcases hp n (2 * n + 1) n (by omega) z with ⟨S, hSA, hScard, hSprop⟩
    -- Pick a ∈ Finset (Fin n) with a ≠ ∅ and (subsetToBits a ++ [2]) ∉ S.
    let emb : Finset (Fin n) ↪ List (Fin 3) :=
      ⟨fun a ↦ subsetToBits a ++ [2], fun a₁ a₂ heq ↦ by
        have hlen : (subsetToBits a₁).length = (subsetToBits a₂).length := by
          rw [length_subsetToBits, length_subsetToBits]
        have hpre := (List.append_inj heq hlen).1
        ext i
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) hpre
        have hi1 : i.val < (subsetToBits a₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits a₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ a₁ <;> by_cases h2 : i ∈ a₂ <;> simp_all⟩
    let allP : Finset (List (Fin 3)) := Finset.univ.map emb
    have hallP_card : allP.card = 2 ^ n := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hlt_card : (insert (subsetToBits (∅ : Finset (Fin n)) ++ [2]) S).card < allP.card := by
      calc (insert (subsetToBits (∅ : Finset (Fin n)) ++ [2]) S).card
          ≤ S.card + 1 := Finset.card_insert_le _ _
        _ ≤ p.eval n + 1 := by omega
        _ < 2 ^ n := hn
        _ = allP.card := hallP_card.symm
    obtain ⟨w₀, hw₀_mem, hw₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    rcases Finset.mem_map.mp hw₀_mem with ⟨a, _, rfl⟩
    have ha_ne_empty : a ≠ ∅ := fun h ↦ hw₀_not (by subst h; exact Finset.mem_insert_self _ _)
    have ha_not_S : subsetToBits a ++ [2] ∉ S := fun h ↦ hw₀_not (Finset.mem_insert_of_mem h)
    have hA_a : subsetToBits a ++ [2] ∈ { x : List (Fin 3) |
        x.length = 2 * n + 1 - n ∧ x ++ z ∈ (neqFamily n).yes } :=
      ⟨by rw [List.length_append, length_subsetToBits, List.length_singleton]; omega,
        ⟨a, ∅, rfl, ha_ne_empty⟩⟩
    have hS_yes : ∀ w ∈ S, w ++ subsetToBits a ∈ (neqFamily n).yes := by
      intro w hw
      have hwA := hSA hw
      rcases hwA.2 with ⟨c, d, hcd, _⟩
      have hlen : (subsetToBits c ++ [2]).length = w.length := by
        simp only [List.length_append, length_subsetToBits, List.length_singleton, hwA.1]
        omega
      have hcd' : w ++ z = (subsetToBits c ++ [2]) ++ subsetToBits d := hcd
      have hw_eq : w = subsetToBits c ++ [2] := (List.append_inj hcd' hlen.symm).1
      refine ⟨c, a, by rw [hw_eq], fun hca ↦ ha_not_S (by rw [← hca, ← hw_eq]; exact hw)⟩
    have hnotno := (hSprop (subsetToBits a) hS_yes).1 (subsetToBits a ++ [2]) hA_a
    exact hnotno ⟨a, rfl⟩
  refine ⟨fun Sym _ _ ↦ ⟨Class1N_subset_coClass_Class1CEqual, coClass_Class1N_subset_Class1CEqual⟩,
    ?_, ⟨Fin 3, inferInstance, inferInstance, hnot_sub⟩⟩
  rcases theorem_4_4_separate_co_oneu with ⟨Sym, hF, hN, hnot⟩
  refine ⟨Sym, hF, hN, ?_, ?_⟩
  · intro heq
    apply hnot
    calc coClass (Class1U Sym) ⊆ Class1SP Sym := coClass_Class1U_subset_Class1SP
      _ ⊆ coClass (Class1CEqual Sym) := Class1SP_subset_coClass_Class1CEqual
      _ = Class1N Sym := heq.symm
  · intro heq
    apply hnot
    have heq' : Class1N Sym = coClass (Class1CEqual Sym) := by
      rw [← heq]; simp [coClass_coClass]
    calc coClass (Class1U Sym) ⊆ Class1SP Sym := coClass_Class1U_subset_Class1SP
      _ ⊆ coClass (Class1CEqual Sym) := Class1SP_subset_coClass_Class1CEqual
      _ = Class1N Sym := heq'.symm

/-- **Corollary 4.7 (`counting-nfa-2023-web-posting-ver01.tex:984`)**: `1C_=` is not closed under
complementation (`1C_= ≠ co-1C_=`). -/
theorem corollary_4_7_cequal_complement :
    ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      Class1CEqual Sym ≠ coClass (Class1CEqual Sym) := by
  rcases theorem_4_6_N_vs_cequal.2.2 with ⟨Sym, hF, hN, hnot⟩
  exact ⟨Sym, hF, hN, fun heq ↦ hnot (Class1N_subset_coClass_Class1CEqual.trans heq.symm.subset)⟩

/-- **Proposition 4.8 (`counting-nfa-2023-web-posting-ver01.tex:994`)**:
`1SP ⊊ co-1C_=` and `1SP ⊊ 1C_=`. -/
theorem proposition_4_8_onesp_vs_onecequal :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym],
      Class1SP Sym ⊆ coClass (Class1CEqual Sym) ∧ Class1SP Sym ⊆ Class1CEqual Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      Class1SP Sym ≠ coClass (Class1CEqual Sym) ∧ Class1SP Sym ≠ Class1CEqual Sym) := by
  refine ⟨fun Sym _ _ ↦ ⟨Class1SP_subset_coClass_Class1CEqual, Class1SP_subset_Class1CEqual⟩, ?_⟩
  rcases corollary_4_7_cequal_complement with ⟨Sym, hF, hN, hne⟩
  refine ⟨Sym, hF, hN, ?_, ?_⟩
  · intro heq
    apply hne
    have hco : coClass (Class1SP Sym) = Class1CEqual Sym := by
      rw [heq, coClass_coClass]
    rw [← lemma_4_1_parity_complement.2, heq] at hco
    exact hco.symm
  · intro heq
    apply hne
    have hco : coClass (Class1SP Sym) = coClass (Class1CEqual Sym) := by rw [heq]
    rw [← lemma_4_1_parity_complement.2, heq] at hco
    exact hco

/-- `1C_= ⊆ 1P` (first half of Proposition 4.9). -/
lemma Class1CEqual_subset_Class1P {Sym : Type*} : Class1CEqual Sym ⊆ Class1P Sym := by
  intro L hL
  rw [Class1P_eq_coClass_Class1P]
  change coFamily L ∈ Class1P Sym
  rw [mem_Class1CEqual_iff_oneNFA] at hL
  rw [mem_Class1P_iff_oneNFA]
  rcases hL with ⟨p, M, hsc, hM⟩
  refine ⟨p * p, fun n ↦ (M n).gapSquare, fun n ↦ ?_, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [OneNFA.sc_gapSquare, Polynomial.eval_mul, sq]
    exact Nat.mul_le_mul (hsc n) (hsc n)
  · rw [OneNFA.gap_gapSquare]
    exact sq_pos_of_ne_zero ((hM n).2 x hx)
  · rw [OneNFA.gap_gapSquare, (hM n).1 x hx]
    norm_num

/-- **Proposition 4.9 (`counting-nfa-2023-web-posting-ver01.tex:1006`)**: `1C_= ⊊ 1P`. -/
theorem proposition_4_9_onecequal_vs_onep :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], Class1CEqual Sym ⊆ Class1P Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), Class1CEqual Sym ≠ Class1P Sym) := by
  refine ⟨fun Sym _ _ ↦ Class1CEqual_subset_Class1P, ?_⟩
  rcases theorem_4_6_N_vs_cequal.2.2 with ⟨Sym, hF, hN, hnot⟩
  exact ⟨Sym, hF, hN, fun heq ↦ hnot (Class1N_subset_Class1P.trans heq.symm.subset)⟩

end Papers.arxiv_2310_18965
