module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWBand

import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq

/-!
# Appendix C (Part 3b): Modular Assignment Recovery for `xsatToPerfMatchGraph`

This module completes the ZW-calculus correctness theorem `xsatToPerfMatchGraph_spec`
(`Theorem 8`, `qpl_paper.tex:769–811`): collapsing the `Z`-chain after
`perfMatch_zwCoreGraph_mod_after_z3`, identifying surviving `f1` configurations with exact-one
satisfying assignments of `φ`, and recovering `SharpDeclaredXSAT φ` modulo `2^(L + 1) + 1`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 4. `Z`-Chain Collapse, Assignment Correspondence, and Modular Recovery -/

private def zSign (b : Bool) : ℤ := if b then -1 else 1

private lemma zwZInt1_eq (a : Bool) : zwZInt 1 ![a] = zSign a := by
  cases a <;> decide

private lemma zwZInt2_eq (a b : Bool) :
    zwZInt 2 ![a, b] = if a = b then zSign a else 0 := by
  cases a <;> cases b <;> decide

private lemma zwZInt3_eq (a b c : Bool) :
    zwZInt 3 ![a, b, c] = if a = b ∧ b = c then zSign a else 0 := by
  cases a <;> cases b <;> cases c <;> decide

private def z3PartnerEquiv (Cs : CNF ℕ) :
    Fin (zwNonFirstOccs (zwFlatLits Cs)).length ≃
      Fin (zwTwoPlusOccs (zwFlatLits Cs)).length ⊕
      Fin (zwLastMultiOccs (zwFlatLits Cs)).length :=
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  let twoPlus := zwTwoPlusOccs lits
  let lastMulti := zwLastMultiOccs lits
  { toFun := fun k ↦
      let e := nonFirst[k.1]'k.2
      if hlm : e ∈ lastMulti then
        Sum.inr ⟨zwFilterIdx lastMulti e, zwFilterIdx_lt_raw hlm⟩
      else
        have he_nf : e ∈ nonFirst := List.getElem_mem k.2
        have hnext : (zwNextOccs lits e).isEmpty = false := by
          by_contra h
          have hemp : (zwNextOccs lits e).isEmpty = true := by
            cases hc : (zwNextOccs lits e).isEmpty <;> simp_all
          exact hlm (mem_zwLastMultiOccs.mpr
            ⟨(mem_zwNonFirstOccs.mp he_nf).1, (mem_zwNonFirstOccs.mp he_nf).2, hemp⟩)
        let e₁ := (zwNextOccs lits e).getD 0 0
        have he₁ : e₁ ∈ twoPlus :=
          (zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext).2.2.2.2
            (mem_zwNonFirstOccs.mp he_nf).2
        Sum.inl ⟨zwFilterIdx twoPlus e₁, zwFilterIdx_lt_raw he₁⟩
    invFun := fun
      | Sum.inl g =>
        let e := twoPlus[g.1]'g.2
        have he_lt : e < lits.length := (mem_zwTwoPlusOccs.mp (List.getElem_mem g.2)).1
        have he_nf : e ∈ nonFirst := by
          refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
          cases h : (zwPrevOccs lits e).isEmpty
          · rfl
          · have h2 := (mem_zwTwoPlusOccs.mp (List.getElem_mem g.2)).2
            rw [List.isEmpty_iff.mp h] at h2; simp at h2
        let e₀ := (zwPrevOccs lits e).reverse.getD 0 0
        have he₀ : e₀ ∈ nonFirst := (zwPredOcc_spec he_nf).2.2.2.1 (List.getElem_mem g.2)
        ⟨zwFilterIdx nonFirst e₀, zwFilterIdx_lt_raw he₀⟩
      | Sum.inr m =>
        let e := lastMulti[m.1]'m.2
        have he_nf : e ∈ nonFirst := mem_zwNonFirstOccs.mpr
          ⟨(mem_zwLastMultiOccs.mp (List.getElem_mem m.2)).1,
           (mem_zwLastMultiOccs.mp (List.getElem_mem m.2)).2.1⟩
        ⟨zwFilterIdx nonFirst e, zwFilterIdx_lt_raw he_nf⟩
    left_inv := fun k ↦ by
      dsimp only
      split_ifs with hlm
      · have hget : lastMulti[zwFilterIdx lastMulti (nonFirst[k.1]'k.2)]'
            (zwFilterIdx_lt_raw hlm) = nonFirst[k.1]'k.2 :=
          (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) hlm).2
        ext; simp only [hget]
        exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _)
          (List.getElem_mem k.2) k).mpr rfl
      · have he_nf : nonFirst[k.1]'k.2 ∈ nonFirst := List.getElem_mem k.2
        have hnext : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty = false := by
          by_contra h
          have hemp : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty = true := by
            cases hc : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty <;> simp_all
          exact hlm (mem_zwLastMultiOccs.mpr
            ⟨(mem_zwNonFirstOccs.mp he_nf).1, (mem_zwNonFirstOccs.mp he_nf).2, hemp⟩)
        have hspec := zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext
        have he₁ : (zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0 ∈ twoPlus :=
          hspec.2.2.2.2 (mem_zwNonFirstOccs.mp he_nf).2
        have hget : twoPlus[zwFilterIdx twoPlus ((zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0)]'
            (zwFilterIdx_lt_raw he₁) = (zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0 :=
          (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he₁).2
        ext; simp only [hget, hspec.2.2.1]
        exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_nf k).mpr rfl
    right_inv := fun
      | Sum.inl g => by
        dsimp only
        have he_2p : twoPlus[g.1]'g.2 ∈ twoPlus := List.getElem_mem g.2
        have he_lt := (mem_zwTwoPlusOccs.mp he_2p).1
        have he_nf : twoPlus[g.1]'g.2 ∈ nonFirst := by
          refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
          cases h : (zwPrevOccs lits _).isEmpty
          · rfl
          · have h2 := (mem_zwTwoPlusOccs.mp he_2p).2
            rw [List.isEmpty_iff.mp h] at h2; simp at h2
        have hspec := zwPredOcc_spec he_nf
        have he₀ : (zwPrevOccs lits (twoPlus[g.1]'g.2)).reverse.getD 0 0 ∈ nonFirst :=
          hspec.2.2.2.1 he_2p
        have hget : nonFirst[zwFilterIdx nonFirst _]'(zwFilterIdx_lt_raw he₀) =
            (zwPrevOccs lits (twoPlus[g.1]'g.2)).reverse.getD 0 0 :=
          (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he₀).2
        have hnlm : nonFirst[zwFilterIdx nonFirst _]'(zwFilterIdx_lt_raw he₀) ∉ lastMulti := by
          rw [hget]
          intro hmem
          have hemp := (mem_zwLastMultiOccs.mp hmem).2.2
          have hne := hspec.2.1
          rw [hemp] at hne
          exact Bool.noConfusion hne
        simp only [hnlm, ↓reduceDIte, Sum.inl.injEq]
        ext; simp only [hget, hspec.2.2.1]
        exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_2p g).mpr rfl
      | Sum.inr m => by
        dsimp only
        have he_lm : lastMulti[m.1]'m.2 ∈ lastMulti := List.getElem_mem m.2
        have he_nf : lastMulti[m.1]'m.2 ∈ nonFirst :=
          mem_zwNonFirstOccs.mpr
            ⟨(mem_zwLastMultiOccs.mp he_lm).1, (mem_zwLastMultiOccs.mp he_lm).2.1⟩
        have hget : nonFirst[zwFilterIdx nonFirst (lastMulti[m.1]'m.2)]'
            (zwFilterIdx_lt_raw he_nf) = lastMulti[m.1]'m.2 :=
          (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he_nf).2
        have hlm : nonFirst[zwFilterIdx nonFirst (lastMulti[m.1]'m.2)]'
            (zwFilterIdx_lt_raw he_nf) ∈ lastMulti := by rw [hget]; exact he_lm
        simp only [hlm, ↓reduceDIte, Sum.inr.injEq]
        ext; simp only [hget]
        exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_lm m).mpr rfl }

private lemma sum_zChain_eq_ite {Cs : CNF ℕ} (f1 : Fin (zwFlatLits Cs).length → Bool) :
    (∑ f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool,
     ∑ zMulti : Fin (zwLastMultiOccs (zwFlatLits Cs)).length → Bool,
      (∏ k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length,
        zwZInt 3 ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k),
          z3Out1Val Cs f7 zMulti k]) *
      (∏ g : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length, zwZInt 2 ![f7 g 0, f7 g 1]) *
      (∏ m : Fin (zwLastMultiOccs (zwFlatLits Cs)).length, zwZInt 1 ![zMulti m])) =
    if ∀ k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length,
        litVal Cs f1 (z3PrevOccIdx k) = litVal Cs f1 (z3OccIdx k) then 1 else 0 := by
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  let twoPlus := zwTwoPlusOccs lits
  let lastMulti := zwLastMultiOccs lits
  let v : Fin lits.length → Bool := litVal Cs f1
  let tpPrevOcc : Fin twoPlus.length → Fin lits.length := fun g ↦
    let e := twoPlus[g.1]'g.2
    have he_lt := (mem_zwTwoPlusOccs.mp (List.getElem_mem g.2)).1
    have he_nf : e ∈ nonFirst := by
      refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
      cases h : (zwPrevOccs lits e).isEmpty
      · rfl
      · have h2 := (mem_zwTwoPlusOccs.mp (List.getElem_mem g.2)).2
        rw [List.isEmpty_iff.mp h] at h2; simp at h2
    ⟨(zwPrevOccs lits e).reverse.getD 0 0,
      (mem_zwPrevOccs.mp (zwPredOcc_spec he_nf).1).1.trans he_lt⟩
  let lmOcc : Fin lastMulti.length → Fin lits.length := fun m ↦
    ⟨lastMulti[m.1]'m.2, (mem_zwLastMultiOccs.mp (List.getElem_mem m.2)).1⟩
  let f7₀ : Fin twoPlus.length → Fin 2 → Bool := fun g _ ↦ v (tpPrevOcc g)
  let zM₀ : Fin lastMulti.length → Bool := fun m ↦ v (lmOcc m)
  rw [← Fintype.sum_prod_type', Finset.sum_eq_single (f7₀, zM₀)]
  · dsimp only
    by_cases hsame : ∀ k : Fin nonFirst.length, v (z3PrevOccIdx k) = v (z3OccIdx k)
    · split_ifs with hif
      · have hin0 : ∀ k : Fin nonFirst.length, z3In0Val Cs f1 f7₀ k = v (z3PrevOccIdx k) := by
          intro k; rw [z3In0Val_def]; dsimp only; split_ifs with h2p
          · dsimp only [f7₀, tpPrevOcc]
            have hget : twoPlus[zwFilterIdx twoPlus (nonFirst[k.1]'k.2)]'
                (zwFilterIdx_lt_raw h2p) = nonFirst[k.1]'k.2 :=
              (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) h2p).2
            exact congrArg v
              (Fin.ext (congrArg (fun a ↦ (zwPrevOccs lits a).reverse.getD 0 0) hget))
          · rfl
        have hout1 : ∀ k : Fin nonFirst.length, z3Out1Val Cs f7₀ zM₀ k = v (z3OccIdx k) := by
          intro k; rw [z3Out1Val_def]; dsimp only; split_ifs with hlm
          · dsimp only [zM₀, lmOcc]
            have hget : lastMulti[zwFilterIdx lastMulti (nonFirst[k.1]'k.2)]'
                (zwFilterIdx_lt_raw hlm) = nonFirst[k.1]'k.2 :=
              (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) hlm).2
            exact congrArg v (Fin.ext hget)
          · dsimp only [f7₀, tpPrevOcc]
            have he_nf : nonFirst[k.1]'k.2 ∈ nonFirst := List.getElem_mem k.2
            have hnext : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty = false := by
              by_contra h
              have hemp : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty = true := by
                cases hc : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty <;> simp_all
              exact hlm (mem_zwLastMultiOccs.mpr
                ⟨(mem_zwNonFirstOccs.mp he_nf).1, (mem_zwNonFirstOccs.mp he_nf).2, hemp⟩)
            have hspec := zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext
            have he₁ : (zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0 ∈ twoPlus :=
              hspec.2.2.2.2 (mem_zwNonFirstOccs.mp he_nf).2
            have hget : twoPlus[zwFilterIdx twoPlus
                ((zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0)]'(zwFilterIdx_lt_raw he₁) =
                (zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0 :=
              (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he₁).2
            exact congrArg v (Fin.ext
              ((congrArg (fun a ↦ (zwPrevOccs lits a).reverse.getD 0 0) hget).trans hspec.2.2.1))
        have hz3 : (∏ k : Fin nonFirst.length,
            zwZInt 3 ![z3In0Val Cs f1 f7₀ k, v (z3OccIdx k), z3Out1Val Cs f7₀ zM₀ k]) =
            ∏ k : Fin nonFirst.length, zSign (v (z3OccIdx k)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [hin0 k, hout1 k, show v (z3PrevOccIdx k) = v (z3OccIdx k) from hsame k, zwZInt3_eq]
          simp
        have hz2 : (∏ g : Fin twoPlus.length, zwZInt 2 ![f7₀ g 0, f7₀ g 1]) =
            ∏ g : Fin twoPlus.length, zSign (v (tpPrevOcc g)) := by
          refine Finset.prod_congr rfl fun g _ ↦ ?_
          dsimp only [f7₀]; rw [zwZInt2_eq]; simp
        have hz1 : (∏ m : Fin lastMulti.length, zwZInt 1 ![zM₀ m]) =
            ∏ m : Fin lastMulti.length, zSign (v (lmOcc m)) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          dsimp only [zM₀]; rw [zwZInt1_eq]
        rw [hz3, hz2, hz1, mul_assoc]
        have hpart : (∏ g : Fin twoPlus.length, zSign (v (tpPrevOcc g))) *
            (∏ m : Fin lastMulti.length, zSign (v (lmOcc m))) =
            ∏ k : Fin nonFirst.length, zSign (v (z3OccIdx k)) := by
          let G : Fin twoPlus.length ⊕ Fin lastMulti.length → ℤ :=
            Sum.elim (fun g ↦ zSign (v (tpPrevOcc g))) (fun m ↦ zSign (v (lmOcc m)))
          change (∏ g, G (Sum.inl g)) * (∏ m, G (Sum.inr m)) = _
          rw [← Fintype.prod_sum_type G]
          refine Fintype.prod_equiv (z3PartnerEquiv Cs).symm _ _ fun s ↦ ?_
          rcases s with g | m
          · have he_2p : twoPlus[g.1]'g.2 ∈ twoPlus := List.getElem_mem g.2
            have he_lt := (mem_zwTwoPlusOccs.mp he_2p).1
            have he_nf : twoPlus[g.1]'g.2 ∈ nonFirst := by
              refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
              cases h : (zwPrevOccs lits _).isEmpty
              · rfl
              · have h2 := (mem_zwTwoPlusOccs.mp he_2p).2
                rw [List.isEmpty_iff.mp h] at h2; simp at h2
            have he₀ := (zwPredOcc_spec he_nf).2.2.2.1 he_2p
            have hget : nonFirst[zwFilterIdx nonFirst _]'(zwFilterIdx_lt_raw he₀) =
                (zwPrevOccs lits (twoPlus[g.1]'g.2)).reverse.getD 0 0 :=
              (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he₀).2
            dsimp only [G, Sum.elim_inl]
            exact congrArg (fun x ↦ zSign (v x)) (Fin.ext hget.symm)
          · have he_lm : lastMulti[m.1]'m.2 ∈ lastMulti := List.getElem_mem m.2
            have he_nf : lastMulti[m.1]'m.2 ∈ nonFirst :=
              mem_zwNonFirstOccs.mpr
                ⟨(mem_zwLastMultiOccs.mp he_lm).1, (mem_zwLastMultiOccs.mp he_lm).2.1⟩
            have hget : nonFirst[zwFilterIdx nonFirst (lastMulti[m.1]'m.2)]'
                (zwFilterIdx_lt_raw he_nf) = lastMulti[m.1]'m.2 :=
              (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he_nf).2
            dsimp only [G, Sum.elim_inr]
            exact congrArg (fun x ↦ zSign (v x)) (Fin.ext hget.symm)
        rw [hpart, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun k _ ↦ by cases v (z3OccIdx k) <;> decide
      · exact absurd hsame hif
    · split_ifs with hif
      · exact absurd hif hsame
      · push Not at hsame
        obtain ⟨k, hk⟩ := hsame
        have hin0 : z3In0Val Cs f1 f7₀ k = v (z3PrevOccIdx k) := by
          rw [z3In0Val_def]; dsimp only; split_ifs with h2p
          · dsimp only [f7₀, tpPrevOcc]
            have hget : twoPlus[zwFilterIdx twoPlus (nonFirst[k.1]'k.2)]'
                (zwFilterIdx_lt_raw h2p) = nonFirst[k.1]'k.2 :=
              (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) h2p).2
            exact congrArg v
              (Fin.ext (congrArg (fun a ↦ (zwPrevOccs lits a).reverse.getD 0 0) hget))
          · rfl
        have hzero : zwZInt 3 ![z3In0Val Cs f1 f7₀ k, v (z3OccIdx k),
            z3Out1Val Cs f7₀ zM₀ k] = 0 := by
          rw [hin0, zwZInt3_eq]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk
        have hprod0 : (∏ k' : Fin nonFirst.length,
            zwZInt 3 ![z3In0Val Cs f1 f7₀ k', v (z3OccIdx k'), z3Out1Val Cs f7₀ zM₀ k']) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hzero
        dsimp only [v] at hprod0
        rw [hprod0, zero_mul, zero_mul]
  · rintro ⟨f7, zM⟩ _ hne
    by_cases hzM : zM = zM₀
    · subst hzM
      have hex_g : ∃ g : Fin twoPlus.length, f7 g ≠ f7₀ g := by
        by_contra hall; push Not at hall; exact hne (Prod.ext (funext hall) rfl)
      obtain ⟨g, hg⟩ := hex_g
      by_cases hg01 : f7 g 0 = f7 g 1
      · have hg0 : f7 g 0 ≠ f7₀ g 0 := by
          intro h0; apply hg; ext i; fin_cases i
          · exact h0
          · exact hg01.symm.trans h0
        have he_2p : twoPlus[g.1]'g.2 ∈ twoPlus := List.getElem_mem g.2
        have he_lt := (mem_zwTwoPlusOccs.mp he_2p).1
        have he_nf : twoPlus[g.1]'g.2 ∈ nonFirst := by
          refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
          cases h : (zwPrevOccs lits _).isEmpty
          · rfl
          · have h2 := (mem_zwTwoPlusOccs.mp he_2p).2
            rw [List.isEmpty_iff.mp h] at h2; simp at h2
        have hspec := zwPredOcc_spec he_nf
        have he₀ := hspec.2.2.2.1 he_2p
        let k : Fin nonFirst.length := ⟨zwFilterIdx nonFirst _, zwFilterIdx_lt_raw he₀⟩
        have hzero : zwZInt 3 ![z3In0Val Cs f1 f7 k, v (z3OccIdx k),
            z3Out1Val Cs f7 zM₀ k] = 0 := by
          have hget : nonFirst[k.1]'k.2 = (zwPrevOccs lits (twoPlus[g.1]'g.2)).reverse.getD 0 0 :=
            (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he₀).2
          have hout : z3Out1Val Cs f7 zM₀ k = f7 g 0 := by
            rw [z3Out1Val_def]; dsimp only
            have hnlm : nonFirst[k.1]'k.2 ∉ lastMulti := by
              rw [hget]
              intro hmem
              have hemp := (mem_zwLastMultiOccs.mp hmem).2.2
              have hne2 := hspec.2.1
              rw [hemp] at hne2
              exact Bool.noConfusion hne2
            split_ifs with hlm'
            · exact absurd hlm' hnlm
            · have hidx_eq : ⟨zwFilterIdx twoPlus ((zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0),
                  zwFilterIdx_lt_raw (by
                    have hnext : (zwNextOccs lits (nonFirst[k.1]'k.2)).isEmpty = false := by
                      rw [hget]; exact hspec.2.1
                    exact (zwSuccOcc_spec (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1
                      hnext).2.2.2.2 (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).2)⟩ = g := by
                ext; dsimp only
                have hnext_eq :
                    (zwNextOccs lits (nonFirst[k.1]'k.2)).getD 0 0 = twoPlus[g.1]'g.2 := by
                  rw [hget]; exact hspec.2.2.1
                rw [hnext_eq]
                exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_2p g).mpr rfl
              exact congrArg (fun x ↦ f7 x 0) hidx_eq
          have hvk : v (z3OccIdx k) = f7₀ g 0 := by
            rw [z3OccIdx_def]; dsimp only [f7₀, tpPrevOcc]
            exact congrArg v (Fin.ext hget)
          rw [hout, hvk, zwZInt3_eq]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hg0
        have hprod0 : (∏ k' : Fin nonFirst.length,
            zwZInt 3 ![z3In0Val Cs f1 f7 k', v (z3OccIdx k'), z3Out1Val Cs f7 zM₀ k']) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hzero
        dsimp only [v] at hprod0
        rw [hprod0, zero_mul, zero_mul]
      · have hzero : zwZInt 2 ![f7 g 0, f7 g 1] = 0 := by
          rw [zwZInt2_eq]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hg01
        have hprod0 : (∏ g' : Fin twoPlus.length, zwZInt 2 ![f7 g' 0, f7 g' 1]) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ g) hzero
        rw [hprod0, mul_zero, zero_mul]
    · have hex_m : ∃ m : Fin lastMulti.length, zM m ≠ zM₀ m := by
        by_contra hall; push Not at hall; exact hzM (funext hall)
      obtain ⟨m, hm⟩ := hex_m
      have he_lm : lastMulti[m.1]'m.2 ∈ lastMulti := List.getElem_mem m.2
      have he_nf : lastMulti[m.1]'m.2 ∈ nonFirst :=
        mem_zwNonFirstOccs.mpr
          ⟨(mem_zwLastMultiOccs.mp he_lm).1, (mem_zwLastMultiOccs.mp he_lm).2.1⟩
      let k : Fin nonFirst.length :=
        ⟨zwFilterIdx nonFirst (lastMulti[m.1]'m.2), zwFilterIdx_lt_raw he_nf⟩
      have hget : nonFirst[k.1]'k.2 = lastMulti[m.1]'m.2 :=
        (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he_nf).2
      have hout : z3Out1Val Cs f7 zM k = zM m := by
        rw [z3Out1Val_def]; dsimp only
        have hlm : nonFirst[k.1]'k.2 ∈ lastMulti := by rw [hget]; exact he_lm
        split_ifs with hlm'
        · refine congrArg zM (Fin.ext ?_)
          dsimp only
          rw [hget]
          exact (zw_sorted_filter_lt_iff (zw_pairwise_filter_range _ _) he_lm m).mpr rfl
        · exact absurd hlm hlm'
      have hvk : v (z3OccIdx k) = zM₀ m := by
        rw [z3OccIdx_def]; dsimp only [zM₀, lmOcc]
        exact congrArg v (Fin.ext hget)
      have hzero : zwZInt 3 ![z3In0Val Cs f1 f7 k, v (z3OccIdx k), z3Out1Val Cs f7 zM k] = 0 := by
        rw [hout, hvk, zwZInt3_eq]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hm
      have hprod0 : (∏ k' : Fin nonFirst.length,
          zwZInt 3 ![z3In0Val Cs f1 f7 k', v (z3OccIdx k'), z3Out1Val Cs f7 zM k']) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hzero
      dsimp only [v] at hprod0
      rw [hprod0, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ (f7₀, zM₀)) h

private lemma pairwise_le_getLast {l : List ℕ} (hp : l.Pairwise (· < ·)) {a : ℕ}
    (ha : a ∈ l) (hne : l ≠ []) : a ≤ l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x tl ih =>
    rcases tl with _ | ⟨y, tl'⟩
    · simp only [List.mem_singleton] at ha; simp [ha]
    · rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact (hp.1 _ (List.getLast_mem (List.cons_ne_nil y tl'))).le
      · exact ih hp.2 hmem (List.cons_ne_nil y tl')

private lemma sameVarLit_iff_nonFirst (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool) :
    (∀ k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length,
      litVal Cs f1 (z3PrevOccIdx k) = litVal Cs f1 (z3OccIdx k)) ↔
    (∀ e₁ e₂ : Fin (zwFlatLits Cs).length,
      ((zwFlatLits Cs)[e₁.1]'e₁.2).1 = ((zwFlatLits Cs)[e₂.1]'e₂.2).1 →
      litVal Cs f1 e₁ = litVal Cs f1 e₂) := by
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  constructor
  · intro hnf
    have hlt_eq : ∀ b : ℕ, ∀ hb : b < lits.length, ∀ a : ℕ, ∀ ha : a < lits.length,
        a < b → (lits[a]'ha).1 = (lits[b]'hb).1 →
        litVal Cs f1 ⟨a, ha⟩ = litVal Cs f1 ⟨b, hb⟩ := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ih =>
        intro hb a ha hab hvar
        have ha_prev : a ∈ zwPrevOccs lits b := by
          refine mem_zwPrevOccs.mpr ⟨hab, ?_⟩
          rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
          exact hvar
        have hb_nf : b ∈ nonFirst := by
          refine mem_zwNonFirstOccs.mpr ⟨hb, ?_⟩
          cases hc : (zwPrevOccs lits b).isEmpty
          · rfl
          · rw [List.isEmpty_iff.mp hc] at ha_prev; cases ha_prev
        let k : Fin nonFirst.length := ⟨zwFilterIdx nonFirst b, zwFilterIdx_lt_raw hb_nf⟩
        have hget : nonFirst[k.1]'k.2 = b :=
          (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) hb_nf).2
        have hprev_ne : zwPrevOccs lits b ≠ [] := by
          intro h; rw [h] at ha_prev; cases ha_prev
        have ha_le : a ≤ (zwPrevOccs lits b).reverse.getD 0 0 := by
          have hlast := pairwise_le_getLast (zw_pairwise_filter_range b _) ha_prev hprev_ne
          have hrev : (zwPrevOccs lits b).reverse.getD 0 0 =
              (zwPrevOccs lits b).getLast hprev_ne := by
            cases hr : (zwPrevOccs lits b).reverse with
            | nil => exfalso; exact hprev_ne (List.reverse_eq_nil_iff.mp hr)
            | cons hd tl =>
              have hlast_eq : (zwPrevOccs lits b).reverse.head? = some hd := by rw [hr]; rfl
              rw [← List.getLast?_eq_head?_reverse] at hlast_eq
              rw [List.getLast?_eq_some_getLast hprev_ne] at hlast_eq
              have hhd := Option.some.inj hlast_eq
              rw [List.getD_cons_zero, hhd]
          rw [hrev]; exact hlast
        have hk_eq := hnf k
        have heq_b : z3OccIdx k = ⟨b, hb⟩ := by ext; exact hget
        have heq_a0 : z3PrevOccIdx k = ⟨(zwPrevOccs lits b).reverse.getD 0 0,
            (mem_zwPrevOccs.mp (zwPredOcc_spec hb_nf).1).1.trans hb⟩ := by
          ext; rw [z3PrevOccIdx_def]; dsimp only; rw [hget]
        rw [heq_a0, heq_b] at hk_eq
        rcases lt_or_eq_of_le ha_le with hlt | heq
        · have he₀_mem := (zwPredOcc_spec hb_nf).1
          have he₀_lt : (zwPrevOccs lits b).reverse.getD 0 0 < b := (mem_zwPrevOccs.mp he₀_mem).1
          have he₀_var := (mem_zwPrevOccs.mp he₀_mem).2
          rw [List.getD_eq_getElem _ _ (he₀_lt.trans hb),
              List.getD_eq_getElem _ _ hb] at he₀_var
          exact (ih _ he₀_lt (he₀_lt.trans hb) a ha hlt (hvar.trans he₀_var.symm)).trans hk_eq
        · have heq' : (⟨a, ha⟩ : Fin lits.length) =
              ⟨(zwPrevOccs lits b).reverse.getD 0 0,
                (mem_zwPrevOccs.mp (zwPredOcc_spec hb_nf).1).1.trans hb⟩ := Fin.ext heq
          rw [heq']; exact hk_eq
    intro e₁ e₂ hvar
    rcases lt_trichotomy e₁.1 e₂.1 with hlt | heq | hgt
    · exact hlt_eq e₂.1 e₂.2 e₁.1 e₁.2 hlt hvar
    · rw [Fin.ext heq]
    · exact (hlt_eq e₁.1 e₁.2 e₂.1 e₂.2 hgt hvar.symm).symm
  · intro hsame k
    have he₀ := (zwPredOcc_spec (List.getElem_mem k.2)).1
    have hvar := (mem_zwPrevOccs.mp he₀).2
    apply hsame
    rw [← List.getD_eq_getElem _ (0, false) (z3PrevOccIdx k).2,
        ← List.getD_eq_getElem _ (0, false) (z3OccIdx k).2]
    exact hvar

private lemma fin_card_filter_eq_list {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun j : Fin l.length ↦ p l[j] = true).card = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [Finset.card_filter]
    simp only [List.length_cons, Fin.sum_univ_succ]
    change (if p a = true then 1 else 0) +
        (∑ i : Fin tl.length, if p tl[i] = true then 1 else 0) = ((a :: tl).filter p).length
    rw [← Finset.card_filter, ih, List.filter_cons]
    cases hpa : p a <;> simp [Nat.add_comm]

private lemma card_filter_fin_clauseProd (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (u : Fin Cs.length) (σ : ℕ → Bool)
    (hf1 : ∀ i : Fin Cs[u.1].length,
      f1 ⟨zwLitPrefixLen Cs u.1 + i.1, (zwFlatLits_getElem Cs u.2 i.2).1⟩ =
        (σ Cs[u.1][i.1].1 == Cs[u.1][i.1].2)) :
    (Finset.univ.filter fun i : Fin Cs[u.1].length ↦
      f1 ⟨zwLitPrefixLen Cs u.1 + i.1, (zwFlatLits_getElem Cs u.2 i.2).1⟩ = true).card =
      (Cs[u.1].filter fun l ↦ σ l.1 == l.2).length := by
  have h1 : (Finset.univ.filter fun i : Fin Cs[u.1].length ↦
      f1 ⟨zwLitPrefixLen Cs u.1 + i.1, (zwFlatLits_getElem Cs u.2 i.2).1⟩ = true) =
      (Finset.univ.filter fun i : Fin Cs[u.1].length ↦
        (σ Cs[u.1][i.1].1 == Cs[u.1][i.1].2) = true) := by
    ext i; simp [hf1 i]
  rw [h1]
  exact fin_card_filter_eq_list Cs[u.1] (fun l ↦ σ l.1 == l.2)

private lemma sum_f1_sameVar_eq_xsat (φ : DeclaredCNF) (hwf : φ.WellFormed) :
    let Cs := φ.formula
    let lits := zwFlatLits Cs
    let L := lits.length
    let nAct := (zwOneOccs lits).length + (zwLastMultiOccs lits).length
    let S : ℤ := ∑ f1 : Fin L → Bool, clauseProd Cs f1 *
      (if ∀ e₁ e₂ : Fin L, (lits[e₁.1]'e₁.2).1 = (lits[e₂.1]'e₂.2).1 →
        litVal Cs f1 e₁ = litVal Cs f1 e₂ then 1 else 0)
    0 ≤ S ∧ S ≤ (2 : ℤ) ^ nAct ∧
      (2 : ℤ) ^ (φ.numVars - nAct) * S = (SharpDeclaredXSAT φ : ℤ) := by
  intro Cs lits L nAct S
  let actVars : Finset ℕ := (lits.map Prod.fst).toFinset
  have hact_card : nAct = actVars.card := (zw_nOne_add_nMulti_add_c_eq lits).1
  have hmem_var : ∀ l ∈ lits, l.1 < φ.numVars := by
    intro l hl
    dsimp only [lits, Cs] at hl; rw [zwFlatLits_def] at hl
    rw [List.mem_flatMap] at hl
    obtain ⟨j, hjR, hjc⟩ := hl
    have hj := List.mem_range.mp hjR
    rw [List.getD_eq_getElem _ _ hj] at hjc
    exact hwf l.1 (CNF.mem_vars.mpr ⟨Cs[j], List.getElem_mem hj, l.2, hjc⟩)
  have hact_lt : ∀ v ∈ actVars, v < φ.numVars := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact hmem_var l hl
  have hclause_mem_act : ∀ u : Fin Cs.length, ∀ i : Fin Cs[u.1].length,
      Cs[u.1][i.1].1 ∈ actVars := fun u i ↦ by
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨Cs[u.1][i.1], ?_, rfl⟩)
    have hge := zwFlatLits_getElem Cs u.2 i.2
    rw [← hge.2]; exact List.getElem_mem hge.1
  let actEval (y : {v // v ∈ actVars} → Bool) : Bool :=
    Cs.all fun c ↦
      evalExactOneClause (fun v ↦ if hv : v ∈ actVars then y ⟨v, hv⟩ else false) c
  let P : (Fin L → Bool) → Prop := fun f1 ↦
    clauseProd Cs f1 = 1 ∧
    ∀ e₁ e₂ : Fin L, (lits[e₁.1]'e₁.2).1 = (lits[e₂.1]'e₂.2).1 →
      litVal Cs f1 e₁ = litVal Cs f1 e₂
  have hsum_card :
      S = ((Finset.univ.filter P).card : ℤ) := by
    dsimp only [S]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f1 _ ↦ ?_
    have hcp := clauseProd_eq_ite f1
    split_ifs at hcp with hcu
    · rw [hcp, one_mul]
      by_cases hs : ∀ e₁ e₂ : Fin L, (lits[e₁.1]'e₁.2).1 = (lits[e₂.1]'e₂.2).1 →
          litVal Cs f1 e₁ = litVal Cs f1 e₂ <;> simp [hs]
    · rw [hcp, zero_mul]
      simp
  have lit_to_f1_equiv : ∀ (f1 : Fin L → Bool) (e : Fin L),
      f1 e = (litVal Cs f1 e == (lits[e.1]'e.2).2) := fun f1 e ↦ by
    rw [litVal_def]
    rw [List.getD_eq_getElem _ _ e.2]
    cases (lits[e.1]'e.2).2 <;> cases f1 e <;> rfl
  have actRep_ex : ∀ v : {v // v ∈ actVars}, ∃ e : Fin L, (lits[e.1]'e.2).1 = v.1 := by
    intro v
    obtain ⟨l, hl, hlv⟩ := List.mem_map.mp (List.mem_toFinset.mp v.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact ⟨⟨i, hi⟩, hlv⟩
  let actRep (v : {v // v ∈ actVars}) : Fin L := Classical.choose (actRep_ex v)
  have hactRep (v : {v // v ∈ actVars}) :
      (lits[(actRep v).1]'(actRep v).2).1 = v.1 := Classical.choose_spec (actRep_ex v)
  let eBij : {y : {v // v ∈ actVars} → Bool // actEval y = true} ≃
      {f1 : Fin L → Bool // P f1} :=
    { toFun := fun ⟨y, hy⟩ ↦
        let f1' : Fin L → Bool := fun e ↦ y ⟨(lits[e.1]'e.2).1,
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem e.2, rfl⟩)⟩ ==
            (lits[e.1]'e.2).2
        ⟨f1',
         by
          have hlit_y : ∀ e : Fin L, litVal Cs f1' e =
              y ⟨(lits[e.1]'e.2).1,
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem e.2, rfl⟩)⟩ := by
            intro e; rw [litVal_def]
            rw [List.getD_eq_getElem _ _ e.2]
            dsimp only [f1']
            cases y _ <;> cases (lits[e.1]'e.2).2 <;> decide
          refine ⟨?_, fun e₁ e₂ hv ↦ by
            rw [hlit_y e₁, hlit_y e₂]; exact congrArg y (Subtype.ext hv)⟩
          rw [clauseProd_eq_ite]
          split_ifs with hall
          · rfl
          · exfalso; apply hall; intro u
            have hu_ev := List.all_eq_true.mp hy Cs[u.1] (List.getElem_mem u.2)
            rw [evalExactOneClause_def, beq_iff_eq] at hu_ev
            rw [card_filter_fin_clauseProd Cs _ u
              (fun v ↦ if hv : v ∈ actVars then y ⟨v, hv⟩ else false)]
            · exact hu_ev
            · intro i
              have hge := zwFlatLits_getElem Cs u.2 i.2
              have hm1 : (Cs[u.1][i.1]).1 ∈ actVars := hclause_mem_act u i
              dsimp only [f1']
              simp only [hm1, ↓reduceDIte]
              exact congrArg₂ (· == ·)
                (congrArg y (Subtype.ext (congrArg Prod.fst hge.2)))
                (congrArg Prod.snd hge.2)⟩
      invFun := fun ⟨f1, hf1⟩ ↦
        ⟨fun v ↦ litVal Cs f1 (actRep v),
         by
          rw [List.all_eq_true]
          intro cl hcl
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hcl
          rw [evalExactOneClause_def, beq_iff_eq]
          have hcp := hf1.1
          rw [clauseProd_eq_ite] at hcp
          split_ifs at hcp with hall
          · rw [← card_filter_fin_clauseProd Cs f1 ⟨u, hu⟩
              (fun v ↦ if hv : v ∈ actVars then litVal Cs f1 (actRep ⟨v, hv⟩) else false)]
            · exact hall ⟨u, hu⟩
            · intro i
              let e : Fin L :=
                ⟨zwLitPrefixLen Cs u + i.1, (zwFlatLits_getElem Cs hu i.2).1⟩
              have hge := (zwFlatLits_getElem Cs hu i.2).2
              have hm1 : (Cs[u][i.1]).1 ∈ actVars := hclause_mem_act ⟨u, hu⟩ i
              simp only [hm1, ↓reduceDIte]
              have hsame := hf1.2 (actRep ⟨(Cs[u][i.1]).1, hm1⟩) e
                (by dsimp only [e]; rw [hactRep, hge])
              rw [hsame, lit_to_f1_equiv f1 e, hge]
          · cases hcp⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext; ext v; dsimp only
        rw [litVal_def]
        rw [List.getD_eq_getElem _ _ (actRep v).2]
        have heqv : (⟨(lits[(actRep v).1]'(actRep v).2).1,
            List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨_, List.getElem_mem (actRep v).2, rfl⟩)⟩ :
            {x // x ∈ actVars}) = v := Subtype.ext (hactRep v)
        rw [heqv]
        cases y v <;> cases (lits[(actRep v).1]'(actRep v).2).2 <;> decide
      right_inv := fun ⟨f1, hf1⟩ ↦ by
        apply Subtype.ext; ext e; dsimp only
        let hm : (lits[e.1]'e.2).1 ∈ actVars :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem e.2, rfl⟩)
        have hsame := hf1.2 (actRep ⟨(lits[e.1]'e.2).1, hm⟩) e (hactRep _)
        rw [hsame]; exact (lit_to_f1_equiv f1 e).symm }
  have hcard_p : (Finset.univ.filter P).card =
      (Finset.univ.filter fun y : {v // v ∈ actVars} → Bool ↦ actEval y = true).card := by
    simpa [Fintype.card_subtype] using (Fintype.card_congr eBij).symm
  have hS_le : S ≤ (2 : ℤ) ^ nAct := by
    rw [hsum_card, hcard_p, hact_card]
    have hle : (Finset.univ.filter fun y : {v // v ∈ actVars} → Bool ↦ actEval y = true).card ≤
        Fintype.card ({v // v ∈ actVars} → Bool) := Finset.card_filter_le _ _
    have hpow : Fintype.card ({v // v ∈ actVars} → Bool) = 2 ^ actVars.card := by simp
    exact_mod_cast hle.trans_eq hpow
  have hS_nonneg : 0 ≤ S := by rw [hsum_card]; exact Nat.cast_nonneg _
  refine ⟨hS_nonneg, hS_le, ?_⟩
  let eVar : Fin φ.numVars ≃ {v // v ∈ actVars} ⊕ {i : Fin φ.numVars // i.1 ∉ actVars} :=
    { toFun := fun i ↦ if h : i.1 ∈ actVars then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i, h⟩
      invFun := fun
        | Sum.inl v => ⟨v.1, hact_lt v.1 v.2⟩
        | Sum.inr j => j.1
      left_inv := fun i ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | Sum.inl v => by simp [v.2]
        | Sum.inr j => by simp [j.2] }
  let eX : (Fin φ.numVars → Bool) ≃
      ({v // v ∈ actVars} → Bool) × ({i : Fin φ.numVars // i.1 ∉ actVars} → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) eVar).trans
      (Equiv.sumArrowEquivProdArrow {v // v ∈ actVars} {i : Fin φ.numVars // i.1 ∉ actVars} Bool)
  have heX_eval : ∀ p : ({v // v ∈ actVars} → Bool) ×
      ({i : Fin φ.numVars // i.1 ∉ actVars} → Bool),
      evalDeclaredXSAT φ (eX.symm p) = actEval p.1 := fun p ↦ by
    rw [evalDeclaredXSAT_def]; dsimp only [actEval, Cs]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    refine forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hc
    rw [evalExactOneClause_def, evalExactOneClause_def]
    have hfilt : (Cs[u].filter fun l ↦
          (if h : l.1 < φ.numVars then eX.symm p ⟨l.1, h⟩ else false) == l.2) =
        (Cs[u].filter fun l ↦
          (if hv : l.1 ∈ actVars then p.1 ⟨l.1, hv⟩ else false) == l.2) := by
      refine List.filter_congr fun l hl ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hm1 : (Cs[u][i]).1 ∈ actVars := hclause_mem_act ⟨u, hu⟩ ⟨i, hi⟩
      have hlt : (Cs[u][i]).1 < φ.numVars := hact_lt _ hm1
      simp only [hm1, hlt, ↓reduceDIte]
      have hinv : eX.symm p ⟨(Cs[u][i]).1, hlt⟩ = p.1 ⟨(Cs[u][i]).1, hm1⟩ := by
        simp [eX, eVar, hm1]
        rfl
      rw [hinv]
    rw [hfilt]
  have hunused : Fintype.card {i : Fin φ.numVars // i.1 ∉ actVars} = φ.numVars - nAct := by
    have hc := Fintype.card_congr eVar
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe actVars, ← hact_card] at hc
    omega
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  have hxsat_card : SharpDeclaredXSAT φ =
      2 ^ (φ.numVars - nAct) *
        (Finset.univ.filter fun y : {v // v ∈ actVars} → Bool ↦ actEval y = true).card := by
    rw [SharpDeclaredXSAT_def]; simp only [hwft, ↓reduceIte]
    have hc1 : (Finset.univ.filter fun x : Fin φ.numVars → Bool ↦
        evalDeclaredXSAT φ x = true).card =
        (Finset.univ.filter fun p :
          ({v // v ∈ actVars} → Bool) × ({i : Fin φ.numVars // i.1 ∉ actVars} → Bool) ↦
          actEval p.1 = true).card := by
      refine Finset.card_bij (fun x _ ↦ eX x) ?_ (fun _ _ _ _ h ↦ eX.injective h) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have h := heX_eval (eX x)
        rw [Equiv.symm_apply_apply] at h
        exact h.symm.trans hx
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨eX.symm p, ?_, eX.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [heX_eval]
    have hfilt : (Finset.univ.filter fun p :
          ({v // v ∈ actVars} → Bool) × ({i : Fin φ.numVars // i.1 ∉ actVars} → Bool) ↦
          actEval p.1 = true) =
        (Finset.univ.filter fun y : {v // v ∈ actVars} → Bool ↦ actEval y = true) ×ˢ
          (Finset.univ : Finset ({i : Fin φ.numVars // i.1 ∉ actVars} → Bool)) := by
      ext ⟨y, z⟩; simp
    rw [hc1, hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      hunused, mul_comm]
  rw [hsum_card, hcard_p, hxsat_card]
  push_cast; rfl

private lemma perfMatch_empty_graph : PerfMatch ⟨[], []⟩ = 1 := by
  have he : IsEmpty ({v : ℕ // v ∈ ([] : List ℕ)}) := ⟨fun v ↦ List.not_mem_nil v.2⟩
  let _inst : Unique {M : (⟨[], []⟩ : Graph).induced.Subgraph // M.IsPerfectMatching} :=
    { default := ⟨⊥, _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ he.elim v⟩
      uniq := fun ⟨M, _⟩ ↦ by
        apply Subtype.ext; ext u v
        · exact he.elim u
        · exact he.elim u }
  exact Nat.card_unique

/-- **Theorem 8 (`perfMatch_sharpPComplete` correctness, `qpl_paper.tex:769–811`)**:
`xsatToPerfMatchPost (φ, PerfMatch (xsatToPerfMatchGraph φ)) = SharpDeclaredXSAT φ`
for every `DeclaredCNF` `φ`. -/
theorem xsatToPerfMatchGraph_spec (φ : DeclaredCNF) :
    xsatToPerfMatchPost (φ, PerfMatch (xsatToPerfMatchGraph φ)) = SharpDeclaredXSAT φ := by
  rw [xsatToPerfMatchGraph_def, xsatToPerfMatchPost_def]; dsimp only
  by_cases h1 : (!φ.wellFormed || φ.formula.any List.isEmpty) = true
  · simp only [h1, ↓reduceIte]
    rcases Bool.or_eq_true_iff.mp h1 with hwf | hemp
    · have hwff : φ.wellFormed = false := Bool.eq_false_iff.mpr (by simpa using hwf)
      rw [SharpDeclaredXSAT_def]; simp [hwff]
    · obtain ⟨cl, hcl_mem, hcl_emp⟩ := List.any_eq_true.mp hemp
      have hcl_nil : cl = [] := List.isEmpty_iff.mp hcl_emp
      subst hcl_nil
      rw [SharpDeclaredXSAT_def]
      split_ifs with hwf
      · have hzero : ∀ x : Fin φ.numVars → Bool, evalDeclaredXSAT φ x = false := fun x ↦ by
          rw [evalDeclaredXSAT_def]
          exact List.all_eq_false.mpr ⟨[], hcl_mem, by rw [evalExactOneClause_def]; simp⟩
        rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _; simp [hzero x]
      · rfl
  · have h1f : (!φ.wellFormed || φ.formula.any List.isEmpty) = false :=
      Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    have hwf_b : φ.wellFormed = true := by
      have : (!φ.wellFormed) = false := by
        cases h : φ.wellFormed <;> simp [h] at h1f ⊢
      simpa using this
    have hwf : φ.WellFormed := φ.wellFormed_eq_true_iff.mp hwf_b
    have hne : ∀ cl ∈ φ.formula, cl ≠ [] := by
      intro cl hcl hnil
      have hany : φ.formula.any List.isEmpty = true :=
        List.any_eq_true.mpr ⟨cl, hcl, List.isEmpty_iff.mpr hnil⟩
      simp [hany] at h1f
    by_cases h2 : φ.formula.isEmpty = true
    · simp only [h2, ↓reduceIte, perfMatch_empty_graph, mul_one]
      have hnil : φ.formula = [] := List.isEmpty_iff.mp h2
      rw [SharpDeclaredXSAT_def]; simp_rw [evalDeclaredXSAT_def]; simp [hwf_b, hnil]
    · have h2f : φ.formula.isEmpty = false := Bool.eq_false_iff.mpr h2
      have hCs : φ.formula ≠ [] := fun h ↦ by simp [h] at h2f
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      set Cs := φ.formula
      set lits := zwFlatLits Cs
      set L := lits.length
      set nAct := (zwOneOccs lits).length + (zwLastMultiOccs lits).length
      set c := (zwNonFirstOccs lits).length
      set M : ℕ := 2 ^ (L + 1) + 1
      set sign : ℤ := if zwVpre Cs % 2 == 0 then 1 else -1
      set coeff : ℕ := if zwVpre Cs % 2 == 0 then M - 2 ^ (nAct + 1) else 2 ^ (nAct + 1)
      set S : ℤ := ∑ f1 : Fin L → Bool, clauseProd Cs f1 *
        (if ∀ e₁ e₂ : Fin L, (lits[e₁.1]'e₁.2).1 = (lits[e₂.1]'e₂.2).1 →
          litVal Cs f1 e₁ = litVal Cs f1 e₂ then 1 else 0)
      have hsum_ac : nAct + c = L := (zw_nOne_add_nMulti_add_c_eq lits).2
      have hmod_pm := perfMatch_zwCoreGraph_mod_after_z3 hCs hne
      have hcollapse :
          (∑ f1 : Fin L → Bool, clauseProd Cs f1 *
            ∑ f7 : Fin (zwTwoPlusOccs lits).length → Fin 2 → Bool,
            ∑ zMulti : Fin (zwLastMultiOccs lits).length → Bool,
              (∏ k : Fin c,
                zwZInt 3 ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k),
                  z3Out1Val Cs f7 zMulti k]) *
              (∏ g : Fin (zwTwoPlusOccs lits).length, zwZInt 2 ![f7 g 0, f7 g 1]) *
              (∏ m : Fin (zwLastMultiOccs lits).length, zwZInt 1 ![zMulti m])) = S := by
        refine Finset.sum_congr rfl fun f1 _ ↦ ?_
        rw [sum_zChain_eq_ite]
        simp_rw [sameVarLit_iff_nonFirst Cs f1]
        rfl
      dsimp only at hmod_pm
      rw [hcollapse] at hmod_pm
      have htwoL : (2 : ℤ) ^ (L + 1) ≡ -1 [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by dsimp only [M]; push_cast; ring⟩
      have hcoeff_mod : (coeff : ℤ) * sign * (2 : ℤ) ^ c ≡ 1 [ZMOD (M : ℤ)] := by
        have hn_le : nAct + 1 ≤ L + 1 := by omega
        have hpow_le : 2 ^ (nAct + 1) ≤ M :=
          (Nat.pow_le_pow_right (by omega) hn_le).trans (Nat.le_succ _)
        have hexp : (2 : ℤ) ^ (nAct + 1) * (2 : ℤ) ^ c = (2 : ℤ) ^ (L + 1) := by
          rw [← pow_add, show nAct + 1 + c = L + 1 by omega]
        by_cases hpar : (zwVpre Cs % 2 == 0) = true
        · have hcz : (coeff : ℤ) = (M : ℤ) - (2 : ℤ) ^ (nAct + 1) := by
            dsimp only [coeff]; simp only [hpar, ↓reduceIte]
            exact Int.ofNat_sub hpow_le
          have hsz : sign = 1 := by dsimp only [sign]; simp [hpar]
          have hM0 : (M : ℤ) - (2 : ℤ) ^ (nAct + 1) ≡ -(2 : ℤ) ^ (nAct + 1) [ZMOD (M : ℤ)] := by
            rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
          calc (coeff : ℤ) * sign * (2 : ℤ) ^ c
              = ((M : ℤ) - (2 : ℤ) ^ (nAct + 1)) * 1 * (2 : ℤ) ^ c := by rw [hcz, hsz]
            _ ≡ -(2 : ℤ) ^ (nAct + 1) * 1 * (2 : ℤ) ^ c [ZMOD (M : ℤ)] :=
                (hM0.mul (Int.ModEq.refl 1)).mul (Int.ModEq.refl _)
            _ = -((2 : ℤ) ^ (nAct + 1) * (2 : ℤ) ^ c) := by ring
            _ = -(2 : ℤ) ^ (L + 1) := by rw [hexp]
            _ ≡ -(-1 : ℤ) [ZMOD (M : ℤ)] := htwoL.neg
            _ = 1 := by ring
        · have hparf : (zwVpre Cs % 2 == 0) = false := Bool.eq_false_iff.mpr hpar
          have hcz : (coeff : ℤ) = (2 : ℤ) ^ (nAct + 1) := by
            dsimp only [coeff]; simp [hparf]
          have hsz : sign = -1 := by dsimp only [sign]; simp [hparf]
          calc (coeff : ℤ) * sign * (2 : ℤ) ^ c
              = -((2 : ℤ) ^ (nAct + 1) * (2 : ℤ) ^ c) := by rw [hcz, hsz]; ring
            _ = -(2 : ℤ) ^ (L + 1) := by rw [hexp]
            _ ≡ -(-1 : ℤ) [ZMOD (M : ℤ)] := htwoL.neg
            _ = 1 := by ring
      have hmul_mod : ((coeff * PerfMatch (zwCoreGraph Cs) : ℕ) : ℤ) ≡ S [ZMOD (M : ℤ)] := by
        have hstep1 : (coeff : ℤ) * (PerfMatch (zwCoreGraph Cs) : ℤ) ≡
            (coeff : ℤ) * (sign * (2 : ℤ) ^ c * S) [ZMOD (M : ℤ)] :=
          (Int.ModEq.refl _).mul hmod_pm
        have hstep2 : (coeff : ℤ) * (sign * (2 : ℤ) ^ c * S) ≡ 1 * S [ZMOD (M : ℤ)] := by
          simpa [mul_assoc] using hcoeff_mod.mul (Int.ModEq.refl S)
        push_cast
        simpa [one_mul] using hstep1.trans hstep2
      obtain ⟨hS0, hS_le, hS_eq⟩ := sum_f1_sameVar_eq_xsat φ hwf
      have hS_lt_M : S < (M : ℤ) := by
        have h2 : (2 : ℤ) ^ nAct ≤ (2 : ℤ) ^ L := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : nAct ≤ L)
        have h2L : (2 : ℤ) ^ L < (2 : ℤ) ^ (L + 1) + 1 := by
          have : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
          rw [pow_succ]; linarith
        exact hS_le.trans_lt (h2.trans_lt (by simpa [M] using h2L))
      have hrem : ((coeff * PerfMatch (zwCoreGraph Cs) % M : ℕ) : ℤ) = S := by
        rw [Int.natCast_mod]
        have hmod_eq : ((coeff * PerfMatch (zwCoreGraph Cs) : ℕ) : ℤ) % (M : ℤ) = S % (M : ℤ) :=
          hmul_mod
        rwa [Int.emod_eq_of_lt hS0 hS_lt_M] at hmod_eq
      zify
      rw [← Int.natCast_mul, ← Int.natCast_mod, hrem, hS_eq]

end Papers.arxiv_2304_02524

end
