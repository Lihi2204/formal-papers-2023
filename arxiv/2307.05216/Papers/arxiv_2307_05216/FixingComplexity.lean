module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05216.FixingSets
public import Papers.arxiv_2307_05216.PermisBasic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Find

/-!
# Complexity of Fixing Words (`Theorem 1`) and Open Questions (`Questions 1–2`)

Formalization of Theorem 1 (`fixingWordLanguage` is $\mathrm{coNP}$-complete), Question 1
(`shortestFixingWordLength`), Question 2 (`permisLanguage`), and concrete intended-domain yes/no
witnesses of Maximilien Gadouleau and David C. Kutner, *"Words fixing the kernel network and maximum
independent sets in graphs"* (`arXiv:2307.05216v1`).

## Main declarations

- **Theorem 1 (`fixingWordLanguage` is $\mathrm{coNP}$-complete)**:
  `Papers.arxiv_2307_05216.fixingWordLanguage`,
  `Papers.arxiv_2307_05216.fixingWordLanguage_inCoNP`,
  `Papers.arxiv_2307_05216.fixingSetToFixingWord`,
  `Papers.arxiv_2307_05216.fixingSetToFixingWord_mem_iff`,
  `Papers.arxiv_2307_05216.computableInPolyTime_fixingSetToFixingWord`,
  `Papers.arxiv_2307_05216.polyTimeManyOneReducible_fixingSet_fixingWord`,
  `Papers.arxiv_2307_05216.polyTimeManyOneReducible_threeSAT_fixingWord_compl`,
  `Papers.arxiv_2307_05216.theorem_complexity_fixing_word_K`.
- **Open questions and concrete witnesses**:
  `Papers.arxiv_2307_05216.exists_fixes_kernelNet`,
  `Papers.arxiv_2307_05216.shortestFixingWordLength`,
  `Papers.arxiv_2307_05216.shortestFixingWordLength_le_two_mul_card`,
  `Papers.arxiv_2307_05216.shortestFixingWordLength_le_card_of_hasPermis`,
  `Papers.arxiv_2307_05216.permisLanguage`,
  `Papers.arxiv_2307_05216.exists_yes_and_no_fixingWordLanguage`,
  `Papers.arxiv_2307_05216.exists_yes_and_no_fixingSetLanguage`.

## Source correspondence

- Section 3 (`\label{theorem:complexity_fixing_word_K}`, lines 271, 422):
  `fixingWordLanguage`, `fixingWordLanguage_inCoNP`, `fixingSetToFixingWord`,
  `theorem_complexity_fixing_word_K`.
- Question 1 (`\label{question:complexity_shortest_fixing_word_K}`, line 431) and
  Question 2 (`\label{question:permis}`, line 709):
  `shortestFixingWordLength`, `shortestFixingWordLength_le_two_mul_card`,
  `shortestFixingWordLength_le_card_of_hasPermis`, `permisLanguage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph Computability

private lemma getElem?_flatMap_const_fc {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_fc hf as k j hj

private lemma encodeFinGraph_getD_entry_fc (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_fc (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range_fc {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_fc {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-! ### 1. Theorem 1 (`fixingWordLanguage` is $\mathrm{coNP}$-Complete) -/

section FixingWordComplexity

/-- The decision language **Fixing Word**: pairs `(G, w)` where `w` fixes $\mathrm{K}(G)$. -/
@[expose] def fixingWordLanguage : Set GraphWordInstance :=
  {I | Fixes (kernelNet I.graph.2) I.word}

lemma fixingWordLanguage_def :
    fixingWordLanguage = {I : GraphWordInstance | Fixes (kernelNet I.graph.2) I.word} := rfl

@[simp, grind =]
lemma mem_fixingWordLanguage_iff {I : GraphWordInstance} :
    I ∈ fixingWordLanguage ↔ Fixes (kernelNet I.graph.2) I.word := Iff.rfl

private noncomputable def evalKernelBitList (G : SimpleGraph.FinGraph) (cfg : List Bool)
    (v : ℕ) : Bool :=
  (List.range G.1).all fun u ↦
    !((SimpleGraph.encodeFinGraph G).getD (v * G.1 + u) false && cfg.getD u false)

private noncomputable def stepWordBitList (I : GraphWordInstance) (k : ℕ) (cfg : List Bool) :
    List Bool :=
  (List.range I.graph.1).map fun v ↦
    if (wordBits I).getD (k * I.graph.1 + v) false then
      evalKernelBitList I.graph cfg v
    else
      cfg.getD v false

private lemma evalKernelBitList_eq (G : SimpleGraph.FinGraph) (x : Fin G.1 → Bool)
    (cfg : List Bool) (hcfg : ∀ u : Fin G.1, cfg.getD u.1 false = x u) (v : Fin G.1) :
    evalKernelBitList G cfg v.1 = kernelNet G.2 x v := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [kernelNet_eq_true_iff]
  simp only [evalKernelBitList, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · intro hall u hadj
    rcases hall u.1 u.2 with hnotadj | hxu
    · have hbit := encodeFinGraph_getD_entry_fc G v u
      change (SimpleGraph.encodeFinGraph G).getD (v.1 * G.1 + u.1) false = _ at hbit
      rw [hbit, decide_eq_true hadj] at hnotadj
      exact Bool.noConfusion hnotadj
    · rwa [hcfg u] at hxu
  · intro h u hu
    by_cases hadj_bit : (SimpleGraph.encodeFinGraph G).getD (v.1 * G.1 + u) false = true
    · rw [encodeFinGraph_getD_entry_fc G v ⟨u, hu⟩, decide_eq_true_eq] at hadj_bit
      right
      rw [hcfg ⟨u, hu⟩]
      exact h ⟨u, hu⟩ hadj_bit
    · left; exact Bool.eq_false_iff.mpr hadj_bit

private lemma iterUnary_stepWordBitList_getD (I : GraphWordInstance)
    (x : Fin I.graph.1 → Bool) (cfg₀ : List Bool)
    (hcfg₀ : ∀ u : Fin I.graph.1, cfg₀.getD u.1 false = x u) :
    ∀ k ≤ I.word.length, ∀ u : Fin I.graph.1,
      (iterUnary (fun p : ((GraphWordInstance × List Bool) × ℕ) × List Bool ↦
        stepWordBitList p.1.1.1 p.1.2 p.2) Prod.snd (I, cfg₀) k).getD u.1 false =
        updateWord (kernelNet I.graph.2) (I.word.take k) x u := by
  intro k
  induction k with
  | zero =>
    intro _ u
    rw [iterUnary_zero, List.take_zero, updateWord_nil]
    exact hcfg₀ u
  | succ k ih =>
    intro hk u
    have hk_lt : k < I.word.length := Nat.lt_of_succ_le hk
    rw [iterUnary_succ, List.take_succ_eq_append_getElem hk_lt, updateWord_append,
      updateWord_singleton]
    let prev := iterUnary (fun p : ((GraphWordInstance × List Bool) × ℕ) × List Bool ↦
      stepWordBitList p.1.1.1 p.1.2 p.2) Prod.snd (I, cfg₀) k
    have hprev : ∀ z : Fin I.graph.1,
        prev.getD z.1 false = updateWord (kernelNet I.graph.2) (I.word.take k) x z :=
      ih (Nat.le_of_lt hk_lt)
    dsimp only [stepWordBitList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.2, Option.map_some,
      Option.getD_some, wordBits_getD_entry I hk_lt u]
    by_cases huv : u = I.word[k]
    · subst huv
      simp only [decide_true, ite_true, updateVertex_self]
      exact evalKernelBitList_eq I.graph _ prev hprev _
    · simp only [decide_eq_false huv, Bool.false_eq_true, ite_false]
      rw [updateVertex_of_ne (kernelNet I.graph.2) _ huv]
      exact hprev u

/-- `fixingWordLanguage` belongs to `InCoNP encodeGraphWord` (certificate: an initial configuration
`x` whose sequential update `K(G)^w(x)` is not a fixed point of `K(G)`). -/
theorem fixingWordLanguage_inCoNP : InCoNP encodeGraphWord fixingWordLanguage := by
  rw [inCoNP_iff_compl_inNP]
  let enc := encodeProdList encodeGraphWord (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encStep1 := encodeProdList encStep unaryUnit
  let encStep2 := encodeProdList encStep1 unaryUnit
  have hI : ComputableInPolyTime enc encodeGraphWord Prod.fst :=
    computableInPolyTime_fst encodeGraphWord (id : List Bool → List Bool)
  have hcfg0 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd encodeGraphWord (id : List Bool → List Bool)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.graph.1) :=
    hI.comp computableInPolyTime_numVertices_graphWord
  have hwlen : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.word.length) :=
    hI.comp computableInPolyTime_wordLen_graphWord
  have hgbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.graph) :=
    hI.comp computableInPolyTime_graphBits_graphWord
  have hwbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ wordBits p.1) :=
    hI.comp computableInPolyTime_wordBits_graphWord
  -- Step function computability
  have hn_s : ComputableInPolyTime encStep unaryUnit (fun p ↦ p.1.1.1.graph.1) :=
    ((computableInPolyTime_fst (encodeProdList enc unaryUnit) _).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hn
  have hn_s1 : ComputableInPolyTime encStep1 unaryUnit (fun q ↦ q.1.1.1.1.graph.1) :=
    (computableInPolyTime_fst encStep unaryUnit).comp hn_s
  have hgbits_s1 : ComputableInPolyTime encStep1 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1.graph) :=
    (((computableInPolyTime_fst encStep unaryUnit).comp
      (computableInPolyTime_fst (encodeProdList enc unaryUnit) _)).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hgbits
  have hwbits_s1 : ComputableInPolyTime encStep1 (id : List Bool → List Bool)
      (fun q ↦ wordBits q.1.1.1.1) :=
    (((computableInPolyTime_fst encStep unaryUnit).comp
      (computableInPolyTime_fst (encodeProdList enc unaryUnit) _)).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hwbits
  have hk_s1 : ComputableInPolyTime encStep1 unaryUnit (fun q ↦ q.1.1.2) :=
    ((computableInPolyTime_fst encStep unaryUnit).comp
      (computableInPolyTime_fst (encodeProdList enc unaryUnit) _)).comp
      (computableInPolyTime_snd enc unaryUnit)
  have hcfg_s1 : ComputableInPolyTime encStep1 (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst encStep unaryUnit).comp
      (computableInPolyTime_snd (encodeProdList enc unaryUnit) _)
  have hv_s1 : ComputableInPolyTime encStep1 unaryUnit (fun q ↦ q.2) :=
    computableInPolyTime_snd encStep unaryUnit
  have hidx_kv := (((hk_s1.prodMk hn_s1).comp computableInPolyTime_mul_unary).prodMk hv_s1).comp
    computableInPolyTime_add_unary
  have his_wk := (hwbits_s1.prodMk hidx_kv).comp computableInPolyTime_list_getD
  have hold_v := (hcfg_s1.prodMk hv_s1).comp computableInPolyTime_list_getD
  have hn_s2 : ComputableInPolyTime encStep2 unaryUnit (fun r ↦ r.1.1.1.1.1.graph.1) :=
    (computableInPolyTime_fst encStep1 unaryUnit).comp hn_s1
  have hgbits_s2 : ComputableInPolyTime encStep2 (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1.1.graph) :=
    (computableInPolyTime_fst encStep1 unaryUnit).comp hgbits_s1
  have hcfg_s2 : ComputableInPolyTime encStep2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (computableInPolyTime_fst encStep1 unaryUnit).comp hcfg_s1
  have hv_s2 : ComputableInPolyTime encStep2 unaryUnit (fun r ↦ r.1.2) :=
    (computableInPolyTime_fst encStep1 unaryUnit).comp hv_s1
  have hu_s2 : ComputableInPolyTime encStep2 unaryUnit (fun r ↦ r.2) :=
    computableInPolyTime_snd encStep1 unaryUnit
  have hidx_vu2 := (((hv_s2.prodMk hn_s2).comp computableInPolyTime_mul_unary).prodMk hu_s2).comp
    computableInPolyTime_add_unary
  have hadj_vu2 := (hgbits_s2.prodMk hidx_vu2).comp computableInPolyTime_list_getD
  have hcfg_u2 := (hcfg_s2.prodMk hu_s2).comp computableInPolyTime_list_getD
  have hker_v := hn_s1.forall_lt ((hadj_vu2.and hcfg_u2).not)
  have hnew_v := ComputableInPolyTime.ite his_wk hker_v hold_v
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun p ↦ stepWordBitList p.1.1.1 p.1.2 p.2) :=
    (hn_s.build_bool_list hnew_v).of_eq fun ⟨⟨⟨I, cfg₀⟩, k⟩, cfg⟩ ↦ by
      dsimp only [stepWordBitList, evalKernelBitList, Function.comp_apply, id_eq]
  have hfinal : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ iterUnary (fun q : ((GraphWordInstance × List Bool) × ℕ) × List Bool ↦
        stepWordBitList q.1.1.1 q.1.2 q.2) Prod.snd p p.1.word.length) :=
    hwlen.iterate_unary hcfg0 hstep Polynomial.X fun ⟨I, cfg₀⟩ j _ ↦ by
      have henc_len : (enc (I, cfg₀)).length = (encodeGraphWord I).length + cfg₀.length :=
        length_encodeProdList encodeGraphWord id (I, cfg₀)
      cases j with
      | zero =>
        rw [iterUnary_zero, Polynomial.eval_X, henc_len]
        exact Nat.le_add_left cfg₀.length (encodeGraphWord I).length
      | succ j =>
        rw [iterUnary_succ]
        dsimp only [stepWordBitList]
        rw [List.length_map, List.length_range, Polynomial.eval_X, henc_len,
          length_encodeGraphWord]
        have := Nat.le_mul_self I.graph.1
        omega
  -- Check if final configuration is NOT a fixed point: ∃ v < n, y_v != K(G)(y)_v
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1.graph.1) :=
    (computableInPolyTime_fst enc unaryUnit).comp hn
  have hy1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) _ :=
    (computableInPolyTime_fst enc unaryUnit).comp hfinal
  have hv1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (GraphWordInstance × List Bool) × ℕ ↦ p.2) :=
    computableInPolyTime_snd enc unaryUnit
  have hyv1 := (hy1.prodMk hv1).comp computableInPolyTime_list_getD
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.graph.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hn1
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.graph) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hgbits
  have hy2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) _ :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hy1
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphWordInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hv1
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((GraphWordInstance × List Bool) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hidx_f := (((hv2.prodMk hn2).comp computableInPolyTime_mul_unary).prodMk hu2).comp
    computableInPolyTime_add_unary
  have hadj_f := (hgbits2.prodMk hidx_f).comp computableInPolyTime_list_getD
  have hyu2 := (hy2.prodMk hu2).comp computableInPolyTime_list_getD
  have hkyv1 := hn1.forall_lt ((hadj_f.and hyu2).not)
  have hnotfp := hn.exists_lt (hyv1.beq_bool hkyv1).not
  refine inNP_iff.mpr ⟨Polynomial.X, _, hnotfp, fun I ↦ ?_⟩
  classical
  simp only [Set.mem_compl_iff, mem_fixingWordLanguage_iff, fixes_iff, funext_iff, not_forall,
    Polynomial.eval_X, List.any_eq_true, List.mem_range, Bool.not_eq_true',
    beq_eq_false_iff_ne, Function.comp_apply]
  constructor
  · rintro ⟨x, v, hne⟩
    let w : List Bool := (List.finRange I.graph.1).map x
    have hw_len : w.length ≤ (encodeGraphWord I).length := by
      rw [length_encodeGraphWord]
      simp only [w, List.length_map, List.length_finRange]
      have := Nat.le_mul_self I.graph.1
      omega
    have hw_getD : ∀ u : Fin I.graph.1, w.getD u.1 false = x u := fun u ↦ by
      simp [w, List.getD_eq_getElem?_getD, u.2]
    have hiter := iterUnary_stepWordBitList_getD I x w hw_getD I.word.length le_rfl
    simp only [List.take_length] at hiter
    have hker := evalKernelBitList_eq I.graph (updateWord (kernelNet I.graph.2) I.word x) _ hiter v
    refine ⟨w, hw_len, v.1, v.2, ?_⟩
    intro heq
    have h1 : updateWord (kernelNet I.graph.2) I.word x v =
        kernelNet I.graph.2 (updateWord (kernelNet I.graph.2) I.word x) v := by
      rw [← hiter v, ← hker]
      exact heq
    exact hne h1.symm
  · rintro ⟨w, _, v, hv, hne⟩
    let x : Fin I.graph.1 → Bool := fun u ↦ w.getD u.1 false
    have hiter := iterUnary_stepWordBitList_getD I x w (fun _ ↦ rfl) I.word.length le_rfl
    simp only [List.take_length] at hiter
    have hker := evalKernelBitList_eq I.graph (updateWord (kernelNet I.graph.2) I.word x) _ hiter
      ⟨v, hv⟩
    refine ⟨x, ⟨v, hv⟩, fun hfp ↦ hne ?_⟩
    change (iterUnary (fun q ↦ stepWordBitList q.1.1.1 q.1.2 q.2) Prod.snd (I, w)
        I.word.length).getD (⟨v, hv⟩ : Fin I.graph.1).1 false =
      evalKernelBitList I.graph
        (iterUnary (fun q ↦ stepWordBitList q.1.1.1 q.1.2 q.2) Prod.snd (I, w)
          I.word.length) v
    rw [hiter ⟨v, hv⟩, hker]
    exact hfp.symm

/-- The Theorem 1 Karp reduction `(G, S) ↦ (G, ω ++ ω)` from `fixingSetLanguage` to
`fixingWordLanguage`, where `ω` enumerates `S` in increasing vertex order. -/
@[expose] def fixingSetToFixingWord (I : GraphSubsetInstance) : GraphWordInstance where
  graph := I.graph
  word :=
    let ω := (List.finRange I.graph.1).filter fun v ↦ decide (v ∈ I.subset)
    ω ++ ω

/-- Exact soundness and completeness of `fixingSetToFixingWord`:
`fixingSetToFixingWord I ∈ fixingWordLanguage ↔ I ∈ fixingSetLanguage`. -/
theorem fixingSetToFixingWord_mem_iff (I : GraphSubsetInstance) :
    fixingSetToFixingWord I ∈ fixingWordLanguage ↔ I ∈ fixingSetLanguage := by
  rw [mem_fixingWordLanguage_iff, mem_fixingSetLanguage_iff, isFixingSet_iff]
  dsimp only [fixingSetToFixingWord]
  let ω := (List.finRange I.graph.1).filter fun v ↦ decide (v ∈ I.subset)
  have hω : visited ω = (I.subset : Set (Fin I.graph.1)) := by
    ext v
    simp [ω]
  exact fixes_append_self_iff_of_visited_eq hω

/-- `fixingSetToFixingWord` is computable in polynomial time from `encodeGraphSubset` to
`encodeGraphWord`. -/
theorem computableInPolyTime_fixingSetToFixingWord :
    ComputableInPolyTime encodeGraphSubset encodeGraphWord fixingSetToFixingWord := by
  let enc1 := encodeProdList encodeGraphSubset unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numVertices_graphSubset
  have hgbits0 := computableInPolyTime_graphBits_graphSubset
  have hsbits0 := computableInPolyTime_subsetBits_graphSubset
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.graph.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hn0
  have hsbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ subsetBits p.1) :=
    (computableInPolyTime_fst encodeGraphSubset unaryUnit).comp hsbits0
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun p : GraphSubsetInstance × ℕ ↦ p.2) :=
    computableInPolyTime_snd encodeGraphSubset unaryUnit
  have hinS1 := (hsbits1.prodMk hi1).comp computableInPolyTime_list_getD
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp hi1
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (GraphSubsetInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hblock : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ if (subsetBits p.1).getD p.2 false then
          (List.range p.1.graph.1).map fun j ↦ decide (j = p.2)
        else []) :=
    ComputableInPolyTime.ite hinS1
      (hn1.build_bool_list ((hj2.prodMk hi2).comp computableInPolyTime_eq_unary))
      (computableInPolyTime_const enc1 (id : List Bool → List Bool) [])
  have homega := hn0.build_flatMap_bool hblock
  have hwbits := (homega.prodMk homega).comp computableInPolyTime_list_append
  let rawEnc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime encodeGraphSubset rawEnc _ := hgbits0.prodMk hwbits
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have hω_eq :
      ((List.finRange I.graph.1).filter fun v ↦ decide (v ∈ I.subset)).flatMap
          (fun v ↦ (List.finRange I.graph.1).map fun u ↦ decide (u = v)) =
        (List.range I.graph.1).flatMap fun i ↦
          if (subsetBits I).getD i false then
            (List.range I.graph.1).map fun j ↦ decide (j = i)
          else [] := by
    have hflt : ∀ (L : List (Fin I.graph.1)),
        (L.filter fun v ↦ decide (v ∈ I.subset)).flatMap
          (fun v ↦ (List.finRange I.graph.1).map fun u ↦ decide (u = v)) =
        L.flatMap fun v ↦
          if decide (v ∈ I.subset) then
            (List.finRange I.graph.1).map fun u ↦ decide (u = v)
          else [] := fun L ↦ by
      induction L with
      | nil => rfl
      | cons a as ih =>
        by_cases ha : decide (a ∈ I.subset) = true
        · rw [List.filter_cons, List.flatMap_cons]
          simp only [ha, ↓reduceIte, List.flatMap_cons, ih]
        · rw [List.filter_cons, List.flatMap_cons]
          have haf : decide (a ∈ I.subset) = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    rw [hflt]
    refine flatMap_finRange_eq_range_fc I.graph.1 _ _ fun i ↦ ?_
    rw [subsetBits_getD_entry I i]
    by_cases hi : i ∈ I.subset
    · simp only [decide_eq_true hi, ↓reduceIte]
      refine map_finRange_eq_range_fc I.graph.1 _ _ fun j ↦ ?_
      rw [decide_eq_decide, Fin.ext_iff]
    · simp [decide_eq_false hi]
  have heq : encodeGraphWord (fixingSetToFixingWord I) =
      rawEnc
        (SimpleGraph.encodeFinGraph I.graph,
          ((List.range I.graph.1).flatMap fun i ↦
            if (subsetBits I).getD i false then
              (List.range I.graph.1).map fun j ↦ decide (j = i)
            else []) ++
          ((List.range I.graph.1).flatMap fun i ↦
            if (subsetBits I).getD i false then
              (List.range I.graph.1).map fun j ↦ decide (j = i)
            else [])) := by
    rw [encodeGraphWord_def]
    dsimp only [rawEnc]
    rw [encodeProdList_apply, encodeProdList_apply]
    congr 1
    congr 1
    rw [wordBits_def]
    dsimp only [fixingSetToFixingWord]
    rw [List.flatMap_append]
    congr 1
    exact congrArg₂ (· ++ ·) hω_eq hω_eq
  simpa [heq] using hout

/-- Polynomial-time many-one reduction from `fixingSetLanguage` to `fixingWordLanguage`. -/
theorem polyTimeManyOneReducible_fixingSet_fixingWord :
    PolyTimeManyOneReducible encodeGraphSubset encodeGraphWord
      fixingSetLanguage fixingWordLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨fixingSetToFixingWord, computableInPolyTime_fixingSetToFixingWord,
     fun I ↦ (fixingSetToFixingWord_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `fixingWordLanguageᶜ`. -/
theorem polyTimeManyOneReducible_threeSAT_fixingWord_compl :
    PolyTimeManyOneReducible encodeThreeSAT encodeGraphWord
      threeSATLanguage fixingWordLanguageᶜ := by
  have h1 : PolyTimeManyOneReducible encodeGraphSubset encodeGraphSubset
      dominionLanguage fixingSetLanguageᶜ := by
    simpa only [nonDominionLanguage_eq_compl_dominionLanguage, compl_compl] using
      polyTimeManyOneReducible_compl polyTimeManyOneReducible_nonDominion_fixingSet
  have h2 : PolyTimeManyOneReducible encodeGraphSubset encodeGraphWord
      fixingSetLanguageᶜ fixingWordLanguageᶜ :=
    polyTimeManyOneReducible_compl polyTimeManyOneReducible_fixingSet_fixingWord
  exact polyTimeManyOneReducible_threeSAT_dominion.trans (h1.trans h2)

/-- **Theorem 1**: the **Fixing Word** decision
problem is $\mathrm{coNP}$-complete. -/
theorem theorem_complexity_fixing_word_K : IsCoNPComplete encodeGraphWord fixingWordLanguage :=
  ⟨fixingWordLanguage_inCoNP,
   IsCoNPHard.of_compl_threeSAT_reducible polyTimeManyOneReducible_threeSAT_fixingWord_compl⟩

end FixingWordComplexity

/-! ### 2. Open Questions (`shortestFixingWordLength`, `permisLanguage`) and Concrete Witnesses -/

section QuestionsAndWitnesses

/-- Every finite graph `G` admits at least one fixing word for $\mathrm{K}(G)$ (namely `w ++ w` for
any permutation word `w` of `V`). -/
theorem exists_fixes_kernelNet {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ w : List V, Fixes (kernelNet G) w := by
  classical
  cases nonempty_fintype V
  let w : List V := Finset.univ.toList
  have hw : IsPermutationWord w := ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (by simp)⟩
  exact ⟨w ++ w, hw.fixes_append_self⟩

/-- **Question 1**: the optimization target
function assigning to any finite graph `G` the minimum length of a word fixing $\mathrm{K}(G)$. -/
noncomputable def shortestFixingWordLength {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    have hex : ∃ k : ℕ, ∃ w : List V, w.length = k ∧ Fixes (kernelNet G) w := by
      obtain ⟨w, hw⟩ := exists_fixes_kernelNet G
      exact ⟨w.length, w, rfl, hw⟩
    exact Nat.find hex

/-- For every finite graph `G`, `shortestFixingWordLength G ≤ 2 * Nat.card V` (attained or beaten
by `w ++ w` for any permutation `w` of `V`). -/
theorem shortestFixingWordLength_le_two_mul_card {V : Type*} [Finite V] (G : SimpleGraph V) :
    shortestFixingWordLength G ≤ 2 * Nat.card V := by
  classical
  cases nonempty_fintype V
  let w : List V := Finset.univ.toList
  have hw : IsPermutationWord w := ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (by simp)⟩
  have hlen : (w ++ w).length = 2 * Nat.card V := by
    simp [w, Nat.two_mul, Nat.card_eq_fintype_card]
  dsimp only [shortestFixingWordLength]
  exact Nat.find_min' _ ⟨w ++ w, hlen, hw.fixes_append_self⟩

/-- If `G` has a permis, then `shortestFixingWordLength G ≤ Nat.card V`. -/
theorem shortestFixingWordLength_le_card_of_hasPermis {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : HasPermis G) :
    shortestFixingWordLength G ≤ Nat.card V := by
  classical
  cases nonempty_fintype V
  obtain ⟨w, hw_perm, hw_fix⟩ := h
  have hlen : w.length = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have htoFinset : w.toFinset = Finset.univ := by
      ext v; simp [hw_perm.mem v]
    rw [← htoFinset, List.toFinset_card_of_nodup hw_perm.nodup]
  dsimp only [shortestFixingWordLength]
  exact Nat.find_min' _ ⟨w, hlen, hw_fix⟩

/-- **Question 2**: the decision language of finite simple graphs
`G : SimpleGraph.FinGraph` that admit a permis. -/
@[expose] def permisLanguage : Set SimpleGraph.FinGraph :=
  {G | HasPermis G.2}

@[simp, grind =]
lemma mem_permisLanguage_iff {G : SimpleGraph.FinGraph} :
    G ∈ permisLanguage ↔ HasPermis G.2 := Iff.rfl

/-- Concrete yes-instance (`(P_3, [0, 2, 1])`) and no-instance (`(P_3, [0, 1, 2])`) for
`fixingWordLanguage` from Section 3 (p. 5). -/
theorem exists_yes_and_no_fixingWordLanguage :
    (⟨⟨3, SimpleGraph.pathGraph 3⟩, [0, 2, 1]⟩ : GraphWordInstance) ∈ fixingWordLanguage ∧
      (⟨⟨3, SimpleGraph.pathGraph 3⟩, [0, 1, 2]⟩ : GraphWordInstance) ∉ fixingWordLanguage :=
  ⟨fixes_kernelNet_pathGraph_three_021, not_fixes_kernelNet_pathGraph_three_012⟩

/-- Concrete non-trivial yes-instance (`(P_3, {0, 1, 2})`) and no-instance (`(K_3, {1})`) for
`fixingSetLanguage`. -/
theorem exists_yes_and_no_fixingSetLanguage :
    (⟨⟨3, SimpleGraph.pathGraph 3⟩, Finset.univ⟩ : GraphSubsetInstance) ∈ fixingSetLanguage ∧
      (⟨⟨3, ⊤⟩, {1}⟩ : GraphSubsetInstance) ∉ fixingSetLanguage := by
  refine ⟨?_, ?_⟩
  · rw [mem_fixingSetLanguage_iff, isFixingSet_iff_exists_fixes]
    refine ⟨[0, 2, 1], ?_, fixes_kernelNet_pathGraph_three_021⟩
    ext v
    fin_cases v <;> simp
  · rw [mem_fixingSetLanguage_iff, isFixingSet_iff]
    rintro ⟨hvc, _⟩
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    rcases hvc hadj with h | h <;> simp at h

end QuestionsAndWitnesses

end Papers.arxiv_2307_05216
