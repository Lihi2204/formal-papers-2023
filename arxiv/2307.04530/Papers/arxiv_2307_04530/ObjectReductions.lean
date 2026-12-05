module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.Objects

/-!
# Positive Complexity Reductions, Bounded-Step Approximations, and Theorem 1

Formalizes all positive Kolmogorov complexity and total conditional Kolmogorov complexity reductions
from Section 1 and Figure 1 of Nikolay Vereshchagin, *"On information content in
certain objects"* (`arXiv:2307.04530v1`), building on `Papers.arxiv_2307_04530.Objects`:

- Direct Figure 1 total reductions (`L → N`, `\tilde{L} → \tilde{N}`, `LC → L`,
  `LC → N`, `L → H`, `LC → H`, `L → B`, `LC → B`, `G → H`).
- Primitive-recursive bounded-step approximations of all 10 objects, agreement above
  `busyBeaverTime c n`, and uniform total reductions to `encBB c n` (`X ≠ .G`).
- Proof of **Theorem 1** (, `plainComplexityCond_infoObject_le`,
  `plainComplexityCondOn_infoObject_le`, `plainComplexityCond_infoObject_machine_le`).
- Transitivity of `totalComplexityCond`, `totalComplexityCond_encG_encBB_le`,
  `totalComplexityCond_encBB_encB_le`, `totalComplexityCond_encBB_encLC_le`, Q2 positive answers
  (`totalComplexityCond_infoObject_large_le`), and Q1 positive answers
  (`totalComplexityCond_large_cross_le`, `totalComplexityCond_large_cross_machine_le`).

## Source correspondence

* Section 1 (`main-eng.tex`, lines 135–139, ): `plainComplexityCond_infoObject_le`,
  `plainComplexityCondOn_infoObject_le`, `plainComplexityCond_infoObject_machine_le`.
* Section 1 & Figure 1 (`main-eng.tex`, lines 179–206, ):
  `totalComplexityCond_large_cross_le`, `totalComplexityCond_infoObject_large_le`,
  `totalComplexityCond_encG_encBB_le`, `totalComplexityCond_encBB_encB_le`,
  `totalComplexityCond_encBB_encLC_le`, `totalComplexityCond_encN_encL_le`,
  `totalComplexityCond_encNtilde_encLtilde_le`, `totalComplexityCond_encH_encL_le`, and
  `totalComplexityCond_encH_encG_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability Encodable Denumerable Computable
open scoped KolmogorovComplexity

/-! ## Section 3: Direct Figure 1 Total Conditional Complexity Reductions -/
/-- Figure 1, $X = N, Y = L$: $CT(N^U_n \mid L^U_n) \le d$. -/
theorem totalComplexityCond_encN_encL_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encN U n) (encL U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le ([] : List (List Bool))
    (Primrec.list_length.comp Primrec.fst).to₂
  exact ⟨d, fun U n ↦ by rw [encN_def, encL_def, simpleWordCount_def]; exact hd _ n⟩
/-- Figure 1, $X = \tilde{N}, Y = \tilde{L}$:
$CT(\tilde{N}^U_n \mid \tilde{L}^U_n) \le d$. -/
theorem totalComplexityCond_encNtilde_encLtilde_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encNtilde U n) (encLtilde U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le ([] : List (List Bool))
    (Primrec.list_length.comp Primrec.fst).to₂
  exact ⟨d, fun U n ↦ by rw [encNtilde_def, encLtilde_def, haltingProgCount_def]; exact hd _ n⟩
/-- Figure 1, $X = L, Y = LC$: $CT(L^U_n \mid LC^U_n) \le d$. -/
theorem totalComplexityCond_encL_encLC_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encL U n) (encLC U n) ≤ d := by
  have hg : Primrec₂ (fun (LC : List (List Bool × ℕ)) (_ : ℕ) ↦ LC.map Prod.fst) :=
    Primrec.list_map Primrec.fst (Primrec.fst.comp Primrec.snd).to₂
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le [] hg
  exact ⟨d, fun U n ↦ by
    rw [encL_def, encLC_def, ← map_fst_simpleWordsWithComplexity]
    exact hd (simpleWordsWithComplexity U n) n⟩
/-- Figure 1, $X = N, Y = LC$: $CT(N^U_n \mid LC^U_n) \le d$. -/
theorem totalComplexityCond_encN_encLC_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encN U n) (encLC U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le ([] : List (List Bool × ℕ))
    (Primrec.list_length.comp Primrec.fst).to₂
  exact ⟨d, fun U n ↦ by
    rw [encN_def, encLC_def, simpleWordCount_def, ← length_simpleWordsWithComplexity]
    exact hd (simpleWordsWithComplexity U n) n⟩
/-- Extraction of the lexicographically first word of length `n` absent from `L`. -/
def lexFirstFromWordList (L : List (List Bool)) (n : ℕ) : List Bool :=
  ((wordsOfLength n).find? fun w ↦ !decide (w ∈ L)).getD (natAsString n)
lemma lexFirstFromWordList_def (L : List (List Bool)) (n : ℕ) :
    lexFirstFromWordList L n =
      ((wordsOfLength n).find? fun w ↦ !decide (w ∈ L)).getD (natAsString n) := by rfl
lemma primrec_lexFirstFromWordList : Primrec₂ lexFirstFromWordList :=
  Primrec.option_getD.comp (primrec_list_find? (primrec_wordsOfLength.comp Primrec.snd)
    (Primrec.not.comp (primrec_list_decide_mem Primrec.snd (Primrec.fst.comp Primrec.fst))).to₂)
    (primrec_natAsString.comp Primrec.snd)
/-- Figure 1, $X = H, Y = L$: $CT(H^U_n \mid L^U_n) \le d$. -/
theorem totalComplexityCond_encH_encL_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encH U n) (encL U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le [] primrec_lexFirstFromWordList
  exact ⟨d, fun U n ↦ by
    rw [encH_def, encL_def, lexFirstIncompressible_eq_find?_simpleWordList]
    exact hd (simpleWordList U n) n⟩
/-- Figure 1, $X = H, Y = LC$: $CT(H^U_n \mid LC^U_n) \le d$. -/
theorem totalComplexityCond_encH_encLC_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encH U n) (encLC U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le ([] : List (List Bool × ℕ))
    (primrec_lexFirstFromWordList.comp
      (Primrec.list_map Primrec.fst (Primrec.fst.comp Primrec.snd).to₂) Primrec.snd).to₂
  exact ⟨d, fun U n ↦ by
    rw [encH_def, encLC_def, lexFirstIncompressible_eq_find?_simpleWordList,
      ← map_fst_simpleWordsWithComplexity]
    exact hd (simpleWordsWithComplexity U n) n⟩
/-- Extraction of the maximal unary-word length from a word list `L`. -/
def maxSimpleFromWordList (L : List (List Bool)) (_ : ℕ) : ℕ :=
  maxLenList (L.filter fun x ↦ decide (x = natAsString x.length))
lemma maxSimpleFromWordList_def (L : List (List Bool)) (n : ℕ) :
    maxSimpleFromWordList L n =
      maxLenList (L.filter fun x ↦ decide (x = natAsString x.length)) := by rfl
lemma primrec_maxSimpleFromWordList : Primrec₂ maxSimpleFromWordList :=
  (primrec_maxLenList.comp (primrec_list_filter Primrec.id ((Primrec.eq.comp Primrec.snd
    (primrec_natAsString.comp (Primrec.list_length.comp Primrec.snd))).decide).to₂)).comp
    Primrec.fst
/-- Figure 1, $X = B, Y = L$: $CT(B^U_n \mid L^U_n) \le d$. -/
theorem totalComplexityCond_encB_encL_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encB U n) (encL U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le [] primrec_maxSimpleFromWordList
  exact ⟨d, fun U n ↦ by
    rw [encB_def, encL_def, maxSimpleNat_eq_maxLenList_simpleWordList]
    exact hd (simpleWordList U n) n⟩
/-- Figure 1, $X = B, Y = LC$: $CT(B^U_n \mid LC^U_n) \le d$. -/
theorem totalComplexityCond_encB_encLC_le :
    ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool) (n : ℕ),
      totalComplexityCond (encB U n) (encLC U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le ([] : List (List Bool × ℕ))
    (primrec_maxSimpleFromWordList.comp
      (Primrec.list_map Primrec.fst (Primrec.fst.comp Primrec.snd).to₂) Primrec.snd).to₂
  exact ⟨d, fun U n ↦ by
    rw [encB_def, encLC_def, maxSimpleNat_eq_maxLenList_simpleWordList,
      ← map_fst_simpleWordsWithComplexity]
    exact hd (simpleWordsWithComplexity U n) n⟩
/-- Extraction of the first incompressible word of length `n` from complexity graph `G`. -/
def lexFirstFromGraph (G : List (List Bool × ℕ)) (n : ℕ) : List Bool :=
  ((G.find? fun xc ↦ decide (n ≤ xc.2)).map Prod.fst).getD (natAsString n)
lemma lexFirstFromGraph_def (G : List (List Bool × ℕ)) (n : ℕ) :
    lexFirstFromGraph G n =
      ((G.find? fun xc ↦ decide (n ≤ xc.2)).map Prod.fst).getD (natAsString n) := by rfl
lemma primrec_lexFirstFromGraph : Primrec₂ lexFirstFromGraph :=
  Primrec.option_getD.comp (Primrec.option_map (primrec_list_find? Primrec.fst
    ((PrimrecRel.comp Primrec.nat_le (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).decide).to₂) (Primrec.fst.comp Primrec.snd).to₂)
    (primrec_natAsString.comp Primrec.snd)
/-- Figure 1, $X = H, Y = G$: $CT(H^U_n \mid G^U_n) \le d$ for all optimal plain
machines `U` and all `n : ℕ`. -/
theorem totalComplexityCond_encH_encG_le : ∃ d : ℕ, ∀ (U : List Bool → List Bool →. List Bool),
      IsOptimalPlainMachine U → ∀ n : ℕ, totalComplexityCond (encH U n) (encG U n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_encodeObj_le [] primrec_lexFirstFromGraph
  refine ⟨d, fun U hU n ↦ ?_⟩
  rw [encH_def, encG_def, lexFirstIncompressible_eq_find?_complexityGraphOnLength
    fun w _ ↦ plainComplexityCondOn_lt_top_of_isOptimalPlainMachine hU w []]
  exact hd (complexityGraphOnLength U n) n

/-! ## Section 4: Bounded-Step Approximations and $BB^c_n$ Reductions -/
private lemma find?_range_eq_some {n k : ℕ} {P : ℕ → Bool}
    (hk : k < n) (hP : P k = true) (hmin : ∀ j < k, P j = false) :
    (List.range n).find? P = some k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · rw [ih hlt]; rfl
    · subst heq
      have hnone : (List.range k).find? P = none :=
        List.find?_eq_none.mpr fun j hj ↦ by simp [hmin j (List.mem_range.mp hj)]
      rw [hnone]; simp [hP]
/-- Bounded-step halting time of program `p` on `[]` under Kleene code `c` up to step budget `t`. -/
def progHaltingTimeStep (c : Nat.Partrec.Code) (t : ℕ) (p : List Bool) : ℕ :=
  ((List.range (t + 1)).find? fun k ↦ (evalPlainStep c p [] k).isSome).getD 0
lemma progHaltingTimeStep_def (c : Nat.Partrec.Code) (t : ℕ) (p : List Bool) :
    progHaltingTimeStep c t p =
      ((List.range (t + 1)).find? fun k ↦ (evalPlainStep c p [] k).isSome).getD 0 := by rfl
lemma primrec_progHaltingTimeStep (c : Nat.Partrec.Code) : Primrec₂ (progHaltingTimeStep c) :=
  Primrec.option_getD.comp (primrec_list_find?
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
    (Primrec.option_isSome.comp ((primrec_evalPlainStep_code c).comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.const [])).pair Primrec.snd))).to₂)
    (Primrec.const 0)
lemma progHaltingTimeStep_eq {c : Nat.Partrec.Code} {n t : ℕ} {p : List Bool}
    (hp : p.length < n) (ht : busyBeaverTime c n ≤ t) :
    progHaltingTimeStep c t p = progHaltingTime c p := by
  by_cases hdom : (evalPlainCode c p []).Dom
  · have hlt : progHaltingTime c p < t + 1 :=
      Nat.lt_succ_of_le ((progHaltingTime_le_busyBeaverTime hp).trans ht)
    rcases mem_codeStepTime_iff.mp (progHaltingTime_mem_codeStepTime hdom) with ⟨hsome, hmin⟩
    have hfind : ((List.range (t + 1)).find? fun k ↦ (evalPlainStep c p [] k).isSome) =
        some (progHaltingTime c p) := find?_range_eq_some hlt hsome fun j hj ↦ by simp [hmin j hj]
    simp [progHaltingTimeStep_def, hfind]
  · have hnone : ((List.range (t + 1)).find? fun k ↦ (evalPlainStep c p [] k).isSome) = none :=
      List.find?_eq_none.mpr fun k _ ↦ by
        simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
        by_contra hne; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
        exact hdom (mem_evalPlainCode_of_mem_evalPlainStep hx).fst
    rw [progHaltingTimeStep_def, hnone, Option.getD_none,
      progHaltingTime_of_not_dom (mt codeStepTime_dom_iff.mp hdom)]
/-- Bounded-step approximation of `busyBeaverTime c n` at step budget `t`. -/
def busyBeaverTimeStep (c : Nat.Partrec.Code) (n t : ℕ) : ℕ :=
  (progsLengthLt n).foldr (fun p acc ↦ max (progHaltingTimeStep c t p) acc) 0
lemma busyBeaverTimeStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    busyBeaverTimeStep c n t =
      (progsLengthLt n).foldr (fun p acc ↦ max (progHaltingTimeStep c t p) acc) 0 := by rfl
lemma primrec_busyBeaverTimeStep (c : Nat.Partrec.Code) : Primrec₂ (busyBeaverTimeStep c) :=
  Primrec.list_foldr (primrec_progsLengthLt.comp Primrec.fst) (Primrec.const 0)
    (Primrec.nat_max.comp ((primrec_progHaltingTimeStep c).comp
      (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
private lemma foldr_max_eq_toFinset_sup {α : Type*} [DecidableEq α] (L : List α) (f : α → ℕ) :
    L.foldr (fun x acc ↦ max (f x) acc) 0 = L.toFinset.sup f := by
  induction L with | nil => simp | cons x xs ih => simp [ih]
lemma busyBeaverTimeStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    busyBeaverTimeStep c n t = busyBeaverTime c n := by
  rw [busyBeaverTimeStep_def, foldr_max_eq_toFinset_sup, toFinset_progsLengthLt,
    busyBeaverTime_def]
  exact Finset.sup_congr rfl fun p hp ↦ progHaltingTimeStep_eq (mem_stringsLengthLt.mp hp) ht
/-- Bounded-step approximation of `longestRunningProg c n` at step budget `t`. -/
def longestRunningProgStep (c : Nat.Partrec.Code) (n t : ℕ) : List Bool :=
  ((progsLengthLt n).find? fun p ↦ (evalPlainStep c p [] t).isSome &&
      decide (progHaltingTimeStep c t p = busyBeaverTimeStep c n t)).getD []
lemma longestRunningProgStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    longestRunningProgStep c n t =
      ((progsLengthLt n).find? fun p ↦ (evalPlainStep c p [] t).isSome &&
        decide (progHaltingTimeStep c t p = busyBeaverTimeStep c n t)).getD [] := by rfl
lemma primrec_longestRunningProgStep (c : Nat.Partrec.Code) :
    Primrec₂ (longestRunningProgStep c) :=
  Primrec.option_getD.comp (primrec_list_find? (primrec_progsLengthLt.comp Primrec.fst)
    (Primrec.and.comp (Primrec.option_isSome.comp ((primrec_evalPlainStep_code c).comp
      ((Primrec.snd.pair (Primrec.const [])).pair (Primrec.snd.comp Primrec.fst))))
      ((Primrec.eq.comp ((primrec_progHaltingTimeStep c).comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd) (Primrec.comp (primrec_busyBeaverTimeStep c) Primrec.fst)).decide)).to₂)
    (Primrec.const [])
lemma longestRunningProgStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    longestRunningProgStep c n t = longestRunningProg c n := by
  rw [longestRunningProgStep_def, longestRunningProg_def]; congr 1
  refine List.find?_congr fun p hp ↦ ?_; have hlt := mem_progsLengthLt.mp hp
  rw [progHaltingTimeStep_eq hlt ht, busyBeaverTimeStep_eq ht]
  by_cases hdom : (evalPlainCode c p []).Dom
  · have hsome := (evalPlainStep_isSome_iff_of_busyBeaverTime_le hlt ht).mpr hdom
    by_cases heq : progHaltingTime c p = busyBeaverTime c n <;> simp [hdom, hsome, heq]
  · simp [hdom, Bool.eq_false_iff.mpr (mt (evalPlainStep_isSome_iff_of_busyBeaverTime_le hlt ht).mp
      hdom)]
/-- Minimal length `< n` of a binary program outputting `x` within `t` steps on `[]` under `c`. -/
def minProgLenStep (c : Nat.Partrec.Code) (n t : ℕ) (x : List Bool) : Option ℕ :=
  (List.range n).find? fun k ↦
    (wordsOfLength k).any fun p ↦ decide (evalPlainStep c p [] t = some x)
lemma minProgLenStep_def (c : Nat.Partrec.Code) (n t : ℕ) (x : List Bool) :
    minProgLenStep c n t x = (List.range n).find? fun k ↦
      (wordsOfLength k).any fun p ↦ decide (evalPlainStep c p [] t = some x) := by rfl
lemma primrec_minProgLenStep (c : Nat.Partrec.Code) :
    Primrec (fun q : (ℕ × ℕ) × List Bool ↦ minProgLenStep c q.1.1 q.1.2 q.2) :=
  primrec_list_find? (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (primrec_list_any (primrec_wordsOfLength.comp Primrec.snd)
      ((Primrec.eq.comp ((primrec_evalPlainStep_code c).comp ((Primrec.snd.pair
        (Primrec.const [])).pair (Primrec.snd.comp (Primrec.fst.comp
          (Primrec.fst.comp Primrec.fst))))) (Primrec.option_some.comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).decide).to₂).to₂
lemma minProgLenStep_isSome_iff {c : Nat.Partrec.Code} {n t : ℕ} {x : List Bool} :
    (minProgLenStep c n t x).isSome = true ↔
      ∃ p ∈ progsLengthLt n, evalPlainStep c p [] t = some x := by
  simp only [minProgLenStep_def, Option.isSome_iff_exists]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨p, hp_mem, hp_eq⟩ ↦ ?_⟩
  · have hk_pred := List.find?_some
      (p := fun k ↦ (wordsOfLength k).any fun p ↦ decide (evalPlainStep c p [] t = some x)) hk
    rcases List.any_eq_true.mp hk_pred with ⟨p, hp_w, hp_eq⟩
    exact ⟨p, mem_progsLengthLt.mpr ((mem_wordsOfLength.mp hp_w).symm ▸
      List.mem_range.mp (List.mem_of_find?_eq_some hk)), of_decide_eq_true hp_eq⟩
  · refine Option.ne_none_iff_exists'.mp fun h ↦ ?_
    have hfalse :=
      List.find?_eq_none.mp h p.length (List.mem_range.mpr (mem_progsLengthLt.mp hp_mem))
    simp only [Bool.not_eq_true, List.any_eq_false] at hfalse
    have hdec := hfalse p (mem_wordsOfLength.mpr rfl); rw [decide_eq_true hp_eq] at hdec; cases hdec
lemma minProgLenStep_eq_some_of_busyBeaverTime_le {c : Nat.Partrec.Code} {n t : ℕ} {x : List Bool}
    (ht : busyBeaverTime c n ≤ t) (hx : plainComplexityOn (evalPlainCode c) x < n) :
    minProgLenStep c n t x = some (plainComplexityOn (evalPlainCode c) x).toNat := by
  obtain ⟨p, hp_len, hp_mem⟩ := exists_prog_plainComplexityOn (hx.trans_le le_top)
  have hp_lt : p.length < n := Nat.cast_lt.mp (hp_len.trans_lt hx)
  have htoNat : (plainComplexityOn (evalPlainCode c) x).toNat = p.length := by rw [← hp_len]; rfl
  rw [htoNat, minProgLenStep_def]; refine find?_range_eq_some hp_lt ?_ fun j hj ↦ ?_
  · rw [List.any_eq_true]
    exact ⟨p, mem_wordsOfLength.mpr rfl,
      decide_eq_true ((evalPlainStep_eq_some_iff_of_busyBeaverTime_le hp_lt ht).mpr hp_mem)⟩
  · rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨q, hq_w, hq_eq⟩
    have hle :=
      plainComplexityOn_le (mem_evalPlainCode_of_mem_evalPlainStep (of_decide_eq_true hq_eq))
    rw [← hp_len, Nat.cast_le, mem_wordsOfLength.mp hq_w] at hle; omega
/-- Bounded-step approximation of `haltingProgList (evalPlainCode c) n` at step budget `t`. -/
def haltingProgListStep (c : Nat.Partrec.Code) (n t : ℕ) : List (List Bool) :=
  (progsLengthLt n).filter fun p ↦ (evalPlainStep c p [] t).isSome
lemma haltingProgListStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    haltingProgListStep c n t =
      (progsLengthLt n).filter fun p ↦ (evalPlainStep c p [] t).isSome := by rfl
lemma primrec_haltingProgListStep (c : Nat.Partrec.Code) : Primrec₂ (haltingProgListStep c) :=
  primrec_list_filter (primrec_progsLengthLt.comp Primrec.fst) (Primrec.option_isSome.comp
    ((primrec_evalPlainStep_code c).comp
      ((Primrec.snd.pair (Primrec.const [])).pair (Primrec.snd.comp Primrec.fst)))).to₂
lemma nodup_haltingProgListStep (c : Nat.Partrec.Code) (n t : ℕ) :
    (haltingProgListStep c n t).Nodup := (nodup_progsLengthLt n).filter _
lemma haltingProgListStep_subset (c : Nat.Partrec.Code) (n t : ℕ) :
    (haltingProgListStep c n t).toFinset ⊆ (haltingProgList (evalPlainCode c) n).toFinset := by
  intro p hp; rw [List.mem_toFinset, haltingProgListStep_def, List.mem_filter] at hp
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hp.2; rw [List.mem_toFinset]
  exact (mem_haltingProgList (U := evalPlainCode c)).mpr
    ⟨mem_progsLengthLt.mp hp.1, (mem_evalPlainCode_of_mem_evalPlainStep hx).fst⟩
lemma haltingProgListStep_mono {c : Nat.Partrec.Code} {n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (haltingProgListStep c n t₁).toFinset ⊆ (haltingProgListStep c n t₂).toFinset := by
  intro p hp; rw [List.mem_toFinset, haltingProgListStep_def, List.mem_filter] at hp ⊢
  exact ⟨hp.1, by rw [evalPlainStep_eq_of_isSome_of_le ht hp.2]; exact hp.2⟩
lemma haltingProgListStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    haltingProgListStep c n t = haltingProgList (evalPlainCode c) n := by
  rw [haltingProgListStep_def, haltingProgList_def (evalPlainCode c)]
  refine List.filter_congr fun p hp ↦ ?_; have hlt := mem_progsLengthLt.mp hp
  by_cases hdom : (evalPlainCode c p []).Dom
  · simp [hdom, (evalPlainStep_isSome_iff_of_busyBeaverTime_le hlt ht).mpr hdom]
  · simp [hdom, Bool.eq_false_iff.mpr (mt (evalPlainStep_isSome_iff_of_busyBeaverTime_le hlt ht).mp
      hdom)]
/-- List of all outputs emitted within `t` steps by programs `p ∈ haltingProgListStep c n t`. -/
def outsStep (c : Nat.Partrec.Code) (n t : ℕ) : List (List Bool) :=
  (haltingProgListStep c n t).map fun p ↦ (evalPlainStep c p [] t).getD []
lemma outsStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    outsStep c n t = (haltingProgListStep c n t).map fun p ↦ (evalPlainStep c p [] t).getD [] :=
  by rfl
lemma primrec_outsStep (c : Nat.Partrec.Code) : Primrec₂ (outsStep c) :=
  Primrec.list_map (primrec_haltingProgListStep c) (Primrec.option_getD.comp
    ((primrec_evalPlainStep_code c).comp
      ((Primrec.snd.pair (Primrec.const [])).pair (Primrec.snd.comp Primrec.fst)))
    (Primrec.const [])).to₂
lemma mem_outsStep_of_evalPlainStep {c : Nat.Partrec.Code} {n t : ℕ} {p x : List Bool}
    (hp : p ∈ progsLengthLt n) (hx : evalPlainStep c p [] t = some x) : x ∈ outsStep c n t := by
  rw [outsStep_def, List.mem_map]; refine ⟨p, ?_, by simp [hx]⟩
  rw [haltingProgListStep_def, List.mem_filter, hx]; exact ⟨hp, rfl⟩
lemma outsStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    outsStep c n t = haltingOutputs (evalPlainCode c) n := by
  rw [outsStep_def, haltingOutputs_def (evalPlainCode c), haltingProgListStep_eq ht]
  refine List.map_congr_left fun p hp ↦ ?_
  rcases (mem_haltingProgList (U := evalPlainCode c)).mp hp with ⟨hp_lt, hdom⟩
  simp [hdom, (evalPlainStep_eq_some_iff_of_busyBeaverTime_le hp_lt ht).mpr (Part.get_mem hdom)]
/-- Bounded-step approximation of `simpleWordList (evalPlainCode c) n` at step budget `t`. -/
def simpleWordListStep (c : Nat.Partrec.Code) (n t : ℕ) : List (List Bool) :=
  (progsLengthLt (maxLenList (outsStep c n t) + 1)).filter fun x ↦ (minProgLenStep c n t x).isSome
lemma simpleWordListStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    simpleWordListStep c n t =
      (progsLengthLt (maxLenList (outsStep c n t) + 1)).filter fun x ↦
        (minProgLenStep c n t x).isSome := by rfl
lemma primrec_simpleWordListStep (c : Nat.Partrec.Code) : Primrec₂ (simpleWordListStep c) :=
  primrec_list_filter (primrec_progsLengthLt.comp
    (Primrec.nat_add.comp (primrec_maxLenList.comp (primrec_outsStep c)) (Primrec.const 1)))
    (Primrec.option_isSome.comp (primrec_minProgLenStep c)).to₂
lemma nodup_simpleWordListStep (c : Nat.Partrec.Code) (n t : ℕ) :
    (simpleWordListStep c n t).Nodup := (nodup_progsLengthLt _).filter _
@[simp, grind =] lemma mem_simpleWordListStep {c : Nat.Partrec.Code} {n t : ℕ} {x : List Bool} :
    x ∈ simpleWordListStep c n t ↔ ∃ p ∈ progsLengthLt n, evalPlainStep c p [] t = some x := by
  rw [simpleWordListStep_def, List.mem_filter, mem_progsLengthLt, minProgLenStep_isSome_iff,
    and_iff_right_iff_imp]; rintro ⟨p, hp, hx⟩
  exact Nat.lt_succ_of_le (length_le_maxLenList (mem_outsStep_of_evalPlainStep hp hx))
lemma simpleWordListStep_subset (c : Nat.Partrec.Code) (n t : ℕ) :
    (simpleWordListStep c n t).toFinset ⊆ (simpleWordList (evalPlainCode c) n).toFinset := by
  intro x hx; rw [List.mem_toFinset, mem_simpleWordListStep] at hx
  rcases hx with ⟨p, hp_mem, hp_eq⟩; rw [List.mem_toFinset]
  exact (mem_simpleWordList (U := evalPlainCode c)).mpr (plainComplexityOn_lt_iff.mpr
    ⟨p, Nat.cast_lt.mpr (mem_progsLengthLt.mp hp_mem),
      mem_evalPlainCode_of_mem_evalPlainStep hp_eq⟩)
lemma simpleWordListStep_mono {c : Nat.Partrec.Code} {n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (simpleWordListStep c n t₁).toFinset ⊆ (simpleWordListStep c n t₂).toFinset := by
  intro x hx; rw [List.mem_toFinset, mem_simpleWordListStep] at hx ⊢
  rcases hx with ⟨p, hp_mem, hp_eq⟩; exact ⟨p, hp_mem, evalPlainStep_mono ht hp_eq⟩
lemma simpleWordListStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    simpleWordListStep c n t = simpleWordList (evalPlainCode c) n := by
  rw [simpleWordListStep_def, simpleWordList_def (evalPlainCode c), outsStep_eq ht]
  refine List.filter_congr fun x _ ↦ ?_
  by_cases h : plainComplexityOn (evalPlainCode c) x < n
  · obtain ⟨p, hp_len, hp_mem⟩ := plainComplexityOn_lt_iff.mp h
    have hp_lt : p.length < n := Nat.cast_lt.mp hp_len
    simp [h, minProgLenStep_isSome_iff.mpr
      ⟨p, mem_progsLengthLt.mpr hp_lt,
        (evalPlainStep_eq_some_iff_of_busyBeaverTime_le hp_lt ht).mpr hp_mem⟩]
  · have hnsome : (minProgLenStep c n t x).isSome = false := by
      rw [Bool.eq_false_iff, ne_eq, minProgLenStep_isSome_iff]; rintro ⟨p, hp_mem, hp_eq⟩
      exact h (plainComplexityOn_lt_iff.mpr ⟨p, Nat.cast_lt.mpr (mem_progsLengthLt.mp hp_mem),
        mem_evalPlainCode_of_mem_evalPlainStep hp_eq⟩)
    simp [h, hnsome]
/-- Bounded-step approximation of `simpleWordsWithComplexity (evalPlainCode c) n` at step `t`. -/
def simpleWordsWithComplexityStep (c : Nat.Partrec.Code) (n t : ℕ) : List (List Bool × ℕ) :=
  (simpleWordListStep c n t).map fun x ↦ (x, (minProgLenStep c n t x).getD 0)
lemma simpleWordsWithComplexityStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    simpleWordsWithComplexityStep c n t =
      (simpleWordListStep c n t).map fun x ↦ (x, (minProgLenStep c n t x).getD 0) := by rfl
lemma primrec_simpleWordsWithComplexityStep (c : Nat.Partrec.Code) :
    Primrec₂ (simpleWordsWithComplexityStep c) :=
  Primrec.list_map (primrec_simpleWordListStep c)
    (Primrec.snd.pair (Primrec.option_getD.comp (primrec_minProgLenStep c) (Primrec.const 0))).to₂
lemma simpleWordsWithComplexityStep_eq {c : Nat.Partrec.Code} {n t : ℕ}
    (ht : busyBeaverTime c n ≤ t) :
    simpleWordsWithComplexityStep c n t = simpleWordsWithComplexity (evalPlainCode c) n := by
  rw [simpleWordsWithComplexityStep_def, simpleWordsWithComplexity_def (evalPlainCode c),
    simpleWordListStep_eq ht]
  refine List.map_congr_left fun x hx ↦ ?_
  rw [minProgLenStep_eq_some_of_busyBeaverTime_le ht ((mem_simpleWordList (U := evalPlainCode c)).mp
    hx), Option.getD_some]
/-- Bounded-step approximation of `complexityGraphOnLength (evalPlainCode c) n` at step `t` with
program-length margin `c₀`. -/
def complexityGraphOnLengthStep (c : Nat.Partrec.Code) (c₀ n t : ℕ) : List (List Bool × ℕ) :=
  (wordsOfLength n).map fun x ↦ (x, (minProgLenStep c (n + c₀) t x).getD 0)
lemma complexityGraphOnLengthStep_def (c : Nat.Partrec.Code) (c₀ n t : ℕ) :
    complexityGraphOnLengthStep c c₀ n t =
      (wordsOfLength n).map fun x ↦ (x, (minProgLenStep c (n + c₀) t x).getD 0) := by rfl
lemma primrec_complexityGraphOnLengthStep (c : Nat.Partrec.Code) (c₀ : ℕ) :
    Primrec₂ (complexityGraphOnLengthStep c c₀) :=
  Primrec.list_map (primrec_wordsOfLength.comp Primrec.fst) (Primrec.snd.pair
    (Primrec.option_getD.comp ((primrec_minProgLenStep c).comp (((Primrec.nat_add.comp
      (Primrec.fst.comp Primrec.fst) (Primrec.const c₀)).pair
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)) (Primrec.const 0))).to₂
lemma complexityGraphOnLengthStep_eq {c : Nat.Partrec.Code} {c₀ n t : ℕ}
    (hc₀ : ∀ w ∈ wordsOfLength n, plainComplexityOn (evalPlainCode c) w < n + c₀)
    (ht : busyBeaverTime c (n + c₀) ≤ t) :
    complexityGraphOnLengthStep c c₀ n t = complexityGraphOnLength (evalPlainCode c) n := by
  rw [complexityGraphOnLengthStep_def, complexityGraphOnLength_def (evalPlainCode c)]
  refine List.map_congr_left fun w hw ↦ ?_
  rw [minProgLenStep_eq_some_of_busyBeaverTime_le ht (hc₀ w hw), Option.getD_some]
/-- Bounded-step approximation of `lexFirstIncompressible (evalPlainCode c) n` at step `t`. -/
def lexFirstUnproducedStep (c : Nat.Partrec.Code) (n t : ℕ) : List Bool :=
  lexFirstFromWordList (simpleWordListStep c n t) n
lemma lexFirstUnproducedStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    lexFirstUnproducedStep c n t = lexFirstFromWordList (simpleWordListStep c n t) n := by rfl
lemma primrec_lexFirstUnproducedStep (c : Nat.Partrec.Code) :
    Primrec₂ (lexFirstUnproducedStep c) :=
  (primrec_lexFirstFromWordList.comp (primrec_simpleWordListStep c) Primrec.fst).to₂
lemma lexFirstUnproducedStep_eq_of_toFinset_eq {c : Nat.Partrec.Code} {n t : ℕ}
    (heq : (simpleWordListStep c n t).toFinset = (simpleWordList (evalPlainCode c) n).toFinset) :
    lexFirstUnproducedStep c n t = lexFirstIncompressible (evalPlainCode c) n := by
  rw [lexFirstUnproducedStep_def, lexFirstFromWordList_def,
    lexFirstIncompressible_eq_find?_simpleWordList (evalPlainCode c) n]
  congr 1; refine List.find?_congr fun w _ ↦ ?_
  have hmem : w ∈ simpleWordListStep c n t ↔ w ∈ simpleWordList (evalPlainCode c) n := by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
  by_cases h : w ∈ simpleWordList (evalPlainCode c) n <;> simp [h, hmem]
lemma lexFirstUnproducedStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    lexFirstUnproducedStep c n t = lexFirstIncompressible (evalPlainCode c) n :=
  lexFirstUnproducedStep_eq_of_toFinset_eq (by rw [simpleWordListStep_eq ht])
/-- Bounded-step approximation of `maxSimpleNat (evalPlainCode c) n` at step `t`. -/
def maxSimpleNatStep (c : Nat.Partrec.Code) (n t : ℕ) : ℕ :=
  maxSimpleFromWordList (simpleWordListStep c n t) n
lemma maxSimpleNatStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    maxSimpleNatStep c n t = maxSimpleFromWordList (simpleWordListStep c n t) n := by rfl
lemma primrec_maxSimpleNatStep (c : Nat.Partrec.Code) : Primrec₂ (maxSimpleNatStep c) :=
  (primrec_maxSimpleFromWordList.comp (primrec_simpleWordListStep c) Primrec.fst).to₂
lemma maxSimpleNatStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    maxSimpleNatStep c n t = maxSimpleNat (evalPlainCode c) n := by
  rw [maxSimpleNatStep_def, simpleWordListStep_eq ht, maxSimpleFromWordList_def,
    ← maxSimpleNat_eq_maxLenList_simpleWordList (evalPlainCode c) n]
/-- Bounded-step approximation of `simpleWordCount (evalPlainCode c) n` at step `t`. -/
def simpleWordCountStep (c : Nat.Partrec.Code) (n t : ℕ) : ℕ := (simpleWordListStep c n t).length
lemma simpleWordCountStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    simpleWordCountStep c n t = (simpleWordListStep c n t).length := by rfl
lemma primrec_simpleWordCountStep (c : Nat.Partrec.Code) : Primrec₂ (simpleWordCountStep c) :=
  Primrec.list_length.comp (primrec_simpleWordListStep c)
lemma simpleWordCountStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    simpleWordCountStep c n t = simpleWordCount (evalPlainCode c) n := by
  rw [simpleWordCountStep_def, simpleWordListStep_eq ht, simpleWordCount_def (evalPlainCode c)]
/-- Bounded-step approximation of `haltingProgCount (evalPlainCode c) n` at step `t`. -/
def haltingProgCountStep (c : Nat.Partrec.Code) (n t : ℕ) : ℕ := (haltingProgListStep c n t).length
lemma haltingProgCountStep_def (c : Nat.Partrec.Code) (n t : ℕ) :
    haltingProgCountStep c n t = (haltingProgListStep c n t).length := by rfl
lemma primrec_haltingProgCountStep (c : Nat.Partrec.Code) : Primrec₂ (haltingProgCountStep c) :=
  Primrec.list_length.comp (primrec_haltingProgListStep c)
lemma haltingProgCountStep_eq {c : Nat.Partrec.Code} {n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    haltingProgCountStep c n t = haltingProgCount (evalPlainCode c) n := by
  rw [haltingProgCountStep_def, haltingProgListStep_eq ht, haltingProgCount_def (evalPlainCode c)]
/-- Unified bounded-step approximation of `infoObjectEnc X c n` at step budget `t` (with
complexity margin `c₀` for `X = .G`). -/
def infoObjectEncStep (X : InfoObject) (c : Nat.Partrec.Code) (c₀ n t : ℕ) : List Bool :=
  match X with
  | .B => encodeObj (maxSimpleNatStep c n t) n | .BB => encodeObj (busyBeaverTimeStep c n t) n
  | .T => encodeObj (longestRunningProgStep c n t) n
  | .LC => encodeObj (simpleWordsWithComplexityStep c n t) n
  | .L => encodeObj (simpleWordListStep c n t) n
  | .Ltilde => encodeObj (haltingProgListStep c n t) n
  | .G => encodeObj (complexityGraphOnLengthStep c c₀ n t) n
  | .H => encodeObj (lexFirstUnproducedStep c n t) n
  | .N => encodeObj (simpleWordCountStep c n t) n
  | .Ntilde => encodeObj (haltingProgCountStep c n t) n
lemma infoObjectEncStep_def (X : InfoObject) (c : Nat.Partrec.Code) (c₀ n t : ℕ) :
    infoObjectEncStep X c c₀ n t =
      match X with
      | .B => encodeObj (maxSimpleNatStep c n t) n | .BB => encodeObj (busyBeaverTimeStep c n t) n
      | .T => encodeObj (longestRunningProgStep c n t) n
      | .LC => encodeObj (simpleWordsWithComplexityStep c n t) n
      | .L => encodeObj (simpleWordListStep c n t) n
      | .Ltilde => encodeObj (haltingProgListStep c n t) n
      | .G => encodeObj (complexityGraphOnLengthStep c c₀ n t) n
      | .H => encodeObj (lexFirstUnproducedStep c n t) n
      | .N => encodeObj (simpleWordCountStep c n t) n
      | .Ntilde => encodeObj (haltingProgCountStep c n t) n := by rfl
lemma primrec_infoObjectEncStep (X : InfoObject) (c : Nat.Partrec.Code) (c₀ : ℕ) :
    Primrec₂ (infoObjectEncStep X c c₀) := by
  cases X
  · exact primrec_encodeObj.comp (primrec_maxSimpleNatStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_busyBeaverTimeStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_longestRunningProgStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_simpleWordsWithComplexityStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_simpleWordListStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_haltingProgListStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_complexityGraphOnLengthStep c c₀) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_lexFirstUnproducedStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_simpleWordCountStep c) Primrec.fst
  · exact primrec_encodeObj.comp (primrec_haltingProgCountStep c) Primrec.fst
lemma infoObjectEncStep_eq_of_ne_G {X : InfoObject} (hX : X ≠ .G)
    {c : Nat.Partrec.Code} {c₀ n t : ℕ} (ht : busyBeaverTime c n ≤ t) :
    infoObjectEncStep X c c₀ n t = infoObjectEnc X c n := by
  cases X <;> simp only [infoObjectEncStep_def, infoObjectEnc_B, infoObjectEnc_BB,
    infoObjectEnc_T, infoObjectEnc_LC, infoObjectEnc_L, infoObjectEnc_Ltilde,
    infoObjectEnc_H, infoObjectEnc_N, infoObjectEnc_Ntilde]
  · rw [maxSimpleNatStep_eq ht]; exact (encB_def _ _).symm
  · rw [busyBeaverTimeStep_eq ht]; exact (encBB_def _ _).symm
  · rw [longestRunningProgStep_eq ht]; exact (encT_def _ _).symm
  · rw [simpleWordsWithComplexityStep_eq ht]; exact (encLC_def _ _).symm
  · rw [simpleWordListStep_eq ht]; exact (encL_def _ _).symm
  · rw [haltingProgListStep_eq ht]; exact (encLtilde_def _ _).symm
  · exact absurd rfl hX
  · rw [lexFirstUnproducedStep_eq ht]; exact (encH_def _ _).symm
  · rw [simpleWordCountStep_eq ht]; exact (encN_def _ _).symm
  · rw [haltingProgCountStep_eq ht]; exact (encNtilde_def _ _).symm
/-- Uniform reduction from any `X ≠ .G` to `encBB c n` under total conditional complexity. -/
theorem totalComplexityCond_infoObjectEnc_encBB_le {X : InfoObject} (hX : X ≠ .G)
    (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (infoObjectEnc X c n) (encBB c n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_apply_le ((primrec_infoObjectEncStep X c 0).comp
    primrec_decodeObjNat (Primrec.option_getD.comp (primrec_decodeObjVal ℕ)
      (Primrec.const 0))).to_comp
  exact ⟨d, fun n ↦ by
    simpa [encBB_def, infoObjectEncStep_eq_of_ne_G (c := c) (c₀ := 0) (n := n) hX le_rfl]
      using hd (encBB c n)⟩
/-- Figure 1, $X = T, Y = BB$: $CT(T^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encT_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encT c n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .T) (by decide) c
  simpa only [infoObjectEnc_T] using h
/-- Figure 1, $X = LC, Y = BB$: $CT(LC^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encLC_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encLC (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .LC) (by decide) c
  simpa only [infoObjectEnc_LC] using h
/-- Figure 1, $X = L, Y = BB$: $CT(L^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encL_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encL (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .L) (by decide) c
  simpa only [infoObjectEnc_L] using h
/-- Figure 1, $X = \tilde{L}, Y = BB$: $CT(\tilde{L}^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encLtilde_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encLtilde (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .Ltilde) (by decide) c
  simpa only [infoObjectEnc_Ltilde] using h
/-- Figure 1, $X = B, Y = BB$: $CT(B^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encB_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encB (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .B) (by decide) c
  simpa only [infoObjectEnc_B] using h
/-- Figure 1, $X = H, Y = BB$: $CT(H^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encH_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encH (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .H) (by decide) c
  simpa only [infoObjectEnc_H] using h
/-- Figure 1, $X = N, Y = BB$: $CT(N^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encN_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encN (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .N) (by decide) c
  simpa only [infoObjectEnc_N] using h
/-- Figure 1, $X = \tilde{N}, Y = BB$: $CT(\tilde{N}^c_n \mid BB^c_n) \le d$. -/
theorem totalComplexityCond_encNtilde_encBB_le (c : Nat.Partrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encNtilde (evalPlainCode c) n) (encBB c n) ≤ d := by
  have h := totalComplexityCond_infoObjectEnc_encBB_le (X := .Ntilde) (by decide) c
  simpa only [infoObjectEnc_Ntilde] using h

/-! ## Section 5: Proof of Theorem 1 -/
/-- Step 1 of Theorem 1: for any `X : InfoObject` and optimal plain Kleene code `cU`, there exists
a constant margin `c₀ : ℕ` such that `infoObjectEncStep X cU c₀ n t = infoObjectEnc X cU n` for
all `n : ℕ` and all step budgets `t ≥ busyBeaverTime cU (n + c₀)`. -/
lemma exists_margin_infoObjectEncStep_eq (X : InfoObject) (cU : Nat.Partrec.Code)
    (hU : IsOptimalPlainMachine (evalPlainCode cU)) :
    ∃ c₀ : ℕ, ∀ n t : ℕ, busyBeaverTime cU (n + c₀) ≤ t →
      infoObjectEncStep X cU c₀ n t = infoObjectEnc X cU n := by
  obtain ⟨d₀, hd₀⟩ := hU.2 (fun p _ ↦ Part.some p) isPlainMachine_fst
  refine ⟨d₀ + 1, fun n t ht ↦ ?_⟩
  by_cases hX : X = .G
  · subst hX
    have hc₀ : ∀ w ∈ wordsOfLength n,
        plainComplexityOn (evalPlainCode cU) w < (n + (d₀ + 1) : ℕ) := fun w hw ↦ by
      have hle : plainComplexityCondOn (fun p _ ↦ Part.some p) w [] ≤ w.length :=
        plainComplexityCondOn_le (Part.mem_some w)
      have h1 : plainComplexityOn (evalPlainCode cU) w ≤ (n : ℕ∞) + (d₀ : ℕ∞) := by
        rw [← mem_wordsOfLength.mp hw]; exact (hd₀ w []).trans (by gcongr)
      exact h1.trans_lt (by rw [← Nat.cast_add, Nat.cast_lt]; omega)
    rw [infoObjectEncStep_def, complexityGraphOnLengthStep_eq hc₀ ht, infoObjectEnc_G]
    exact (encG_def _ _).symm
  · exact infoObjectEncStep_eq_of_ne_G hX
      ((busyBeaverTime_mono cU (Nat.le_add_right n (d₀ + 1))).trans ht)
/-- Diagonal witness word associated to `Y : InfoObject`, Kleene code `cV`, and `(t, m)`. -/
def diagWitness (Y : InfoObject) (cV : Nat.Partrec.Code) (tm : ℕ × ℕ) : List Bool :=
  match Y with | .B => natAsString (tm.1 + 1) | _ => lexFirstUnproducedStep cV tm.2 tm.1
lemma diagWitness_def (Y : InfoObject) (cV : Nat.Partrec.Code) (tm : ℕ × ℕ) :
    diagWitness Y cV tm =
      match Y with | .B => natAsString (tm.1 + 1) | _ => lexFirstUnproducedStep cV tm.2 tm.1 := by
  rfl
lemma primrec_diagWitness (Y : InfoObject) (cV : Nat.Partrec.Code) :
    Primrec (diagWitness Y cV) := by
  cases Y
  · exact primrec_natAsString.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  all_goals exact (primrec_lexFirstUnproducedStep cV).comp Primrec.snd Primrec.fst
/-- Partial recursive step-bound extractor $\tau_{Y, c_V}$ from an encoded object
`u : List Bool`. -/
def extractBound (Y : InfoObject) (cV : Nat.Partrec.Code) (p₀ : List Bool) (t₀ : ℕ)
    (u : List Bool) : Part ℕ :=
  let m := decodeObjNat u
  match Y with
  | .B => Part.some ((decodeObjVal ℕ u).getD 0) | .BB => Part.some ((decodeObjVal ℕ u).getD 0)
  | .T => (codeStepTime cV
      (if m ≤ p₀.length then p₀ else (decodeObjVal (List Bool) u).getD []) []).map (· + t₀)
  | .LC => Nat.rfind fun t ↦ Part.some (decide
      (((decodeObjVal (List (List Bool × ℕ)) u).getD []).length ≤ simpleWordCountStep cV m t))
  | .L => Nat.rfind fun t ↦ Part.some (decide
      (((decodeObjVal (List (List Bool)) u).getD []).length ≤ simpleWordCountStep cV m t))
  | .N => Nat.rfind fun t ↦ Part.some (decide
      ((decodeObjVal ℕ u).getD 0 ≤ simpleWordCountStep cV m t))
  | .Ltilde => Nat.rfind fun t ↦ Part.some (decide
      (((decodeObjVal (List (List Bool)) u).getD []).length ≤ haltingProgCountStep cV m t))
  | .Ntilde => Nat.rfind fun t ↦ Part.some (decide
      ((decodeObjVal ℕ u).getD 0 ≤ haltingProgCountStep cV m t))
  | .G => Nat.rfind fun t ↦ Part.some (decide (lexFirstUnproducedStep cV m t =
      lexFirstFromGraph ((decodeObjVal (List (List Bool × ℕ)) u).getD []) m))
  | .H => Nat.rfind fun t ↦ Part.some (decide
      (lexFirstUnproducedStep cV m t = (decodeObjVal (List Bool) u).getD (natAsString m)))
lemma extractBound_def (Y : InfoObject) (cV : Nat.Partrec.Code) (p₀ : List Bool) (t₀ : ℕ)
    (u : List Bool) :
    extractBound Y cV p₀ t₀ u =
      let m := decodeObjNat u
      match Y with
      | .B => Part.some ((decodeObjVal ℕ u).getD 0) | .BB => Part.some ((decodeObjVal ℕ u).getD 0)
      | .T => (codeStepTime cV
          (if m ≤ p₀.length then p₀ else (decodeObjVal (List Bool) u).getD []) []).map (· + t₀)
      | .LC => Nat.rfind fun t ↦ Part.some (decide
          (((decodeObjVal (List (List Bool × ℕ)) u).getD []).length ≤ simpleWordCountStep cV m t))
      | .L => Nat.rfind fun t ↦ Part.some (decide
          (((decodeObjVal (List (List Bool)) u).getD []).length ≤ simpleWordCountStep cV m t))
      | .N => Nat.rfind fun t ↦ Part.some (decide
          ((decodeObjVal ℕ u).getD 0 ≤ simpleWordCountStep cV m t))
      | .Ltilde => Nat.rfind fun t ↦ Part.some (decide
          (((decodeObjVal (List (List Bool)) u).getD []).length ≤ haltingProgCountStep cV m t))
      | .Ntilde => Nat.rfind fun t ↦ Part.some (decide
          ((decodeObjVal ℕ u).getD 0 ≤ haltingProgCountStep cV m t))
      | .G => Nat.rfind fun t ↦ Part.some (decide (lexFirstUnproducedStep cV m t =
          lexFirstFromGraph ((decodeObjVal (List (List Bool × ℕ)) u).getD []) m))
      | .H => Nat.rfind fun t ↦ Part.some (decide (lexFirstUnproducedStep cV m t =
          (decodeObjVal (List Bool) u).getD (natAsString m))) := by rfl
lemma partrec_extractBound (Y : InfoObject) (cV : Nat.Partrec.Code) (p₀ : List Bool) (t₀ : ℕ) :
    Partrec (extractBound Y cV p₀ t₀) := by
  have hm : Primrec (fun ut : List Bool × ℕ ↦ decodeObjNat ut.1) :=
    primrec_decodeObjNat.comp Primrec.fst
  have hnat : Primrec (fun ut : List Bool × ℕ ↦ (decodeObjVal ℕ ut.1).getD 0) :=
    Primrec.option_getD.comp ((primrec_decodeObjVal ℕ).comp Primrec.fst) (Primrec.const 0)
  have hlist : Primrec (fun ut : List Bool × ℕ ↦
      ((decodeObjVal (List (List Bool)) ut.1).getD []).length) :=
    Primrec.list_length.comp (Primrec.option_getD.comp
      ((primrec_decodeObjVal (List (List Bool))).comp Primrec.fst)
      (Primrec.const ([] : List (List Bool))))
  have hGlist : Primrec (fun ut : List Bool × ℕ ↦
      (decodeObjVal (List (List Bool × ℕ)) ut.1).getD []) :=
    Primrec.option_getD.comp ((primrec_decodeObjVal (List (List Bool × ℕ))).comp Primrec.fst)
      (Primrec.const ([] : List (List Bool × ℕ)))
  cases Y
  · exact (Primrec.option_getD.comp (primrec_decodeObjVal ℕ) (Primrec.const 0)).to_comp.partrec
  · exact (Primrec.option_getD.comp (primrec_decodeObjVal ℕ) (Primrec.const 0)).to_comp.partrec
  · have hprog : Primrec (fun u : List Bool ↦
        if decodeObjNat u ≤ p₀.length then p₀ else (decodeObjVal (List Bool) u).getD []) :=
      Primrec.ite (PrimrecRel.comp Primrec.nat_le primrec_decodeObjNat (Primrec.const p₀.length))
        (Primrec.const p₀) (Primrec.option_getD.comp (primrec_decodeObjVal (List Bool))
          (Primrec.const ([] : List Bool)))
    exact Partrec.map ((partrec_codeStepTime_code cV).comp hprog.to_comp
        (Computable.const ([] : List Bool) : Computable fun _ : List Bool ↦ ([] : List Bool)))
      ((Primrec.nat_add.comp (Primrec.snd : Primrec fun q : List Bool × ℕ ↦ q.2)
        (Primrec.const t₀)).to_comp.to₂)
  · exact Partrec.rfind ((PrimrecRel.comp Primrec.nat_le (Primrec.list_length.comp hGlist)
      ((primrec_simpleWordCountStep cV).comp hm Primrec.snd)).decide).to_comp.partrec
  · exact Partrec.rfind ((PrimrecRel.comp Primrec.nat_le hlist
      ((primrec_simpleWordCountStep cV).comp hm Primrec.snd)).decide).to_comp.partrec
  · exact Partrec.rfind ((PrimrecRel.comp Primrec.nat_le hlist
      ((primrec_haltingProgCountStep cV).comp hm Primrec.snd)).decide).to_comp.partrec
  · exact Partrec.rfind ((Primrec.eq.comp ((primrec_lexFirstUnproducedStep cV).comp hm Primrec.snd)
      (primrec_lexFirstFromGraph.comp hGlist hm)).decide).to_comp.partrec
  · exact Partrec.rfind ((Primrec.eq.comp ((primrec_lexFirstUnproducedStep cV).comp hm Primrec.snd)
      (Primrec.option_getD.comp ((primrec_decodeObjVal (List Bool)).comp Primrec.fst)
        (primrec_natAsString.comp hm))).decide).to_comp.partrec
  · exact Partrec.rfind ((PrimrecRel.comp Primrec.nat_le hnat
      ((primrec_simpleWordCountStep cV).comp hm Primrec.snd)).decide).to_comp.partrec
  · exact Partrec.rfind ((PrimrecRel.comp Primrec.nat_le hnat
      ((primrec_haltingProgCountStep cV).comp hm Primrec.snd)).decide).to_comp.partrec
private lemma rfind_simpleWordCountStep_spec (cV : Nat.Partrec.Code) (m : ℕ) :
    ∃ T ∈ (Nat.rfind fun t ↦ Part.some
        (decide (simpleWordCount (evalPlainCode cV) m ≤ simpleWordCountStep cV m t))),
      ∀ t ≥ T, lexFirstUnproducedStep cV m t = lexFirstIncompressible (evalPlainCode cV) m := by
  have hdom : (Nat.rfind fun t ↦ Part.some
      (decide (simpleWordCount (evalPlainCode cV) m ≤ simpleWordCountStep cV m t))).Dom := by
    erw [Nat.rfind_dom]; exact ⟨busyBeaverTime cV m, by simp [simpleWordCountStep_eq le_rfl]⟩
  obtain ⟨T, hT⟩ := Part.dom_iff_mem.mp hdom
  have hspec : simpleWordCount (evalPlainCode cV) m ≤ simpleWordCountStep cV m T := by
    simpa using Nat.rfind_spec hT
  refine ⟨T, hT, fun t ht ↦ lexFirstUnproducedStep_eq_of_toFinset_eq ?_⟩
  refine Finset.eq_of_subset_of_card_le (simpleWordListStep_subset cV m t) ?_
  rw [List.toFinset_card_of_nodup (nodup_simpleWordList (evalPlainCode cV) m),
    List.toFinset_card_of_nodup (nodup_simpleWordListStep cV m t)]
  have hmono := Finset.card_le_card (simpleWordListStep_mono (c := cV) (n := m) ht)
  rw [List.toFinset_card_of_nodup (nodup_simpleWordListStep cV m T),
    List.toFinset_card_of_nodup (nodup_simpleWordListStep cV m t)] at hmono
  have hcnt := simpleWordCount_def (evalPlainCode cV) m; rw [hcnt] at hspec; exact hspec.trans hmono
private lemma rfind_haltingProgCountStep_spec (cV : Nat.Partrec.Code) (m : ℕ) :
    ∃ T ∈ (Nat.rfind fun t ↦ Part.some
        (decide (haltingProgCount (evalPlainCode cV) m ≤ haltingProgCountStep cV m t))),
      ∀ t ≥ T, lexFirstUnproducedStep cV m t = lexFirstIncompressible (evalPlainCode cV) m := by
  have hdom : (Nat.rfind fun t ↦ Part.some
      (decide (haltingProgCount (evalPlainCode cV) m ≤ haltingProgCountStep cV m t))).Dom := by
    erw [Nat.rfind_dom]; exact ⟨busyBeaverTime cV m, by simp [haltingProgCountStep_eq le_rfl]⟩
  obtain ⟨T, hT⟩ := Part.dom_iff_mem.mp hdom
  have hspec : haltingProgCount (evalPlainCode cV) m ≤ haltingProgCountStep cV m T := by
    simpa using Nat.rfind_spec hT
  refine ⟨T, hT, fun t ht ↦ lexFirstUnproducedStep_eq_of_toFinset_eq ?_⟩
  have hprog_eq :
      (haltingProgListStep cV m t).toFinset = (haltingProgList (evalPlainCode cV) m).toFinset := by
    refine Finset.eq_of_subset_of_card_le (haltingProgListStep_subset cV m t) ?_
    rw [List.toFinset_card_of_nodup (nodup_haltingProgList (evalPlainCode cV) m),
      List.toFinset_card_of_nodup (nodup_haltingProgListStep cV m t)]
    have hmono := Finset.card_le_card (haltingProgListStep_mono (c := cV) (n := m) ht)
    rw [List.toFinset_card_of_nodup (nodup_haltingProgListStep cV m T),
      List.toFinset_card_of_nodup (nodup_haltingProgListStep cV m t)] at hmono
    have hcnt := haltingProgCount_def (evalPlainCode cV) m
    rw [hcnt] at hspec; exact hspec.trans hmono
  refine Finset.Subset.antisymm (simpleWordListStep_subset cV m t) fun x hx ↦ ?_
  rw [List.mem_toFinset] at hx ⊢
  obtain ⟨p, hp_len, hp_mem⟩ :=
    plainComplexityOn_lt_iff.mp ((mem_simpleWordList (U := evalPlainCode cV)).mp hx)
  have hp_in : p ∈ (haltingProgListStep cV m t).toFinset := by
    rw [hprog_eq, List.mem_toFinset]
    exact (mem_haltingProgList (U := evalPlainCode cV)).mpr ⟨Nat.cast_lt.mp hp_len, hp_mem.fst⟩
  rw [List.mem_toFinset, haltingProgListStep_def, List.mem_filter] at hp_in
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hp_in.2
  rw [Part.mem_unique (mem_evalPlainCode_of_mem_evalPlainStep hx') hp_mem] at hx'
  exact mem_simpleWordListStep.mpr ⟨p, hp_in.1, hx'⟩
private lemma rfind_lexFirstUnproducedStep_spec (cV : Nat.Partrec.Code) (m : ℕ) :
    ∃ T ∈ (Nat.rfind fun t ↦ Part.some
        (decide (lexFirstUnproducedStep cV m t = lexFirstIncompressible (evalPlainCode cV) m))),
      ∀ t ≥ T, lexFirstUnproducedStep cV m t = lexFirstIncompressible (evalPlainCode cV) m := by
  let H := lexFirstIncompressible (evalPlainCode cV) m
  have hH_mem : H ∈ wordsOfLength m := mem_wordsOfLength_lexFirstIncompressible (evalPlainCode cV) m
  have hH_not : ∀ s : ℕ, H ∉ simpleWordListStep cV m s := fun s hs ↦
    not_le_of_gt ((mem_simpleWordList (U := evalPlainCode cV)).mp
      (List.mem_toFinset.mp (simpleWordListStep_subset cV m s (List.mem_toFinset.mpr hs))))
      (le_plainComplexityOn_lexFirstIncompressible (evalPlainCode cV) m)
  have hfind_eq : ∀ s : ℕ,
      ((wordsOfLength m).find? fun w ↦ !decide (w ∈ simpleWordListStep cV m s)) =
        some (lexFirstUnproducedStep cV m s) := fun s ↦ by
    have hnone : ((wordsOfLength m).find? fun w ↦
        !decide (w ∈ simpleWordListStep cV m s)) ≠ none := fun h ↦ by
      have hfalse := List.find?_eq_none.mp h H hH_mem; simp [hH_not s] at hfalse
    rcases hfind : (wordsOfLength m).find? fun w ↦
        !decide (w ∈ simpleWordListStep cV m s) with _ | w
    · exact absurd hfind hnone
    · simp [lexFirstUnproducedStep_def, lexFirstFromWordList_def, hfind]
  have hdom : (Nat.rfind fun t ↦ Part.some
      (decide (lexFirstUnproducedStep cV m t = H))).Dom := by
    erw [Nat.rfind_dom]; exact ⟨busyBeaverTime cV m, by simp [H, lexFirstUnproducedStep_eq le_rfl]⟩
  obtain ⟨T, hT⟩ := Part.dom_iff_mem.mp hdom
  have hspec : lexFirstUnproducedStep cV m T = H := by simpa using Nat.rfind_spec hT
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  rcases List.find?_eq_some_iff_append.mp ((hfind_eq T).trans (congrArg some hspec))
    with ⟨_, xs, ys, heq, hxs⟩
  have ht_find : ((wordsOfLength m).find? fun w ↦
      !decide (w ∈ simpleWordListStep cV m t)) = some H :=
    List.find?_eq_some_iff_append.mpr ⟨by simp [hH_not t], xs, ys, heq, fun w hw ↦ by
      simp [List.mem_toFinset.mp (simpleWordListStep_mono ht
        (List.mem_toFinset.mpr (by simpa using hxs w hw)))]⟩
  simpa [lexFirstUnproducedStep_def, lexFirstFromWordList_def] using
    congr_arg (fun o ↦ o.getD (natAsString m)) ht_find
/-- Step 2 of Theorem 1: for any `Y : InfoObject`, optimal plain code `cV`, halting program `p₀`
on `cV`, and `t₀ = busyBeaverTime cV (p₀.length + 1)`, `extractBound Y cV p₀ t₀` halts on
`infoObjectEnc Y cV m` for every `m : ℕ` with a step bound `T` above which `diagWitness Y cV (t,
m)` has `cV`-complexity at least `m`. -/
lemma exists_mem_extractBound_le_plainComplexityOn_diagWitness
    (Y : InfoObject) (cV : Nat.Partrec.Code)
    (hV : IsOptimalPlainMachine (evalPlainCode cV))
    {p₀ : List Bool} (hp₀ : (evalPlainCode cV p₀ []).Dom) (m : ℕ) :
    ∃ T ∈ extractBound Y cV p₀ (busyBeaverTime cV (p₀.length + 1)) (infoObjectEnc Y cV m),
      ∀ t ≥ T, (m : ℕ∞) ≤ plainComplexityOn (evalPlainCode cV) (diagWitness Y cV (t, m)) := by
  let t₀ := busyBeaverTime cV (p₀.length + 1)
  have hH_ge := le_plainComplexityOn_lexFirstIncompressible (evalPlainCode cV) m
  cases Y
  · refine ⟨maxSimpleNat (evalPlainCode cV) m, ?_,
      fun t ht ↦ plainComplexityNatOn_gt_of_gt_maxSimpleNat (Nat.lt_succ_of_le ht)⟩
    rw [(infoObjectEnc_B cV m).trans (encB_def _ _)]; simp [extractBound_def]
  · refine ⟨busyBeaverTime cV m, ?_, fun t ht ↦ ?_⟩
    · rw [infoObjectEnc_BB, encBB_def]; simp [extractBound_def]
    · simp only [diagWitness_def, lexFirstUnproducedStep_eq ht]; exact hH_ge
  · by_cases hm : m ≤ p₀.length
    · refine ⟨progHaltingTime cV p₀ + t₀, ?_, fun t ht ↦ ?_⟩
      · rw [extractBound_def, decodeObjNat_infoObjectEnc]
        simp only [hm, ↓reduceIte, Part.mem_map_iff]
        exact ⟨progHaltingTime cV p₀, progHaltingTime_mem_codeStepTime hp₀, rfl⟩
      · have hBB : busyBeaverTime cV m ≤ t :=
          ((busyBeaverTime_mono cV (Nat.le_succ_of_le hm)).trans (Nat.le_add_left _ _)).trans ht
        simp only [diagWitness_def, lexFirstUnproducedStep_eq hBB]; exact hH_ge
    · obtain ⟨_, hdom, htime⟩ := longestRunningProg_spec ⟨p₀, Nat.lt_of_not_ge hm, hp₀⟩
      refine ⟨busyBeaverTime cV m + t₀, ?_, fun t ht ↦ ?_⟩
      · rw [extractBound_def, decodeObjNat_infoObjectEnc, infoObjectEnc_T, encT_def]
        simp only [hm, ↓reduceIte, decodeObjVal_encodeObj, Option.getD_some, Part.mem_map_iff]
        exact ⟨busyBeaverTime cV m, htime ▸ progHaltingTime_mem_codeStepTime hdom, rfl⟩
      · simp only [diagWitness_def, lexFirstUnproducedStep_eq ((Nat.le_add_right _ _).trans ht)]
        exact hH_ge
  · obtain ⟨T, hT, hspec⟩ := rfind_simpleWordCountStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only
    rw [(infoObjectEnc_LC cV m).trans (encLC_def _ _), decodeObjVal_encodeObj, Option.getD_some,
      length_simpleWordsWithComplexity (evalPlainCode cV) m,
      ← simpleWordCount_def (evalPlainCode cV) m]; exact hT
  · obtain ⟨T, hT, hspec⟩ := rfind_simpleWordCountStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only
    rw [(infoObjectEnc_L cV m).trans (encL_def _ _), decodeObjVal_encodeObj, Option.getD_some,
      ← simpleWordCount_def (evalPlainCode cV) m]; exact hT
  · obtain ⟨T, hT, hspec⟩ := rfind_haltingProgCountStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only
    rw [(infoObjectEnc_Ltilde cV m).trans (encLtilde_def _ _), decodeObjVal_encodeObj,
      Option.getD_some, ← haltingProgCount_def (evalPlainCode cV) m]; exact hT
  · obtain ⟨T, hT, hspec⟩ := rfind_lexFirstUnproducedStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    have hval : lexFirstFromGraph
        ((decodeObjVal (List (List Bool × ℕ)) (infoObjectEnc .G cV m)).getD []) m =
        lexFirstIncompressible (evalPlainCode cV) m := by
      rw [(infoObjectEnc_G cV m).trans (encG_def _ _), decodeObjVal_encodeObj, Option.getD_some,
        lexFirstFromGraph_def]
      exact (lexFirstIncompressible_eq_find?_complexityGraphOnLength fun w _ ↦
        plainComplexityCondOn_lt_top_of_isOptimalPlainMachine hV w []).symm
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only; rw [hval]; exact hT
  · obtain ⟨T, hT, hspec⟩ := rfind_lexFirstUnproducedStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only
    rw [(infoObjectEnc_H cV m).trans (encH_def _ _), decodeObjVal_encodeObj, Option.getD_some]
    exact hT
  · obtain ⟨T, hT, hspec⟩ := rfind_simpleWordCountStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only
    rw [(infoObjectEnc_N cV m).trans (encN_def _ _), decodeObjVal_encodeObj, Option.getD_some]
    exact hT
  · obtain ⟨T, hT, hspec⟩ := rfind_haltingProgCountStep_spec cV m
    refine ⟨T, ?_, fun t ht ↦ by simp only [diagWitness_def, hspec t ht]; exact hH_ge⟩
    rw [extractBound_def, decodeObjNat_infoObjectEnc]; dsimp only
    rw [(infoObjectEnc_Ntilde cV m).trans (encNtilde_def _ _), decodeObjVal_encodeObj,
      Option.getD_some]; exact hT
/-- Self-delimiting padding of a program `p` of length `< n` to exact length `n` via
`1 0^{n-1-|p|}`. -/
def padProg (p : List Bool) (n : ℕ) : List Bool := p ++ true :: natAsString (n - 1 - p.length)
lemma padProg_def (p : List Bool) (n : ℕ) :
    padProg p n = p ++ true :: natAsString (n - 1 - p.length) := by rfl
/-- Primitive-recursive unpadding recovering `p` from `padProg p n`. -/
def unpadProg (w : List Bool) : List Bool := (w.reverse.dropWhile (fun b ↦ !b)).tail.reverse
lemma unpadProg_def (w : List Bool) :
    unpadProg w = (w.reverse.dropWhile (fun b ↦ !b)).tail.reverse := by rfl
lemma primrec_unpadProg : Primrec unpadProg := Primrec.list_reverse.comp
    (Primrec.list_tail.comp ((Primrec.list_dropWhile Primrec.not).comp Primrec.list_reverse))
@[simp, grind =] lemma unpadProg_padProg (p : List Bool) (n : ℕ) : unpadProg (padProg p n) = p := by
  have hrev : (padProg p n).reverse = encodeWithIndex (n - 1 - p.length) p.reverse := by
    simp [padProg_def, encodeWithIndex_def, natAsString_def, List.reverse_append]
  simp [unpadProg_def, hrev]
lemma length_padProg {p : List Bool} {n : ℕ} (hp : p.length < n) : (padProg p n).length = n := by
  simp only [padProg_def, List.length_append, List.length_cons, length_natAsString]; omega
/-- Plain machine used in Step 3 of Theorem 1: parses `q = pairStrings c₁.bits (padProg p n)` into
`(c₁, p, n)`, runs `codeStepTime cU p []` to obtain `t`, and outputs `diagWitness Y cV (t, n +
c₁)`. -/
def stepDiagMachine (Y : InfoObject) (cU cV : Nat.Partrec.Code)
    (q _y : List Bool) : Part (List Bool) :=
  let ks := (decodeWithIndex q).getD (0, [])
  let c₁ := ofBits (ks.2.take ks.1); let w := ks.2.drop ks.1
  (codeStepTime cU (unpadProg w) []).map fun t ↦ diagWitness Y cV (t, w.length + c₁)
lemma stepDiagMachine_def (Y : InfoObject) (cU cV : Nat.Partrec.Code) (q y : List Bool) :
    stepDiagMachine Y cU cV q y =
      let ks := (decodeWithIndex q).getD (0, [])
      let c₁ := ofBits (ks.2.take ks.1); let w := ks.2.drop ks.1
      (codeStepTime cU (unpadProg w) []).map fun t ↦ diagWitness Y cV (t, w.length + c₁) := by
  rfl
lemma isPlainMachine_stepDiagMachine (Y : InfoObject) (cU cV : Nat.Partrec.Code) :
    IsPlainMachine (stepDiagMachine Y cU cV) := by
  have hks := Primrec.option_getD.comp primrec_decodeWithIndex (Primrec.const (0, []))
  have hc₁ := primrec_ofBits.comp
    (Primrec.list_take.comp (Primrec.fst.comp hks) (Primrec.snd.comp hks))
  have hw := Primrec.list_drop.comp (Primrec.fst.comp hks) (Primrec.snd.comp hks)
  have hf₁ : Primrec (Prod.fst : List Bool × List Bool → List Bool) := Primrec.fst
  have hf₂ : Primrec (Prod.fst : (List Bool × List Bool) × ℕ → List Bool × List Bool) := Primrec.fst
  exact Partrec.map ((partrec_codeStepTime_code cU).comp
      (primrec_unpadProg.comp (hw.comp hf₁)).to_comp (Computable.const []))
    ((primrec_diagWitness Y cV).comp (Primrec.snd.pair
      ((Primrec.nat_add.comp (Primrec.list_length.comp (hw.comp hf₁))
        (hc₁.comp hf₁)).comp hf₂))).to_comp.to₂
lemma mem_stepDiagMachine {Y : InfoObject} {cU cV : Nat.Partrec.Code}
    {c₁ n t : ℕ} {p : List Bool} (hp : p.length < n) (ht : t ∈ codeStepTime cU p []) :
    diagWitness Y cV (t, n + c₁) ∈
      stepDiagMachine Y cU cV (pairStrings c₁.bits (padProg p n)) [] := by
  simp only [stepDiagMachine_def, pairStrings_def, decodeWithIndex_encodeWithIndex,
    Option.getD_some, List.take_left, ofBits_bits, List.drop_left, unpadProg_padProg,
    length_padProg hp, Part.mem_map_iff]
  exact ⟨t, ht, rfl⟩
/-- Step 3 of Theorem 1: by optimality of `V = evalPlainCode cV`, there exists a shift `c₁ : ℕ`
such that for every `n : ℕ`, `extractBound` on `infoObjectEnc Y cV (n + c₁)` halts with a step
bound `T ≥ busyBeaverTime cU n`. -/
lemma exists_shift_busyBeaverTime_le_extractBound (Y : InfoObject) (cU cV : Nat.Partrec.Code)
    (hV : IsOptimalPlainMachine (evalPlainCode cV))
    {p₀ : List Bool} (hp₀ : (evalPlainCode cV p₀ []).Dom) :
    ∃ c₁ : ℕ, ∀ n : ℕ, ∃ T ∈ extractBound Y cV p₀ (busyBeaverTime cV (p₀.length + 1))
          (infoObjectEnc Y cV (n + c₁)), busyBeaverTime cU n ≤ T := by
  obtain ⟨dM, hdM⟩ := hV.2 (stepDiagMachine Y cU cV) (isPlainMachine_stepDiagMachine Y cU cV)
  let c₁ := 2 * dM + 12; refine ⟨c₁, fun n ↦ ?_⟩
  obtain ⟨T, hT_mem, hT_spec⟩ :=
    exists_mem_extractBound_le_plainComplexityOn_diagWitness Y cV hV hp₀ (n + c₁)
  refine ⟨T, hT_mem, ?_⟩
  rcases Nat.eq_zero_or_pos (busyBeaverTime cU n) with hzero | hpos
  · omega
  · obtain ⟨hp_lt, hBB_mem⟩ := longestRunningProg_spec_of_busyBeaverTime_pos hpos
    let q := pairStrings c₁.bits (padProg (longestRunningProg cU n) n)
    have hlen : q.length = n + 2 * c₁.bits.length + 1 := by
      simp only [q, length_pairStrings, length_padProg hp_lt]; omega
    have hle₂ : plainComplexityOn (evalPlainCode cV)
        (diagWitness Y cV (busyBeaverTime cU n, n + c₁)) ≤
        ((n + 2 * c₁.bits.length + 1 + dM : ℕ) : ℕ∞) := by
      calc plainComplexityOn (evalPlainCode cV) (diagWitness Y cV (busyBeaverTime cU n, n + c₁))
          ≤ plainComplexityOn (stepDiagMachine Y cU cV)
              (diagWitness Y cV (busyBeaverTime cU n, n + c₁)) + dM := hdM _ []
        _ ≤ (q.length : ℕ∞) + (dM : ℕ∞) := by
            gcongr; exact plainComplexityOn_le (mem_stepDiagMachine hp_lt hBB_mem)
        _ = ((n + 2 * c₁.bits.length + 1 + dM : ℕ) : ℕ∞) := by rw [hlen]; norm_cast
    have hbits := four_mul_length_bits_le c₁
    by_contra hnot
    exact not_le_of_gt (hle₂.trans_lt (Nat.cast_lt.mpr (by omega)))
      (hT_spec (busyBeaverTime cU n) (Nat.le_of_not_ge hnot))
/-- **Theorem 1** (, `main-eng.tex` lines 136–139): for any objects $X, Y \in
\mathrm{InfoObject}$ and any optimal plain machines $U = \Phi_{c_U}^{\mathrm{plain}}$ and $V =
\Phi_{c_V}^{\mathrm{plain}}$, there exist constants $c, d \in \mathbb{N}$ such that $C(X^{c_U}_n
\mid Y^{c_V}_{n+c}) \le d$ for all $n \in \mathbb{N}$. -/
theorem plainComplexityCond_infoObject_le (X Y : InfoObject) (cU cV : Nat.Partrec.Code)
    (hU : IsOptimalPlainMachine (evalPlainCode cU))
    (hV : IsOptimalPlainMachine (evalPlainCode cV)) :
    ∃ c d : ℕ, ∀ n : ℕ,
      plainComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cV (n + c)) ≤ d := by
  obtain ⟨c₀, hc₀⟩ := exists_margin_infoObjectEncStep_eq X cU hU
  obtain ⟨p₀, hp₀_mem⟩ := plainComplexityCondOn_lt_top_iff.mp
    (plainComplexityCondOn_lt_top_of_isOptimalPlainMachine hV [] [])
  obtain ⟨c₁, hc₁⟩ := exists_shift_busyBeaverTime_le_extractBound Y cU cV hV hp₀_mem.fst
  let c := c₀ + c₁; let t₀ := busyBeaverTime cV (p₀.length + 1)
  let M : List Bool → List Bool →. List Bool := fun _ y ↦
    (extractBound Y cV p₀ t₀ y).map fun T ↦ infoObjectEncStep X cU c₀ (decodeObjNat y - c) T
  have hM : IsPlainMachine M := Partrec.map ((partrec_extractBound Y cV p₀ t₀).comp Computable.snd)
    ((primrec_infoObjectEncStep X cU c₀).comp (Primrec.nat_sub.comp
      (primrec_decodeObjNat.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const c))
      Primrec.snd).to_comp.to₂
  obtain ⟨d, hd⟩ := plainComplexityCond_le_of_isPlainMachine hM; refine ⟨c, d, fun n ↦ ?_⟩
  obtain ⟨T, hT_mem, hT_le⟩ := hc₁ (n + c₀); have hadd : n + c₀ + c₁ = n + c := by omega
  rw [hadd] at hT_mem
  have hmem : infoObjectEnc X cU n ∈ M [] (infoObjectEnc Y cV (n + c)) := by
    simp only [M, Part.mem_map_iff]; refine ⟨T, hT_mem, ?_⟩
    rw [decodeObjNat_infoObjectEnc, Nat.add_sub_cancel, hc₀ n T hT_le]
  simpa using hd [] (infoObjectEnc X cU n) (infoObjectEnc Y cV (n + c)) hmem
/-- Machine-relative form of **Theorem 1**: on any optimal plain machine `W`,
there exist constants $c, d \in \mathbb{N}$ such that $\mathrm{plainComplexityCondOn}\ W\
(X^{c_U}_n)\ (Y^{c_V}_{n+c}) \le d$ for all $n \in \mathbb{N}$. -/
theorem plainComplexityCondOn_infoObject_le
    {W : List Bool → List Bool →. List Bool} (hW : IsOptimalPlainMachine W)
    (X Y : InfoObject) (cU cV : Nat.Partrec.Code)
    (hU : IsOptimalPlainMachine (evalPlainCode cU))
    (hV : IsOptimalPlainMachine (evalPlainCode cV)) :
    ∃ c d : ℕ, ∀ n : ℕ,
      plainComplexityCondOn W (infoObjectEnc X cU n) (infoObjectEnc Y cV (n + c)) ≤ d := by
  obtain ⟨c, d₁, hd₁⟩ := plainComplexityCond_infoObject_le X Y cU cV hU hV
  obtain ⟨d₂, hd₂⟩ := hW.2 univPlainMachine isPlainMachine_univPlainMachine
  exact ⟨c, d₁ + d₂, fun n ↦ by
    calc plainComplexityCondOn W (infoObjectEnc X cU n) (infoObjectEnc Y cV (n + c))
        ≤ plainComplexityCondOn univPlainMachine (infoObjectEnc X cU n)
            (infoObjectEnc Y cV (n + c)) + d₂ := hd₂ _ _
      _ ≤ (d₁ : ℕ∞) + (d₂ : ℕ∞) := by
          rw [plainComplexityCondOn_univPlainMachine]; gcongr; exact Nat.cast_le.mpr (hd₁ n)
      _ = ((d₁ + d₂ : ℕ) : ℕ∞) := (Nat.cast_add d₁ d₂).symm⟩
/-- Classification of the 8 objects determined solely by an extensional machine `U`
(`X ≠ .BB` and `X ≠ .T`). -/
def IsCodeIndependent (X : InfoObject) : Prop := X ≠ .BB ∧ X ≠ .T
lemma isCodeIndependent_def (X : InfoObject) :
    IsCodeIndependent X = (X ≠ .BB ∧ X ≠ .T) := by rfl
@[simp, grind =] lemma isCodeIndependent_iff {X : InfoObject} :
    IsCodeIndependent X ↔ X ≠ .BB ∧ X ≠ .T := Iff.rfl
/-- Paired binary-string encoding of a code-independent object `X : InfoObject` (`X ≠ .BB` and
`X ≠ .T`) relative to an arbitrary machine `U : List Bool → List Bool →. List Bool` and `n : ℕ`. -/
noncomputable def infoObjectMachineEnc (X : InfoObject) (hX : IsCodeIndependent X)
    (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  match X with
  | .B => encB U n | .BB => absurd rfl (isCodeIndependent_iff.mp hX).1
  | .T => absurd rfl (isCodeIndependent_iff.mp hX).2 | .LC => encLC U n
  | .L => encL U n | .Ltilde => encLtilde U n | .G => encG U n
  | .H => encH U n | .N => encN U n | .Ntilde => encNtilde U n
lemma infoObjectMachineEnc_def (X : InfoObject) (hX : IsCodeIndependent X)
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    infoObjectMachineEnc X hX U n =
      match X with
      | .B => encB U n | .BB => absurd rfl (isCodeIndependent_iff.mp hX).1
      | .T => absurd rfl (isCodeIndependent_iff.mp hX).2 | .LC => encLC U n
      | .L => encL U n | .Ltilde => encLtilde U n | .G => encG U n
      | .H => encH U n | .N => encN U n | .Ntilde => encNtilde U n := by rfl
lemma infoObjectMachineEnc_evalPlainCode (X : InfoObject) (hX : IsCodeIndependent X)
    (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectMachineEnc X hX (evalPlainCode c) n = infoObjectEnc X c n := by
  cases X
  · exact (infoObjectEnc_B c n).symm
  · exact absurd rfl (isCodeIndependent_iff.mp hX).1
  · exact absurd rfl (isCodeIndependent_iff.mp hX).2
  · exact (infoObjectEnc_LC c n).symm
  · exact (infoObjectEnc_L c n).symm
  · exact (infoObjectEnc_Ltilde c n).symm
  · exact (infoObjectEnc_G c n).symm
  · exact (infoObjectEnc_H c n).symm
  · exact (infoObjectEnc_N c n).symm
  · exact (infoObjectEnc_Ntilde c n).symm
/-- **Theorem 1** (, `main-eng.tex` lines 136–139), direct machine formulation for
the 8 code-independent objects `X, Y ∈ {B, LC, L, Ltilde, G, H, N, Ntilde}`: for any optimal
plain machines `U, V : List Bool → List Bool →. List Bool`, there exist constants `c, d : ℕ`
such that `plainComplexityCond (infoObjectMachineEnc X hX U n)
(infoObjectMachineEnc Y hY V (n + c)) ≤ d` for all `n : ℕ`. -/
theorem plainComplexityCond_infoObject_machine_le (X Y : InfoObject)
    (hX : IsCodeIndependent X) (hY : IsCodeIndependent Y)
    {U V : List Bool → List Bool →. List Bool}
    (hU : IsOptimalPlainMachine U) (hV : IsOptimalPlainMachine V) :
    ∃ c d : ℕ, ∀ n : ℕ,
      plainComplexityCond (infoObjectMachineEnc X hX U n)
        (infoObjectMachineEnc Y hY V (n + c)) ≤ d := by
  obtain ⟨cU, hcU⟩ := exists_evalPlainCode_eq hU.isPlainMachine
  obtain ⟨cV, hcV⟩ := exists_evalPlainCode_eq hV.isPlainMachine
  obtain ⟨c, d, hcd⟩ := plainComplexityCond_infoObject_le X Y cU cV (hcU ▸ hU) (hcV ▸ hV)
  exact ⟨c, d, fun n ↦ by
    have h1 := hcd n
    rwa [← infoObjectMachineEnc_evalPlainCode X hX cU n,
      ← infoObjectMachineEnc_evalPlainCode Y hY cV (n + c), hcU, hcV] at h1⟩

/-! ## Section 6: Positive Q1/Q2 Answers and Remaining Figure 1 Reductions -/
/-- Uniform reflexivity of `totalComplexityCond`: `∃ d, ∀ x, totalComplexityCond x x ≤ d`. -/
theorem totalComplexityCond_self_le :
    ∃ d : ℕ, ∀ x : List Bool, totalComplexityCond x x ≤ d :=
  exists_totalComplexityCond_apply_le Computable.id
private def seqTotalMachine (q z : List Bool) : Part (List Bool) :=
  (Part.ofOption (decodeWithIndex q)).bind fun ks ↦
    (univPlainMachine (ks.2.drop ks.1) z).bind fun y ↦ univPlainMachine (ks.2.take ks.1) y
private lemma isPlainMachine_seqTotalMachine : IsPlainMachine seqTotalMachine := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hp₁ : Primrec (fun a : (List Bool × List Bool) × (ℕ × List Bool) ↦ a.2.2.take a.2.1) :=
    Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hp₂ : Primrec (fun a : (List Bool × List Bool) × (ℕ × List Bool) ↦ a.2.2.drop a.2.1) :=
    Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact isPlainMachine_iff.mpr (Partrec.bind
    (primrec_decodeWithIndex.to_comp.comp Computable.fst).ofOption
    (Partrec.bind (hU.comp hp₂.to_comp (Computable.snd.comp Computable.fst))
      (hU.comp (hp₁.to_comp.comp Computable.fst) Computable.snd).to₂).to₂)
/-- Transitivity of `totalComplexityCond` under uniform constant bounds. -/
theorem totalComplexityCond_trans_le (d₁ d₂ : ℕ) :
    ∃ d : ℕ, ∀ x y z : List Bool,
      totalComplexityCond x y ≤ d₁ → totalComplexityCond y z ≤ d₂ →
      totalComplexityCond x z ≤ d := by
  obtain ⟨c, hc⟩ := totalComplexityCond_le_of_isPlainMachine isPlainMachine_seqTotalMachine
  refine ⟨2 * d₁ + d₂ + 1 + c, fun x y z hxy hyz ↦ ?_⟩
  obtain ⟨p₁, hp₁_len, hx_mem, hp₁_tot⟩ := totalComplexityCond_le_iff.mp hxy
  obtain ⟨p₂, hp₂_len, hy_mem, hp₂_tot⟩ := totalComplexityCond_le_iff.mp hyz
  have hmem : x ∈ seqTotalMachine (pairStrings p₁ p₂) z := by
    simp only [seqTotalMachine, pairStrings_def, decodeWithIndex_encodeWithIndex, Part.coe_some,
      Part.bind_some, List.take_left, List.drop_left, Part.mem_bind_iff]
    exact ⟨y, hy_mem, hx_mem⟩
  have htot : IsTotalProgram seqTotalMachine (pairStrings p₁ p₂) := fun z' ↦ by
    simp only [seqTotalMachine, pairStrings_def, decodeWithIndex_encodeWithIndex, Part.coe_some,
      Part.bind_some, List.take_left, List.drop_left, Part.bind_dom]
    exact ⟨hp₂_tot z', hp₁_tot _⟩
  calc totalComplexityCond x z
      ≤ ((pairStrings p₁ p₂).length : ℕ∞) + c := hc (pairStrings p₁ p₂) x z hmem htot
    _ ≤ ((2 * d₁ + d₂ + 1 + c : ℕ) : ℕ∞) := by
        rw [length_pairStrings]; norm_cast; omega
/-- For any `X : InfoObject` and optimal code `c`, `CT(X^c_n | BB^c_{n+c₀}) ≤ d`. -/
theorem totalComplexityCond_infoObjectEnc_encBB_shift_le (X : InfoObject)
    (c : Nat.Partrec.Code) (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (infoObjectEnc X c n) (encBB c (n + c₀)) ≤ d := by
  obtain ⟨c₀, hc₀⟩ := exists_margin_infoObjectEncStep_eq X c hc
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_apply_le ((primrec_infoObjectEncStep X c c₀).comp
    (Primrec.nat_sub.comp primrec_decodeObjNat (Primrec.const c₀))
    (Primrec.option_getD.comp (primrec_decodeObjVal ℕ) (Primrec.const 0))).to_comp
  exact ⟨c₀, d, fun n ↦ by
    simpa [encBB_def, Nat.add_sub_cancel, hc₀ n (busyBeaverTime c (n + c₀)) le_rfl]
      using hd (encBB c (n + c₀))⟩
/-- Figure 1, $X = G, Y = BB$: $CT(G^c_n \mid BB^c_{n+c_0}) \le d$. -/
theorem totalComplexityCond_encG_encBB_le (c : Nat.Partrec.Code)
    (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (encG (evalPlainCode c) n) (encBB c (n + c₀)) ≤ d := by
  simpa [infoObjectEnc_G] using totalComplexityCond_infoObjectEnc_encBB_shift_le .G c hc
/-- For every optimal plain Kleene code `c`, there exists `c₀ : ℕ` such that
`busyBeaverTime c n ≤ maxSimpleNat (evalPlainCode c) (n + c₀)` for all `n : ℕ`. -/
lemma busyBeaverTime_le_maxSimpleNat_shift (c : Nat.Partrec.Code)
    (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ : ℕ, ∀ n : ℕ, busyBeaverTime c n ≤ maxSimpleNat (evalPlainCode c) (n + c₀) := by
  let F : List Bool → List Bool →. List Bool := fun p _ ↦ (codeStepTime c p []).map natAsString
  have hF : IsPlainMachine F := isPlainMachine_iff.mpr (Partrec.map
    ((partrec_codeStepTime_code c).comp Computable.fst (Computable.const []))
    (computable_natAsString.comp Computable.snd).to₂)
  obtain ⟨c₀, hc₀⟩ := hc.2 F hF
  refine ⟨c₀, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (busyBeaverTime c n) with hzero | hpos
  · omega
  · obtain ⟨hp_lt, hmem⟩ := longestRunningProg_spec_of_busyBeaverTime_pos hpos
    have hFmem : natAsString (busyBeaverTime c n) ∈ F (longestRunningProg c n) [] :=
      Part.mem_map natAsString hmem
    have hleF : plainComplexityOn F (natAsString (busyBeaverTime c n)) ≤
        (longestRunningProg c n).length := plainComplexityOn_le hFmem
    rw [plainComplexityOn_def] at hleF
    have hlt : plainComplexityNatOn (evalPlainCode c) (busyBeaverTime c n) <
        ((n + c₀ : ℕ) : ℕ∞) := by
      calc plainComplexityNatOn (evalPlainCode c) (busyBeaverTime c n)
          = plainComplexityCondOn (evalPlainCode c) (natAsString (busyBeaverTime c n)) [] := rfl
        _ ≤ plainComplexityCondOn F (natAsString (busyBeaverTime c n)) [] + c₀ := hc₀ _ []
        _ ≤ ((longestRunningProg c n).length : ℕ∞) + c₀ := by gcongr
        _ = (((longestRunningProg c n).length + c₀ : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
        _ < ((n + c₀ : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
    exact le_maxSimpleNat_of_plainComplexityNatOn_lt hlt
private lemma totalComplexityCond_encBB_of_bound (cU : Nat.Partrec.Code) (c₀ : ℕ)
    {val : ℕ → ℕ} (hBB : ∀ n : ℕ, busyBeaverTime cU n ≤ val (n + c₀)) :
    ∃ d : ℕ, ∀ n : ℕ, totalComplexityCond (encBB cU n) (encodeObj (val (n + c₀)) (n + c₀)) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_apply_le (primrec_encodeObj.comp
    ((primrec_busyBeaverTimeStep cU).comp
      (Primrec.nat_sub.comp primrec_decodeObjNat (Primrec.const c₀))
      (Primrec.option_getD.comp (primrec_decodeObjVal ℕ) (Primrec.const 0)))
    (Primrec.nat_sub.comp primrec_decodeObjNat (Primrec.const c₀))).to_comp
  exact ⟨d, fun n ↦ by
    simpa [encBB_def, Nat.add_sub_cancel, busyBeaverTimeStep_eq (hBB n)]
      using hd (encodeObj (val (n + c₀)) (n + c₀))⟩
/-- Figure 1, $X = BB, Y = B$: $CT(BB^c_n \mid B^c_{n+c_0}) \le d$. -/
theorem totalComplexityCond_encBB_encB_le (c : Nat.Partrec.Code)
    (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (encBB c n) (encB (evalPlainCode c) (n + c₀)) ≤ d := by
  obtain ⟨c₀, hc₀⟩ := busyBeaverTime_le_maxSimpleNat_shift c hc
  obtain ⟨d, hd⟩ := totalComplexityCond_encBB_of_bound c c₀ hc₀
  exact ⟨c₀, d, fun n ↦ by have hb := encB_def (evalPlainCode c) (n + c₀); rw [hb]; exact hd n⟩
/-- Figure 1, $X = BB, Y = LC$: $CT(BB^c_n \mid LC^c_{n+c_0}) \le d$. -/
theorem totalComplexityCond_encBB_encLC_le (c : Nat.Partrec.Code)
    (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (encBB c n) (encLC (evalPlainCode c) (n + c₀)) ≤ d := by
  obtain ⟨c₀, d₁, hd₁⟩ := totalComplexityCond_encBB_encB_le c hc
  obtain ⟨d₂, hd₂⟩ := totalComplexityCond_encB_encLC_le
  obtain ⟨d, hd⟩ := totalComplexityCond_trans_le d₁ d₂
  exact ⟨c₀, d, fun n ↦ hd _ _ _ (hd₁ n) (hd₂ (evalPlainCode c) (n + c₀))⟩
/-- Reduction from any large object `Y` (`IsLargeObject Y`) to `encBB c n`. -/
lemma totalComplexityCond_encBB_large_le (Y : InfoObject) (hY : IsLargeObject Y)
    (c : Nat.Partrec.Code) (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (encBB c n) (infoObjectEnc Y c (n + c₀)) ≤ d := by
  rcases isLargeObject_iff.mp hY with rfl | rfl | rfl
  · simpa [infoObjectEnc_B] using totalComplexityCond_encBB_encB_le c hc
  · obtain ⟨d, hd⟩ := totalComplexityCond_self_le
    exact ⟨0, d, fun n ↦ by simpa [infoObjectEnc_BB] using hd (encBB c n)⟩
  · simpa [infoObjectEnc_LC] using totalComplexityCond_encBB_encLC_le c hc
/-- Cross-machine total reduction between `encBB cU n` and `encBB cV (n + c₀)` for optimal
plain Kleene codes `cU, cV`. -/
theorem totalComplexityCond_encBB_cross_le (cU cV : Nat.Partrec.Code)
    (hV : IsOptimalPlainMachine (evalPlainCode cV)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (encBB cU n) (encBB cV (n + c₀)) ≤ d := by
  obtain ⟨p₀, hp₀_mem⟩ := plainComplexityCondOn_lt_top_iff.mp
    (plainComplexityCondOn_lt_top_of_isOptimalPlainMachine hV [] [])
  obtain ⟨c₀, hc₀⟩ := exists_shift_busyBeaverTime_le_extractBound .BB cU cV hV hp₀_mem.fst
  have hBB : ∀ n : ℕ, busyBeaverTime cU n ≤ busyBeaverTime cV (n + c₀) := fun n ↦ by
    obtain ⟨T, hT_mem, hT_le⟩ := hc₀ n
    exact (by simpa [extractBound_def, encBB_def] using hT_mem : T = _) ▸ hT_le
  obtain ⟨d, hd⟩ := totalComplexityCond_encBB_of_bound cU c₀ hBB
  exact ⟨c₀, d, fun n ↦ by rw [encBB_def cV]; exact hd n⟩
/-- Combined Section 1 Q1/Q2 positive reduction: for `IsLargeObject Y` and optimal `cU, cV`,
`CT(infoObjectEnc X cU n | infoObjectEnc Y cV (n + c₀)) ≤ d`. -/
theorem totalComplexityCond_infoObject_large_cross_le (X Y : InfoObject)
    (hY : IsLargeObject Y) (cU cV : Nat.Partrec.Code)
    (hU : IsOptimalPlainMachine (evalPlainCode cU))
    (hV : IsOptimalPlainMachine (evalPlainCode cV)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cV (n + c₀)) ≤ d := by
  obtain ⟨c₁, d₁, hd₁⟩ := totalComplexityCond_infoObjectEnc_encBB_shift_le X cU hU
  obtain ⟨c₂, d₂, hd₂⟩ := totalComplexityCond_encBB_cross_le cU cV hV
  obtain ⟨c₃, d₃, hd₃⟩ := totalComplexityCond_encBB_large_le Y hY cV hV
  obtain ⟨d₁₂, hd₁₂⟩ := totalComplexityCond_trans_le d₁ d₂
  obtain ⟨d, hd⟩ := totalComplexityCond_trans_le d₁₂ d₃
  exact ⟨c₁ + c₂ + c₃, d, fun n ↦ hd _ _ _ (hd₁₂ _ _ _ (hd₁ n) (hd₂ (n + c₁)))
    (by simpa [Nat.add_assoc] using hd₃ (n + c₁ + c₂))⟩
/-- Section 1 Q2 positive answers and Figure 1: for `IsLargeObject Y`,
`CT(infoObjectEnc X cU n | infoObjectEnc Y cU (n + c₀)) ≤ d`. -/
theorem totalComplexityCond_infoObject_large_le (X Y : InfoObject) (hY : IsLargeObject Y)
    (cU : Nat.Partrec.Code) (hU : IsOptimalPlainMachine (evalPlainCode cU)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc Y cU (n + c₀)) ≤ d :=
  totalComplexityCond_infoObject_large_cross_le X Y hY cU cU hU hU
/-- Section 1 Q1 positive answers for large objects (`IsLargeObject X`). -/
theorem totalComplexityCond_large_cross_le (X : InfoObject) (hX : IsLargeObject X)
    (cU cV : Nat.Partrec.Code) (hU : IsOptimalPlainMachine (evalPlainCode cU))
    (hV : IsOptimalPlainMachine (evalPlainCode cV)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (infoObjectEnc X cU n) (infoObjectEnc X cV (n + c₀)) ≤ d :=
  totalComplexityCond_infoObject_large_cross_le X X hX cU cV hU hV
/-- Figure 1, $X = LC, Y = B$: $CT(LC^c_n \mid B^c_{n+c_0}) \le d$. -/
theorem totalComplexityCond_encLC_encB_le (c : Nat.Partrec.Code)
    (hc : IsOptimalPlainMachine (evalPlainCode c)) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (encLC (evalPlainCode c) n) (encB (evalPlainCode c) (n + c₀)) ≤ d := by
  simpa [infoObjectEnc_LC, infoObjectEnc_B] using
    totalComplexityCond_infoObject_large_le .LC .B (by simp) c hc
/-- Section 1 Q1 positive answers on arbitrary optimal plain machines `U, V` for the
code-independent large objects `X ∈ {B, LC}`. -/
theorem totalComplexityCond_large_cross_machine_le (X : InfoObject)
    (hX : IsLargeObject X) (hXind : IsCodeIndependent X)
    {U V : List Bool → List Bool →. List Bool}
    (hU : IsOptimalPlainMachine U) (hV : IsOptimalPlainMachine V) :
    ∃ c₀ d : ℕ, ∀ n : ℕ,
      totalComplexityCond (infoObjectMachineEnc X hXind U n)
        (infoObjectMachineEnc X hXind V (n + c₀)) ≤ d := by
  obtain ⟨cU, hcU⟩ := exists_evalPlainCode_eq hU.isPlainMachine
  obtain ⟨cV, hcV⟩ := exists_evalPlainCode_eq hV.isPlainMachine
  obtain ⟨c₀, d, hcd⟩ := totalComplexityCond_large_cross_le X hX cU cV (hcU ▸ hU) (hcV ▸ hV)
  exact ⟨c₀, d, fun n ↦ by
    have h1 := hcd n
    rwa [← infoObjectMachineEnc_evalPlainCode X hXind cU n,
      ← infoObjectMachineEnc_evalPlainCode X hXind cV (n + c₀), hcU, hcV] at h1⟩

end Papers.arxiv_2307_04530
end
