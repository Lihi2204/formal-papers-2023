module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.PolytreeCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Polytree and Arborescence Approximations: Section 4 (`arXiv:2307.08505`)

Completes the formalization of Section 4 of `arXiv:2307.08505`:

* **Region extraction theorem** (`getCentersPolytreeList_regions`) & full specification
  (`getCentersPolytreeList_spec`), proving **Lemma `lemmabs`** (`main.tex:485-496`),
  **Lemma `lemmabsd`** (`main.tex:544-553`), and pairwise-disjoint full-length witness paths for
  every non-root center in `BS` (reused in Section 5).
* **Theorem 2** (`polytreeBurnApproxList_spec`, `exists_polytree_burningSeq_approx_3`,
  `main.tex:556-562`): `3`-approximation (`≤ 3 * b(T) - 1 ≤ 3 * b(T)`) for multi-rooted directed
  trees (polytrees).
* **Theorem 3** (`arborescenceBurnApprox2List_spec`, `exists_arborescence_burningSeq_approx_2`,
  `main.tex:566-570`): `2`-approximation (`≤ 2 * b(T) - 1 ≤ 2 * b(T)`) for single-rooted directed
  trees (arborescences).
* **Formalization note witness** (`polytree_literal_guard_fails_P40`): concrete proof that the
  literal `while i > 0` loop guard (`main.tex:513`) stops after `b = 4` iterations on the directed
  path `P_40` (which has `b(P_40) > 4`), falsely returning `|BS| = 4 ≤ 4` while leaving vertex `0`
  uncovered.
-/

public section

namespace Papers.arxiv_2307_08505

section PolytreeMain

variable {n : ℕ}

/-- Right-step characterization of `DigraphReachIn`. -/
lemma digraphReachIn_succ_right_iff {V : Type*} {D : Digraph V} {k : ℕ} {u v : V} :
    DigraphReachIn D (k + 1) u v ↔
      DigraphReachIn D k u v ∨ ∃ w : V, DigraphReachIn D k u w ∧ D.Adj w v := by
  constructor
  · intro h
    cases h with
    | refl _ => exact Or.inl (.refl k u)
    | @step _ _ x _ h1 hrest =>
      suffices ∀ (m : ℕ) {a b : V}, DigraphReachIn D m a b →
          a = b ∨ (1 ≤ m ∧ ∃ c : V, DigraphReachIn D (m - 1) a c ∧ D.Adj c b) by
        rcases this k hrest with rfl | ⟨hk1, c, hxc, hcb⟩
        · exact Or.inr ⟨u, .refl k u, h1⟩
        · exact Or.inr ⟨c, (DigraphReachIn.step h1 hxc).mono (by omega), hcb⟩
      intro m a b hr
      induction hr with
      | refl _ _ => exact Or.inl rfl
      | @step m' a' x' b' hax _ ih =>
        rcases ih with rfl | ⟨hm1, c, hxc, hcb⟩
        · exact Or.inr ⟨by omega, a', .refl m' a', hax⟩
        · exact Or.inr ⟨by omega, c, (DigraphReachIn.step hax hxc).mono (by omega), hcb⟩
  · rintro (h | ⟨w, huw, hwv⟩)
    · exact h.mono (Nat.le_succ k)
    · exact huw.trans (.step hwv (.refl 0 v))

/-- State invariant maintained across every step of `getCentersPolytreeList`. -/
structure PolytreeExtractInv (D : Digraph (Fin n)) [DecidableRel D.Adj] (b : ℕ)
    (act : List Bool) (bs bs' : List ℕ) : Prop where
  act_len : act.length = n
  in_closed : ∀ x ∈ maskSet n act, ∀ u : Fin n, D.Adj u x → u ∈ maskSet n act
  bs_lt : ∀ v ∈ bs, v < n
  bs'_lt : ∀ v ∈ bs', v < n
  bs_nodup : bs.Nodup
  bs'_nodup : bs'.Nodup
  centers_not_act : ∀ c ∈ bs ++ bs', ∀ hc : c < n, (⟨c, hc⟩ : Fin n) ∉ maskSet n act
  bs'_inDeg_ge2 : ∀ v ∈ bs', ∀ hv : v < n,
    2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u ⟨v, hv⟩).card
  covered : ∀ w : Fin n, w ∉ maskSet n act →
    ∃ c ∈ bs ++ bs', ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w
  exists_bs_regions : ∃ (Sub : Fin bs.length → Finset (Fin n)) (leaf : Fin bs.length → Fin n),
    (∀ i, Disjoint (Sub i) (maskSet n act)) ∧
    (Pairwise fun i j ↦ Disjoint (Sub i) (Sub j)) ∧
    (∀ i, (⟨bs[i.val], bs_lt _ (List.getElem_mem i.isLt)⟩ : Fin n) ∈ Sub i) ∧
    (∀ i, leaf i ∈ Sub i) ∧
    (∀ i (a : Fin n), DigraphReachIn D (b - 1) a (leaf i) → a ∈ Sub i) ∧
    (∀ i, (∃ u : Fin n, D.Adj u ⟨bs[i.val], bs_lt _ (List.getElem_mem i.isLt)⟩) →
      ∃ p : Fin ((b - 1) + 1) → Fin n,
        p 0 = ⟨bs[i.val], bs_lt _ (List.getElem_mem i.isLt)⟩ ∧
        (∀ j, p j ∈ Sub i) ∧
        (∀ j : Fin (b - 1), D.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)))

/-- **Rich region-extraction specification for `getCentersPolytreeList`**:
in addition to covering and cardinality bounds, exports pairwise-disjoint witness regions
`Sub : Fin res.1.length → Finset (Fin n)` with witness leaves and length-`(b - 1)` directed paths
starting at every non-root center of `BS` (reused in Section 5 for Theorem 4). -/
theorem getCentersPolytreeList_regions {adj : List (List Bool)} {D : Digraph (Fin n)}
    [DecidableRel D.Adj] (hD : IsPolytree D) (hadj : MatchesDigraphAdj adj D) (b : ℕ) :
    let res := getCentersPolytreeList adj b
    ∃ (hlt1 : ∀ v ∈ res.1, v < n),
      (∀ v ∈ res.2, v < n) ∧
      res.1.Nodup ∧
      res.2.Nodup ∧
      (∀ v ∈ res.2, ∀ hv : v < n,
        2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u ⟨v, hv⟩).card) ∧
      (∀ w : Fin n, ∃ c ∈ res.1 ++ res.2, ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w) ∧
      (∃ (Sub : Fin res.1.length → Finset (Fin n)) (leaf : Fin res.1.length → Fin n),
        (Pairwise fun i j ↦ Disjoint (Sub i) (Sub j)) ∧
        (∀ i, (⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩ : Fin n) ∈ Sub i) ∧
        (∀ i, leaf i ∈ Sub i) ∧
        (∀ i (a : Fin n), DigraphReachIn D (b - 1) a (leaf i) → a ∈ Sub i) ∧
        (∀ i, (∃ u : Fin n, D.Adj u ⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩) →
          ∃ p : Fin ((b - 1) + 1) → Fin n,
            p 0 = ⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩ ∧
            (∀ j, p j ∈ Sub i) ∧
            (∀ j : Fin (b - 1), D.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)))) := by
  classical
  have hstep : ∀ st : List Bool × List ℕ × List ℕ,
      PolytreeExtractInv D b st.1 st.2.1 st.2.2 →
      PolytreeExtractInv D b (extractCenterStep adj b st).1
        (extractCenterStep adj b st).2.1 (extractCenterStep adj b st).2.2 ∧
      ((maskSet n st.1).Nonempty →
        (maskSet n (extractCenterStep adj b st).1).card < (maskSet n st.1).card) := by
    intro ⟨act, bs, bs'⟩ hinv
    rw [extractCenterStep_eq]
    dsimp only
    rw [hadj.1]
    set act' := bCuttingList adj act (b - 1)
    set A := maskSet n act
    set A' := maskSet n act'
    obtain ⟨hfind_ex, hA'_in, hSub_prop⟩ :=
      bCutting_sink_properties hD hadj hinv.in_closed (b - 1)
    generalize hfind : (List.range n).find? (fun v ↦ act'.getD v false &&
        digraphOutDeg adj act' v == 0) = opt
    cases opt with
    | none =>
      dsimp only
      refine ⟨hinv, fun hAne ↦ ?_⟩
      obtain ⟨v, hvA', hv_sink⟩ := hfind_ex hAne
      have hfalse := List.find?_eq_none.mp hfind v.val (List.mem_range.mpr v.isLt)
      have hv_act' : act'.getD v.val false = true := mem_maskSet.mp hvA'
      have hv_out0 : digraphOutDeg adj act' v.val = 0 := by
        rw [digraphOutDeg_eq_card hadj v, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact hv_sink
      simp only [hv_act', hv_out0, beq_self_eq_true, Bool.and_self] at hfalse
      exact absurd trivial hfalse
    | some vN =>
      dsimp only
      have hv_mem := List.mem_of_find?_eq_some hfind
      have hv_pred := List.find?_some hfind
      have hv_lt : vN < n := List.mem_range.mp hv_mem
      let v : Fin n := ⟨vN, hv_lt⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hv_pred
      have hvA' : v ∈ A' := mem_maskSet.mpr hv_pred.1
      have hv_sink : ∀ u ∈ A', ¬ D.Adj v u := by
        have h0 : (A'.filter fun u ↦ D.Adj v u).card = 0 := by
          rw [← digraphOutDeg_eq_card hadj v]; exact hv_pred.2
        exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
      obtain ⟨hvSub, hSub_A, hSub_out, hSub_in, hSub_path⟩ := hSub_prop v hvA' hv_sink
      set rem := outBallMask adj act vN (b - 1)
      set Sub := maskSet n rem
      set actNext := diffMask act rem
      have hactNext_len : actNext.length = n := by
        simp [actNext, diffMask_length, hinv.act_len]
      have hactNext_set : maskSet n actNext = A \ Sub := by
        ext x
        have hx_lt : x.val < act.length := hinv.act_len.symm ▸ x.isLt
        simp only [mem_maskSet, actNext, diffMask_eq, Finset.mem_sdiff, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range, hx_lt, Option.map_some, Option.getD_some,
          Bool.and_eq_true, Bool.not_eq_true']
        simp [A, Sub, mem_maskSet, List.getD_eq_getElem?_getD]
      have hcard_lt : (maskSet n actNext).card < A.card := by
        rw [hactNext_set]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hSub_A ⟨v, hvSub⟩)
      have hin_closed_next : ∀ x ∈ maskSet n actNext, ∀ u : Fin n, D.Adj u x →
          u ∈ maskSet n actNext := by
        intro x hx u hux
        rw [hactNext_set, Finset.mem_sdiff] at hx ⊢
        have huA : u ∈ A := hinv.in_closed x hx.1 u hux
        exact ⟨huA, fun huSub ↦ hx.2 (hSub_out u huSub x hx.1 hux)⟩
      have hv_inDeg_A : ((A'.filter fun u ↦ D.Adj u v).card) =
          (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card := by
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA'_in v hvA' u h, h⟩⟩
      have hv_inDeg_A_eq : (A.filter fun u ↦ D.Adj u v).card =
          (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card := by
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hinv.in_closed v (hSub_A hvSub) u h, h⟩⟩
      have hv_not_prev : vN ∉ bs ++ bs' := fun hmem ↦
        hinv.centers_not_act vN hmem hv_lt (hSub_A hvSub)
      have hv_not_bs : vN ∉ bs := fun h ↦ hv_not_prev (List.mem_append_left bs' h)
      have hv_not_bs' : vN ∉ bs' := fun h ↦ hv_not_prev (List.mem_append_right bs h)
      have hSub_reach : ∀ w ∈ Sub, DigraphReachIn D (b - 1) v w := fun w hw ↦
        ((outBallMask_spec hadj (hSub_A hvSub) (b - 1)).2 w |>.mp hw).to_digraphReachIn
      split_ifs with hdeg1
      · -- Branch 1: `inDeg_D(v) ≤ 1`, append `vN` to `bs`!
        refine ⟨?_, fun _ ↦ hcard_lt⟩
        have hv_inDeg_le1 : (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card ≤ 1 := by
          rw [← hv_inDeg_A, ← digraphInDeg_eq_card hadj v]; exact hdeg1
        have hbs_lt' : ∀ x ∈ bs ++ [vN], x < n := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hinv.bs_lt x h
          · exact List.mem_singleton.mp h ▸ hv_lt
        have hbs_nod' : (bs ++ [vN]).Nodup :=
          List.nodup_append.mpr ⟨hinv.bs_nodup, List.nodup_singleton _, fun a ha b hb h ↦
            hv_not_bs ((h.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
        have hcenters_not' : ∀ c ∈ (bs ++ [vN]) ++ bs', ∀ hc : c < n,
            (⟨c, hc⟩ : Fin n) ∉ maskSet n actNext := by
          intro c hc_mem hc hact
          rw [hactNext_set, Finset.mem_sdiff] at hact
          simp only [List.mem_append, List.mem_singleton] at hc_mem
          rcases hc_mem with (h1 | rfl) | h2
          · exact hinv.centers_not_act c (List.mem_append_left bs' h1) hc hact.1
          · exact hact.2 hvSub
          · exact hinv.centers_not_act c (List.mem_append_right bs h2) hc hact.1
        have hcov' : ∀ w : Fin n, w ∉ maskSet n actNext →
            ∃ c ∈ (bs ++ [vN]) ++ bs', ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w := by
          intro w hw
          rw [hactNext_set, Finset.mem_sdiff] at hw
          by_cases hwA : w ∈ A
          · have hwSub : w ∈ Sub := by by_contra h; exact hw ⟨hwA, h⟩
            exact ⟨vN, by simp, hv_lt, hSub_reach w hwSub⟩
          · obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hinv.covered w hwA
            refine ⟨c, ?_, hc_lt, hrc⟩
            rcases List.mem_append.mp hc_mem with h1 | h2
            · exact List.mem_append_left bs' (List.mem_append_left [vN] h1)
            · exact List.mem_append_right _ h2
        -- Construct the witness leaf `leafV ∈ Sub` and (when `inDeg_D(v) = 1`) path `pV`!
        have hleafV_ex : ∃ leafV ∈ Sub,
            (∀ a : Fin n, DigraphReachIn D (b - 1) a leafV → a ∈ Sub) ∧
            ((∃ u : Fin n, D.Adj u v) →
              ∃ p : Fin ((b - 1) + 1) → Fin n,
                p 0 = v ∧ (∀ j, p j ∈ Sub) ∧
                (∀ j : Fin (b - 1), D.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩))) := by
          by_cases hv_root : ∀ u : Fin n, ¬ D.Adj u v
          · refine ⟨v, hvSub, fun a ha ↦ ?_, fun ⟨u, huv⟩ ↦ absurd huv (hv_root u)⟩
            have hreach_v : ∀ k (a : Fin n), DigraphReachIn D k a v → a = v := by
              intro k
              induction k with
              | zero => intro a hr; cases hr; rfl
              | succ k ih =>
                intro a hr
                rcases digraphReachIn_succ_right_iff.mp hr with hr0 | ⟨w, _, hwv⟩
                · exact ih a hr0
                · exact absurd hwv (hv_root w)
            exact (hreach_v (b - 1) a ha) ▸ hvSub
          · push Not at hv_root
            have hv_in1 : (A.filter fun u ↦ D.Adj u v).card = 1 := by
              rw [hv_inDeg_A_eq]
              obtain ⟨u, huv⟩ := hv_root
              have hpos : 1 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card :=
                Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
              omega
            obtain ⟨p, hp0, hpSub, hpAdj, hpIn1⟩ := hSub_path hv_in1
            refine ⟨p ⟨b - 1, by omega⟩, hpSub _, ?_, fun _ ↦ ⟨p, hp0, hpSub, hpAdj⟩⟩
            -- Induction on `d ≤ j`: any vertex reaching `p j` in `≤ d` steps is `p t` for `t ≤ j`!
            have hback : ∀ d (j : Fin ((b - 1) + 1)), d ≤ j.val →
                ∀ a : Fin n, DigraphReachIn D d a (p j) → ∃ t : Fin ((b - 1) + 1), a = p t := by
              intro d
              induction d with
              | zero => intro j _ a hr; cases hr; exact ⟨j, rfl⟩
              | succ d ih =>
                intro j hdj a hr
                rcases digraphReachIn_succ_right_iff.mp hr with hr0 | ⟨u, hru, hupj⟩
                · exact ih j (by omega) a hr0
                · have hjpos : 1 ≤ j.val := by omega
                  let jpred : Fin (b - 1) := ⟨j.val - 1, by omega⟩
                  have hj_eq : (⟨jpred.val + 1, by omega⟩ : Fin ((b - 1) + 1)) = j :=
                    Fin.ext (by dsimp [jpred]; omega)
                  have hin1_j : (A.filter fun x ↦ D.Adj x (p j)).card = 1 := by
                    simpa [hj_eq] using hpIn1 jpred
                  have hadj_pred : D.Adj (p ⟨jpred.val, by omega⟩) (p j) := by
                    simpa [hj_eq] using hpAdj jpred
                  have huA : u ∈ A := hinv.in_closed (p j) (hSub_A (hpSub j)) u hupj
                  have hpA : p ⟨jpred.val, by omega⟩ ∈ A := hSub_A (hpSub _)
                  have hu_eq : u = p ⟨jpred.val, by omega⟩ :=
                    Finset.card_le_one.mp (le_of_eq hin1_j) u
                      (Finset.mem_filter.mpr ⟨huA, hupj⟩) (p ⟨jpred.val, by omega⟩)
                      (Finset.mem_filter.mpr ⟨hpA, hadj_pred⟩)
                  exact ih ⟨jpred.val, by omega⟩ (by dsimp [jpred]; omega) a (hu_eq ▸ hru)
            intro a ha
            obtain ⟨t, rfl⟩ := hback (b - 1) ⟨b - 1, by omega⟩ le_rfl a ha
            exact hpSub t
        obtain ⟨leafV, hleafV_mem, hleafV_reach, hpathV⟩ := hleafV_ex
        obtain ⟨Sub0, leaf0, hdisjA0, hpair0, hcen0, hleaf0, hreach0, hpath0⟩ :=
          hinv.exists_bs_regions
        -- Extend `Sub0, leaf0` by appending `(Sub, leafV)` at index `bs.length`!
        let Sub' : Fin (bs ++ [vN]).length → Finset (Fin n) := fun i ↦
          if hi : i.val < bs.length then Sub0 ⟨i.val, hi⟩ else Sub
        let leaf' : Fin (bs ++ [vN]).length → Fin n := fun i ↦
          if hi : i.val < bs.length then leaf0 ⟨i.val, hi⟩ else leafV
        refine ⟨hactNext_len, hin_closed_next, hbs_lt', hinv.bs'_lt, hbs_nod', hinv.bs'_nodup,
          hcenters_not', hinv.bs'_inDeg_ge2, hcov', ⟨Sub', leaf', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro i
          dsimp only [Sub']
          rw [hactNext_set]
          split_ifs with hi
          · exact Finset.disjoint_of_subset_right Finset.sdiff_subset (hdisjA0 ⟨i.val, hi⟩)
          · exact Finset.disjoint_sdiff
        · intro i j hij
          dsimp only [Sub']
          by_cases hi : i.val < bs.length <;> by_cases hj : j.val < bs.length <;>
            simp only [hi, hj, ↓reduceDIte]
          · exact hpair0 (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
          · exact Finset.disjoint_of_subset_right hSub_A (hdisjA0 ⟨i.val, hi⟩)
          · exact (Finset.disjoint_of_subset_right hSub_A (hdisjA0 ⟨j.val, hj⟩)).symm
          · exfalso
            have hi_lt : i.val < (bs ++ [vN]).length := i.isLt
            have hj_lt : j.val < (bs ++ [vN]).length := j.isLt
            have hlen_app : (bs ++ [vN]).length = bs.length + 1 := by simp
            exact hij (Fin.ext (by omega))
        · intro i
          dsimp only [Sub']
          split_ifs with hi
          · have hget : (bs ++ [vN])[i.val]'i.isLt = bs[i.val]'hi := List.getElem_append_left hi
            have heq : (⟨(bs ++ [vN])[i.val]'i.isLt, hbs_lt' _ (List.getElem_mem i.isLt)⟩ : Fin n) =
                ⟨bs[i.val]'hi, hinv.bs_lt _ (List.getElem_mem hi)⟩ := Fin.ext hget
            exact heq ▸ hcen0 ⟨i.val, hi⟩
          · have hi_eq : i.val = bs.length := by
              have hlen_app : (bs ++ [vN]).length = bs.length + 1 := by simp
              omega
            have hget : (bs ++ [vN])[i.val]'i.isLt = vN := by
              simp [hi_eq]
            have heq : (⟨(bs ++ [vN])[i.val]'i.isLt, hbs_lt' _ (List.getElem_mem i.isLt)⟩ : Fin n) =
                v := Fin.ext hget
            exact heq ▸ hvSub
        · intro i
          dsimp only [Sub', leaf']
          split_ifs with hi
          · exact hleaf0 ⟨i.val, hi⟩
          · exact hleafV_mem
        · intro i a ha
          dsimp only [Sub', leaf'] at ha ⊢
          split_ifs at ha ⊢ with hi
          · exact hreach0 ⟨i.val, hi⟩ a ha
          · exact hleafV_reach a ha
        · intro i hex_in
          dsimp only [Sub']
          split_ifs with hi
          · have hget : (bs ++ [vN])[i.val]'i.isLt = bs[i.val]'hi := List.getElem_append_left hi
            have heq : (⟨(bs ++ [vN])[i.val]'i.isLt, hbs_lt' _ (List.getElem_mem i.isLt)⟩ : Fin n) =
                ⟨bs[i.val]'hi, hinv.bs_lt _ (List.getElem_mem hi)⟩ := Fin.ext hget
            rw [heq] at hex_in ⊢
            exact hpath0 ⟨i.val, hi⟩ hex_in
          · have hi_eq : i.val = bs.length := by
              have hlen_app : (bs ++ [vN]).length = bs.length + 1 := by simp
              omega
            have hget : (bs ++ [vN])[i.val]'i.isLt = vN := by simp [hi_eq]
            have heq : (⟨(bs ++ [vN])[i.val]'i.isLt, hbs_lt' _ (List.getElem_mem i.isLt)⟩ : Fin n) =
                v := Fin.ext hget
            rw [heq] at hex_in ⊢
            exact hpathV hex_in
      · -- Branch 2: `inDeg_D(v) ≥ 2`, append `vN` to `bs'`!
        refine ⟨?_, fun _ ↦ hcard_lt⟩
        have hv_inDeg_ge2 : 2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card := by
          rw [← hv_inDeg_A, ← digraphInDeg_eq_card hadj v]
          change ¬ digraphInDeg adj act' v.val ≤ 1 at hdeg1
          omega
        have hbs'_lt' : ∀ x ∈ bs' ++ [vN], x < n := by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hinv.bs'_lt x h
          · exact List.mem_singleton.mp h ▸ hv_lt
        have hbs'_nod' : (bs' ++ [vN]).Nodup :=
          List.nodup_append.mpr ⟨hinv.bs'_nodup, List.nodup_singleton _, fun a ha b hb h ↦
            hv_not_bs' ((h.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
        have hcenters_not' : ∀ c ∈ bs ++ (bs' ++ [vN]), ∀ hc : c < n,
            (⟨c, hc⟩ : Fin n) ∉ maskSet n actNext := by
          intro c hc_mem hc hact
          rw [hactNext_set, Finset.mem_sdiff] at hact
          simp only [List.mem_append, List.mem_singleton] at hc_mem
          rcases hc_mem with h1 | h2 | rfl
          · exact hinv.centers_not_act c (List.mem_append_left bs' h1) hc hact.1
          · exact hinv.centers_not_act c (List.mem_append_right bs h2) hc hact.1
          · exact hact.2 hvSub
        have hbs'_ge2' : ∀ x ∈ bs' ++ [vN], ∀ hx : x < n,
            2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u ⟨x, hx⟩).card := by
          intro x hx_mem hx
          rcases List.mem_append.mp hx_mem with h1 | h2
          · exact hinv.bs'_inDeg_ge2 x h1 hx
          · have hEq : (⟨x, hx⟩ : Fin n) = v := Fin.ext (List.mem_singleton.mp h2)
            exact hEq ▸ hv_inDeg_ge2
        have hcov' : ∀ w : Fin n, w ∉ maskSet n actNext →
            ∃ c ∈ bs ++ (bs' ++ [vN]), ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w := by
          intro w hw
          rw [hactNext_set, Finset.mem_sdiff] at hw
          by_cases hwA : w ∈ A
          · have hwSub : w ∈ Sub := by by_contra h; exact hw ⟨hwA, h⟩
            exact ⟨vN, by simp, hv_lt, hSub_reach w hwSub⟩
          · obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hinv.covered w hwA
            refine ⟨c, ?_, hc_lt, hrc⟩
            rcases List.mem_append.mp hc_mem with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right bs (List.mem_append_left [vN] h2)
        obtain ⟨Sub0, leaf0, hdisjA0, hpair0, hcen0, hleaf0, hreach0, hpath0⟩ :=
          hinv.exists_bs_regions
        refine ⟨hactNext_len, hin_closed_next, hinv.bs_lt, hbs'_lt', hinv.bs_nodup, hbs'_nod',
          hcenters_not', hbs'_ge2', hcov',
          ⟨Sub0, leaf0, fun i ↦ by
            rw [hactNext_set]
            exact Finset.disjoint_of_subset_right Finset.sdiff_subset (hdisjA0 i),
            hpair0, hcen0, hleaf0, hreach0, hpath0⟩⟩
  -- Foldl induction over `List.range k`: `PolytreeExtractInv` holds AND `(maskSet n st.1).card + k
  -- ≤ n`
  -- whenever `(maskSet n st.1).Nonempty`!
  let initSt : List Bool × List ℕ × List ℕ := (List.replicate n true, [], [])
  have hinv0 : PolytreeExtractInv D b initSt.1 initSt.2.1 initSt.2.2 := by
    refine ⟨by simp [initSt], fun _ _ u _ ↦ by simp [initSt, maskSet_replicate_true],
      by simp [initSt], by simp [initSt], List.nodup_nil, List.nodup_nil, by simp [initSt],
      by simp [initSt], fun w hw ↦ by simp [initSt, maskSet_replicate_true] at hw,
      ⟨fun i ↦ absurd i.isLt (by simp [initSt]), fun i ↦ absurd i.isLt (by simp [initSt]),
        fun i ↦ absurd i.isLt (by simp [initSt]),
        fun i _ _ ↦ absurd i.isLt (by simp [initSt]),
        fun i ↦ absurd i.isLt (by simp [initSt]),
        fun i ↦ absurd i.isLt (by simp [initSt]),
        fun i _ _ ↦ absurd i.isLt (by simp [initSt]),
        fun i _ ↦ absurd i.isLt (by simp [initSt])⟩⟩
  have hfold : ∀ k,
      let st := (List.range k).foldl (fun s _ ↦ extractCenterStep adj b s) initSt
      PolytreeExtractInv D b st.1 st.2.1 st.2.2 ∧
      (maskSet n st.1).card + k ≤ n + (if maskSet n st.1 = ∅ then k else 0) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, add_zero]
      refine ⟨hinv0, ?_⟩
      simp [initSt, maskSet_replicate_true]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (fun s _ ↦ extractCenterStep adj b s) initSt
      obtain ⟨hinv_k, hcard_k⟩ := ih
      obtain ⟨hinv_s, hdec_s⟩ := hstep st hinv_k
      refine ⟨hinv_s, ?_⟩
      by_cases hemp : maskSet n st.1 = ∅
      · -- If `maskSet n st.1 = ∅`, then `maskSet n st'.1 ⊆ ∅`, so it stays `∅`!
        have hemp' : maskSet n (extractCenterStep adj b st).1 = ∅ := by
          rw [extractCenterStep_eq]
          dsimp only
          rw [hadj.1]
          cases hfind : (List.range n).find? (fun v ↦
              (bCuttingList adj st.1 (b - 1)).getD v false &&
              digraphOutDeg adj (bCuttingList adj st.1 (b - 1)) v == 0) with
          | none => exact hemp
          | some vN =>
            have hv_lt : vN < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hv_pred := List.find?_some hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hv_pred
            have hv_in : (⟨vN, hv_lt⟩ : Fin n) ∈ maskSet n (bCuttingList adj st.1 (b - 1)) :=
              mem_maskSet.mpr hv_pred.1
            have hv_st : (⟨vN, hv_lt⟩ : Fin n) ∈ maskSet n st.1 :=
              bCuttingList_subset hadj st.1 0 (b - 1) (Nat.zero_le _) hv_in
            rw [hemp] at hv_st
            exact absurd hv_st (Finset.notMem_empty _)
        simp [hemp']
      · have hne : (maskSet n st.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hlt := hdec_s hne
        split_ifs at hcard_k ⊢ <;> omega
  obtain ⟨hinv_n, hcard_n⟩ := hfold n
  set finalSt := (List.range n).foldl (fun s _ ↦ extractCenterStep adj b s) initSt
  have hfinal_empty : maskSet n finalSt.1 = ∅ := by
    by_contra hne
    simp only [hne, ↓reduceIte, add_zero] at hcard_n
    have hpos : 1 ≤ (maskSet n finalSt.1).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  have hres_eq : getCentersPolytreeList adj b = finalSt.2 := by
    rw [getCentersPolytreeList_eq, hadj.1]
  suffices ∀ res : List ℕ × List ℕ, finalSt.2 = res →
      ∃ (hlt1 : ∀ v ∈ res.1, v < n),
        (∀ v ∈ res.2, v < n) ∧
        res.1.Nodup ∧
        res.2.Nodup ∧
        (∀ v ∈ res.2, ∀ hv : v < n,
          2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u ⟨v, hv⟩).card) ∧
        (∀ w : Fin n, ∃ c ∈ res.1 ++ res.2, ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w) ∧
        (∃ (Sub : Fin res.1.length → Finset (Fin n)) (leaf : Fin res.1.length → Fin n),
          (Pairwise fun i j ↦ Disjoint (Sub i) (Sub j)) ∧
          (∀ i, (⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩ : Fin n) ∈ Sub i) ∧
          (∀ i, leaf i ∈ Sub i) ∧
          (∀ i (a : Fin n), DigraphReachIn D (b - 1) a (leaf i) → a ∈ Sub i) ∧
          (∀ i, (∃ u : Fin n, D.Adj u ⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩) →
            ∃ p : Fin ((b - 1) + 1) → Fin n,
              p 0 = ⟨res.1[i.val], hlt1 _ (List.getElem_mem i.isLt)⟩ ∧
              (∀ j, p j ∈ Sub i) ∧
              (∀ j : Fin (b - 1), D.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)))) from
    this _ hres_eq.symm
  rintro _ rfl
  obtain ⟨Sub, leaf, -, hpair, hcen, hleaf, hreach, hpath⟩ := hinv_n.exists_bs_regions
  refine ⟨hinv_n.bs_lt, hinv_n.bs'_lt, hinv_n.bs_nodup, hinv_n.bs'_nodup, hinv_n.bs'_inDeg_ge2,
    fun w ↦ hinv_n.covered w (by rw [hfinal_empty]; exact Finset.notMem_empty w),
    ⟨Sub, leaf, hpair, hcen, hleaf, hreach, hpath⟩⟩

/-- **Full specification of `getCentersPolytreeList`** (Algorithm 3):
on any finite polytree `D` matching `adj` and any `b : ℕ`, returns `(BS, BS')` such that:
1. Every vertex in `BS ++ BS'` is `< n`, and `BS ++ BS'` `(b - 1)`-dominates all of `Fin n`.
2. **Lemma `lemmabs`** (`main.tex:485-496`): whenever `digraphBurningNumber D ≤ b`,
   `BS.length ≤ digraphBurningNumber D` (contrapositively, `b < BS.length → b < b(D)`).
3. **Lemma `lemmabsd`** (`main.tex:544-553`): `BS'.length < digraphBurningNumber D` (hence
   `b < BS'.length → b < b(D)`).
4. On any single-rooted arborescence (`inDeg ≤ 1` everywhere), `BS' = []`. -/
theorem getCentersPolytreeList_spec {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsPolytree D) (hadj : MatchesDigraphAdj adj D) (b : ℕ) :
    let res := getCentersPolytreeList adj b
    (∀ v ∈ res.1, v < n) ∧
    (∀ v ∈ res.2, v < n) ∧
    (∀ w : Fin n, ∃ c ∈ res.1 ++ res.2, ∃ hc : c < n, DigraphReachIn D (b - 1) ⟨c, hc⟩ w) ∧
    (digraphBurningNumber D ≤ b → res.1.length ≤ digraphBurningNumber D) ∧
    res.2.length < digraphBurningNumber D ∧
    ((∀ v : Fin n, ∀ u₁ u₂ : Fin n, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂) → res.2 = []) := by
  classical
  have hne : Nonempty (Fin n) := hD.nonempty
  set res := getCentersPolytreeList adj b
  obtain ⟨hlt1, hlt2, -, hnod2, hge2, hcov, Sub, leaf, hpair, -, -, hreach, -⟩ :=
    getCentersPolytreeList_regions hD hadj b
  -- Proof of Lemma `lemmabs`: if `b(D) ≤ b`, then `res.1.length ≤ b(D)`.
  have hlemmabs : digraphBurningNumber D ≤ b → res.1.length ≤ digraphBurningNumber D := by
    intro hb
    obtain ⟨x, hx⟩ := exists_digraphIsBurningSeq_burningNumber D
    rw [digraphIsBurningSeq_iff] at hx
    have hcov_leaf : ∀ i : Fin res.1.length, ∃ t : Fin (digraphBurningNumber D),
        DigraphReachIn D (digraphBurningNumber D - 1 - t.val) (x t) (leaf i) :=
      fun i ↦ hx (leaf i)
    choose f hf using hcov_leaf
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne_ij
      have hi_in : x (f i) ∈ Sub i := hreach i (x (f i)) ((hf i).mono (by omega))
      have hj_in : x (f j) ∈ Sub j := hreach j (x (f j)) ((hf j).mono (by omega))
      rw [hij] at hi_in
      exact Finset.disjoint_left.mp (hpair hne_ij) hi_in hj_in
    have hle := Fintype.card_le_of_injective f hinj
    simpa using hle
  -- Proof of Lemma `lemmabsd`: `res.2.length < digraphBurningNumber D`.
  have hlemmabsd : res.2.length < digraphBurningNumber D := by
    let S2 : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ 2 ≤ (Finset.univ.filter fun u : Fin n ↦ D.Adj u v).card
    have hinj2 : Function.Injective (fun i : Fin res.2.length ↦
        (⟨res.2[i.val], hlt2 _ (List.getElem_mem i.isLt)⟩ : Fin n)) := by
      intro i j hij
      have hval : res.2[i.val] = res.2[j.val] := congrArg Fin.val hij
      exact (List.nodup_iff_injective_getElem.mp hnod2) hval
    have hmem2 : ∀ i : Fin res.2.length,
        (⟨res.2[i.val], hlt2 _ (List.getElem_mem i.isLt)⟩ : Fin n) ∈ S2 := fun i ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2 _ (List.getElem_mem i.isLt) _⟩
    have hcard_le : res.2.length ≤ S2.card := by
      let f : Fin res.2.length → S2 := fun i ↦ ⟨⟨res.2[i.val], hlt2 _ (List.getElem_mem i.isLt)⟩,
        hmem2 i⟩
      have hf_inj : Function.Injective f := fun i j h ↦ hinj2 (congrArg Subtype.val h)
      simpa using Fintype.card_le_of_injective f hf_inj
    have hbal := hD.card_inDegGeTwo_lt_inDegZero
    have hroot := card_inDegZero_le_digraphBurningNumber D
    change S2.card + 1 ≤ _ at hbal
    omega
  -- On an arborescence (`inDeg ≤ 1` everywhere), `res.2 = []`:
  have harb : (∀ v : Fin n, ∀ u₁ u₂ : Fin n, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂) →
      res.2 = [] := by
    intro huniq
    cases h2 : res.2 with
    | nil => rfl
    | cons x tl =>
      have hx_mem : x ∈ res.2 := by rw [h2]; exact List.mem_cons_self
      have hx_lt : x < n := hlt2 x hx_mem
      have h2le := hge2 x hx_mem hx_lt
      have hle1 : (Finset.univ.filter fun u : Fin n ↦ D.Adj u ⟨x, hx_lt⟩).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦
          huniq ⟨x, hx_lt⟩ a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      omega
  exact ⟨hlt1, hlt2, hcov, hlemmabs, hlemmabsd, harb⟩

/-- **Lemma `lemmabs` (`main.tex:485-496`)**: if `|BS| > b`, then `b < digraphBurningNumber D`. -/
theorem card_bs_gt_imp_lt_digraphBurningNumber {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsPolytree D) (hadj : MatchesDigraphAdj adj D) (b : ℕ)
    (hgt : b < (getCentersPolytreeList adj b).1.length) :
    b < digraphBurningNumber D := by
  by_contra hle
  push Not at hle
  have h := (getCentersPolytreeList_spec hD hadj b).2.2.2.1 hle
  omega

/-- **Lemma `lemmabsd` (`main.tex:544-553`)**: if `|BS'| > b`, then `b < digraphBurningNumber D`. -/
theorem card_bsPrime_gt_imp_lt_digraphBurningNumber {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsPolytree D) (hadj : MatchesDigraphAdj adj D) (b : ℕ)
    (hgt : b < (getCentersPolytreeList adj b).2.length) :
    b < digraphBurningNumber D := by
  have h := (getCentersPolytreeList_spec hD hadj b).2.2.2.2.1
  omega

/-- Helper: minimality of the index selected by `List.findSome?` on `List.range n`. -/
lemma findSome?_range_first {α : Type*} (f : ℕ → Option α) (n : ℕ) {a : α}
    (hfind : (List.range n).findSome? f = some a) :
    ∃ k₀ < n, f k₀ = some a ∧ ∀ m < k₀, f m = none := by
  obtain ⟨l₁, k₀, l₂, hsplit, hfk₀, hprev⟩ := List.findSome?_eq_some_iff.mp hfind
  have hk₀_mem : k₀ ∈ List.range n := hsplit ▸ List.mem_append_right l₁ List.mem_cons_self
  have hk₀_lt : k₀ < n := List.mem_range.mp hk₀_mem
  refine ⟨k₀, hk₀_lt, hfk₀, fun m hm ↦ ?_⟩
  have hm_lt : m < n := by omega
  have hlen : (List.range n).length = n := List.length_range
  have hm_idx : (List.range n)[m]'(by omega) = m := List.getElem_range _
  have hk₀_idx : (List.range n)[k₀]'(by omega) = k₀ := List.getElem_range _
  have hl1_len : l₁.length = k₀ := by
    have hlt_l1 : l₁.length < n := by
      have := congrArg List.length hsplit
      simp only [List.length_range, List.length_append, List.length_cons] at this
      omega
    have hget : (List.range n)[l₁.length]'(by omega) = k₀ := by
      have := congrArg (fun l : List ℕ ↦ l[l₁.length]?) hsplit
      simp only [List.getElem?_eq_getElem (show l₁.length < (List.range n).length by omega),
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at this
      exact Option.some.inj this
    rw [List.getElem_range] at hget
    exact hget
  have hm_in_l1 : m ∈ l₁ := by
    have hm_lt1 : m < l₁.length := by omega
    have hget : l₁[m]'hm_lt1 = m := by
      have := congrArg (fun l : List ℕ ↦ l[m]?) hsplit
      simp only [List.getElem?_eq_getElem (show m < (List.range n).length by omega),
        List.getElem?_append_left hm_lt1, List.getElem?_eq_getElem hm_lt1] at this
      rw [List.getElem_range] at this
      exact (Option.some.inj this).symm
    exact hget ▸ List.getElem_mem hm_lt1
  exact hprev m hm_in_l1

/-! ### Theorem 2 (`main.tex:556-562`): `3`-approximation on polytrees -/

/-- **Theorem 2 (`main.tex:556-562`, executable specification)**:
on any finite polytree `D` matching `adj`, `polytreeBurnApproxList adj` returns a valid directed
burning sequence of length at most `3 * digraphBurningNumber D - 1` (hence `≤ 3 * b(D)`). -/
theorem polytreeBurnApproxList_spec {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsPolytree D) (hadj : MatchesDigraphAdj adj D) :
    let seq := polytreeBurnApproxList adj
    (∀ x ∈ seq, x < n) ∧
    (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < n,
      DigraphIsBurningSeq D seq.length (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin n))) ∧
    seq.length ≤ 3 * digraphBurningNumber D - 1 := by
  classical
  have hne : Nonempty (Fin n) := hD.nonempty
  have hn : 1 ≤ n := by
    have hpos : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
    omega
  set bOpt := digraphBurningNumber D
  have hbOpt_pos : 1 ≤ bOpt := digraphBurningNumber_pos D
  have hbOpt_le_n : bOpt ≤ n := by simpa using digraphBurningNumber_le_card D
  let f : ℕ → Option (List ℕ) := fun k ↦
    let b := k + 1
    let res := getCentersPolytreeList adj b
    if res.1.length ≤ b && res.2.length ≤ b then
      some (res.1 ++ res.2 ++ List.replicate (b - 1) 0)
    else none
  have hf_bOpt : (f (bOpt - 1)).isSome := by
    have hsub : bOpt - 1 + 1 = bOpt := by omega
    obtain ⟨-, -, -, hbs, hbs', -⟩ := getCentersPolytreeList_spec hD hadj bOpt
    have h1 : (getCentersPolytreeList adj bOpt).1.length ≤ bOpt := hbs le_rfl
    have h2 : (getCentersPolytreeList adj bOpt).2.length ≤ bOpt := le_of_lt hbs'
    simp [f, hsub, h1, h2]
  cases hfind : (List.range n).findSome? f with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hfind (bOpt - 1) (List.mem_range.mpr (by omega))
    simp [hnone] at hf_bOpt
  | some seq =>
    have hseq_eq : polytreeBurnApproxList adj = seq := by
      rw [polytreeBurnApproxList_eq, hadj.1]
      change (match (List.range n).findSome? f with | some s => s | none => List.range n) = seq
      rw [hfind]
    suffices ∀ s : List ℕ, seq = s →
        (∀ x ∈ s, x < n) ∧
        (∃ hlt : ∀ i : Fin s.length, s[i.val] < n,
          DigraphIsBurningSeq D s.length (fun i : Fin s.length ↦ (⟨s[i.val], hlt i⟩ : Fin n))) ∧
        s.length ≤ 3 * bOpt - 1 from this _ hseq_eq.symm
    rintro _ rfl
    obtain ⟨k₀, hk₀_lt, hfk₀, hprev⟩ := findSome?_range_first f n hfind
    have hk₀_le : k₀ ≤ bOpt - 1 := by
      by_contra hgt
      have hnone := hprev (bOpt - 1) (by omega)
      simp [hnone] at hf_bOpt
    set b := k₀ + 1
    set res := getCentersPolytreeList adj b
    have hfb : (if res.1.length ≤ b && res.2.length ≤ b then
        some (res.1 ++ res.2 ++ List.replicate (b - 1) 0) else none) = some seq := hfk₀
    split_ifs at hfb with hcond
    injection hfb with hseq_def
    subst hseq_def
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hlt1, hlt2, hcov, -, -, -⟩ := getCentersPolytreeList_spec hD hadj b
    change ∀ w : Fin n, ∃ c ∈ res.1 ++ res.2, ∃ hc : c < n, DigraphReachIn D (b -
      1) ⟨c, hc⟩ w at hcov
    have hall_lt : ∀ x ∈ res.1 ++ res.2 ++ List.replicate (b - 1) 0, x < n := by
      intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (h1 | h2) | ⟨-, rfl⟩
      · exact hlt1 x h1
      · exact hlt2 x h2
      · omega
    have hlen_seq : (res.1 ++ res.2 ++ List.replicate (b - 1) 0).length =
        res.1.length + res.2.length + (b - 1) := by
      simp only [List.length_append, List.length_replicate]
    refine ⟨hall_lt, ⟨fun i ↦ hall_lt _ (List.getElem_mem i.isLt),
      digraphIsBurningSeq_iff.mpr fun w ↦ ?_⟩, ?_⟩
    · obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hcov w
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hc_mem
      have hj_seq : j < (res.1 ++ res.2 ++ List.replicate (b - 1) 0).length := by
        simp only [List.length_append] at hj_lt ⊢; omega
      refine ⟨⟨j, hj_seq⟩, ?_⟩
      have hget : (res.1 ++ res.2 ++ List.replicate (b - 1) 0)[j]'hj_seq = c := by
        rw [List.getElem_append_left hj_lt, hj_eq]
      have hvc : (⟨(res.1 ++ res.2 ++ List.replicate (b - 1) 0)[j]'hj_seq,
          hall_lt _ (List.getElem_mem _)⟩ : Fin n) = ⟨c, hc_lt⟩ := Fin.ext hget
      rw [hvc]
      refine hrc.mono ?_
      simp only [List.length_append] at hj_lt
      dsimp only
      omega
    · omega

/-- Helper: digraph isomorphism preserves `digraphBurningNumber`. -/
lemma digraphBurningNumber_eq_of_equiv {V W : Type*} [Finite V] [Finite W]
    {D : Digraph V} {D' : Digraph W} (e : V ≃ W)
    (hrel : ∀ u v : V, D.Adj u v ↔ D'.Adj (e u) (e v)) :
    digraphBurningNumber D' = digraphBurningNumber D := by
  have hreach_fwd : ∀ {k : ℕ} {u v : V}, DigraphReachIn D k u v →
      DigraphReachIn D' k (e u) (e v) := by
    intro k u v h
    induction h with
    | refl k u => exact .refl k (e u)
    | step hadj _ ih => exact .step ((hrel _ _).mp hadj) ih
  have hreach_bwd : ∀ {k : ℕ} {u v : W}, DigraphReachIn D' k u v →
      DigraphReachIn D k (e.symm u) (e.symm v) := by
    intro k u v h
    induction h with
    | refl k u => exact .refl k (e.symm u)
    | step hadj _ ih =>
      exact .step ((hrel _ _).mpr (by simpa using hadj)) ih
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_digraphIsBurningSeq_burningNumber D
    rw [digraphIsBurningSeq_iff] at hx
    refine digraphBurningNumber_le_of_isBurningSeq (x := fun i ↦ e (x i))
      (digraphIsBurningSeq_iff.mpr fun y ↦ ?_)
    obtain ⟨k, hk⟩ := hx (e.symm y)
    exact ⟨k, by simpa using hreach_fwd hk⟩
  · obtain ⟨x, hx⟩ := exists_digraphIsBurningSeq_burningNumber D'
    rw [digraphIsBurningSeq_iff] at hx
    refine digraphBurningNumber_le_of_isBurningSeq (x := fun i ↦ e.symm (x i))
      (digraphIsBurningSeq_iff.mpr fun y ↦ ?_)
    obtain ⟨k, hk⟩ := hx (e y)
    exact ⟨k, by simpa using hreach_bwd hk⟩

/-- **Theorem 2 (`main.tex:556-562`, polymorphic finite-polytree statement)**:
every finite multi-rooted directed tree (polytree) `D` admits a directed burning sequence of length
at most `3 * digraphBurningNumber D - 1` (and at most `3 * digraphBurningNumber D`). -/
theorem exists_polytree_burningSeq_approx_3 {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsPolytree D) :
    ∃ (m : ℕ) (x : Fin m → V),
      DigraphIsBurningSeq D m x ∧
      m ≤ 3 * digraphBurningNumber D - 1 ∧
      m ≤ 3 * digraphBurningNumber D := by
  have := Fintype.ofFinite V
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  have hrel : ∀ u v : V, D.Adj u v ↔ D'.Adj (e u) (e v) := by
    intro u v; simp [D']
  have hne' : Nonempty (Fin (Fintype.card V)) := ⟨e hD.nonempty.some⟩
  have hD' : IsPolytree D' := by
    refine ⟨fun v hv ↦ hD.loopless _ hv, fun u v huv hvu ↦ hD.asymm huv hvu, ?_⟩
    have hiso : SimpleGraph.fromRel D.Adj ≃g SimpleGraph.fromRel D'.Adj :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.fromRel_adj, hrel, ne_eq, EmbeddingLike.apply_eq_iff_eq] }
    have htree := hD.underlying_isTree
    refine ⟨⟨fun u v ↦ ?_⟩, fun u c hc ↦ ?_⟩
    · obtain ⟨w⟩ := htree.1.preconnected (hiso.symm u) (hiso.symm v)
      exact ⟨(w.map hiso.toHom).copy (by simp) (by simp)⟩
    · exact htree.2 (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)
  let adj : List (List Bool) :=
    (List.finRange (Fintype.card V)).map fun u ↦
      (List.finRange (Fintype.card V)).map fun v ↦ decide (D'.Adj u v)
  have hadj : MatchesDigraphAdj adj D' := by
    refine ⟨by simp [adj], fun u v ↦ ?_⟩
    simp [adj, digraphAdjGet_eq, List.getD_eq_getElem?_getD, u.isLt, v.isLt]
  obtain ⟨-, ⟨hlt, hburn'⟩, hlen'⟩ := polytreeBurnApproxList_spec hD' hadj
  rw [digraphIsBurningSeq_iff] at hburn'
  have hbn_eq := digraphBurningNumber_eq_of_equiv e hrel
  rw [hbn_eq] at hlen'
  have hreach_bwd : ∀ {k : ℕ} {u v : Fin (Fintype.card V)}, DigraphReachIn D' k u v →
      DigraphReachIn D k (e.symm u) (e.symm v) := by
    intro k u v h
    induction h with
    | refl k u => exact .refl k (e.symm u)
    | step hadj _ ih => exact .step hadj ih
  refine ⟨(polytreeBurnApproxList adj).length,
    fun i ↦ e.symm ⟨(polytreeBurnApproxList adj)[i.val], hlt i⟩,
    digraphIsBurningSeq_iff.mpr fun y ↦ ?_, hlen', by omega⟩
  obtain ⟨k, hk⟩ := hburn' (e y)
  exact ⟨k, by simpa using hreach_bwd hk⟩

/-! ### Theorem 3 (`main.tex:566-570`): `2`-approximation on arborescences -/

/-- **Theorem 3 (`main.tex:566-570`, executable specification)**:
on any finite single-rooted directed tree (arborescence) `D` matching `adj`,
`arborescenceBurnApprox2List adj` returns a valid directed burning sequence of length at most
`2 * digraphBurningNumber D - 1` (hence `≤ 2 * b(D)`). -/
theorem arborescenceBurnApprox2List_spec {adj : List (List Bool)} {D : Digraph (Fin n)}
    (hD : IsSingleRootedTree D) (hadj : MatchesDigraphAdj adj D) :
    let seq := arborescenceBurnApprox2List adj
    (∀ x ∈ seq, x < n) ∧
    (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < n,
      DigraphIsBurningSeq D seq.length (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin n))) ∧
    seq.length ≤ 2 * digraphBurningNumber D - 1 := by
  classical
  have hP : IsPolytree D := hD.isPolytree
  have hne : Nonempty (Fin n) := hP.nonempty
  have hn : 1 ≤ n := by
    have hpos : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
    omega
  obtain ⟨r0, hr0⟩ := isSingleRootedTree_iff.mp hD
  have huniq : ∀ v u₁ u₂ : Fin n, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ :=
    fun _ _ _ h1 h2 ↦ (Digraph.IsBranching.of_isOutArborescence hr0).in_unique h1 h2
  set bOpt := digraphBurningNumber D
  have hbOpt_pos : 1 ≤ bOpt := digraphBurningNumber_pos D
  have hbOpt_le_n : bOpt ≤ n := by simpa using digraphBurningNumber_le_card D
  let f : ℕ → Option (List ℕ) := fun k ↦
    let b := k + 1
    let res := getCentersPolytreeList adj b
    if res.1.length ≤ b then some (res.1 ++ List.replicate (b - 1) 0) else none
  have hf_bOpt : (f (bOpt - 1)).isSome := by
    have hsub : bOpt - 1 + 1 = bOpt := by omega
    have h1 : (getCentersPolytreeList adj bOpt).1.length ≤ bOpt :=
      (getCentersPolytreeList_spec hP hadj bOpt).2.2.2.1 le_rfl
    simp [f, hsub, h1]
  cases hfind : (List.range n).findSome? f with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hfind (bOpt - 1) (List.mem_range.mpr (by omega))
    simp [hnone] at hf_bOpt
  | some seq =>
    have hseq_eq : arborescenceBurnApprox2List adj = seq := by
      rw [arborescenceBurnApprox2List_eq, hadj.1]
      change (match (List.range n).findSome? f with | some s => s | none => List.range n) = seq
      rw [hfind]
    suffices ∀ s : List ℕ, seq = s →
        (∀ x ∈ s, x < n) ∧
        (∃ hlt : ∀ i : Fin s.length, s[i.val] < n,
          DigraphIsBurningSeq D s.length (fun i : Fin s.length ↦ (⟨s[i.val], hlt i⟩ : Fin n))) ∧
        s.length ≤ 2 * bOpt - 1 from this _ hseq_eq.symm
    rintro _ rfl
    obtain ⟨k₀, hk₀_lt, hfk₀, hprev⟩ := findSome?_range_first f n hfind
    have hk₀_le : k₀ ≤ bOpt - 1 := by
      by_contra hgt
      have hnone := hprev (bOpt - 1) (by omega)
      simp [hnone] at hf_bOpt
    set b := k₀ + 1
    set res := getCentersPolytreeList adj b
    have hfb : (if res.1.length ≤ b then some (res.1 ++ List.replicate (b - 1) 0) else none) =
        some seq := hfk₀
    split_ifs at hfb with hcond
    injection hfb with hseq_def
    subst hseq_def
    obtain ⟨hlt1, -, hcov, -, -, harb⟩ := getCentersPolytreeList_spec hP hadj b
    change ∀ w : Fin n, ∃ c ∈ res.1 ++ res.2, ∃ hc : c < n, DigraphReachIn D (b -
      1) ⟨c, hc⟩ w at hcov
    have hnil : res.2 = [] := harb huniq
    have hall_lt : ∀ x ∈ res.1 ++ List.replicate (b - 1) 0, x < n := by
      intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with h1 | ⟨-, rfl⟩
      · exact hlt1 x h1
      · omega
    have hlen_seq : (res.1 ++ List.replicate (b - 1) 0).length = res.1.length + (b - 1) := by
      simp only [List.length_append, List.length_replicate]
    refine ⟨hall_lt, ⟨fun i ↦ hall_lt _ (List.getElem_mem i.isLt),
      digraphIsBurningSeq_iff.mpr fun w ↦ ?_⟩, ?_⟩
    · obtain ⟨c, hc_mem, hc_lt, hrc⟩ := hcov w
      rw [hnil, List.append_nil] at hc_mem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hc_mem
      have hj_seq : j < (res.1 ++ List.replicate (b - 1) 0).length := by
        simp only [List.length_append]; omega
      refine ⟨⟨j, hj_seq⟩, ?_⟩
      have hget : (res.1 ++ List.replicate (b - 1) 0)[j]'hj_seq = c := by
        rw [List.getElem_append_left hj_lt, hj_eq]
      have hvc : (⟨(res.1 ++ List.replicate (b - 1) 0)[j]'hj_seq,
          hall_lt _ (List.getElem_mem _)⟩ : Fin n) = ⟨c, hc_lt⟩ := Fin.ext hget
      rw [hvc]
      refine hrc.mono ?_
      dsimp only
      omega
    · omega

/-- **Theorem 3 (`main.tex:566-570`, polymorphic finite-arborescence statement)**:
every finite single-rooted directed tree (arborescence) `D` admits a directed burning sequence of
length at most `2 * digraphBurningNumber D - 1` (and at most `2 * digraphBurningNumber D`). -/
theorem exists_arborescence_burningSeq_approx_2 {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsSingleRootedTree D) :
    ∃ (m : ℕ) (x : Fin m → V),
      DigraphIsBurningSeq D m x ∧
      m ≤ 2 * digraphBurningNumber D - 1 ∧
      m ≤ 2 * digraphBurningNumber D := by
  have := Fintype.ofFinite V
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  have hrel : ∀ u v : V, D.Adj u v ↔ D'.Adj (e u) (e v) := by
    intro u v; simp [D']
  have hD' : IsSingleRootedTree D' := by
    obtain ⟨r, hr⟩ := isSingleRootedTree_iff.mp hD
    obtain ⟨hno, huniq, hreach⟩ := Digraph.isOutArborescence_iff.mp hr
    refine isSingleRootedTree_iff.mpr ⟨e r, Digraph.isOutArborescence_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro u hu; exact hno (e.symm u) (by simpa [D'] using hu)
    · intro v hvr
      obtain ⟨u, huv, hu_uniq⟩ := huniq (e.symm v) (fun h ↦ hvr (by simpa using congrArg e h))
      refine ⟨e u, by simpa [D'] using huv, fun u' hu' ↦ ?_⟩
      have hEq := hu_uniq (e.symm u') hu'
      simpa using congrArg e hEq
    · intro v
      have h1 := hreach (e.symm v)
      have hmap : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b →
          Relation.ReflTransGen D'.Adj (e a) (e b) := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hab ih => exact ih.tail ((hrel _ _).mp hab)
      simpa using hmap h1
  let adj : List (List Bool) :=
    (List.finRange (Fintype.card V)).map fun u ↦
      (List.finRange (Fintype.card V)).map fun v ↦ decide (D'.Adj u v)
  have hadj : MatchesDigraphAdj adj D' := by
    refine ⟨by simp [adj], fun u v ↦ ?_⟩
    simp [adj, digraphAdjGet_eq, List.getD_eq_getElem?_getD, u.isLt, v.isLt]
  obtain ⟨-, ⟨hlt, hburn'⟩, hlen'⟩ := arborescenceBurnApprox2List_spec hD' hadj
  rw [digraphIsBurningSeq_iff] at hburn'
  have hbn_eq := digraphBurningNumber_eq_of_equiv e hrel
  rw [hbn_eq] at hlen'
  have hreach_bwd : ∀ {k : ℕ} {u v : Fin (Fintype.card V)}, DigraphReachIn D' k u v →
      DigraphReachIn D k (e.symm u) (e.symm v) := by
    intro k u v h
    induction h with
    | refl k u => exact .refl k (e.symm u)
    | step hadj _ ih => exact .step hadj ih
  refine ⟨(arborescenceBurnApprox2List adj).length,
    fun i ↦ e.symm ⟨(arborescenceBurnApprox2List adj)[i.val], hlt i⟩,
    digraphIsBurningSeq_iff.mpr fun y ↦ ?_, hlen', by omega⟩
  obtain ⟨k, hk⟩ := hburn' (e y)
  exact ⟨k, by simpa using hreach_bwd hk⟩

/-! ### Formalization note witness: literal `while i > 0` guard in Algorithm 3 (`main.tex:513`) -/

/-- Directed path `P_m`: `0 → 1 → ⋯ → m - 1`. -/
@[expose] def pathDigraph (m : ℕ) : Digraph (Fin m) where
  Adj u v := u.val + 1 = v.val

/-- Row-major adjacency matrix of `pathDigraph m`. -/
@[expose] def pathDigraphAdj (m : ℕ) : List (List Bool) :=
  (List.range m).map fun u ↦ (List.range m).map fun v ↦ u + 1 == v

/-- Literal `b`-iteration version of Algorithm 3 (`while i > 0` with `i` initialized to `b`,
`main.tex:513-537`), stopping after `b` outer loop iterations even when active vertices remain. -/
@[expose] def getCentersPolytreeLiteral (adj : List (List Bool)) (b : ℕ) : List ℕ × List ℕ :=
  let n := adj.length
  let initSt : List Bool × List ℕ × List ℕ := (List.replicate n true, [], [])
  let finalSt := (List.range b).foldl (fun st _ ↦ extractCenterStep adj b st) initSt
  finalSt.2

/-- Symbolic bound: `getCentersPolytreeLiteral adj b` performs only `b` iterations, so it outputs
at most `b` total centers across `BS` and `BS'`. -/
private lemma getCentersPolytreeLiteral_len_le (adj : List (List Bool)) (b : ℕ) :
    (getCentersPolytreeLiteral adj b).1.length +
      (getCentersPolytreeLiteral adj b).2.length ≤ b := by
  have hstep_len : ∀ st : List Bool × List ℕ × List ℕ,
      (extractCenterStep adj b st).2.1.length + (extractCenterStep adj b st).2.2.length ≤
        st.2.1.length + st.2.2.length + 1 := by
    intro ⟨act, bs, bs'⟩
    rw [extractCenterStep_eq]
    dsimp only
    generalize (List.range adj.length).find? _ = opt
    cases opt with
    | none => dsimp only; omega
    | some v =>
      dsimp only
      split_ifs <;> simp <;> omega
  have hfold_len : ∀ k,
      let st := (List.range k).foldl (fun s _ ↦ extractCenterStep adj b s)
        (List.replicate adj.length true, [], [])
      st.2.1.length + st.2.2.length ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact le_trans (hstep_len _) (by omega)
  exact hfold_len b

/-- **Formalization note witness (`main.tex:513`)**:
on the 40-vertex directed path `P_40` (a single-rooted arborescence with `4 < b(P_40)`), the
literal `while i > 0` loop guard executes at most `b = 4` iterations and outputs at most `4`
centers (`|BS| ≤ 4 ∧ |BS'| ≤ 4`), falsely reporting feasibility for `b = 4` while leaving at least
one vertex of `P_40` uncovered within distance `b - 1 = 3`. -/
theorem polytree_literal_guard_fails_P40 :
    IsSingleRootedTree (pathDigraph 40) ∧
    4 < digraphBurningNumber (pathDigraph 40) ∧
    let res := getCentersPolytreeLiteral (pathDigraphAdj 40) 4
    res.1.length ≤ 4 ∧ res.2.length ≤ 4 ∧
    ∃ w : Fin 40, ∀ c ∈ res.1 ++ res.2, ∀ hc : c < 40,
      ¬ DigraphReachIn (pathDigraph 40) 3 ⟨c, hc⟩ w := by
  classical
  have hreach_path : ∀ {k : ℕ} {u v : Fin 40},
      DigraphReachIn (pathDigraph 40) k u v → u.val ≤ v.val ∧ v.val ≤ u.val + k := by
    intro k u v h
    induction h with
    | refl _ _ => omega
    | step hadj _ ih =>
      change _ + 1 = _ at hadj
      omega
  have hball_card : ∀ (c : Fin 40) (r : ℕ),
      (digraphOutBallFinset (pathDigraph 40) c r).card ≤ r + 1 := by
    intro c r
    have hsub : digraphOutBallFinset (pathDigraph 40) c r ⊆
        (Finset.univ.filter fun w : Fin 40 ↦ c.val ≤ w.val ∧ w.val ≤ c.val + r) := by
      intro w hw
      rw [mem_digraphOutBallFinset] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_path hw⟩
    have hinj : Set.InjOn (fun w : Fin 40 ↦ w.val - c.val)
        (Finset.univ.filter fun w : Fin 40 ↦ c.val ≤ w.val ∧ w.val ≤ c.val + r : Set (Fin 40)) := by
      intro a ha b hb heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    have hmap : ((Finset.univ.filter fun w : Fin 40 ↦ c.val ≤ w.val ∧ w.val ≤ c.val + r).image
        fun w : Fin 40 ↦ w.val - c.val) ⊆ Finset.range (r + 1) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_range.mpr (by omega)
    calc
      (digraphOutBallFinset (pathDigraph 40) c r).card
        ≤ (Finset.univ.filter fun w : Fin 40 ↦ c.val ≤ w.val ∧ w.val ≤ c.val + r).card :=
          Finset.card_le_card hsub
      _ = ((Finset.univ.filter fun w : Fin 40 ↦ c.val ≤ w.val ∧ w.val ≤ c.val + r).image
            fun w : Fin 40 ↦ w.val - c.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (r + 1)).card := Finset.card_le_card hmap
      _ = r + 1 := Finset.card_range (r + 1)
  refine ⟨?_, ?_, ?_⟩
  · -- `pathDigraph 40` is a single-rooted tree rooted at `0`:
    refine isSingleRootedTree_iff.mpr
      ⟨⟨0, by decide⟩, Digraph.isOutArborescence_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro u hu; change u.val + 1 = 0 at hu; omega
    · intro v hv0
      have hv_pos : 1 ≤ v.val := by
        have : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
        omega
      refine ⟨⟨v.val - 1, by omega⟩, by change v.val - 1 + 1 = v.val; omega, fun u hu ↦ ?_⟩
      change u.val + 1 = v.val at hu
      exact Fin.ext (by dsimp only; omega)
    · intro v
      suffices ∀ k (hk : k < 40), Relation.ReflTransGen (pathDigraph 40).Adj ⟨0, by decide⟩ ⟨k, hk⟩
        from this v.val v.isLt
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        exact (ih (by omega)).tail (by change k + 1 = k + 1; rfl)
  · -- `4 < digraphBurningNumber (pathDigraph 40)`: any 4-round sequence covers at most 10 < 40!
    rw [lt_digraphBurningNumber_iff]
    intro x hx
    rw [digraphIsBurningSeq_iff_burnedFinset] at hx
    have hcard_le : (digraphBurnedFinset (pathDigraph 40) 4 x).card ≤ 10 := by
      calc
        (digraphBurnedFinset (pathDigraph 40) 4 x).card
          ≤ ∑ k : Fin 4, (digraphOutBallFinset (pathDigraph 40) (x k) (4 - 1 - k.val)).card :=
            card_digraphBurnedFinset_le
        _ ≤ ∑ k : Fin 4, (4 - 1 - k.val + 1) :=
            Finset.sum_le_sum fun k _ ↦ hball_card (x k) (4 - 1 - k.val)
        _ = 10 := by decide
    have h40 : (digraphBurnedFinset (pathDigraph 40) 4 x).card = 40 := by
      rw [hx]; simp
    omega
  · -- After 4 steps of `extractCenterStep`, `(res.1 ++ res.2).length ≤ 4`, so at most `4 * 4 = 16`
    -- vertices are covered within distance 3!
    have hsum4 := getCentersPolytreeLiteral_len_le (pathDigraphAdj 40) 4
    generalize hres_def : getCentersPolytreeLiteral (pathDigraphAdj 40) 4 = res
    rw [hres_def] at hsum4
    refine ⟨by omega, by omega, ?_⟩
    let allC := res.1 ++ res.2
    let covered : Finset (Fin 40) :=
      (Finset.univ : Finset (Fin allC.length)).biUnion fun i ↦
        if h : allC[i.val] < 40 then
          digraphOutBallFinset (pathDigraph 40) ⟨allC[i.val], h⟩ 3
        else ∅
    have hcov_card : covered.card ≤ 16 := by
      calc
        covered.card
          ≤ ∑ i : Fin allC.length,
              (if h : allC[i.val] < 40 then
                digraphOutBallFinset (pathDigraph 40) ⟨allC[i.val], h⟩ 3
              else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin allC.length, 4 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with h
            · exact hball_card ⟨allC[i.val], h⟩ 3
            · simp
        _ = allC.length * 4 := by simp
        _ ≤ 16 := by
            have : allC.length = res.1.length + res.2.length := List.length_append
            omega
    have hne_univ : covered ≠ Finset.univ := fun h ↦ by
      have : covered.card = 40 := by rw [h]; simp
      omega
    obtain ⟨w, hw⟩ : ∃ w : Fin 40, w ∉ covered := by
      by_contra hno; push Not at hno
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hno)
    refine ⟨w, fun c hc_mem hc_lt hreach ↦ hw ?_⟩
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hc_mem
    refine Finset.mem_biUnion.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, ?_⟩
    have hj_lt40 : allC[j] < 40 := hj_eq.symm ▸ hc_lt
    simp only [hj_lt40, ↓reduceDIte, mem_digraphOutBallFinset]
    have heq : (⟨allC[j], hj_lt40⟩ : Fin 40) = ⟨c, hc_lt⟩ := Fin.ext hj_eq
    exact heq ▸ hreach

end PolytreeMain

end Papers.arxiv_2307_08505
