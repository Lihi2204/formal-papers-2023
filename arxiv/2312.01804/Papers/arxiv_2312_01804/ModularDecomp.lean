module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2312_01804.ModularDecompAlgo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# Polynomial-Time Modular Decomposition Correctness and Complexity (Theorem 9)

This module proves exact minimality (`computePathISModularPartition_spec`) and polynomial-time
computability (`computableInPolyTime_computePathISModularPartition`) of the minimum path-or-IS
modular partition algorithm defined in `ModularDecompAlgo` (**Theorem 9, `th:module-decomp`**).

## Main results

* `Papers.arxiv_2312_01804.computePathISModularPartition_spec`: exactness and minimality on
  every finite DAG.
* `Papers.arxiv_2312_01804.computableInPolyTime_computePathISModularPartition`: polynomial-time
  computability.
-/

public section

namespace Papers.arxiv_2312_01804

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- **Theorem 9 (`th:module-decomp`, polynomial-time exact minimum partition on all finite DAGs)**:
for every finite DAG `G`, `computePathISModularPartition G` returns a minimum-cardinality partition
into induced directed path modules (`(true, p)` in path order) and independent set modules
(`(false, b)`), of exact length `minPathISModuleCount G.toDigraph`. -/
theorem computePathISModularPartition_spec (G : DigraphRep) (hDAG : IsDAG G.toDigraph) :
    let out := computePathISModularPartition G
    (∀ e ∈ out, e.2.Nodup ∧ e.2 ≠ [] ∧ (∀ x ∈ e.2, x < G.numVertices) ∧
      (e.1 = true → IsPathModule G.toDigraph (finsetOfNatList G.numVertices e.2) ∧
        ∀ i j (hi : i < e.2.length) (hj : j < e.2.length)
          (h1 : e.2[i] < G.numVertices) (h2 : e.2[j] < G.numVertices),
          G.toDigraph.Adj ⟨e.2[i], h1⟩ ⟨e.2[j], h2⟩ ↔ j = i + 1) ∧
      (e.1 = false → IsIndepSetModule G.toDigraph (finsetOfNatList G.numVertices e.2))) ∧
    (out.map fun e => finsetOfNatList G.numVertices e.2).Nodup ∧
    IsPathOrISModularPartition G.toDigraph
      (out.map fun e => finsetOfNatList G.numVertices e.2).toFinset ∧
    out.length = minPathISModuleCount G.toDigraph := by
  classical
  set n := G.numVertices
  have hloopless : ∀ v : Fin n, ¬ G.toDigraph.Adj v v := hDAG.irrefl
  set isBlocks := (computeISModularPartition G).filter fun b => decide (2 ≤ b.length)
  set p3Blocks := (List.range n).flatMap fun u =>
    match (List.range n).find? fun v =>
        G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
    | some v => [tracePath G u v]
    | none => []
  set ltStarts := (List.range n).filter (isLinearTwinStart G)
  set ltBlocks := ltStarts.flatMap fun u => pairUpChain (traceLinearChain G u)
  set covered := (isBlocks ++ p3Blocks ++ ltBlocks).flatten
  set singBlocks :=
    ((List.range n).filter fun v => !(covered.any fun x => x == v)).map fun v => [v]
  set allBlocks := isBlocks ++ p3Blocks ++ ltBlocks ++ singBlocks
  -- Step 1: Validate every block in `isBlocks`, `p3Blocks`, `ltBlocks`, `singBlocks`.
  obtain ⟨hIS_el, hIS_nd, hIS_set, _⟩ := computeISModularPartition_spec G hloopless
  have his_valid : ∀ b ∈ isBlocks, b.Nodup ∧ b ≠ [] ∧ (∀ x ∈ b, x < n) ∧
      IsIndepSetModule G.toDigraph (finsetOfNatList n b) ∧ 2 ≤ (finsetOfNatList n b).card := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    obtain ⟨hnd, hne, hlt⟩ := hIS_el b hb1
    have hmem_ft : finsetOfNatList n b ∈ falseTwinPartition G.toDigraph := by
      rw [← hIS_set, List.mem_toFinset, List.mem_map]; exact ⟨b, hb1, rfl⟩
    refine ⟨hnd, hne, hlt,
      (isISModularPartition_iff.mp (isISModularPartition_falseTwinPartition hloopless)).1 _ hmem_ft,
      ?_⟩
    rw [card_finsetOfNatList hnd hlt]; exact decide_eq_true_eq.mp hb2
  have hp3_valid : ∀ p ∈ p3Blocks, 3 ≤ p.length ∧ p.Nodup ∧ (∀ x ∈ p, x < n) ∧
      IsPathModule G.toDigraph (finsetOfNatList n p) ∧
      ∀ i j (hi : i < p.length) (hj : j < p.length) (h1 : p[i] < n) (h2 : p[j] < n),
        G.toDigraph.Adj ⟨p[i], h1⟩ ⟨p[j], h2⟩ ↔ j = i + 1 := by
    intro p hp
    simp only [p3Blocks, List.mem_flatMap, List.mem_range] at hp
    obtain ⟨u, _, hp'⟩ := hp
    cases hfind : (List.range n).find?
        (fun v => G.adjBool u v && isInducedPathModuleBool G (tracePath G u v)) with
    | none => rw [hfind] at hp'; simp at hp'
    | some v =>
      rw [hfind] at hp'; simp only [List.mem_singleton] at hp'; subst hp'
      have hspec := List.find?_some hfind
      rw [Bool.and_eq_true] at hspec
      exact isInducedPathModuleBool_spec G hspec.2
  have hltStart_spec : ∀ u ∈ ltStarts, u < n ∧ isLinearTwinStart G u = true := fun u hu =>
    ⟨List.mem_range.mp (List.mem_filter.mp hu).1, (List.mem_filter.mp hu).2⟩
  have hlt_closed : ∀ u (hu : u ∈ ltStarts) (v w : Fin n),
      v.val ∈ traceLinearChain G u →
      (LinearTwin G.toDigraph v w ∨ LinearTwin G.toDigraph w v) →
      w.val ∈ traceLinearChain G u := by
    intro u hu v w hv hlt_vw
    obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
    obtain ⟨hge2, hnd, hlt, hchain, hhead, hmax⟩ := traceLinearChain_spec G hDAG (u :=
      ⟨u, hu_lt⟩) hu_st
    dsimp only at hge2 hnd hlt hchain hhead hmax
    set ch := traceLinearChain G u
    have hlen_ch : (traceLinearChain G u).length = ch.length := rfl
    obtain ⟨i, hi, hchi⟩ := List.mem_iff_getElem.mp hv
    rcases hlt_vw with hvw | hwv
    · by_cases hnext : i + 1 < ch.length
      · have hstep := hchain i hnext (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
        have hv_eq : (⟨ch[i], hlt _ (List.getElem_mem _)⟩ : Fin n) = v := Fin.ext hchi
        have hw_eq := linearTwin_right_unique hDAG (hv_eq ▸ hstep) hvw
        rw [← hw_eq]; exact List.getElem_mem hnext
      · have hlast_eq : ch.getLastD 0 = v.val := by
          have haux : ∀ (L : List ℕ) (k : ℕ) (hk : L.length = k + 1),
              L.getLastD 0 = L[k]'(by omega) := by
            intro L; induction L with
            | nil => intro k hk; simp at hk
            | cons a tl ih =>
              intro k hk
              cases tl with
              | nil =>
                simp only [List.length_cons, List.length_nil] at hk
                have hk0 : k = 0 := by omega
                subst hk0; rfl
              | cons b bs =>
                simp only [List.length_cons] at hk
                have hk1 : k = bs.length + 1 := by omega
                subst hk1
                simpa [List.getLastD] using ih bs.length rfl
          exact (haux ch i (by omega)).trans hchi
        have hlast_lt : ch.getLastD 0 < n := hlast_eq ▸ v.isLt
        have hlt_last : LinearTwin G.toDigraph ⟨ch.getLastD 0, hlast_lt⟩ w := by
          have hv_eq : (⟨ch.getLastD 0, hlast_lt⟩ : Fin n) = v := Fin.ext hlast_eq
          exact hv_eq.symm ▸ hvw
        exact absurd hlt_last (hmax hlast_lt w)
    · by_cases hpos : 0 < i
      · have hstep := hchain (i - 1) (by omega)
          (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
        have hv_eq : (⟨ch[i - 1 + 1]'(by omega), hlt _ (List.getElem_mem _)⟩ : Fin n) = v := by
          apply Fin.ext; simpa [Nat.sub_add_cancel hpos] using hchi
        have hw_eq := linearTwin_left_unique hDAG (hv_eq ▸ hstep) hwv
        rw [← hw_eq]; exact List.getElem_mem _
      · have hi0 : i = 0 := by omega
        have hvu : v = ⟨u, hu_lt⟩ := by
          apply Fin.ext
          have hget0 : ch[0]? = some u := by rw [← List.head?_eq_getElem?]; exact hhead
          rw [List.getElem?_eq_getElem (by omega)] at hget0
          have h0u : ch[0]'(by omega) = u := Option.some.inj hget0
          exact hchi.symm.trans (by simpa [hi0] using h0u)
        simp only [isLinearTwinStart_eq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          List.mem_range] at hu_st
        have hfalse := hu_st.1 w.val w.isLt
        have htrue := (linearTwinBool_eq_true_iff G w ⟨u, hu_lt⟩).mpr (hvu ▸ hwv)
        exact False.elim (hfalse htrue)
  have hlt_disj_chains : ltStarts.Pairwise fun u₁ u₂ =>
      Disjoint (finsetOfNatList n (traceLinearChain G u₁))
        (finsetOfNatList n (traceLinearChain G u₂)) := by
    refine (List.nodup_range.filter _).pairwise_of_forall_ne fun u₁ hu₁ u₂ hu₂ hne => ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨hu1_lt, hu1_st⟩ := hltStart_spec u₁ hu₁
    obtain ⟨hu2_lt, hu2_st⟩ := hltStart_spec u₂ hu₂
    obtain ⟨hge1, _, hlt1, hch1, hhd1, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u₁, hu1_lt⟩) hu1_st
    obtain ⟨hge2, _, hlt2, hch2, hhd2, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u₂, hu2_lt⟩) hu2_st
    dsimp only at hge1 hlt1 hch1 hhd1 hge2 hlt2 hch2 hhd2
    set c1 := traceLinearChain G u₁
    set c2 := traceLinearChain G u₂
    have hlen_c1 : (traceLinearChain G u₁).length = c1.length := rfl
    have hlen_c2 : (traceLinearChain G u₂).length = c2.length := rfl
    obtain ⟨i1, hi1, hx1'⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp hx1)
    obtain ⟨i2, hi2, hx2'⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp hx2)
    have hback : ∀ t, t ≤ i1 → t ≤ i2 → c1[i1 - t]'(by omega) = c2[i2 - t]'(by omega) := by
      intro t; induction t with
      | zero => intro _ _; simpa using hx1'.trans hx2'.symm
      | succ t ih =>
        intro ht1 ht2
        have hprev := ih (by omega) (by omega)
        have ha1 := hch1 (i1 - (t + 1)) (by omega)
          (hlt1 _ (List.getElem_mem _)) (hlt1 _ (List.getElem_mem _))
        have ha2 := hch2 (i2 - (t + 1)) (by omega)
          (hlt2 _ (List.getElem_mem _)) (hlt2 _ (List.getElem_mem _))
        have hsame : (⟨c1[i1 - (t + 1) + 1]'(by omega), hlt1 _ (List.getElem_mem _)⟩ : Fin n) =
            ⟨c2[i2 - (t + 1) + 1]'(by omega), hlt2 _ (List.getElem_mem _)⟩ := by
          apply Fin.ext
          have e1 : i1 - (t + 1) + 1 = i1 - t := by omega
          have e2 : i2 - (t + 1) + 1 = i2 - t := by omega
          simpa [e1, e2] using hprev
        exact congrArg Fin.val (linearTwin_left_unique hDAG (hsame ▸ ha1) ha2)
    have hc1_0 : c1[0]'(by omega) = u₁ := by
      have hget0 : c1[0]? = some u₁ := by rw [← List.head?_eq_getElem?]; exact hhd1
      rw [List.getElem?_eq_getElem (by omega)] at hget0
      exact Option.some.inj hget0
    have hc2_0 : c2[0]'(by omega) = u₂ := by
      have hget0 : c2[0]? = some u₂ := by rw [← List.head?_eq_getElem?]; exact hhd2
      rw [List.getElem?_eq_getElem (by omega)] at hget0
      exact Option.some.inj hget0
    by_cases hle : i1 ≤ i2
    · have h0 := hback i1 le_rfl hle
      simp only [Nat.sub_self, hc1_0] at h0
      by_cases heq : i1 = i2
      · have hsub0 : i2 - i1 = 0 := by omega
        have h2eq : c2[i2 - i1]'(by omega) = u₂ := by simpa [hsub0] using hc2_0
        exact hne (h0.trans h2eq)
      · have hlt_u1 := hch2 (i2 - i1 - 1) (by omega)
          (hlt2 _ (List.getElem_mem _)) (hlt2 _ (List.getElem_mem _))
        have heq_u1 : (⟨c2[i2 - i1 - 1 + 1]'(by omega), hlt2 _ (List.getElem_mem _)⟩ : Fin n) =
            ⟨u₁, hu1_lt⟩ := by
          apply Fin.ext; have e : i2 - i1 - 1 + 1 = i2 - i1 := by omega
          simpa [e] using h0.symm
        simp only [isLinearTwinStart_eq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          List.mem_range] at hu1_st
        have hprev_lt : c2[i2 - i1 - 1]'(by omega) < n := hlt2 _ (List.getElem_mem _)
        have hfalse := hu1_st.1 (c2[i2 - i1 - 1]'(by omega)) hprev_lt
        have htrue := (linearTwinBool_eq_true_iff G ⟨c2[i2 - i1 - 1]'(by omega), hprev_lt⟩
          ⟨u₁, hu1_lt⟩).mpr (heq_u1 ▸ hlt_u1)
        exact False.elim (hfalse htrue)
    · have h0 := hback i2 (by omega) le_rfl
      simp only [Nat.sub_self, hc2_0] at h0
      have hlt_u2 := hch1 (i1 - i2 - 1) (by omega)
        (hlt1 _ (List.getElem_mem _)) (hlt1 _ (List.getElem_mem _))
      have heq_u2 : (⟨c1[i1 - i2 - 1 + 1]'(by omega), hlt1 _ (List.getElem_mem _)⟩ : Fin n) =
          ⟨u₂, hu2_lt⟩ := by
        apply Fin.ext; have e : i1 - i2 - 1 + 1 = i1 - i2 := by omega
        simpa [e] using h0
      simp only [isLinearTwinStart_eq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
        List.mem_range] at hu2_st
      have hprev_lt : c1[i1 - i2 - 1]'(by omega) < n := hlt1 _ (List.getElem_mem _)
      have hfalse := hu2_st.1 (c1[i1 - i2 - 1]'(by omega)) hprev_lt
      have htrue := (linearTwinBool_eq_true_iff G ⟨c1[i1 - i2 - 1]'(by omega), hprev_lt⟩
        ⟨u₂, hu2_lt⟩).mpr (heq_u2 ▸ hlt_u2)
      exact False.elim (hfalse htrue)
  have hlt_exists_start : ∀ (a b : Fin n), LinearTwin G.toDigraph a b →
      ∃ u ∈ ltStarts, a.val ∈ traceLinearChain G u ∧ b.val ∈ traceLinearChain G u := by
    suffices ∀ m (a : Fin n), (pred G.toDigraph a).card ≤ m →
        (∃ b : Fin n, LinearTwin G.toDigraph a b) →
        ∃ u ∈ ltStarts, a.val ∈ traceLinearChain G u by
      intro a b hab
      obtain ⟨u, hu, ha⟩ := this (pred G.toDigraph a).card a le_rfl ⟨b, hab⟩
      exact ⟨u, hu, ha, hlt_closed u hu a b ha (Or.inl hab)⟩
    intro m; induction m with
    | zero =>
      intro a hcard ⟨b, hab⟩
      have hno_in : ∀ w : Fin n, ¬ LinearTwin G.toDigraph w a := fun w hwa => by
        have hpos : 0 < (pred G.toDigraph a).card :=
          Finset.card_pos.mpr ⟨w, mem_pred.mpr (strictReaches_single (linearTwin_iff.mp hwa).1)⟩
        omega
      have ha_st : isLinearTwinStart G a.val = true := by
        simp only [isLinearTwinStart_eq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          List.any_eq_true, List.mem_range]
        refine ⟨fun w hw hb => ?_, b.val, b.isLt, (linearTwinBool_eq_true_iff G a b).mpr hab⟩
        exact absurd ((linearTwinBool_eq_true_iff G ⟨w, hw⟩ a).mp hb) (hno_in ⟨w, hw⟩)
      have ha_in : a.val ∈ ltStarts := List.mem_filter.mpr ⟨List.mem_range.mpr a.isLt, ha_st⟩
      obtain ⟨_, _, _, _, hhd, _⟩ := traceLinearChain_spec G hDAG ha_st
      exact ⟨a.val, ha_in, List.mem_of_head? hhd⟩
    | succ m ih =>
      intro a hcard ⟨b, hab⟩
      by_cases hin : ∃ w : Fin n, LinearTwin G.toDigraph w a
      · obtain ⟨w, hwa⟩ := hin
        have hssub : pred G.toDigraph w ⊂ pred G.toDigraph a := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => mem_pred.mpr
            (strictReaches_trans (mem_pred.mp hx)
              (strictReaches_single (linearTwin_iff.mp hwa).1)), fun heq => ?_⟩
          have hw_in : w ∈ pred G.toDigraph w :=
            heq ▸ mem_pred.mpr (strictReaches_single (linearTwin_iff.mp hwa).1)
          exact isDAG_iff.mp hDAG w (mem_pred.mp hw_in)
        have hlt_c := Finset.card_lt_card hssub
        obtain ⟨u, hu, hw_in⟩ := ih w (by omega) ⟨a, hwa⟩
        exact ⟨u, hu, hlt_closed u hu w a hw_in (Or.inl hwa)⟩
      · push Not at hin
        have ha_st : isLinearTwinStart G a.val = true := by
          simp only [isLinearTwinStart_eq, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
            List.any_eq_true, List.mem_range]
          refine ⟨fun w hw hb => ?_, b.val, b.isLt, (linearTwinBool_eq_true_iff G a b).mpr hab⟩
          exact absurd ((linearTwinBool_eq_true_iff G ⟨w, hw⟩ a).mp hb) (hin ⟨w, hw⟩)
        have ha_in : a.val ∈ ltStarts := List.mem_filter.mpr ⟨List.mem_range.mpr a.isLt, ha_st⟩
        obtain ⟨_, _, _, _, hhd, _⟩ := traceLinearChain_spec G hDAG ha_st
        exact ⟨a.val, ha_in, List.mem_of_head? hhd⟩
  have hlt_has_p2 : ∀ u ∈ ltStarts, ∀ v : Fin n, v.val ∈ traceLinearChain G u →
      ∃ Q : Finset (Fin n), v ∈ Q ∧ IsPathModule G.toDigraph Q ∧ Q.card = 2 := by
    intro u hu v hv
    obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
    obtain ⟨hge2, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u, hu_lt⟩) hu_st
    dsimp only at hge2 hnd hlt hch
    set ch := traceLinearChain G u
    have hlen_ch : (traceLinearChain G u).length = ch.length := rfl
    obtain ⟨i, hi, hchi⟩ := List.mem_iff_getElem.mp hv
    by_cases hnext : i + 1 < ch.length
    · set w : Fin n := ⟨ch[i + 1], hlt _ (List.getElem_mem hnext)⟩
      have hlt_vw : LinearTwin G.toDigraph v w := by
        have h1 := hch i hnext (hlt _ (List.getElem_mem hi)) (hlt _ (List.getElem_mem hnext))
        have hv_eq : (⟨ch[i], hlt _ (List.getElem_mem hi)⟩ : Fin n) = v := Fin.ext hchi
        exact hv_eq ▸ h1
      have hne : v ≠ w := fun heq => hDAG.irrefl v (heq ▸ (linearTwin_iff.mp hlt_vw).1)
      exact ⟨{v, w}, by simp, (isPathModule_pair_iff hDAG hne).mpr (Or.inl hlt_vw),
        Finset.card_pair hne⟩
    · have hpos : 0 < i := by omega
      set w : Fin n := ⟨ch[i - 1]'(by omega), hlt _ (List.getElem_mem _)⟩
      have hlt_wv : LinearTwin G.toDigraph w v := by
        have h1 := hch (i - 1) (by omega)
          (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
        have hv_eq : (⟨ch[i - 1 + 1]'(by omega), hlt _ (List.getElem_mem _)⟩ : Fin n) = v := by
          apply Fin.ext; simpa [Nat.sub_add_cancel hpos] using hchi
        exact hv_eq ▸ h1
      have hne : w ≠ v := fun heq => hDAG.irrefl w (heq ▸ (linearTwin_iff.mp hlt_wv).1)
      exact ⟨{w, v}, by simp, (isPathModule_pair_iff hDAG hne).mpr (Or.inl hlt_wv),
        Finset.card_pair hne⟩
  have hlt_valid : ∀ b ∈ ltBlocks, b.Nodup ∧ b ≠ [] ∧ (∀ x ∈ b, x < n) ∧
      IsPathModule G.toDigraph (finsetOfNatList n b) ∧
      ∀ i j (hi : i < b.length) (hj : j < b.length) (h1 : b[i] < n) (h2 : b[j] < n),
        G.toDigraph.Adj ⟨b[i], h1⟩ ⟨b[j], h2⟩ ↔ j = i + 1 := by
    intro b hb
    obtain ⟨u, hu, hbu⟩ := List.mem_flatMap.mp hb
    obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
    obtain ⟨_, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u, hu_lt⟩) hu_st
    exact (pairUpChain_spec G hDAG hnd hlt hch).2.1 b hbu
  -- Step 2: Pairwise disjointness across all 4 block families.
  have his_pw : isBlocks.Pairwise fun b₁ b₂ => ∀ x ∈ b₁, x ∉ b₂ := by
    have hfilt_nd : (isBlocks.map (finsetOfNatList n)).Nodup := by
      have hsub : List.Sublist isBlocks (computeISModularPartition G) := List.filter_sublist
      exact hIS_nd.sublist (hsub.map _)
    have hfilt_nd_base : isBlocks.Nodup := List.Nodup.of_map _ hfilt_nd
    rw [List.nodup_map_iff_inj_on hfilt_nd_base] at hfilt_nd
    refine hfilt_nd_base.pairwise_of_forall_ne
      fun b₁ hb₁ b₂ hb₂ hne x hx1 hx2 => ?_
    have hlt1 := (his_valid b₁ hb₁).2.2.1 x hx1
    have hmem1 : finsetOfNatList n b₁ ∈ falseTwinPartition G.toDigraph := by
      rw [← hIS_set, List.mem_toFinset, List.mem_map]
      exact ⟨b₁, (List.mem_filter.mp hb₁).1, rfl⟩
    have hmem2 : finsetOfNatList n b₂ ∈ falseTwinPartition G.toDigraph := by
      rw [← hIS_set, List.mem_toFinset, List.mem_map]
      exact ⟨b₂, (List.mem_filter.mp hb₂).1, rfl⟩
    have hdisj := (isISModularPartition_iff.mp
      (isISModularPartition_falseTwinPartition hloopless)).2.1 hmem1 hmem2
      (fun heq => hne (hfilt_nd b₁ hb₁ b₂ hb₂ heq))
    exact Finset.disjoint_left.mp hdisj
      ((mem_finsetOfNatList (v := ⟨x, hlt1⟩)).mpr hx1)
      ((mem_finsetOfNatList (v := ⟨x, hlt1⟩)).mpr hx2)
  have hp3_pw : p3Blocks.Pairwise fun b₁ b₂ => ∀ x ∈ b₁, x ∉ b₂ := by
    rw [List.pairwise_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · cases (List.range n).find?
        (fun v => G.adjBool u v && isInducedPathModuleBool G (tracePath G u v)) <;> simp
    · refine List.nodup_range.pairwise_of_forall_ne fun u₁ hu₁ u₂ hu₂ hne => ?_
      intro p₁ hp₁ p₂ hp₂
      cases hf1 : (List.range n).find?
          (fun v => G.adjBool u₁ v && isInducedPathModuleBool G (tracePath G u₁ v)) with
      | none => rw [hf1] at hp₁; simp at hp₁
      | some v₁ =>
        cases hf2 : (List.range n).find?
            (fun v => G.adjBool u₂ v && isInducedPathModuleBool G (tracePath G u₂ v)) with
        | none => rw [hf2] at hp₂; simp at hp₂
        | some v₂ =>
          rw [hf1] at hp₁; rw [hf2] at hp₂
          simp only [List.mem_singleton] at hp₁ hp₂
          subst hp₁; subst hp₂
          have hs1 := isInducedPathModuleBool_spec G
            (by have h := List.find?_some hf1; rw [Bool.and_eq_true] at h; exact h.2)
          have hs2 := isInducedPathModuleBool_spec G
            (by have h := List.find?_some hf2; rw [Bool.and_eq_true] at h; exact h.2)
          intro x hx1 hx2
          have hx_lt := hs1.2.2.1 x hx1
          have hcard1 : 3 ≤ (finsetOfNatList n (tracePath G u₁ v₁)).card := by
            rw [card_finsetOfNatList hs1.2.1 hs1.2.2.1]; exact hs1.1
          have hcard2 : 2 ≤ (finsetOfNatList n (tracePath G u₂ v₂)).card := by
            rw [card_finsetOfNatList hs2.2.1 hs2.2.2.1]; omega
          rcases pathModule_ge3_eq_or_disjoint hs1.2.2.2.1 hcard1 hs2.2.2.2.1 hcard2 with
            heq | hdisj
          · -- Equal path modules must have the same unique source vertex (`head? = some u`)!
            have hu1_in2 : (⟨u₁, List.mem_range.mp hu₁⟩ : Fin n) ∈
                finsetOfNatList n (tracePath G u₂ v₂) :=
              heq ▸ mem_finsetOfNatList.mpr (List.mem_of_head? (tracePath_head G u₁ v₁))
            obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp hu1_in2)
            by_cases hj0 : j = 0
            · have hget0 : (tracePath G u₂ v₂)[0]? = some u₂ := by
                rw [← List.head?_eq_getElem?]; exact tracePath_head G u₂ v₂
              rw [List.getElem?_eq_getElem (by omega)] at hget0
              have h0u2 : (tracePath G u₂ v₂)[0]'(by omega) = u₂ := Option.some.inj hget0
              exact hne (hj_eq.symm.trans (by simpa [hj0] using h0u2))
            · -- `tracePath[j - 1] → u₁`, contradicting `u₁` has no in-neighbor in `P₁`!
              have hadj_in := (hs2.2.2.2.2 (j - 1) j (by omega) hj
                (hs2.2.2.1 _ (List.getElem_mem _))
                  (hs2.2.2.1 _ (List.getElem_mem hj))).mpr (by omega)
              have hprev_in1 : (⟨(tracePath G u₂ v₂)[j - 1]'(by omega),
                  hs2.2.2.1 _ (List.getElem_mem _)⟩ : Fin n) ∈
                  finsetOfNatList n (tracePath G u₁ v₁) :=
                heq.symm ▸ mem_finsetOfNatList.mpr (List.getElem_mem _)
              obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp hprev_in1)
              have hu1_0 : (tracePath G u₁ v₁)[0]'(by omega) = u₁ := by
                have hget0 : (tracePath G u₁ v₁)[0]? = some u₁ := by
                  rw [← List.head?_eq_getElem?]; exact tracePath_head G u₁ v₁
                rw [List.getElem?_eq_getElem (by omega)] at hget0
                exact Option.some.inj hget0
              have hadj1 : G.toDigraph.Adj
                  ⟨(tracePath G u₁ v₁)[i], hs1.2.2.1 _ (List.getElem_mem hi)⟩
                  ⟨(tracePath G u₁ v₁)[0]'(by omega), hs1.2.2.1 _ (List.getElem_mem _)⟩ := by
                convert hadj_in using 1 <;> apply Fin.ext
                · exact hi_eq
                · exact hu1_0.trans hj_eq.symm
              have := (hs1.2.2.2.2 i 0 hi (by omega) _ _).mp hadj1
              omega
          · exact Finset.disjoint_left.mp hdisj
              ((mem_finsetOfNatList (v := ⟨x, hx_lt⟩)).mpr hx1)
              ((mem_finsetOfNatList (v := ⟨x, hx_lt⟩)).mpr hx2)
  have hlt_pw : ltBlocks.Pairwise fun b₁ b₂ => ∀ x ∈ b₁, x ∉ b₂ := by
    rw [List.pairwise_flatMap]
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
      obtain ⟨_, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u, hu_lt⟩) hu_st
      exact (pairUpChain_spec G hDAG hnd hlt hch).2.2.2
    · refine hlt_disj_chains.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hdisj => ?_
      obtain ⟨hu1_lt, hu1_st⟩ := hltStart_spec u₁ hu₁
      obtain ⟨_, hnd1, hlt1, hch1, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u₁, hu1_lt⟩) hu1_st
      obtain ⟨hu2_lt, hu2_st⟩ := hltStart_spec u₂ hu₂
      obtain ⟨_, hnd2, hlt2, hch2, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u₂, hu2_lt⟩) hu2_st
      intro b₁ hb₁ b₂ hb₂ x hx1 hx2
      have hxc1 := (pairUpChain_spec G hDAG hnd1 hlt1 hch1).2.2.1 x |>.mp ⟨b₁, hb₁, hx1⟩
      have hxc2 := (pairUpChain_spec G hDAG hnd2 hlt2 hch2).2.2.1 x |>.mp ⟨b₂, hb₂, hx2⟩
      exact Finset.disjoint_left.mp hdisj
        ((mem_finsetOfNatList (v := ⟨x, hlt1 x hxc1⟩)).mpr hxc1)
        ((mem_finsetOfNatList (v := ⟨x, hlt1 x hxc1⟩)).mpr hxc2)
  have his_p3_disj : ∀ b ∈ isBlocks, ∀ p ∈ p3Blocks, ∀ x ∈ b, x ∉ p := by
    intro b hb p hp x hxb hxp
    obtain ⟨_, _, hltb, hIS, hcard_b⟩ := his_valid b hb
    obtain ⟨hlen3, hndp, hltp, hPM, _⟩ := hp3_valid p hp
    have hcard_p : 2 ≤ (finsetOfNatList n p).card := by
      rw [card_finsetOfNatList hndp hltp]; omega
    exact Finset.disjoint_left.mp (disjoint_indepSetModule_pathModule hIS hcard_b hPM hcard_p)
      ((mem_finsetOfNatList (v := ⟨x, hltb x hxb⟩)).mpr hxb)
      ((mem_finsetOfNatList (v := ⟨x, hltb x hxb⟩)).mpr hxp)
  have his_lt_disj : ∀ b ∈ isBlocks, ∀ u ∈ ltStarts,
      Disjoint (finsetOfNatList n b) (finsetOfNatList n (traceLinearChain G u)) := by
    intro b hb u hu
    obtain ⟨_, _, _, hIS, hcard_b⟩ := his_valid b hb
    rw [Finset.disjoint_left]
    intro v hvb hvu
    obtain ⟨Q, hvQ, hQpm, hQ2⟩ := hlt_has_p2 u hu v (mem_finsetOfNatList.mp hvu)
    exact Finset.disjoint_left.mp
      (disjoint_indepSetModule_pathModule hIS hcard_b hQpm (by omega)) hvb hvQ
  have hp3_lt_disj : ∀ p ∈ p3Blocks, ∀ u ∈ ltStarts,
      Disjoint (finsetOfNatList n p) (finsetOfNatList n (traceLinearChain G u)) := by
    intro p hp u hu
    obtain ⟨hlen3, hndp, hltp, hPM, _⟩ := hp3_valid p hp
    have hcard3 : 3 ≤ (finsetOfNatList n p).card := by
      rw [card_finsetOfNatList hndp hltp]; exact hlen3
    rw [Finset.disjoint_left]
    intro v hvp hvu
    obtain ⟨Q, hvQ, hQpm, hQ2⟩ := hlt_has_p2 u hu v (mem_finsetOfNatList.mp hvu)
    rcases pathModule_ge3_eq_or_disjoint hPM hcard3 hQpm (by omega) with heq | hdisj
    · rw [heq] at hcard3; omega
    · exact Finset.disjoint_left.mp hdisj hvp hvQ
  have hall_pw : allBlocks.Pairwise fun b₁ b₂ => ∀ x ∈ b₁, x ∉ b₂ := by
    dsimp only [allBlocks]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_append.mpr ⟨his_pw, hp3_pw, his_p3_disj⟩, hlt_pw, ?_⟩
      intro b₁ hb₁ b₂ hb₂ x hx1 hx2
      obtain ⟨u, hu, hbu⟩ := List.mem_flatMap.mp hb₂
      obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
      obtain ⟨_, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u, hu_lt⟩) hu_st
      have hxc := (pairUpChain_spec G hDAG hnd hlt hch).2.2.1 x |>.mp ⟨b₂, hbu, hx2⟩
      rcases List.mem_append.mp hb₁ with his1 | hp31
      · exact Finset.disjoint_left.mp (his_lt_disj b₁ his1 u hu)
          ((mem_finsetOfNatList (v := ⟨x, hlt x hxc⟩)).mpr hx1)
          ((mem_finsetOfNatList (v := ⟨x, hlt x hxc⟩)).mpr hxc)
      · exact Finset.disjoint_left.mp (hp3_lt_disj b₁ hp31 u hu)
          ((mem_finsetOfNatList (v := ⟨x, hlt x hxc⟩)).mpr hx1)
          ((mem_finsetOfNatList (v := ⟨x, hlt x hxc⟩)).mpr hxc)
    · dsimp only [singBlocks]
      rw [List.pairwise_map]
      refine (List.nodup_range.filter _).pairwise_of_forall_ne fun v₁ _ v₂ _ hne => ?_
      intro x hx1 hx2
      simp only [List.mem_singleton] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
    · intro b₁ hb₁ b₂ hb₂ x hx1 hx2
      simp only [singBlocks, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at hb₂
      obtain ⟨v, ⟨_, hv_not⟩, rfl⟩ := hb₂
      rw [List.mem_singleton] at hx2; subst hx2
      exact hv_not x (List.mem_flatten.mpr ⟨b₁, hb₁, hx1⟩) rfl
  -- Step 3: Output validity, `Nodup`, and valid `IsPathOrISModularPartition`.
  have hout_map : (computePathISModularPartition G).map (fun e => finsetOfNatList n e.2) =
      allBlocks.map (finsetOfNatList n) := by
    rw [computePathISModularPartition_eq]
    dsimp only [allBlocks, isBlocks, p3Blocks, ltStarts, ltBlocks, covered, singBlocks, n]
    simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
    rfl
  have hout_el : ∀ e ∈ computePathISModularPartition G,
      e.2.Nodup ∧ e.2 ≠ [] ∧ (∀ x ∈ e.2, x < n) ∧
      (e.1 = true → IsPathModule G.toDigraph (finsetOfNatList n e.2) ∧
        ∀ i j (hi : i < e.2.length) (hj : j < e.2.length) (h1 : e.2[i] < n) (h2 : e.2[j] < n),
          G.toDigraph.Adj ⟨e.2[i], h1⟩ ⟨e.2[j], h2⟩ ↔ j = i + 1) ∧
      (e.1 = false → IsIndepSetModule G.toDigraph (finsetOfNatList n e.2)) := by
    intro e he
    simp only [computePathISModularPartition_eq, List.mem_append, List.mem_map] at he
    rcases he with (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
    · obtain ⟨hnd, hne, hlt, hIS, _⟩ := his_valid b hb
      exact ⟨hnd, hne, hlt, fun h => absurd h Bool.false_ne_true, fun _ => hIS⟩
    · rcases hb with hp | hltb
      · obtain ⟨hlen3, hnd, hlt, hPM, hadj⟩ := hp3_valid b hp
        exact ⟨hnd, fun h => by dsimp only at h; rw [h] at hlen3; simp at hlen3, hlt,
          fun _ => ⟨hPM, hadj⟩, fun h => absurd h.symm Bool.false_ne_true⟩
      · obtain ⟨hnd, hne, hlt, hPM, hadj⟩ := hlt_valid b hltb
        exact ⟨hnd, hne, hlt, fun _ => ⟨hPM, hadj⟩, fun h => absurd h.symm Bool.false_ne_true⟩
    · obtain ⟨v, hv, rfl⟩ := hb
      obtain ⟨hv_lt, _⟩ := List.mem_filter.mp hv
      rw [List.mem_range] at hv_lt
      have hset : finsetOfNatList n [v] = {⟨v, hv_lt⟩} := by
        ext w; simp [mem_finsetOfNatList, Fin.ext_iff]
      exact ⟨List.nodup_singleton _, List.cons_ne_nil _ _,
        fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hv_lt,
        fun h => absurd h Bool.false_ne_true,
        fun _ => hset ▸ isIndepSetModule_singleton hloopless ⟨v, hv_lt⟩⟩
  have hall_ne : ∀ b ∈ allBlocks, b ≠ [] ∧ ∀ x ∈ b, x < n := by
    intro b hb
    rcases List.mem_append.mp hb with h123 | hsing
    · rcases List.mem_append.mp h123 with h12 | hltb
      · rcases List.mem_append.mp h12 with his | hp3
        · obtain ⟨_, hne, hlt, _, _⟩ := his_valid b his; exact ⟨hne, hlt⟩
        · obtain ⟨h3, _, hlt, _, _⟩ := hp3_valid b hp3
          exact ⟨fun h => by rw [h] at h3; simp at h3, hlt⟩
      · obtain ⟨_, hne, hlt, _, _⟩ := hlt_valid b hltb; exact ⟨hne, hlt⟩
    · simp only [singBlocks, List.mem_map, List.mem_filter, List.mem_range] at hsing
      obtain ⟨v, ⟨hv_lt, _⟩, rfl⟩ := hsing
      exact ⟨List.cons_ne_nil _ _,
        fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hv_lt⟩
  have hout_nd : ((computePathISModularPartition G).map fun e => finsetOfNatList n e.2).Nodup := by
    rw [hout_map, List.pairwise_iff_getElem] at *
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    by_contra hne
    have hi' : i < allBlocks.length := by simpa using hi
    have hj' : j < allBlocks.length := by simpa using hj
    have hdisj : ∀ x ∈ allBlocks[i], x ∉ allBlocks[j] := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hall_pw i j hi' hj' hlt
      · intro x hx1 hx2; exact hall_pw j i hj' hi' hgt x hx2 hx1
    obtain ⟨hne_i, hlt_i⟩ := hall_ne allBlocks[i] (List.getElem_mem hi')
    cases hb : allBlocks[i] with
    | nil => exact absurd hb hne_i
    | cons a tl =>
      have ha_i : a ∈ allBlocks[i] := by rw [hb]; exact List.mem_cons_self ..
      have ha_lt : a < n := hlt_i a ha_i
      have ha_j : a ∈ allBlocks[j] := by
        have h1 : (⟨a, ha_lt⟩ : Fin n) ∈ finsetOfNatList n allBlocks[i] :=
          mem_finsetOfNatList.mpr ha_i
        simp only [List.getElem_map] at heq
        rw [heq] at h1
        exact mem_finsetOfNatList.mp h1
      exact hdisj a ha_i ha_j
  have hout_part : IsPathOrISModularPartition G.toDigraph
      ((computePathISModularPartition G).map fun e => finsetOfNatList n e.2).toFinset := by
    rw [isPathOrISModularPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_toFinset, List.mem_map] at hX
      obtain ⟨e, he, rfl⟩ := hX
      obtain ⟨_, hne, hlt, ht, hf⟩ := hout_el e he
      have hX_ne : (finsetOfNatList n e.2).Nonempty := by
        cases h2 : e.2 with
        | nil => exact absurd h2 hne
        | cons a tl =>
          have ha : a < n := hlt a (by rw [h2]; exact List.mem_cons_self ..)
          exact ⟨⟨a, ha⟩, mem_finsetOfNatList.mpr (List.mem_cons_self ..)⟩
      refine ⟨hX_ne, ?_⟩
      cases he1 : e.1
      · exact Or.inr (hf he1)
      · exact Or.inl (ht he1).1
    · intro X hX Y hY hne
      simp only [Finset.mem_coe, List.mem_toFinset, hout_map, List.mem_map] at hX hY
      obtain ⟨b₁, hb₁, rfl⟩ := hX
      obtain ⟨b₂, hb₂, rfl⟩ := hY
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb₁
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb₂
      have hij : i ≠ j := fun h => hne (by subst h; rfl)
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [mem_finsetOfNatList] at hv1 hv2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hall_pw i j hi hj hlt) v.val hv1 hv2
      · exact (List.pairwise_iff_getElem.mp hall_pw j i hj hi hgt) v.val hv2 hv1
    · ext v
      simp only [Finset.mem_biUnion, List.mem_toFinset, hout_map, List.mem_map, id_eq,
        Finset.mem_univ, iff_true]
      by_cases hcov : v.val ∈ covered
      · obtain ⟨b, hb, hvb⟩ := List.mem_flatten.mp hcov
        exact ⟨finsetOfNatList n b, ⟨b, List.mem_append_left _ hb, rfl⟩,
          mem_finsetOfNatList.mpr hvb⟩
      · refine ⟨finsetOfNatList n [v.val], ⟨[v.val], List.mem_append_right _ ?_, rfl⟩,
          mem_finsetOfNatList.mpr (List.mem_singleton_self _)⟩
        refine List.mem_map.mpr ⟨v.val, List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, ?_⟩, rfl⟩
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        intro x hx heq; exact hcov (heq ▸ hx)
  -- Step 4: Exact minimality via the 4-zone lower bound.
  have hout_min : (computePathISModularPartition G).length = minPathISModuleCount G.toDigraph := by
    have hge : minPathISModuleCount G.toDigraph ≤ (computePathISModularPartition G).length := by
      have h1 := (minPathISModuleCount_spec hloopless).2 _ hout_part
      rw [List.toFinset_card_of_nodup hout_nd, List.length_map] at h1
      exact h1
    obtain ⟨P, hP, hPcard⟩ := (minPathISModuleCount_spec hloopless).1
    have hle : (computePathISModularPartition G).length ≤ P.card := by
      set zones : List (Finset (Fin n)) :=
        isBlocks.map (finsetOfNatList n) ++ p3Blocks.map (finsetOfNatList n) ++
          ltStarts.map (fun u => finsetOfNatList n (traceLinearChain G u)) ++
          singBlocks.map (finsetOfNatList n)
      have hzones_pw : zones.Pairwise Disjoint := by
        dsimp only [zones]
        rw [List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
          · rw [List.pairwise_map]
            exact his_pw.imp fun h => Finset.disjoint_left.mpr fun v h1 h2 =>
              h v.val (mem_finsetOfNatList.mp h1) (mem_finsetOfNatList.mp h2)
          · rw [List.pairwise_map]
            exact hp3_pw.imp fun h => Finset.disjoint_left.mpr fun v h1 h2 =>
              h v.val (mem_finsetOfNatList.mp h1) (mem_finsetOfNatList.mp h2)
          · intro Z₁ hZ₁ Z₂ hZ₂
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hZ₁
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hZ₂
            exact Finset.disjoint_left.mpr fun v h1 h2 =>
              his_p3_disj b hb p hp v.val (mem_finsetOfNatList.mp h1) (mem_finsetOfNatList.mp h2)
          · rw [List.pairwise_map]; exact hlt_disj_chains
          · intro Z₁ hZ₁ Z₂ hZ₂
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hZ₂
            rcases List.mem_append.mp hZ₁ with h1 | h2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1; exact his_lt_disj b hb u hu
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2; exact hp3_lt_disj p hp u hu
        · rw [List.pairwise_map]
          have hsing_pw : singBlocks.Pairwise fun b₁ b₂ => ∀ x ∈ b₁, x ∉ b₂ := by
            dsimp only [singBlocks]; rw [List.pairwise_map]
            exact (List.nodup_range.filter _).pairwise_of_forall_ne fun v₁ _ v₂ _ hne x h1 h2 => by
              simp only [List.mem_singleton] at h1 h2; exact hne (h1.symm.trans h2)
          exact hsing_pw.imp fun h => Finset.disjoint_left.mpr fun v h1 h2 =>
            h v.val (mem_finsetOfNatList.mp h1) (mem_finsetOfNatList.mp h2)
        · intro Z₁ hZ₁ Z₂ hZ₂
          obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp hZ₂
          simp only [singBlocks, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
            List.any_eq_false, beq_iff_eq] at hsb
          obtain ⟨v, ⟨hv_lt, hv_not⟩, rfl⟩ := hsb
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have hwv : w.val = v := List.mem_singleton.mp (mem_finsetOfNatList.mp hw2)
          rcases List.mem_append.mp hZ₁ with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1
              exact hv_not w.val (List.mem_flatten.mpr ⟨b,
                List.mem_append_left _ (List.mem_append_left _ hb),
                mem_finsetOfNatList.mp hw1⟩) hwv
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
              exact hv_not w.val (List.mem_flatten.mpr ⟨p,
                List.mem_append_left _ (List.mem_append_right _ hp),
                mem_finsetOfNatList.mp hw1⟩) hwv
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h3
            obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
            obtain ⟨_, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u, hu_lt⟩) hu_st
            obtain ⟨b, hb, hwb⟩ := (pairUpChain_spec G hDAG hnd hlt hch).2.2.1 w.val |>.mpr
              (mem_finsetOfNatList.mp hw1)
            exact hv_not w.val (List.mem_flatten.mpr ⟨b,
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hb⟩), hwb⟩) hwv
      have hP_cov : ∀ v : Fin n, ∃ M ∈ P, v ∈ M := fun v => by
        have hv : v ∈ P.biUnion id := (isPathOrISModularPartition_iff.mp hP).2.2 ▸ Finset.mem_univ v
        obtain ⟨M, hMP, hvM⟩ := Finset.mem_biUnion.mp hv
        exact ⟨M, hMP, hvM⟩
      have hsum_le := sum_card_filter_subset_le
        (fun M hM => ((isPathOrISModularPartition_iff.mp hP).1 M hM).1) zones hzones_pw
      have hsum_le_list : ∀ {α : Type} (L : List α) (f g : α → ℕ),
          (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
        intro α L f g hle_fg
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hle_fg x (List.mem_cons_self ..)
          have h2 := ih (fun y hy => hle_fg y (List.mem_cons_of_mem _ hy))
          omega
      -- Lower-bound each of the 4 zone sublists!
      have h1_le : isBlocks.length ≤
          ((isBlocks.map (finsetOfNatList n)).map fun Z => (P.filter fun M => M ⊆ Z).card).sum := by
        have hpt : ∀ b ∈ isBlocks, 1 ≤ (P.filter fun M => M ⊆ finsetOfNatList n b).card := by
          intro b hb
          obtain ⟨_, hne, hlt, hIS, hcard_b⟩ := his_valid b hb
          obtain ⟨a, ha⟩ : ∃ a, a ∈ b := List.exists_mem_of_ne_nil b hne
          set v : Fin n := ⟨a, hlt a ha⟩
          obtain ⟨M, hMP, hvM⟩ := hP_cov v
          refine Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hMP, ?_⟩⟩
          have hmem_ft : finsetOfNatList n b ∈ falseTwinPartition G.toDigraph := by
            rw [← hIS_set, List.mem_toFinset, List.mem_map]
            exact ⟨b, (List.mem_filter.mp hb).1, rfl⟩
          have hft_eq : finsetOfNatList n b = falseTwinClass G.toDigraph v := by
            obtain ⟨w, hw⟩ := mem_falseTwinPartition_iff.mp hmem_ft
            have hv_w : v ∈ falseTwinClass G.toDigraph w :=
              hw.symm ▸ (mem_finsetOfNatList (v := v)).mpr ha
            exact hw.symm.trans (falseTwinClass_eq_of_mem hv_w).symm
          by_cases hM1 : M.card ≤ 1
          · intro x hx
            have hcard1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨v, hvM⟩; omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
            have hxy : x = v :=
              (Finset.mem_singleton.mp (hy ▸ hx)).trans (Finset.mem_singleton.mp (hy ▸ hvM)).symm
            rw [hxy]; exact (mem_finsetOfNatList (v := v)).mpr ha
          · rcases ((isPathOrISModularPartition_iff.mp hP).1 M hMP).2 with hPM | hMIS
            · exfalso
              exact Finset.disjoint_left.mp
                (disjoint_indepSetModule_pathModule hIS hcard_b hPM (by omega))
                ((mem_finsetOfNatList (v := v)).mpr ha) hvM
            · rw [hft_eq]; intro x hx
              exact mem_falseTwinClass.mpr (falseTwin_of_mem_isIndepSetModule hMIS hvM hx)
        calc isBlocks.length = (isBlocks.map fun _ => 1).sum := by simp
          _ ≤ (isBlocks.map fun b => (P.filter fun M => M ⊆ finsetOfNatList n b).card).sum :=
              hsum_le_list isBlocks _ _ hpt
          _ = _ := by rw [List.map_map]; rfl
      have h2_le : p3Blocks.length ≤
          ((p3Blocks.map (finsetOfNatList n)).map fun Z => (P.filter fun M => M ⊆ Z).card).sum := by
        have hpt : ∀ p ∈ p3Blocks, 1 ≤ (P.filter fun M => M ⊆ finsetOfNatList n p).card := by
          intro p hp
          obtain ⟨hlen3, hnd, hlt, hPM, _⟩ := hp3_valid p hp
          have hcard3 : 3 ≤ (finsetOfNatList n p).card := by
            rw [card_finsetOfNatList hnd hlt]; exact hlen3
          obtain ⟨a, ha⟩ : ∃ a, a ∈ p :=
            List.exists_mem_of_ne_nil p (fun h => by rw [h] at hlen3; simp at hlen3)
          set v : Fin n := ⟨a, hlt a ha⟩
          obtain ⟨M, hMP, hvM⟩ := hP_cov v
          refine Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hMP, ?_⟩⟩
          by_cases hM1 : M.card ≤ 1
          · intro x hx
            have hcard1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨v, hvM⟩; omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
            have hxy : x = v :=
              (Finset.mem_singleton.mp (hy ▸ hx)).trans (Finset.mem_singleton.mp (hy ▸ hvM)).symm
            rw [hxy]; exact (mem_finsetOfNatList (v := v)).mpr ha
          · rcases ((isPathOrISModularPartition_iff.mp hP).1 M hMP).2 with hMPM | hMIS
            · rcases pathModule_ge3_eq_or_disjoint hPM hcard3 hMPM (by omega) with heq | hdisj
              · rw [heq]
              · exact absurd hvM
                  (Finset.disjoint_left.mp hdisj ((mem_finsetOfNatList (v := v)).mpr ha))
            · exfalso
              exact Finset.disjoint_left.mp
                (disjoint_indepSetModule_pathModule hMIS (by omega) hPM (by omega))
                hvM ((mem_finsetOfNatList (v := v)).mpr ha)
        calc p3Blocks.length = (p3Blocks.map fun _ => 1).sum := by simp
          _ ≤ (p3Blocks.map fun p => (P.filter fun M => M ⊆ finsetOfNatList n p).card).sum :=
              hsum_le_list p3Blocks _ _ hpt
          _ = _ := by rw [List.map_map]; rfl
      have h3_le : ltBlocks.length ≤
          ((ltStarts.map fun u => finsetOfNatList n (traceLinearChain G u)).map
            fun Z => (P.filter fun M => M ⊆ Z).card).sum := by
        have hpt : ∀ u ∈ ltStarts,
            (pairUpChain (traceLinearChain G u)).length ≤
              (P.filter fun M => M ⊆ finsetOfNatList n (traceLinearChain G u)).card := by
          intro u hu
          obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
          obtain ⟨hge2, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u := ⟨u, hu_lt⟩) hu_st
          set ch := traceLinearChain G u
          set C := finsetOfNatList n ch
          rw [(pairUpChain_spec G hDAG hnd hlt hch).1]
          -- Tournament property on `ch`: `i < j → G.Adj ch[i] ch[j]`.
          have htourn : ∀ i j (hi : i < ch.length) (hj : j < ch.length), i < j →
              G.toDigraph.Adj ⟨ch[i], hlt _ (List.getElem_mem hi)⟩
                ⟨ch[j], hlt _ (List.getElem_mem hj)⟩ := by
            intro i j hi hj hij
            induction j with
            | zero => omega
            | succ j ih =>
              by_cases heq : i = j
              · subst heq; exact (linearTwin_iff.mp (hch i hj _ _)).1
              · have hprev := ih (by omega) (by omega)
                have hstep := hch j hj (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem hj))
                have hne_i_j : (⟨ch[i], hlt _ (List.getElem_mem hi)⟩ : Fin n) ≠
                    ⟨ch[j], hlt _ (List.getElem_mem _)⟩ := fun h => by
                  have := (List.nodup_iff_injective_getElem.mp hnd)
                    (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) (congrArg Fin.val h)
                  simp at this; omega
                have hne_i_j1 : (⟨ch[i], hlt _ (List.getElem_mem hi)⟩ : Fin n) ≠
                    ⟨ch[j + 1], hlt _ (List.getElem_mem hj)⟩ := fun h => by
                  have := (List.nodup_iff_injective_getElem.mp hnd)
                    (a₁ := ⟨i, hi⟩) (a₂ := ⟨j + 1, hj⟩) (congrArg Fin.val h)
                  simp at this; omega
                exact ((linearTwin_iff.mp hstep).2 ⟨ch[i], hlt _ (List.getElem_mem hi)⟩
                  hne_i_j hne_i_j1).1.mp hprev
          -- Every `M ∈ P` meeting `C` is contained in `C` and has `M.card ≤ 2`.
          have hsub_C : C ⊆ (P.filter fun M => M ⊆ C).biUnion id := by
            intro v hv
            obtain ⟨M, hMP, hvM⟩ := hP_cov v
            refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_filter.mpr ⟨hMP, ?_⟩, hvM⟩
            by_cases hM1 : M.card ≤ 1
            · intro x hx
              have hcard1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨v, hvM⟩; omega
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
              have hxy : x = v :=
                (Finset.mem_singleton.mp (hy ▸ hx)).trans (Finset.mem_singleton.mp (hy ▸ hvM)).symm
              rw [hxy]; exact hv
            · obtain ⟨Q, hvQ, hQpm, hQ2⟩ := hlt_has_p2 u hu v (mem_finsetOfNatList.mp hv)
              rcases ((isPathOrISModularPartition_iff.mp hP).1 M hMP).2 with hMPM | hMIS
              · by_cases hM3 : 3 ≤ M.card
                · rcases pathModule_ge3_eq_or_disjoint hMPM hM3 hQpm (by omega) with heq | hdisj
                  · rw [heq] at hM3; omega
                  · exact absurd hvQ (Finset.disjoint_left.mp hdisj hvM)
                · have hM2 : M.card = 2 := by omega
                  obtain ⟨a, b, hab, hMab⟩ := Finset.card_eq_two.mp hM2
                  have hlt_ab := (isPathModule_pair_iff hDAG hab).mp (hMab ▸ hMPM)
                  have hv_ab : v = a ∨ v = b := by
                    have := hvM; rw [hMab, Finset.mem_insert, Finset.mem_singleton] at this
                    exact this
                  intro x hx
                  rw [hMab, Finset.mem_insert, Finset.mem_singleton] at hx
                  rw [mem_finsetOfNatList]
                  rcases hv_ab with hva | hvb <;> rcases hx with hxa | hxb
                  · rw [hxa, ← hva]; exact mem_finsetOfNatList.mp hv
                  · rw [hxb]; exact hlt_closed u hu a b (hva ▸ mem_finsetOfNatList.mp hv) hlt_ab
                  · rw [hxa]
                    exact hlt_closed u hu b a (hvb ▸ mem_finsetOfNatList.mp hv) hlt_ab.symm
                  · rw [hxb, ← hvb]; exact mem_finsetOfNatList.mp hv
              · exfalso
                exact Finset.disjoint_left.mp
                  (disjoint_indepSetModule_pathModule hMIS (by omega) hQpm (by omega)) hvM hvQ
          have hcard_le2 : ∀ M ∈ P.filter (fun M => M ⊆ C), M.card ≤ 2 := by
            intro M hM
            obtain ⟨hMP, hMC⟩ := Finset.mem_filter.mp hM
            by_contra hgt2
            have hge3 : 3 ≤ M.card := by omega
            rcases ((isPathOrISModularPartition_iff.mp hP).1 M hMP).2 with hMPM | hMIS
            · obtain ⟨_, hpath⟩ := isPathModule_iff.mp hMPM
              obtain ⟨p, hpnd, _, hpmem, hpadj⟩ := isInducedDirectedPath_iff.mp hpath
              have hplen : p.length = M.card := by
                have hto : p.toFinset = M := by ext x; simp [hpmem x]
                rw [← List.toFinset_card_of_nodup hpnd, hto]
              set v0 := p[0]'(by omega)
              set v2 := p[2]'(by omega)
              have hv02_ne : v0 ≠ v2 := fun heq => by
                have := (List.nodup_iff_injective_getElem.mp hpnd)
                  (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) heq
                simp at this
              obtain ⟨i0, hi0, hci0⟩ := List.mem_iff_getElem.mp
                (mem_finsetOfNatList.mp (hMC ((hpmem v0).mp (List.getElem_mem _))))
              obtain ⟨i2, hi2, hci2⟩ := List.mem_iff_getElem.mp
                (mem_finsetOfNatList.mp (hMC ((hpmem v2).mp (List.getElem_mem _))))
              have hi02_ne : i0 ≠ i2 := fun heq => by
                subst heq; exact hv02_ne (Fin.ext (hci0.symm.trans hci2))
              rcases lt_or_gt_of_ne hi02_ne with hlt_i | hgt_i
              · have hadj := htourn i0 i2 hi0 hi2 hlt_i
                have hadj' : G.toDigraph.Adj v0 v2 := by
                  convert hadj using 1
                  · exact Fin.ext hci0.symm
                  · exact Fin.ext hci2.symm
                have := (hpadj 0 2 (by omega) (by omega)).mp hadj'; omega
              · have hadj := htourn i2 i0 hi2 hi0 hgt_i
                have hadj' : G.toDigraph.Adj v2 v0 := by
                  convert hadj using 1
                  · exact Fin.ext hci2.symm
                  · exact Fin.ext hci0.symm
                have := (hpadj 2 0 (by omega) (by omega)).mp hadj'; omega
            · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
              obtain ⟨ix, hix, hcix⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp (hMC hx))
              obtain ⟨iy, hiy, hciy⟩ := List.mem_iff_getElem.mp (mem_finsetOfNatList.mp (hMC hy))
              have hne_i : ix ≠ iy := fun heq => by
                subst heq; exact hxy (Fin.ext (hcix.symm.trans hciy))
              rcases lt_or_gt_of_ne hne_i with hlt_i | hgt_i
              · have hadj := htourn ix iy hix hiy hlt_i
                exact (isIndepSet_iff.mp (isIndepSetModule_iff.mp hMIS).2.2) x hx y hy (by
                  convert hadj using 1
                  · exact Fin.ext hcix.symm
                  · exact Fin.ext hciy.symm)
              · have hadj := htourn iy ix hiy hix hgt_i
                exact (isIndepSet_iff.mp (isIndepSetModule_iff.mp hMIS).2.2) y hy x hx (by
                  convert hadj using 1
                  · exact Fin.ext hciy.symm
                  · exact Fin.ext hcix.symm)
          have hC_le : ch.length ≤ 2 * (P.filter fun M => M ⊆ C).card := by
            calc ch.length = C.card := (card_finsetOfNatList hnd hlt).symm
              _ ≤ ((P.filter fun M => M ⊆ C).biUnion id).card := Finset.card_le_card hsub_C
              _ ≤ ∑ M ∈ P.filter (fun M => M ⊆ C), M.card := Finset.card_biUnion_le
              _ ≤ ∑ _M ∈ P.filter (fun M => M ⊆ C), 2 := Finset.sum_le_sum hcard_le2
              _ = 2 * (P.filter fun M => M ⊆ C).card := by simp [Nat.mul_comm]
          omega
        calc ltBlocks.length =
          (ltStarts.map fun u => (pairUpChain (traceLinearChain G u)).length).sum := by
              simp [ltBlocks, List.length_flatMap]
          _ ≤ (ltStarts.map fun u =>
                (P.filter fun M => M ⊆ finsetOfNatList n (traceLinearChain G u)).card).sum :=
              hsum_le_list ltStarts _ _ hpt
          _ = _ := by rw [List.map_map]; rfl
      have h4_le : singBlocks.length ≤
          ((singBlocks.map (finsetOfNatList n)).map
            fun Z => (P.filter fun M => M ⊆ Z).card).sum := by
        have hpt : ∀ sb ∈ singBlocks, 1 ≤ (P.filter fun M => M ⊆ finsetOfNatList n sb).card := by
          intro sb hsb
          simp only [singBlocks, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
            List.any_eq_false, beq_iff_eq] at hsb
          obtain ⟨v, ⟨hv_lt, hv_not⟩, rfl⟩ := hsb
          set vF : Fin n := ⟨v, hv_lt⟩
          obtain ⟨M, hMP, hvM⟩ := hP_cov vF
          have hM_sing : M ⊆ finsetOfNatList n [v] := by
            by_cases hM1 : M.card ≤ 1
            · intro x hx
              have hcard1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨vF, hvM⟩; omega
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
              have hxy : x = vF :=
                (Finset.mem_singleton.mp (hy ▸ hx)).trans (Finset.mem_singleton.mp (hy ▸ hvM)).symm
              rw [hxy]; exact mem_finsetOfNatList.mpr (List.mem_singleton_self _)
            · exfalso
              rcases ((isPathOrISModularPartition_iff.mp hP).1 M hMP).2 with hMPM | hMIS
              · by_cases hM3 : 3 ≤ M.card
                · obtain ⟨_, hpath⟩ := isPathModule_iff.mp hMPM
                  obtain ⟨p, hpnd, _, hpmem, hpadj⟩ := isInducedDirectedPath_iff.mp hpath
                  have hplen : p.length = M.card := by
                    have hto : p.toFinset = M := by ext x; simp [hpmem x]
                    rw [← List.toFinset_card_of_nodup hpnd, hto]
                  obtain ⟨htrace, hisb⟩ := tracePath_eq_of_isPathModule G hMPM hM3 hpnd hpmem hpadj
                  set u0 := p[0]'(by omega)
                  set v0 := p[1]'(by omega)
                  have hadj01 : G.adjBool u0.val v0.val = true :=
                    (G.adjBool_fin_eq_true_iff u0 v0).mpr
                      ((hpadj 0 1 (by omega) (by omega)).mpr rfl)
                  cases hfind : (List.range n).find?
                      (fun w => G.adjBool u0.val w &&
                        isInducedPathModuleBool G (tracePath G u0.val w)) with
                  | none =>
                    have hnone := List.find?_eq_none.mp hfind v0.val (List.mem_range.mpr v0.isLt)
                    rw [hadj01, htrace, hisb] at hnone; exact absurd hnone (by decide)
                  | some w =>
                    have hw_spec := isInducedPathModuleBool_spec G
                      (by have h := List.find?_some hfind; rw [Bool.and_eq_true] at h; exact h.2)
                    have hQ_mem : tracePath G u0.val w ∈ p3Blocks := by
                      refine List.mem_flatMap.mpr ⟨u0.val, List.mem_range.mpr u0.isLt, ?_⟩
                      rw [hfind]; exact List.mem_singleton_self _
                    have hcardQ : 3 ≤ (finsetOfNatList n (tracePath G u0.val w)).card := by
                      rw [card_finsetOfNatList hw_spec.2.1 hw_spec.2.2.1]; exact hw_spec.1
                    have hu0_inQ : u0 ∈ finsetOfNatList n (tracePath G u0.val w) :=
                      mem_finsetOfNatList.mpr (List.mem_of_head? (tracePath_head G u0.val w))
                    have hu0_inM : u0 ∈ M := (hpmem u0).mp (List.getElem_mem _)
                    rcases pathModule_ge3_eq_or_disjoint hw_spec.2.2.2.1 hcardQ hMPM (by omega) with
                        heq | hdisj
                    · have hv_inQ : v ∈ tracePath G u0.val w :=
                        mem_finsetOfNatList.mp (heq ▸ hvM)
                      exact hv_not v (List.mem_flatten.mpr ⟨tracePath G u0.val w,
                        List.mem_append_left _ (List.mem_append_right _ hQ_mem), hv_inQ⟩) rfl
                    · exact Finset.disjoint_left.mp hdisj hu0_inQ hu0_inM
                · have hM2 : M.card = 2 := by omega
                  obtain ⟨a, b, hab, hMab⟩ := Finset.card_eq_two.mp hM2
                  have hlt_ab := (isPathModule_pair_iff hDAG hab).mp (hMab ▸ hMPM)
                  have hex_ch : ∃ u ∈ ltStarts, v ∈ traceLinearChain G u := by
                    have hv_ab : vF = a ∨ vF = b := by
                      have := hvM; rw [hMab, Finset.mem_insert, Finset.mem_singleton] at this
                      exact this
                    have hvF_val : v = vF.val := rfl
                    rcases hlt_ab with h1 | h2
                    · obtain ⟨u, hu, ha_in, hb_in⟩ := hlt_exists_start a b h1
                      rcases hv_ab with h | h
                      · exact ⟨u, hu, by rw [hvF_val, h]; exact ha_in⟩
                      · exact ⟨u, hu, by rw [hvF_val, h]; exact hb_in⟩
                    · obtain ⟨u, hu, hb_in, ha_in⟩ := hlt_exists_start b a h2
                      rcases hv_ab with h | h
                      · exact ⟨u, hu, by rw [hvF_val, h]; exact ha_in⟩
                      · exact ⟨u, hu, by rw [hvF_val, h]; exact hb_in⟩
                  obtain ⟨u, hu, hv_ch⟩ := hex_ch
                  obtain ⟨hu_lt, hu_st⟩ := hltStart_spec u hu
                  obtain ⟨_, hnd, hlt, hch, _, _⟩ := traceLinearChain_spec G hDAG (u :=
                    ⟨u, hu_lt⟩) hu_st
                  obtain ⟨b, hb, hvb⟩ := (pairUpChain_spec G hDAG hnd hlt hch).2.2.1 v |>.mpr hv_ch
                  exact hv_not v (List.mem_flatten.mpr ⟨b,
                    List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hb⟩), hvb⟩) rfl
              · have hsub_ft : M ⊆ falseTwinClass G.toDigraph vF := fun x hx =>
                  mem_falseTwinClass.mpr (falseTwin_of_mem_isIndepSetModule hMIS hvM hx)
                have hft_mem : falseTwinClass G.toDigraph vF ∈
                    ((computeISModularPartition G).map (finsetOfNatList n)).toFinset := by
                  rw [hIS_set]; exact mem_falseTwinPartition_iff.mpr ⟨vF, rfl⟩
                rw [List.mem_toFinset, List.mem_map] at hft_mem
                obtain ⟨b, hb_in, hb_eq⟩ := hft_mem
                obtain ⟨hb_nd, _, hb_lt⟩ := hIS_el b hb_in
                have hblen : 2 ≤ b.length := by
                  rw [← card_finsetOfNatList hb_nd hb_lt, hb_eq]
                  exact (by omega : 2 ≤ M.card).trans (Finset.card_le_card hsub_ft)
                have hb_is : b ∈ isBlocks := List.mem_filter.mpr ⟨hb_in, decide_eq_true hblen⟩
                have hv_b : v ∈ b :=
                  mem_finsetOfNatList.mp (hb_eq.symm ▸ mem_falseTwinClass.mpr (falseTwin_refl _ _))
                exact hv_not v (List.mem_flatten.mpr ⟨b,
                  List.mem_append_left _ (List.mem_append_left _ hb_is), hv_b⟩) rfl
          exact Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hMP, hM_sing⟩⟩
        calc singBlocks.length = (singBlocks.map fun _ => 1).sum := by simp
          _ ≤ (singBlocks.map fun sb => (P.filter fun M => M ⊆ finsetOfNatList n sb).card).sum :=
              hsum_le_list singBlocks _ _ hpt
          _ = _ := by simp only [List.map_map, Function.comp_def]
      have hlen_eq : (computePathISModularPartition G).length =
          isBlocks.length + p3Blocks.length + ltBlocks.length + singBlocks.length := by
        rw [computePathISModularPartition_eq]
        dsimp only [isBlocks, p3Blocks, ltStarts, ltBlocks, covered, singBlocks, n]
        simp only [List.length_append, List.length_map, Nat.add_assoc]
        rfl
      have hzones_sum : (zones.map fun Z => (P.filter fun M => M ⊆ Z).card).sum =
          ((isBlocks.map (finsetOfNatList n)).map fun Z => (P.filter fun M => M ⊆ Z).card).sum +
          ((p3Blocks.map (finsetOfNatList n)).map fun Z => (P.filter fun M => M ⊆ Z).card).sum +
          ((ltStarts.map fun u => finsetOfNatList n (traceLinearChain G u)).map
            fun Z => (P.filter fun M => M ⊆ Z).card).sum +
          ((singBlocks.map (finsetOfNatList n)).map
            fun Z => (P.filter fun M => M ⊆ Z).card).sum := by
        simp only [zones, List.map_append, List.sum_append]
      omega
    omega
  exact ⟨hout_el, hout_nd, hout_part, hout_min⟩

/-! ### Polynomial-Time Computability of `computePathISModularPartition` -/

private theorem computableInPolyTime_linearTwinBool :
    ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => linearTwinBool p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep encUnary) encUnary) encBool := by
  let encP := encPair (encPair encDigraphRep encUnary) encUnary
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => List.range p.1.1.numVertices)
      encP (encList encUnary) := range.comp (by fun_prop)
  have hG : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.1.1.1)
      encQ encDigraphRep := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have htest : ComputableInPolyTime
      (fun q : ((DigraphRep × ℕ) × ℕ) × ℕ =>
        (q.2 == q.1.1.2) || (q.2 == q.1.2) ||
          ((q.1.1.1.adjBool q.2 q.1.1.2 == q.1.1.1.adjBool q.2 q.1.2) &&
            (q.1.1.1.adjBool q.1.1.2 q.2 == q.1.1.1.adjBool q.1.2 q.2))) encQ encBool :=
    bool_or' (bool_or' (unary_beq hz hu) (unary_beq hz hv))
      (bool_and'
        (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hz).prod hu))
          (computableInPolyTime_adjBool_unary.comp ((hG.prod hz).prod hv)))
        (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hu).prod hz))
          (computableInPolyTime_adjBool_unary.comp ((hG.prod hv).prod hz))))
  exact bool_and' computableInPolyTime_adjBool_unary
    (allWithInput
      (test := fun (p : (DigraphRep × ℕ) × ℕ) (z : ℕ) =>
        (z == p.1.2) || (z == p.2) ||
          ((p.1.1.adjBool z p.1.2 == p.1.1.adjBool z p.2) &&
            (p.1.1.adjBool p.1.2 z == p.1.1.adjBool p.2 z))) hr htest)

private theorem computableInPolyTime_isLinearTwinStart :
    ComputableInPolyTime (fun p : DigraphRep × ℕ => isLinearTwinStart p.1 p.2)
      (encPair encDigraphRep encUnary) encBool := by
  let encP := encPair encDigraphRep encUnary
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime (fun p : DigraphRep × ℕ => List.range p.1.numVertices)
      encP (encList encUnary) := range.comp (by fun_prop)
  have hG : ComputableInPolyTime (fun q : (DigraphRep × ℕ) × ℕ => q.1.1) encQ encDigraphRep :=
    by fun_prop
  have hu : ComputableInPolyTime (fun q : (DigraphRep × ℕ) × ℕ => q.1.2) encQ encUnary :=
    by fun_prop
  have hv : ComputableInPolyTime (fun q : (DigraphRep × ℕ) × ℕ => q.2) encQ encUnary :=
    by fun_prop
  have h1 := bool_not.comp (anyWithInput
    (test := fun (p : DigraphRep × ℕ) (w : ℕ) => linearTwinBool p.1 w p.2) hr
    (computableInPolyTime_linearTwinBool.comp ((hG.prod hv).prod hu)))
  have h2 := anyWithInput
    (test := fun (p : DigraphRep × ℕ) (v : ℕ) => linearTwinBool p.1 p.2 v) hr
    (computableInPolyTime_linearTwinBool.comp ((hG.prod hu).prod hv))
  exact bool_and' h1 h2

private theorem computableInPolyTime_traceLinearChain :
    ComputableInPolyTime (fun p : DigraphRep × ℕ => traceLinearChain p.1 p.2)
      (encPair encDigraphRep encUnary) (encList encUnary) := by
  let encP := encPair encDigraphRep encUnary
  have hstep : ComputableInPolyTime
      (fun q : (DigraphRep × ℕ) × List ℕ => traceLinearChainRevStep q.1.1 q.2)
      (encPair encP (encList encUnary)) (encList encUnary) := by
    let encQ := encPair encP (encList encUnary)
    let encR := encPair encQ encUnary
    have hG : ComputableInPolyTime (fun q : (DigraphRep × ℕ) × List ℕ => q.1.1)
        encQ encDigraphRep := by fun_prop
    have hL : ComputableInPolyTime (fun q : (DigraphRep × ℕ) × List ℕ => q.2)
        encQ (encList encUnary) := by fun_prop
    have hr : ComputableInPolyTime
        (fun q : (DigraphRep × ℕ) × List ℕ => List.range q.1.1.numVertices)
        encQ (encList encUnary) := range.comp (by fun_prop)
    have htest : ComputableInPolyTime
        (fun r : ((DigraphRep × ℕ) × List ℕ) × ℕ =>
          linearTwinBool r.1.1.1 (r.1.2.headD 0) r.2 && !(r.1.2.any fun x => x == r.2))
        encR encBool := by
      have hcur : ComputableInPolyTime (fun r : ((DigraphRep × ℕ) × List ℕ) × ℕ => r.1.2.headD 0)
          encR encUnary := (headD 0).comp (hL.comp (fst _ _))
      have hlt := computableInPolyTime_linearTwinBool.comp
        (((hG.comp (fst _ _)).prod hcur).prod (snd _ _))
      have hany := anyWithInput
        (test := fun (r : ((DigraphRep × ℕ) × List ℕ) × ℕ) (x : ℕ) => x == r.2)
        (hL.comp (fst _ _)) (unary_beq (snd _ _) ((snd _ _).comp (fst _ _)))
      exact bool_and' hlt (bool_not.comp hany)
    have hfind : ComputableInPolyTime
        (fun q : (DigraphRep × ℕ) × List ℕ =>
          (List.range q.1.1.numVertices).find? fun v =>
            linearTwinBool q.1.1 (q.2.headD 0) v && !(q.2.any fun x => x == v))
        encQ (encOption encUnary) :=
      findWithInput
        (test := fun (q : (DigraphRep × ℕ) × List ℕ) (v : ℕ) =>
          linearTwinBool q.1.1 (q.2.headD 0) v && !(q.2.any fun x => x == v))
        hr htest
    have hsome : ComputableInPolyTime
        (fun r : ((DigraphRep × ℕ) × List ℕ) × ℕ => r.2 :: r.1.2)
        encR (encList encUnary) :=
      (cons encUnary).comp ((snd _ _).prod (hL.comp (fst _ _)))
    convert optionElimWithInput
      (body := fun (q : (DigraphRep × ℕ) × List ℕ) (v : ℕ) => v :: q.2) hfind hL hsome using 1
    funext q; rw [traceLinearChainRevStep_eq]; dsimp only
    cases (List.range q.1.1.numVertices).find?
      (fun v => linearTwinBool q.1.1 (q.2.headD 0) v && !(q.2.any fun x => x == v)) <;> rfl
  have hn : ComputableInPolyTime (fun p : DigraphRep × ℕ => p.1.numVertices) encP encUnary :=
    by fun_prop
  have hinit : ComputableInPolyTime (fun p : DigraphRep × ℕ => [p.2]) encP (encList encUnary) :=
    (cons encUnary).comp ((snd _ _).prod (const []))
  have hgrow : ComputableInPolyTime (fun p : DigraphRep × ℕ => 2 * p.1.numVertices + 1)
      encP encUnary := unary_add' (unary_mul' (const 2) hn) (const 1)
  have hiter : ComputableInPolyTime
      (fun p : DigraphRep × ℕ => (traceLinearChainRevStep p.1)^[p.1.numVertices] [p.2])
      encP (encList encUnary) := by
    refine iterateWithInput_of_bounded_growth hn hinit hstep
      (growth := fun p => 2 * p.1.numVertices + 1) ⟨hgrow.polyBounded, ?_⟩
    intro p st
    rw [traceLinearChainRevStep_eq]; dsimp only
    cases hfind : (List.range p.1.numVertices).find?
        (fun v => linearTwinBool p.1 (st.headD 0) v && !(st.any fun x => x == v)) with
    | none => exact Nat.le_add_right _ _
    | some v =>
      have hv_lt : v < p.1.numVertices := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
        List.length_replicate]
      omega
  exact (listReverse encUnary).comp hiter

private theorem computableInPolyTime_pairUpChain :
    ComputableInPolyTime pairUpChain (encList encUnary) (encList (encList encUnary)) := by
  let encL := encList encUnary
  have hr : ComputableInPolyTime (fun ch : List ℕ => List.range ((ch.length + 1) / 2))
      encL (encList encUnary) :=
    range.comp ((unary_div_const 2).comp (unary_add' (length_list encUnary) (const 1)))
  have hbody : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        if decide (2 * p.2 + 1 < p.1.length) then [p.1.getD (2 * p.2) 0, p.1.getD (2 * p.2 + 1) 0]
        else [p.1.getD (2 * p.2) 0])
      (encPair encL encUnary) (encList encUnary) := by
    have h2i := unary_mul' (const 2) (snd encL encUnary)
    have h2i1 := unary_add' h2i (const 1)
    have hcond := unary_lt' h2i1 ((length_list encUnary).comp (fst _ _))
    have ha := listGetDWithInput (fst encL encUnary) h2i 0
    have hb := listGetDWithInput (fst encL encUnary) h2i1 0
    have hsing : ComputableInPolyTime (fun p : List ℕ × ℕ => [p.1.getD (2 * p.2) 0])
        (encPair encL encUnary) (encList encUnary) := (cons encUnary).comp (ha.prod (const []))
    have hpair : ComputableInPolyTime
        (fun p : List ℕ × ℕ => [p.1.getD (2 * p.2) 0, p.1.getD (2 * p.2 + 1) 0])
        (encPair encL encUnary) (encList encUnary) :=
      (cons encUnary).comp (ha.prod ((cons encUnary).comp (hb.prod (const []))))
    exact hcond.ite hpair hsing
  exact mapWith hbody id' hr

private theorem computableInPolyTime_tracePath :
    ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => tracePath p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep encUnary) encUnary) (encList encUnary) := by
  let encP := encPair (encPair encDigraphRep encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ => tracePathRevStep q.1.1.1 q.1.1.2 q.2)
      (encPair encP (encList encUnary)) (encList encUnary) := by
    let encQ := encPair encP (encList encUnary)
    let encR := encPair encQ encUnary
    have hG : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ => q.1.1.1)
        encQ encDigraphRep := by fun_prop
    have hu : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ => q.1.1.2)
        encQ encUnary := by fun_prop
    have hL : ComputableInPolyTime (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ => q.2)
        encQ (encList encUnary) := by fun_prop
    have hr : ComputableInPolyTime
        (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ => List.range q.1.1.1.numVertices)
        encQ (encList encUnary) := range.comp (by fun_prop)
    have hcands : ComputableInPolyTime
        (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ =>
          (List.range q.1.1.1.numVertices).filter fun w =>
            q.1.1.1.adjBool (q.2.headD 0) w && !(q.1.1.1.adjBool q.1.1.2 w))
        encQ (encList encUnary) := by
      have hcur : ComputableInPolyTime
          (fun r : (((DigraphRep × ℕ) × ℕ) × List ℕ) × ℕ => r.1.2.headD 0)
          encR encUnary := (headD 0).comp (hL.comp (fst _ _))
      have ha1 := computableInPolyTime_adjBool_unary.comp
        (((hG.comp (fst _ _)).prod hcur).prod (snd _ _))
      have ha2 := bool_not.comp (computableInPolyTime_adjBool_unary.comp
        (((hG.comp (fst _ _)).prod (hu.comp (fst _ _))).prod (snd _ _)))
      exact filterWithInput
        (test := fun (q : ((DigraphRep × ℕ) × ℕ) × List ℕ) (w : ℕ) =>
          q.1.1.1.adjBool (q.2.headD 0) w && !(q.1.1.1.adjBool q.1.1.2 w))
        hr (bool_and' ha1 ha2)
    have hlen1 := unary_beq ((length_list encUnary).comp hcands) (const 1)
    have hw : ComputableInPolyTime
        (fun q : ((DigraphRep × ℕ) × ℕ) × List ℕ =>
          ((List.range q.1.1.1.numVertices).filter fun w =>
            q.1.1.1.adjBool (q.2.headD 0) w && !(q.1.1.1.adjBool q.1.1.2 w)).headD 0)
        encQ encUnary := (headD 0).comp hcands
    have hnotin := bool_not.comp (anyWithInput
      (test := fun (q : ((DigraphRep × ℕ) × ℕ) × List ℕ) (x : ℕ) =>
        x == (((List.range q.1.1.1.numVertices).filter fun w =>
          q.1.1.1.adjBool (q.2.headD 0) w && !(q.1.1.1.adjBool q.1.1.2 w)).headD 0))
      hL (unary_beq (snd _ _) (hw.comp (fst _ _))))
    exact hlen1.ite (hnotin.ite ((cons encUnary).comp (hw.prod hL)) hL) hL
  have hn : ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => p.1.1.numVertices)
      encP encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => [p.2, p.1.2])
      encP (encList encUnary) :=
    (cons encUnary).comp ((snd _ _).prod ((cons encUnary).comp
      (((snd _ _).comp (fst _ _)).prod (const []))))
  have hgrow : ComputableInPolyTime (fun p : (DigraphRep × ℕ) × ℕ => 2 * p.1.1.numVertices + 1)
      encP encUnary := unary_add' (unary_mul' (const 2) hn) (const 1)
  have hiter : ComputableInPolyTime
      (fun p : (DigraphRep × ℕ) × ℕ => (tracePathRevStep p.1.1 p.1.2)^[p.1.1.numVertices] [p.2,
        p.1.2])
      encP (encList encUnary) := by
    refine iterateWithInput_of_bounded_growth hn hinit hstep
      (growth := fun p => 2 * p.1.1.numVertices + 1) ⟨hgrow.polyBounded, ?_⟩
    intro p st
    rw [tracePathRevStep_eq]; dsimp only
    split_ifs with h1 _
    · have hne : ((List.range p.1.1.numVertices).filter fun w =>
          p.1.1.adjBool (st.headD 0) w && !(p.1.1.adjBool p.1.2 w)) ≠ [] := by
        intro h; rw [h] at h1; simp at h1
      have hw_lt : (((List.range p.1.1.numVertices).filter fun w =>
          p.1.1.adjBool (st.headD 0) w && !(p.1.1.adjBool p.1.2 w)).headD 0) <
          p.1.1.numVertices := by
        cases hf : (List.range p.1.1.numVertices).filter
            (fun w => p.1.1.adjBool (st.headD 0) w && !(p.1.1.adjBool p.1.2 w)) with
        | nil => exact absurd hf hne
        | cons a tl =>
          exact List.mem_range.mp (List.mem_filter.mp (hf ▸ List.mem_cons_self ..)).1
      simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
        List.length_replicate]
      omega
    · omega
    · omega
  exact (listReverse encUnary).comp hiter

private theorem computableInPolyTime_isInducedPathModuleBool :
    ComputableInPolyTime (fun p : DigraphRep × List ℕ => isInducedPathModuleBool p.1 p.2)
      (encPair encDigraphRep (encList encUnary)) encBool := by
  let encP := encPair encDigraphRep (encList encUnary)
  have hlen3 : ComputableInPolyTime (fun p : DigraphRep × List ℕ => decide (3 ≤ p.2.length))
      encP encBool := unary_le' (const 3) ((length_list encUnary).comp (snd _ _))
  have hlt : ComputableInPolyTime
      (fun p : DigraphRep × List ℕ => p.2.all fun v => decide (v < p.1.numVertices))
      encP encBool :=
    allWithInput (test := fun (p : DigraphRep × List ℕ) (v : ℕ) => decide (v < p.1.numVertices))
      (snd _ _) (unary_lt' (snd _ _) (by fun_prop))
  have hrp : ComputableInPolyTime (fun p : DigraphRep × List ℕ => List.range p.2.length)
      encP (encList encUnary) := range.comp ((length_list encUnary).comp (snd _ _))
  have hpath : ComputableInPolyTime
      (fun p : DigraphRep × List ℕ =>
        (List.range p.2.length).all fun i =>
          (List.range p.2.length).all fun j =>
            (i == j || !(p.2.getD i 0 == p.2.getD j 0)) &&
              (p.1.adjBool (p.2.getD i 0) (p.2.getD j 0) == (j == i + 1))) encP encBool := by
    let encR := encPair (encPair encP encUnary) encUnary
    have hG : ComputableInPolyTime (fun r : ((DigraphRep × List ℕ) × ℕ) × ℕ => r.1.1.1)
        encR encDigraphRep := by fun_prop
    have hp : ComputableInPolyTime (fun r : ((DigraphRep × List ℕ) × ℕ) × ℕ => r.1.1.2)
        encR (encList encUnary) := by fun_prop
    have hi : ComputableInPolyTime (fun r : ((DigraphRep × List ℕ) × ℕ) × ℕ => r.1.2)
        encR encUnary := by fun_prop
    have hj : ComputableInPolyTime (fun r : ((DigraphRep × List ℕ) × ℕ) × ℕ => r.2)
        encR encUnary := by fun_prop
    have hpi := listGetDWithInput hp hi 0
    have hpj := listGetDWithInput hp hj 0
    have htest := bool_and'
      (bool_or' (unary_beq hi hj) (bool_not.comp (unary_beq hpi hpj)))
      (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hpi).prod hpj))
        (unary_beq hj (unary_add' hi (const 1))))
    have hinner := allWithInput
      (test := fun (q : (DigraphRep × List ℕ) × ℕ) (j : ℕ) =>
        (q.2 == j || !(q.1.2.getD q.2 0 == q.1.2.getD j 0)) &&
          (q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0) == (j == q.2 + 1)))
      (hrp.comp (fst _ _)) htest
    exact allWithInput
      (test := fun (p : DigraphRep × List ℕ) (i : ℕ) =>
        (List.range p.2.length).all fun j =>
          (i == j || !(p.2.getD i 0 == p.2.getD j 0)) &&
            (p.1.adjBool (p.2.getD i 0) (p.2.getD j 0) == (j == i + 1)))
      hrp hinner
  have hmod : ComputableInPolyTime
      (fun p : DigraphRep × List ℕ =>
        p.2.all fun x => p.2.all fun y => (List.range p.1.numVertices).all fun z =>
          p.2.any (fun w => w == z) ||
            ((p.1.adjBool z x == p.1.adjBool z y) && (p.1.adjBool x z == p.1.adjBool y z)))
      encP encBool := by
    let encQ := encPair encP encUnary
    let encR := encPair encQ encUnary
    let encS := encPair encR encUnary
    have hG : ComputableInPolyTime (fun s : (((DigraphRep × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1)
        encS encDigraphRep := by fun_prop
    have hp : ComputableInPolyTime (fun s : (((DigraphRep × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2)
        encS (encList encUnary) := by fun_prop
    have hx : ComputableInPolyTime (fun s : (((DigraphRep × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2)
        encS encUnary := by fun_prop
    have hy : ComputableInPolyTime (fun s : (((DigraphRep × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
        encS encUnary := by fun_prop
    have hz : ComputableInPolyTime (fun s : (((DigraphRep × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
        encS encUnary := by fun_prop
    have hin := anyWithInput
      (test := fun (s : (((DigraphRep × List ℕ) × ℕ) × ℕ) × ℕ) (w : ℕ) => w == s.2)
      hp (unary_beq (snd _ _) (hz.comp (fst _ _)))
    have htest := bool_or' hin
      (bool_and'
        (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hz).prod hx))
          (computableInPolyTime_adjBool_unary.comp ((hG.prod hz).prod hy)))
        (bool_beq_poly (computableInPolyTime_adjBool_unary.comp ((hG.prod hx).prod hz))
          (computableInPolyTime_adjBool_unary.comp ((hG.prod hy).prod hz))))
    have hnr : ComputableInPolyTime (fun r : ((DigraphRep × List ℕ) × ℕ) × ℕ => r.1.1.1.numVertices)
        encR encUnary := by fun_prop
    have hz_all := allWithInput
      (test := fun (r : ((DigraphRep × List ℕ) × ℕ) × ℕ) (z : ℕ) =>
        r.1.1.2.any (fun w => w == z) ||
          ((r.1.1.1.adjBool z r.1.2 == r.1.1.1.adjBool z r.2) &&
            (r.1.1.1.adjBool r.1.2 z == r.1.1.1.adjBool r.2 z)))
      (range.comp hnr) htest
    have hy_all := allWithInput
      (test := fun (q : (DigraphRep × List ℕ) × ℕ) (y : ℕ) =>
        (List.range q.1.1.numVertices).all fun z =>
          q.1.2.any (fun w => w == z) ||
            ((q.1.1.adjBool z q.2 == q.1.1.adjBool z y) &&
              (q.1.1.adjBool q.2 z == q.1.1.adjBool y z)))
      ((snd _ _).comp (fst _ _)) hz_all
    exact allWithInput
      (test := fun (p : DigraphRep × List ℕ) (x : ℕ) =>
        p.2.all fun y => (List.range p.1.numVertices).all fun z =>
          p.2.any (fun w => w == z) ||
            ((p.1.adjBool z x == p.1.adjBool z y) && (p.1.adjBool x z == p.1.adjBool y z)))
      (snd _ _) hy_all
  exact bool_and' (bool_and' (bool_and' hlen3 hlt) hpath) hmod

/-- `computePathISModularPartition` is computable in polynomial time. -/
theorem computableInPolyTime_computePathISModularPartition :
    ComputableInPolyTime computePathISModularPartition encDigraphRep
      (encList (encPair encBool (encList encUnary))) := by
  have hn : ComputableInPolyTime (fun G : DigraphRep => G.numVertices) encDigraphRep encUnary :=
    by fun_prop
  have hr : ComputableInPolyTime (fun G : DigraphRep => List.range G.numVertices)
      encDigraphRep (encList encUnary) := range.comp hn
  have his : ComputableInPolyTime
      (fun G : DigraphRep => (computeISModularPartition G).filter fun b => decide (2 ≤ b.length))
      encDigraphRep (encList (encList encUnary)) :=
    (filter (unary_le' (const 2) (length_list encUnary))).comp
      computableInPolyTime_computeISModularPartition
  have hp3 : ComputableInPolyTime
      (fun G : DigraphRep => (List.range G.numVertices).flatMap fun u =>
        match (List.range G.numVertices).find? fun v =>
            G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
        | some v => [tracePath G u v]
        | none => [])
      encDigraphRep (encList (encList encUnary)) := by
    let encQ := encPair encDigraphRep encUnary
    have hfind : ComputableInPolyTime
        (fun q : DigraphRep × ℕ => (List.range q.1.numVertices).find? fun v =>
          q.1.adjBool q.2 v && isInducedPathModuleBool q.1 (tracePath q.1 q.2 v))
        encQ (encOption encUnary) :=
      findWithInput
        (test := fun (q : DigraphRep × ℕ) (v : ℕ) =>
          q.1.adjBool q.2 v && isInducedPathModuleBool q.1 (tracePath q.1 q.2 v))
        (hr.comp (fst _ _))
        (bool_and' computableInPolyTime_adjBool_unary
          (computableInPolyTime_isInducedPathModuleBool.comp
            (((fst _ _).comp (fst _ _)).prod computableInPolyTime_tracePath)))
    have hsome : ComputableInPolyTime
        (fun p : (DigraphRep × ℕ) × ℕ => [tracePath p.1.1 p.1.2 p.2])
        (encPair encQ encUnary) (encList (encList encUnary)) :=
      (cons (encList encUnary)).comp (computableInPolyTime_tracePath.prod (const []))
    have hstep : ComputableInPolyTime
        (fun q : DigraphRep × ℕ =>
          match (List.range q.1.numVertices).find? fun v =>
              q.1.adjBool q.2 v && isInducedPathModuleBool q.1 (tracePath q.1 q.2 v) with
          | some v => [tracePath q.1 q.2 v]
          | none => [])
        encQ (encList (encList encUnary)) := by
      convert optionElimWithInput
        (body := fun (q : DigraphRep × ℕ) (v : ℕ) => [tracePath q.1 q.2 v])
        hfind (const []) hsome using 1
      funext q
      cases (List.range q.1.numVertices).find?
        (fun v => q.1.adjBool q.2 v && isInducedPathModuleBool q.1 (tracePath q.1 q.2 v)) <;> rfl
    exact flatMapWithInput hr hstep
  have hlt : ComputableInPolyTime
      (fun G : DigraphRep =>
        ((List.range G.numVertices).filter (isLinearTwinStart G)).flatMap fun u =>
          pairUpChain (traceLinearChain G u))
      encDigraphRep (encList (encList encUnary)) :=
    flatMapWithInput (filterWithInput hr computableInPolyTime_isLinearTwinStart)
      (computableInPolyTime_pairUpChain.comp computableInPolyTime_traceLinearChain)
  have hcov : ComputableInPolyTime
      (fun G : DigraphRep =>
        (((computeISModularPartition G).filter fun b => decide (2 ≤ b.length)) ++
          ((List.range G.numVertices).flatMap fun u =>
            match (List.range G.numVertices).find? fun v =>
                G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
            | some v => [tracePath G u v]
            | none => []) ++
          (((List.range G.numVertices).filter (isLinearTwinStart G)).flatMap fun u =>
            pairUpChain (traceLinearChain G u))).flatten)
      encDigraphRep (encList encUnary) :=
    (flatten encUnary).comp ((listAppend (encList encUnary)).comp
      (((listAppend (encList encUnary)).comp (his.prod hp3)).prod hlt))
  have hsing : ComputableInPolyTime
      (fun G : DigraphRep =>
        let covered := (((computeISModularPartition G).filter fun b => decide (2 ≤ b.length)) ++
          ((List.range G.numVertices).flatMap fun u =>
            match (List.range G.numVertices).find? fun v =>
                G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
            | some v => [tracePath G u v]
            | none => []) ++
          (((List.range G.numVertices).filter (isLinearTwinStart G)).flatMap fun u =>
            pairUpChain (traceLinearChain G u))).flatten
        ((List.range G.numVertices).filter fun v => !(covered.any fun x => x == v)).map fun v =>
          [v])
      encDigraphRep (encList (encList encUnary)) := by
    have hnotcov : ComputableInPolyTime
        (fun p : DigraphRep × ℕ =>
          !((((computeISModularPartition p.1).filter fun b => decide (2 ≤ b.length)) ++
            ((List.range p.1.numVertices).flatMap fun u =>
              match (List.range p.1.numVertices).find? fun v =>
                  p.1.adjBool u v && isInducedPathModuleBool p.1 (tracePath p.1 u v) with
              | some v => [tracePath p.1 u v]
              | none => []) ++
            (((List.range p.1.numVertices).filter (isLinearTwinStart p.1)).flatMap fun u =>
              pairUpChain (traceLinearChain p.1 u))).flatten).any fun x => x == p.2)
        (encPair encDigraphRep encUnary) encBool :=
      bool_not.comp (anyWithInput
        (test := fun (q : DigraphRep × ℕ) (x : ℕ) => x == q.2)
        (hcov.comp (fst _ _)) (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))))
    have hfilt := filterWithInput
      (test := fun (G : DigraphRep) (v : ℕ) =>
        !((((computeISModularPartition G).filter fun b => decide (2 ≤ b.length)) ++
          ((List.range G.numVertices).flatMap fun u =>
            match (List.range G.numVertices).find? fun v =>
                G.adjBool u v && isInducedPathModuleBool G (tracePath G u v) with
            | some v => [tracePath G u v]
            | none => []) ++
          (((List.range G.numVertices).filter (isLinearTwinStart G)).flatMap fun u =>
            pairUpChain (traceLinearChain G u))).flatten).any fun x => x == v)
      hr hnotcov
    exact mapWith
      ((cons encUnary).comp ((snd encBool encUnary).prod (const ([] : List ℕ))))
      (const (encOut := encBool) false) hfilt
  have htagF : ComputableInPolyTime (fun L : List (List ℕ) => L.map fun b => (false, b))
      (encList (encList encUnary)) (encList (encPair encBool (encList encUnary))) :=
    mapWith ((const false).prod (snd encBool (encList encUnary)))
      (const (encOut := encBool) false) id'
  have htagT : ComputableInPolyTime (fun L : List (List ℕ) => L.map fun b => (true, b))
      (encList (encList encUnary)) (encList (encPair encBool (encList encUnary))) :=
    mapWith ((const true).prod (snd encBool (encList encUnary)))
      (const (encOut := encBool) false) id'
  have happ := listAppend (encPair encBool (encList encUnary))
  have hres := happ.comp ((happ.comp ((htagF.comp his).prod
    (htagT.comp ((listAppend (encList encUnary)).comp (hp3.prod hlt))))).prod (htagF.comp hsing))
  exact hres

end Papers.arxiv_2312_01804
