module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2309_12031.FlowNetwork
public import Papers.arxiv_2309_12031.SingleMachine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DAG Flow Path Decomposition and Single-Machine Equivalence (Section 4)

Exact path decomposition for nonnegative flows on finite acyclic digraphs, routing coefficients
`c(i, j)` for feasible flows in `D_t`, and equivalence of Algorithm 1 and Algorithm 2 on a single
machine (`m = 1`) (`arXiv:2309.12031`, Section 4, lines 408–425, and Introduction / Appendix A):

* `exists_dag_flow_path_decomp`: exact path decomposition of any real flow on a finite DAG.
* `flow_routing_decomp`: routing coefficients `c(i, j)` supported on precedence chains `i ≼* j`.
* `predecessorPartition_realizes_alg2_single`: every single-machine predecessor-partition rate
  vector `R_i = w(T(i)) / w(U)` is realized by a maximum `A`–`Z`-flow at `π_t = w(U)`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-! ### Exact path decomposition of real flows on a finite DAG -/

/-- Exact path decomposition for a nonnegative flow `f` on a finite acyclic digraph
(`arXiv:2309.12031`, Section 4, lines 408–414): when no arc enters `s` and no arc leaves `t`,
every arc flow is the sum of positive path weights along simple `s`–`t` paths using only arcs
in `edge`. -/
theorem exists_dag_flow_path_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (edge : V → V → Prop) (hacyc : ∀ v, ¬ Relation.TransGen edge v v)
    (s t : V) (hst : s ≠ t)
    (hno_in_s : ∀ u, ¬ edge u s) (hno_out_t : ∀ v, ¬ edge t v)
    (f : V × V → ℝ)
    (hnn : ∀ u v, 0 ≤ f (u, v))
    (hsupp : ∀ u v, 0 < f (u, v) → edge u v)
    (hcons : ∀ v, v ≠ s → v ≠ t → ∑ u, f (u, v) = ∑ w, f (v, w)) :
    ∃ decomp : List (List V × ℝ),
      (∀ pw ∈ decomp, 0 < pw.2 ∧ pw.1.Nodup ∧ pw.1.head? = some s ∧ pw.1.getLast? = some t ∧
        ∀ e ∈ pathArcs pw.1, edge e.1 e.2) ∧
      ∀ u v, f (u, v) =
        (decomp.map fun pw => if (u, v) ∈ pathArcs pw.1 then pw.2 else 0).sum := by
  classical
  have hwf_bwd : WellFounded edge := by
    refine Subrelation.wf (r := InvImage (· < ·) fun x : V =>
        (Finset.univ.filter fun u : V => Relation.TransGen edge u x).card) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro a b hab
    change (Finset.univ.filter fun u : V => Relation.TransGen edge u a).card <
      (Finset.univ.filter fun u : V => Relation.TransGen edge u b).card
    refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.tail hab
    · have ha : a ∈ Finset.univ.filter fun u : V => Relation.TransGen edge u b := by
        simp [Relation.TransGen.single hab]
      have := hsub ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hacyc a this
  have hwf_fwd : WellFounded (fun v u => edge u v) := by
    refine Subrelation.wf (r := InvImage (· < ·) fun x : V =>
        (Finset.univ.filter fun w : V => Relation.TransGen edge x w).card) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro b a hab
    change (Finset.univ.filter fun w : V => Relation.TransGen edge b w).card <
      (Finset.univ.filter fun w : V => Relation.TransGen edge a w).card
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact Relation.TransGen.head hab hw
    · have hb : b ∈ Finset.univ.filter fun w : V => Relation.TransGen edge a w := by
        simp [Relation.TransGen.single hab]
      have := hsub hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hacyc b this
  suffices h : ∀ (k : ℕ) (f : V × V → ℝ),
      (Finset.univ.filter fun e : V × V => 0 < f e).card ≤ k →
      (∀ u v, 0 ≤ f (u, v)) →
      (∀ u v, 0 < f (u, v) → edge u v) →
      (∀ v, v ≠ s → v ≠ t → ∑ u, f (u, v) = ∑ w, f (v, w)) →
      ∃ decomp : List (List V × ℝ),
        (∀ pw ∈ decomp, 0 < pw.2 ∧ pw.1.Nodup ∧ pw.1.head? = some s ∧ pw.1.getLast? = some t ∧
          ∀ e ∈ pathArcs pw.1, edge e.1 e.2) ∧
        ∀ u v, f (u, v) =
          (decomp.map fun pw => if (u, v) ∈ pathArcs pw.1 then pw.2 else 0).sum from
    h (Finset.univ.filter fun e : V × V => 0 < f e).card f le_rfl hnn hsupp hcons
  intro k
  induction k with
  | zero =>
    intro f hcard hnn _ _
    refine ⟨[], by simp, fun u v => ?_⟩
    simp only [List.map_nil, List.sum_nil]
    have h0 : ¬ 0 < f (u, v) := by
      intro hpos
      have hm : (u, v) ∈ Finset.univ.filter fun e : V × V => 0 < f e := by simp [hpos]
      have := Finset.card_pos.mpr ⟨(u, v), hm⟩
      omega
    exact le_antisymm (not_lt.mp h0) (hnn u v)
  | succ k ih =>
    intro f hcard hnn hsupp hcons
    set supp : Finset (V × V) := Finset.univ.filter fun e : V × V => 0 < f e
    by_cases hemp : supp = ∅
    · refine ⟨[], by simp, fun u v => ?_⟩
      simp only [List.map_nil, List.sum_nil]
      have h0 : ¬ 0 < f (u, v) := fun hp => by
        have : (u, v) ∈ supp := by simp [supp, hp]
        rw [hemp] at this; exact Finset.notMem_empty _ this
      exact le_antisymm (not_lt.mp h0) (hnn u v)
    · have hne : supp.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨⟨a₀, b₀⟩, he₀⟩ := hne
      have he₀pos : 0 < f (a₀, b₀) := (Finset.mem_filter.mp he₀).2
      have hreach_t : ∀ v, (∃ w, 0 < f (v, w)) →
          Relation.ReflTransGen (fun a b => 0 < f (a, b)) v t := by
        intro v
        induction v using hwf_fwd.induction with
        | h x ihx =>
          rintro ⟨w, hxw⟩
          by_cases hwt : w = t
          · subst hwt; exact Relation.ReflTransGen.single hxw
          · have hws : w ≠ s := fun hs => hno_in_s x (hs ▸ hsupp x w hxw)
            have hout : 0 < ∑ z, f (w, z) := by
              rw [← hcons w hws hwt]
              exact lt_of_lt_of_le hxw
                (Finset.single_le_sum (fun u _ => hnn u w) (Finset.mem_univ x))
            have hex : ∃ z, 0 < f (w, z) := by
              by_contra hnone; push Not at hnone
              have : ∑ z, f (w, z) ≤ 0 := Finset.sum_nonpos fun z _ => hnone z
              linarith
            exact Relation.ReflTransGen.head hxw (ihx w (hsupp x w hxw) hex)
      have hreach_s : ∀ v, (∃ u, 0 < f (u, v)) →
          Relation.ReflTransGen (fun a b => 0 < f (a, b)) s v := by
        intro v
        induction v using hwf_bwd.induction with
        | h y ihy =>
          rintro ⟨u, huy⟩
          by_cases hus : u = s
          · subst hus; exact Relation.ReflTransGen.single huy
          · have hut : u ≠ t := fun ht => hno_out_t y (ht ▸ hsupp u y huy)
            have hin : 0 < ∑ z, f (z, u) := by
              rw [hcons u hus hut]
              exact lt_of_lt_of_le huy
                (Finset.single_le_sum (fun w _ => hnn u w) (Finset.mem_univ y))
            have hex : ∃ z, 0 < f (z, u) := by
              by_contra hnone; push Not at hnone
              have : ∑ z, f (z, u) ≤ 0 := Finset.sum_nonpos fun z _ => hnone z
              linarith
            exact (ihy u (hsupp u y huy) hex).tail huy
      have hst_reach : Relation.ReflTransGen (fun a b => 0 < f (a, b)) s t := by
        have h1 : Relation.ReflTransGen (fun a b => 0 < f (a, b)) s b₀ :=
          hreach_s b₀ ⟨a₀, he₀pos⟩
        by_cases hb₀t : b₀ = t
        · exact hb₀t ▸ h1
        · have hb₀s : b₀ ≠ s := fun hs => hno_in_s a₀ (hs ▸ hsupp a₀ b₀ he₀pos)
          have hout : 0 < ∑ z, f (b₀, z) := by
            rw [← hcons b₀ hb₀s hb₀t]
            exact lt_of_lt_of_le he₀pos
              (Finset.single_le_sum (fun u _ => hnn u b₀) (Finset.mem_univ a₀))
          have hex : ∃ z, 0 < f (b₀, z) := by
            by_contra hnone; push Not at hnone
            have : ∑ z, f (b₀, z) ≤ 0 := Finset.sum_nonpos fun z _ => hnone z
            linarith
          exact h1.trans (hreach_t b₀ hex)
      obtain ⟨p, hnd, hps, hpt, hparcs⟩ := exists_nodup_list_of_reflTransGen hst_reach
      have hpne : pathArcs p ≠ [] := pathArcs_ne_nil_of_head?_ne_getLast? hst hps hpt
      let E : Finset (V × V) := (pathArcs p).toFinset
      have hEne : E.Nonempty := by
        cases hpa : pathArcs p with
        | nil => exact absurd hpa hpne
        | cons e _ => exact ⟨e, by simp [E, hpa]⟩
      obtain ⟨e_min, he_min_mem, he_min_le⟩ := Finset.exists_min_image E f hEne
      set δ : ℝ := f e_min
      have hδpos : 0 < δ := hparcs e_min (List.mem_toFinset.mp he_min_mem)
      let f' : V × V → ℝ := fun e => if e ∈ pathArcs p then f e - δ else f e
      have hf'_nn : ∀ u v, 0 ≤ f' (u, v) := fun u v => by
        dsimp only [f']
        split_ifs with hm
        · linarith [he_min_le (u, v) (List.mem_toFinset.mpr hm)]
        · exact hnn u v
      have hf'_supp : ∀ u v, 0 < f' (u, v) → edge u v := fun u v hp => by
        dsimp only [f'] at hp
        split_ifs at hp with hm
        · exact hsupp u v (by linarith)
        · exact hsupp u v hp
      have hf'_cons : ∀ v, v ≠ s → v ≠ t → ∑ u, f' (u, v) = ∑ w, f' (v, w) := by
        intro v hvs hvt
        have hsign : ∑ w : V, ((if (v, w) ∈ pathArcs p then (1 : ℝ) else 0) -
            (if (w, v) ∈ pathArcs p then (1 : ℝ) else 0)) = 0 := by
          have hz := sum_pathArcs_sign hnd hps hpt v
          simp only [hvs.symm, hvt.symm, ↓reduceIte, sub_self] at hz
          have hcast : ((∑ w : V, ((if (v, w) ∈ pathArcs p then (1 : ℤ) else 0) -
              (if (w, v) ∈ pathArcs p then (1 : ℤ) else 0)) : ℤ) : ℝ) = (0 : ℝ) := by
            exact_mod_cast hz
          push_cast at hcast
          exact hcast
        have hout : ∑ w, f' (v, w) = (∑ w, f (v, w)) -
            δ * ∑ w, (if (v, w) ∈ pathArcs p then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [f']
          split_ifs <;> ring
        have hin : ∑ u, f' (u, v) = (∑ u, f (u, v)) -
            δ * ∑ u, (if (u, v) ∈ pathArcs p then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [f']
          split_ifs <;> ring
        rw [Finset.sum_sub_distrib] at hsign
        have hEq : (∑ w, if (v, w) ∈ pathArcs p then (1 : ℝ) else 0) =
            ∑ u, if (u, v) ∈ pathArcs p then (1 : ℝ) else 0 := sub_eq_zero.mp hsign
        rw [hin, hout, hcons v hvs hvt, hEq]
      have hcard' : (Finset.univ.filter fun e : V × V => 0 < f' e).card ≤ k := by
        have hsub : (Finset.univ.filter fun e : V × V => 0 < f' e) ⊂ supp := by
          refine ⟨fun e he => ?_, fun hrev => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp] at he ⊢
            dsimp only [f'] at he
            by_cases hm : e ∈ pathArcs p
            · rw [ite_eq_left hm] at he; linarith
            · rw [ite_eq_right hm] at he; exact he
          · have hmin_in : e_min ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδpos⟩
            have hmin_in' := hrev hmin_in
            have hmin_pos : 0 < f' e_min := (Finset.mem_filter.mp hmin_in').2
            have hmin_zero : f' e_min = 0 := by
              dsimp only [f', δ]
              rw [ite_eq_left (List.mem_toFinset.mp he_min_mem), sub_self]
            linarith
        have hlt := Finset.card_lt_card hsub
        omega
      obtain ⟨decomp', hdecomp'_valid, hdecomp'_sum⟩ := ih f' hcard' hf'_nn hf'_supp hf'_cons
      refine ⟨(p, δ) :: decomp', ?_, ?_⟩
      · intro pw hpw
        rcases List.mem_cons.mp hpw with rfl | hmem
        · exact ⟨hδpos, hnd, hps, hpt, fun e he => hsupp e.1 e.2 (hparcs e he)⟩
        · exact hdecomp'_valid pw hmem
      · intro u v
        simp only [List.map_cons, List.sum_cons]
        rw [← hdecomp'_sum u v]
        dsimp only [f']
        split_ifs <;> ring

section RoutingAndEquiv

variable {J : Type*} [Fintype J]

private theorem pathArcs_snd_unique {V : Type*} (l : List V) (hnd : l.Nodup) (y : V)
    {a b : V} (ha : (a, y) ∈ pathArcs l) (hb : (b, y) ∈ pathArcs l) : a = b := by
  induction l with
  | nil => simp [pathArcs] at ha
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathArcs] at ha
    | cons z zs =>
      simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at ha hb
      rcases ha with ⟨h1, h2⟩ | ha' <;> rcases hb with ⟨h3, h4⟩ | hb'
      · exact h1.trans h3.symm
      · exfalso
        have hz : z = y := h2.symm
        subst hz
        have hy_in : z ∈ zs := by
          cases zs with
          | nil => simp [pathArcs] at hb'
          | cons w ws =>
            simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at hb'
            rcases hb' with ⟨_, hEq⟩ | htail
            · exact List.mem_cons.mpr (Or.inl hEq)
            · exact snd_mem_of_mem_pathArcs htail
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hy_in
      · exfalso
        have hz : z = y := h4.symm
        subst hz
        have hy_in : z ∈ zs := by
          cases zs with
          | nil => simp [pathArcs] at ha'
          | cons w ws =>
            simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at ha'
            rcases ha' with ⟨_, hEq⟩ | htail
            · exact List.mem_cons.mpr (Or.inl hEq)
            · exact snd_mem_of_mem_pathArcs htail
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hy_in
      · exact ih (List.nodup_cons.mp hnd).2 ha' hb'

private theorem pathArcs_fst_unique {V : Type*} (l : List V) (hnd : l.Nodup) (x : V)
    {a b : V} (ha : (x, a) ∈ pathArcs l) (hb : (x, b) ∈ pathArcs l) : a = b := by
  induction l with
  | nil => simp [pathArcs] at ha
  | cons u us ih =>
    cases us with
    | nil => simp [pathArcs] at ha
    | cons v vs =>
      simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at ha hb
      rcases ha with ⟨h1, h2⟩ | ha' <;> rcases hb with ⟨h3, h4⟩ | hb'
      · exact h2.trans h4.symm
      · have hu : u = x := h1.symm; subst hu
        exact absurd (fst_mem_of_mem_pathArcs hb') (List.nodup_cons.mp hnd).1
      · have hu : u = x := h3.symm; subst hu
        exact absurd (fst_mem_of_mem_pathArcs ha') (List.nodup_cons.mp hnd).1
      · exact ih (List.nodup_cons.mp hnd).2 ha' hb'

/-- **Routing decomposition of any feasible flow in `D_t`** (`arXiv:2309.12031`, Section 4, lines
408–425): every feasible flow `x` decomposes into nonnegative routing weights `c(i, j)` between
available jobs `i ∈ F(U)` and unfinished jobs `j ∈ U` such that `c(i, j) > 0` implies `j ∈ S(i)`,
`x(B, job i) = ∑_{j ∈ U} c(i, j)`, and `x(job j, Z) = ∑_{i ∈ F(U)} c(i, j)`. -/
theorem flow_routing_decomp (I : SchedulingInstance J) (U : Finset J) (m : ℕ) {π : ℝ}
    {x : FlowNode J × FlowNode J → ℝ}
    (hx : IsFieldFlow (flowCap I U m π) .srcA .sinkZ x) :
    ∃ c : J → J → ℝ,
      (∀ i ∈ I.available U, ∀ j ∈ U, 0 ≤ c i j) ∧
      (∀ i ∈ I.available U, ∀ j ∈ U, 0 < c i j → I.Reachable i j) ∧
      (∀ i ∈ I.available U, x (.midB, .job i) = ∑ j ∈ U, c i j) ∧
      (∀ j ∈ U, x (.job j, .sinkZ) = ∑ i ∈ I.available U, c i j) := by
  classical
  have hsupp : ∀ u v, 0 < x (u, v) → IsFlowArc I U u v := by
    intro u v hp
    by_contra hnot
    have h0 := flowCap_eq_zero_of_not_arc I U m π hnot
    linarith [hx.le_cap u v]
  obtain ⟨decomp, hvalid, hsum⟩ := exists_dag_flow_path_decomp (IsFlowArc I U)
    (isFlowArc_acyclic I U) .srcA .sinkZ (fun h => by cases h)
    (fun u => not_isFlowArc_to_srcA I U u)
    (fun v => not_isFlowArc_sinkZ I U v)
    x hx.nonneg hsupp hx.conservation
  have hpath_struct : ∀ p : List (FlowNode J),
      p.Nodup → p.head? = some .srcA → p.getLast? = some .sinkZ →
      (∀ e ∈ pathArcs p, IsFlowArc I U e.1 e.2) →
      ∃! i : J, i ∈ I.available U ∧ (.midB, .job i) ∈ pathArcs p := by
    intro p hnd hps hpt harcs
    cases p with
    | nil => simp at hps
    | cons u rest =>
      simp only [List.head?_cons, Option.some.injEq] at hps
      subst hps
      cases rest with
      | nil => simp at hpt
      | cons v rest2 =>
        have huv : IsFlowArc I U .srcA v := harcs (.srcA, v) (by simp [pathArcs])
        have hv : v = .midB := (isFlowArc_srcA_iff I U v).mp huv
        subst hv
        cases rest2 with
        | nil => simp at hpt
        | cons w rest3 =>
          have hvw : IsFlowArc I U .midB w := harcs (.midB, w) (by simp [pathArcs])
          obtain ⟨i, hiF, rfl⟩ := (isFlowArc_midB_iff I U w).mp hvw
          refine ⟨i, ⟨hiF, by simp [pathArcs]⟩, ?_⟩
          rintro i' ⟨_, hi'mem⟩
          exact (FlowNode.job.inj (pathArcs_fst_unique _ hnd .midB
            (by simp [pathArcs]) hi'mem)).symm
  have hpath_end : ∀ p : List (FlowNode J),
      p.Nodup → p.head? = some .srcA → p.getLast? = some .sinkZ →
      (∀ e ∈ pathArcs p, IsFlowArc I U e.1 e.2) →
      ∃! j : J, j ∈ U ∧ (.job j, .sinkZ) ∈ pathArcs p := by
    intro p hnd hps hpt harcs
    have hZ_in : FlowNode.sinkZ ∈ p := by
      have hne : p ≠ [] := fun h => by simp [h] at hpt
      rw [List.getLast?_eq_some_getLast hne] at hpt
      exact Option.some.inj hpt ▸ List.getLast_mem hne
    have hZ_not_head : p.head? ≠ some .sinkZ := by rw [hps]; intro h; cases h
    obtain ⟨u, huZ⟩ := exists_mem_pathArcs_snd_eq hZ_in hZ_not_head
    have huarc : IsFlowArc I U u .sinkZ := harcs (u, .sinkZ) huZ
    cases u with
    | job j =>
      refine ⟨j, ⟨(isFlowArc_job_sinkZ_iff I U j).mp huarc, huZ⟩, ?_⟩
      rintro j' ⟨_, hj'mem⟩
      exact FlowNode.job.inj (pathArcs_snd_unique p hnd .sinkZ hj'mem huZ)
    | srcA => exact (not_isFlowArc_srcA_sinkZ I U huarc).elim
    | midB => exact (not_isFlowArc_midB_sinkZ I U huarc).elim
    | sinkZ => exact (not_isFlowArc_sinkZ I U .sinkZ huarc).elim
  have hpath_reach : ∀ p : List (FlowNode J),
      p.Nodup → p.head? = some .srcA → p.getLast? = some .sinkZ →
      (∀ e ∈ pathArcs p, IsFlowArc I U e.1 e.2) →
      ∀ i j : J, (.midB, .job i) ∈ pathArcs p → (.job j, .sinkZ) ∈ pathArcs p →
        I.Reachable i j := by
    intro p hnd hps hpt harcs i j hi hj
    have hwalk : Relation.ReflTransGen (IsFlowArc I U) (.job i) (.job j) := by
      cases p with
      | nil => simp at hps
      | cons u rest =>
        simp only [List.head?_cons, Option.some.injEq] at hps; subst hps
        cases rest with
        | nil => simp at hpt
        | cons v rest2 =>
          have hv : v = .midB :=
            (isFlowArc_srcA_iff I U v).mp (harcs (.srcA, v) (by simp [pathArcs]))
          subst hv
          cases rest2 with
          | nil => simp at hpt
          | cons w rest3 =>
            have hw_eq : w = .job i :=
              pathArcs_fst_unique _ hnd .midB (by simp [pathArcs]) hi
            subst hw_eq
            have hj_in : FlowNode.job j ∈ FlowNode.job i :: rest3 := by
              simp only [pathArcs, List.mem_cons, Prod.mk.injEq] at hj
              rcases hj with ⟨_, h1⟩ | ⟨_, h2⟩ | htail
              · cases h1
              · cases h2
              · exact fst_mem_of_mem_pathArcs htail
            have hgen : ∀ (l : List (FlowNode J)) (a b : FlowNode J),
                l.head? = some a → b ∈ l → (∀ e ∈ pathArcs l, IsFlowArc I U e.1 e.2) →
                Relation.ReflTransGen (IsFlowArc I U) a b := by
              intro l
              induction l with
              | nil => simp
              | cons x xs ihl =>
                intro a b hx hb ha
                simp only [List.head?_cons, Option.some.injEq] at hx
                subst hx
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact Relation.ReflTransGen.refl
                · cases xs with
                  | nil => simp at hb'
                  | cons y ys =>
                    have hxy : IsFlowArc I U x y := ha (x, y) (by simp [pathArcs])
                    have htail : ∀ e ∈ pathArcs (y :: ys), IsFlowArc I U e.1 e.2 :=
                      fun e he => ha e (by simp [pathArcs, he])
                    exact Relation.ReflTransGen.head hxy (ihl y b rfl hb' htail)
            exact hgen (.job i :: rest3) (.job i) (.job j) rfl hj_in
              fun e he => harcs e (by simp [pathArcs, he])
    let rank : FlowNode J → ℕ
      | .srcA => 0
      | .midB => 1
      | .job _ => 2
      | .sinkZ => 3
    have hrank_mono : ∀ {u v : FlowNode J}, Relation.ReflTransGen (IsFlowArc I U) u v →
        rank u ≤ rank v := by
      intro u v h
      induction h with
      | refl => exact le_rfl
      | @tail p q _ hpq ih =>
        have hle : rank p ≤ rank q := by
          cases p with
          | srcA =>
            have hq := (isFlowArc_srcA_iff I U q).mp hpq; subst hq; simp [rank]
          | midB =>
            obtain ⟨_, _, rfl⟩ := (isFlowArc_midB_iff I U q).mp hpq; simp [rank]
          | job a =>
            cases q with
            | srcA => exact (not_isFlowArc_job_srcA I U a hpq).elim
            | midB => exact (not_isFlowArc_job_midB I U a hpq).elim
            | job b => simp [rank]
            | sinkZ => simp [rank]
          | sinkZ => exact (not_isFlowArc_sinkZ I U q hpq).elim
        exact ih.trans hle
    suffices hconv : ∀ {u v : FlowNode J}, Relation.ReflTransGen (IsFlowArc I U) u v →
        ∀ {a b : J}, u = .job a → v = .job b → I.Reachable a b from
      hconv hwalk rfl rfl
    intro u v huv
    induction huv with
    | refl =>
      intro a b hu hv; rw [hu] at hv; cases FlowNode.job.inj hv; exact I.reachable_refl a
    | @tail y z hyz hstep ih =>
      intro a b hu hv; subst hu; subst hv
      cases y with
      | job c => exact I.reachable_trans (ih rfl rfl) (I.reachable_of_prec hstep.2.2)
      | midB =>
        have hge := hrank_mono hyz
        simp [rank] at hge
      | srcA => exact absurd hstep id
      | sinkZ => exact absurd hstep id
  let c : J → J → ℝ := fun i j =>
    (decomp.map fun pw =>
      if (.midB, .job i) ∈ pathArcs pw.1 ∧ (.job j, .sinkZ) ∈ pathArcs pw.1
      then pw.2 else 0).sum
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i _ j _
    exact List.sum_nonneg fun v hv => by
      obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hv
      split_ifs
      · exact (hvalid pw hpw).1.le
      · exact le_rfl
  · intro i _ j _ hcpos
    by_contra hnot
    have hzero : c i j = 0 := by
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hv
      split_ifs with hboth
      · obtain ⟨_, hnd, hps, hpt, harcs⟩ := hvalid pw hpw
        exact absurd (hpath_reach pw.1 hnd hps hpt harcs i j hboth.1 hboth.2) hnot
      · rfl
    linarith
  · intro i hiF
    rw [hsum .midB (.job i)]
    have hswap : ∀ (l : List (List (FlowNode J) × ℝ)),
        (∀ pw ∈ l, ∃! j : J, j ∈ U ∧ (.job j, .sinkZ) ∈ pathArcs pw.1) →
        (l.map fun pw => if (.midB, .job i) ∈ pathArcs pw.1 then pw.2 else 0).sum =
        ∑ j ∈ U, (l.map fun pw =>
          if (.midB, .job i) ∈ pathArcs pw.1 ∧ (.job j, .sinkZ) ∈ pathArcs pw.1
          then pw.2 else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons pw rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih fun q hq => hl q (by simp [hq])]
        congr 1
        obtain ⟨j₀, ⟨hj₀U, hj₀mem⟩, huniq⟩ := hl pw (by simp)
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀mem]
        · intro j hjU hjne
          have hnot : (.job j, .sinkZ) ∉ pathArcs pw.1 := fun hm =>
            hjne (huniq j ⟨hjU, hm⟩)
          simp [hnot]
        · intro h; exact absurd hj₀U h
    exact hswap decomp fun pw hpw => by
      obtain ⟨_, hnd, hps, hpt, harcs⟩ := hvalid pw hpw
      exact hpath_end pw.1 hnd hps hpt harcs
  · intro j hjU
    rw [hsum (.job j) .sinkZ]
    have hswap : ∀ (l : List (List (FlowNode J) × ℝ)),
        (∀ pw ∈ l, ∃! i : J, i ∈ I.available U ∧ (.midB, .job i) ∈ pathArcs pw.1) →
        (l.map fun pw => if (.job j, .sinkZ) ∈ pathArcs pw.1 then pw.2 else 0).sum =
        ∑ i ∈ I.available U, (l.map fun pw =>
          if (.midB, .job i) ∈ pathArcs pw.1 ∧ (.job j, .sinkZ) ∈ pathArcs pw.1
          then pw.2 else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons pw rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih fun q hq => hl q (by simp [hq])]
        congr 1
        obtain ⟨i₀, ⟨hi₀F, hi₀mem⟩, huniq⟩ := hl pw (by simp)
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀mem]
        · intro i hiF hine
          have hnot : (.midB, .job i) ∉ pathArcs pw.1 := fun hm =>
            hine (huniq i ⟨hiF, hm⟩)
          simp [hnot]
        · intro h; exact absurd hi₀F h
    exact hswap decomp fun pw hpw => by
      obtain ⟨_, hnd, hps, hpt, harcs⟩ := hvalid pw hpw
      exact hpath_struct pw.1 hnd hps hpt harcs

/-! ### Equivalence of Algorithm 1 and Algorithm 2 on a single machine (`m = 1`) -/

/-- On a single machine (`m = 1`) with `w(U) > 0`, any predecessor-partition rate vector
`R_i = w(T(i)) / w(U)` (in particular Algorithm 1's output) is realized by a valid maximum
`A`–`Z`-flow in `D_t` at `π_t = w(U)` (`arXiv:2309.12031`, Introduction & Appendix A). -/
theorem predecessorPartition_realizes_alg2_single [DecidableEq J] (I : SchedulingInstance J)
    {U : Finset J} (hU : I.IsUpwardClosed U) (hw : 0 < I.subsetWeight U)
    {T : J → Finset J} (hT : IsPredecessorPartition I U T) :
    ∃ x : FlowNode J × FlowNode J → ℝ,
      IsFieldFlow (flowCap I U 1 (piStar I U 1 one_pos)) .srcA .sinkZ x ∧
      fieldNetOut x .srcA = 1 ∧
      ∀ i ∈ I.available U, x (.midB, .job i) = I.subsetWeight (T i) / I.subsetWeight U := by
  classical
  have hpi : piStar I U 1 one_pos = I.subsetWeight U := piStar_one_eq_subsetWeight I hU
  have hpath_each : ∀ i ∈ I.available U, ∀ j ∈ T i,
      ∃ p : List (FlowNode J),
        p.Nodup ∧ p.head? = some .srcA ∧ p.getLast? = some .sinkZ ∧
        (∀ e ∈ pathArcs p, IsFlowArc I U e.1 e.2) ∧
        (.midB, .job i) ∈ pathArcs p ∧ (.job j, .sinkZ) ∈ pathArcs p := by
    intro i hiF j hjTi
    have hij : I.Reachable i j := hT.reachable i hiF j hjTi
    obtain ⟨q, hqnd, hqs, hqt, hqarcs⟩ := exists_nodup_list_of_reflTransGen (I.reachable_iff.mp hij)
    have hqU : ∀ v ∈ q, v ∈ U := by
      intro v hv
      have hreach_iv : I.Reachable i v := by
        have hgen : ∀ (l : List J) (a b : J),
            l.head? = some a → b ∈ l → (∀ e ∈ pathArcs l, I.prec e.1 e.2) → I.Reachable a b := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            intro x b hx hb ha
            simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact I.reachable_refl _
            · cases rest with
              | nil => simp at hb'
              | cons c cs =>
                exact I.reachable_trans (I.reachable_of_prec (ha (a, c) (by simp [pathArcs])))
                  (ih c b rfl hb' fun e he => ha e (by simp [pathArcs, he]))
        exact hgen q i v hqs hv hqarcs
      exact SchedulingInstance.IsUpwardClosed.mem_of_reachable I hU
        (I.available_subset U hiF) hreach_iv
    let p : List (FlowNode J) := .srcA :: .midB :: (q.map .job ++ [FlowNode.sinkZ])
    have hpnd : p.Nodup := by
      have h1 : (q.map FlowNode.job).Nodup := hqnd.map fun _ _ h => FlowNode.job.inj h
      have h2 : (q.map FlowNode.job ++ [FlowNode.sinkZ]).Nodup := by
        rw [List.nodup_append]
        refine ⟨h1, List.nodup_singleton _, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        intro h; cases h
      refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, h2⟩⟩
    have hps : p.head? = some .srcA := rfl
    have hpt : p.getLast? = some .sinkZ := by
      simp [p, List.getLast?_cons]
    have hqne : q ≠ [] := fun h => by simp [h] at hqs
    have hq_cons : ∃ qtail, q = i :: qtail := by
      cases q with
      | nil => exact absurd rfl hqne
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hqs
        exact ⟨rest, by rw [hqs]⟩
    obtain ⟨qtail, hqeq⟩ := hq_cons
    have hparcs_sub : ∀ e ∈ pathArcs p, IsFlowArc I U e.1 e.2 := by
      intro e he
      simp only [p, hqeq, List.map_cons, List.cons_append, pathArcs, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · trivial
      · exact hiF
      · have hqmap : ∀ (l : List J), (∀ v ∈ l, v ∈ U) → (∀ a ∈ pathArcs l, I.prec a.1 a.2) →
            ∀ e ∈ pathArcs (l.map FlowNode.job ++ [.sinkZ]), IsFlowArc I U e.1 e.2 := by
          intro l
          induction l with
          | nil => simp [pathArcs]
          | cons a as ih =>
            intro hmem harc e he2
            cases as with
            | nil =>
              simp only [List.map_singleton, List.singleton_append, pathArcs,
                List.mem_singleton] at he2
              subst he2
              exact hmem a (by simp)
            | cons b bs =>
              simp only [List.map_cons, List.cons_append, pathArcs, List.mem_cons] at he2
              rcases he2 with rfl | he3
              · exact ⟨hmem a (by simp), hmem b (by simp), harc (a, b) (by simp [pathArcs])⟩
              · exact ih (fun v hv => hmem v (by simp [hv]))
                  (fun x hx => harc x (by simp [pathArcs, hx])) e he3
        exact hqmap (i :: qtail) (hqeq ▸ hqU) (hqeq ▸ hqarcs) e he'
    have hBi : (.midB, .job i) ∈ pathArcs p := by simp [p, hqeq, pathArcs]
    have hjZ : (.job j, .sinkZ) ∈ pathArcs p := by
      have hqm : (q.map FlowNode.job).getLast? = some (.job j) := by
        rw [List.getLast?_map, hqt]; rfl
      have hqm_ne : q.map FlowNode.job ≠ [] := by simp [hqne]
      have happ := pathArcs_append_singleton (y := .sinkZ) hqm_ne hqm
      have hmem1 : (.job j, .sinkZ) ∈ pathArcs (q.map FlowNode.job ++ [.sinkZ]) := by
        rw [happ]; simp
      simp only [p, hqeq, List.map_cons, List.cons_append, pathArcs, List.mem_cons] at hmem1 ⊢
      exact Or.inr (Or.inr hmem1)
    exact ⟨p, hpnd, hps, hpt, hparcs_sub, hBi, hjZ⟩
  let choosePath : (i : J) → (j : J) → List (FlowNode J) := fun i j =>
    if h : i ∈ I.available U ∧ j ∈ T i then (hpath_each i h.1 j h.2).choose else []
  let x : FlowNode J × FlowNode J → ℝ := fun e =>
    ∑ i ∈ I.available U, ∑ j ∈ T i,
      if e ∈ pathArcs (choosePath i j) then I.w j / I.subsetWeight U else 0
  have hPspec : ∀ i ∈ I.available U, ∀ j ∈ T i,
      let p := choosePath i j
      p.Nodup ∧ p.head? = some .srcA ∧ p.getLast? = some .sinkZ ∧
      (∀ e ∈ pathArcs p, IsFlowArc I U e.1 e.2) ∧
      (.midB, .job i) ∈ pathArcs p ∧ (.job j, .sinkZ) ∈ pathArcs p := by
    intro i hiF j hjTi
    dsimp only [choosePath]
    simp only [hiF, hjTi, and_self, ↓reduceDIte]
    exact (hpath_each i hiF j hjTi).choose_spec
  have hBi_eq : ∀ i ∈ I.available U,
      x (.midB, .job i) = I.subsetWeight (T i) / I.subsetWeight U := by
    intro i hiF
    dsimp only [x]
    rw [Finset.sum_eq_single i]
    · rw [I.subsetWeight_eq_sum (S := T i), Finset.sum_div]
      refine Finset.sum_congr rfl fun j hjTi => ?_
      simp [(hPspec i hiF j hjTi).2.2.2.2.1]
    · intro i' hi'F hi'ne
      refine Finset.sum_eq_zero fun j hjTi' => ?_
      have hnot : (.midB, .job i) ∉ pathArcs (choosePath i' j) := fun hm => by
        have hsp := hPspec i' hi'F j hjTi'
        exact hi'ne (FlowNode.job.inj
          (pathArcs_fst_unique _ hsp.1 .midB hsp.2.2.2.2.1 hm))
      simp [hnot]
    · intro h; exact absurd hiF h
  have hjZ_eq : ∀ j ∈ U, x (.job j, .sinkZ) = I.w j / I.subsetWeight U := by
    intro j hjU
    rw [← hT.biUnion_eq] at hjU
    obtain ⟨i₀, hi₀F, hjTi₀⟩ := Finset.mem_biUnion.mp hjU
    dsimp only [x]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j]
      · simp [(hPspec i₀ hi₀F j hjTi₀).2.2.2.2.2]
      · intro j' hj'Ti₀ hj'ne
        have hnot : (.job j, .sinkZ) ∉ pathArcs (choosePath i₀ j') := fun hm => by
          have hsp := hPspec i₀ hi₀F j' hj'Ti₀
          exact hj'ne (FlowNode.job.inj
            (pathArcs_snd_unique _ hsp.1 .sinkZ hsp.2.2.2.2.2 hm))
        simp [hnot]
      · intro h; exact absurd hjTi₀ h
    · intro i' hi'F hi'ne
      refine Finset.sum_eq_zero fun j' hj'Ti' => ?_
      have hj'ne : j' ≠ j := fun h => by
        subst h
        exact Finset.disjoint_left.mp (hT.pairwiseDisjoint hi'F hi₀F hi'ne) hj'Ti' hjTi₀
      have hnot : (.job j, .sinkZ) ∉ pathArcs (choosePath i' j') := fun hm => by
        have hsp := hPspec i' hi'F j' hj'Ti'
        exact hj'ne (FlowNode.job.inj
          (pathArcs_snd_unique _ hsp.1 .sinkZ hsp.2.2.2.2.2 hm))
      simp [hnot]
    · intro h; exact absurd hi₀F h
  have hx_le_one : ∀ u v, x (u, v) ≤ 1 := fun u v => by
    calc x (u, v)
        ≤ ∑ i ∈ I.available U, ∑ j ∈ T i, I.w j / I.subsetWeight U :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (I.w_nonneg j) hw.le
      _ = (∑ i ∈ I.available U, I.subsetWeight (T i)) / I.subsetWeight U := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by
            rw [I.subsetWeight_eq_sum (S := T i), Finset.sum_div]
      _ = 1 := by rw [hT.sum_weights, div_self hw.ne']
  have hx_nonarc : ∀ u v, ¬ IsFlowArc I U u v → x (u, v) = 0 := fun u v hnot => by
    refine Finset.sum_eq_zero fun i hiF => Finset.sum_eq_zero fun j hjTi => ?_
    have hnotmem : (u, v) ∉ pathArcs (choosePath i j) := fun hm =>
      hnot ((hPspec i hiF j hjTi).2.2.2.1 (u, v) hm)
    simp [hnotmem]
  have hx_netOut : ∀ v : FlowNode J,
      fieldNetOut x v =
        (if v = .srcA then (1 : ℝ) else 0) - (if v = .sinkZ then (1 : ℝ) else 0) := by
    intro v
    have hlin : fieldNetOut x v =
        ∑ i ∈ I.available U, ∑ j ∈ T i,
          (I.w j / I.subsetWeight U) *
            ((if v = .srcA then (1 : ℝ) else 0) - (if v = .sinkZ then (1 : ℝ) else 0)) := by
      rw [fieldNetOut_eq_sub_sum]
      dsimp only [x]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hiF => ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hjTi => ?_
      have hsp := hPspec i hiF j hjTi
      have hz := sum_pathArcs_sign hsp.1 hsp.2.1 hsp.2.2.1 v
      have hcast : ((∑ w : FlowNode J,
          ((if (v, w) ∈ pathArcs (choosePath i j) then (1 : ℤ) else 0) -
           (if (w, v) ∈ pathArcs (choosePath i j) then (1 : ℤ) else 0)) : ℤ) : ℝ) =
          (if v = .srcA then (1 : ℝ) else 0) - (if v = .sinkZ then (1 : ℝ) else 0) := by
        rw [hz]
        simp only [eq_comm]
        split_ifs <;> norm_num
      push_cast at hcast
      rw [← hcast, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    rw [hlin]
    have hsum1 : ∑ i ∈ I.available U, ∑ j ∈ T i, I.w j / I.subsetWeight U = 1 := by
      have : ∑ i ∈ I.available U, ∑ j ∈ T i, I.w j / I.subsetWeight U =
          (∑ i ∈ I.available U, I.subsetWeight (T i)) / I.subsetWeight U := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [I.subsetWeight_eq_sum (S := T i), Finset.sum_div]
      rw [this, hT.sum_weights, div_self hw.ne']
    have hfactor : ∑ i ∈ I.available U, ∑ j ∈ T i,
        (I.w j / I.subsetWeight U) *
          ((if v = .srcA then (1 : ℝ) else 0) - (if v = .sinkZ then (1 : ℝ) else 0)) =
        (∑ i ∈ I.available U, ∑ j ∈ T i, I.w j / I.subsetWeight U) *
          ((if v = .srcA then (1 : ℝ) else 0) - (if v = .sinkZ then (1 : ℝ) else 0)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hfactor, hsum1, one_mul]
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_, hBi_eq⟩
  · intro u v
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact div_nonneg (I.w_nonneg j) hw.le
      · exact le_rfl
  · intro u v
    by_cases harc : IsFlowArc I U u v
    · cases u with
      | srcA =>
        have hv := (isFlowArc_srcA_iff I U v).mp harc; subst hv
        rw [flowCap_srcA_midB, Nat.cast_one]; exact hx_le_one .srcA .midB
      | midB =>
        obtain ⟨i, hi, rfl⟩ := (isFlowArc_midB_iff I U v).mp harc
        rw [flowCap_midB_job I U 1 _ hi]; exact hx_le_one _ _
      | job a =>
        cases v with
        | srcA => exact (not_isFlowArc_job_srcA I U a harc).elim
        | midB => exact (not_isFlowArc_job_midB I U a harc).elim
        | job b =>
          have h := (isFlowArc_job_job_iff I U a b).mp harc
          rw [flowCap_job_job I U 1 _ h.1 h.2.1 h.2.2, Nat.cast_one]
          exact (hx_le_one _ _).trans (by norm_num)
        | sinkZ =>
          have h := (isFlowArc_job_sinkZ_iff I U a).mp harc
          rw [flowCap_job_sinkZ I U 1 _ h, hpi]; exact (hjZ_eq _ h).le
      | sinkZ => exact (not_isFlowArc_sinkZ I U v harc).elim
    · rw [hx_nonarc u v harc, flowCap_eq_zero_of_not_arc I U 1 _ harc]
  · intro v hvs hvt
    have h0 := hx_netOut v
    simp only [hvs, hvt, ↓reduceIte, sub_self] at h0
    rw [fieldNetOut_eq_sub_sum] at h0
    linarith
  · simpa using hx_netOut .srcA

end RoutingAndEquiv

end Papers.arxiv_2309_12031
