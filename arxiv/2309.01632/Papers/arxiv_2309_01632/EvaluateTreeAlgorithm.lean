module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01632.TarjanLCA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of Tarjan Offline LCA and Algorithm 5 (`evaluate_tree`)

This module proves functional correctness of `tarjanOfflineLCAAlg` and formalizes **Algorithm 5
(`alg:eval-tree`, `main.tex:825-833`)** (`evaluateTreeAlg`) with exact cycle flow and repaired
cycle length correctness (`main.tex:985-987`) and `BraunHeap` insertion step bounds.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace
open Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet

section TarjanOfflineLCACorrectness

private def tarjanRoot {n : ℕ} (st : TarjanState n) (x : Fin n) : Fin n :=
  ⟨st.uf.uf.rootD x.1,
    Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr
      (Nat.lt_of_lt_of_eq x.2 st.uf.size_eq.symm)) st.uf.size_eq⟩

private theorem tarjanDFS_spec {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (children : Fin n → List (Fin n)) (queries : Fin n → List (ℕ × Fin n))
    (qs : List (Fin n × Fin n))
    (hch_nd : ∀ u, (children u).Nodup)
    (hch : ∀ u v, v ∈ children u ↔ T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v)
    (hq : ∀ u idx w, (idx, w) ∈ queries u →
      ∃ h : idx < qs.length, qs[idx] = (u, w) ∨ qs[idx] = (w, u))
    (hq_symm : ∀ u idx w, (idx, w) ∈ queries u → (idx, u) ∈ queries w) :
    ∀ (fuel : ℕ) (u : Fin n) (st : TarjanState n),
      n - treeDepth hT r u ≤ fuel →
      UnionFind.ValidRank st.uf.uf →
      (∀ x : Fin n, inSubtree hT r u x → st.color x = false) →
      (∀ x : Fin n, inSubtree hT r u x → ∀ y : Fin n, st.uf.uf.Equiv x.1 y.1 → y = x) →
      (∀ x : Fin n, st.color x = true →
        st.ancestor (tarjanRoot st x) = treeLCA hT r u x) →
      let res := tarjanDFS children queries fuel u st
      UnionFind.ValidRank res.uf.uf ∧
      (∀ x : Fin n, inSubtree hT r u x → res.color x = true) ∧
      (∀ x : Fin n, ¬ inSubtree hT r u x → res.color x = st.color x) ∧
      (∀ x : Fin n, res.uf.uf.Equiv x.1 u.1 ↔ inSubtree hT r u x) ∧
      (∀ x : Fin n, ¬ inSubtree hT r u x → res.uf.uf.rootD x.1 = st.uf.uf.rootD x.1) ∧
      res.ancestor (tarjanRoot res u) = u ∧
      (∀ x : Fin n, st.color x = true →
        res.ancestor (tarjanRoot res x) = st.ancestor (tarjanRoot st x)) ∧
      (∀ idx, res.ans idx ≠ st.ans idx →
        ∃ v w, inSubtree hT r u v ∧ (idx, w) ∈ queries v) ∧
      (∀ v w idx, inSubtree hT r u v → (idx, w) ∈ queries v →
        (inSubtree hT r u w ∨ st.color w = true) →
        res.ans idx = treeLCA hT r v w)
  | 0, u, st, hfuel, _, _, _, _ => by
    have hlt := treeDepth_lt_card hT r u
    omega
  | fuel + 1, u, st, hfuel, hvr, hsub_false, hsub_iso, hpre_anc => by
    rw [tarjanDFS_succ]
    dsimp only
    let st0 : TarjanState n := { st with ancestor := fun x ↦ if x = u then u else st.ancestor x }
    have hu_root : st.uf.uf.rootD u.1 = u.1 := by
      have hsub := hsub_iso u (inSubtree_self hT r u)
      let hrt : Fin n := tarjanRoot st u
      have heq : st.uf.uf.Equiv u.1 hrt.1 := by
        simp only [hrt, tarjanRoot, Batteries.UnionFind.Equiv]
        exact Batteries.UnionFind.rootD_rootD.symm
      exact congrArg Fin.val (hsub hrt heq)
    have hpre_anc0 : ∀ x : Fin n, st.color x = true →
        st0.ancestor (tarjanRoot st x) = treeLCA hT r u x := by
      intro x hx
      have hne : tarjanRoot st x ≠ u := by
        intro heq
        have heqv : st.uf.uf.Equiv u.1 x.1 := by
          simp only [Batteries.UnionFind.Equiv]
          exact hu_root.trans (congrArg Fin.val heq).symm
        have hux := hsub_iso u (inSubtree_self hT r u) x heqv
        rw [hux] at hx
        have hfalse := hsub_false u (inSubtree_self hT r u)
        rw [hx] at hfalse
        exact absurd hfalse (by decide)
      simp only [st0, hne, ↓reduceIte]
      exact hpre_anc x hx
    have hst0_anc_u : st0.ancestor u = u := by simp [st0]
    have hloop : ∀ (todo done : List (Fin n)),
        todo.Nodup → done.Nodup → (∀ c, c ∈ todo → c ∉ done) →
        (∀ c ∈ done, c ∈ children u) →
        (∀ c ∈ todo, c ∈ children u) →
        ∀ (acc : TarjanState n),
          UnionFind.ValidRank acc.uf.uf →
          (∀ x : Fin n, acc.color x = true ↔
            st.color x = true ∨ ∃ c ∈ done, inSubtree hT r c x) →
          (∀ x : Fin n, acc.uf.uf.Equiv x.1 u.1 ↔
            x = u ∨ ∃ c ∈ done, inSubtree hT r c x) →
          (∀ x : Fin n, (¬ (x = u ∨ ∃ c ∈ done, inSubtree hT r c x)) →
            acc.uf.uf.rootD x.1 = st.uf.uf.rootD x.1) →
          acc.ancestor (tarjanRoot acc u) = u →
          (∀ x : Fin n, st.color x = true →
            acc.ancestor (tarjanRoot acc x) = treeLCA hT r u x) →
          (∀ idx, acc.ans idx ≠ st.ans idx →
            ∃ v w, inSubtree hT r u v ∧ v ≠ u ∧ (idx, w) ∈ queries v) →
          (∀ v w idx, (∃ c ∈ done, inSubtree hT r c v) → (idx, w) ∈ queries v →
            (st.color w = true ∨ ∃ c ∈ done, inSubtree hT r c w) →
            acc.ans idx = treeLCA hT r v w) →
          let res := todo.foldl (fun acc c ↦
            let acc' := tarjanDFS children queries fuel c acc
            tarjanUnionAndSetAncestor acc' u c) acc
          UnionFind.ValidRank res.uf.uf ∧
          (∀ x : Fin n, res.color x = true ↔
            st.color x = true ∨ ∃ c ∈ done ++ todo, inSubtree hT r c x) ∧
          (∀ x : Fin n, res.uf.uf.Equiv x.1 u.1 ↔
            x = u ∨ ∃ c ∈ done ++ todo, inSubtree hT r c x) ∧
          (∀ x : Fin n, (¬ (x = u ∨ ∃ c ∈ done ++ todo, inSubtree hT r c x)) →
            res.uf.uf.rootD x.1 = st.uf.uf.rootD x.1) ∧
          res.ancestor (tarjanRoot res u) = u ∧
          (∀ x : Fin n, st.color x = true →
            res.ancestor (tarjanRoot res x) = treeLCA hT r u x) ∧
          (∀ idx, res.ans idx ≠ st.ans idx →
            ∃ v w, inSubtree hT r u v ∧ v ≠ u ∧ (idx, w) ∈ queries v) ∧
          (∀ v w idx, (∃ c ∈ done ++ todo, inSubtree hT r c v) → (idx, w) ∈ queries v →
            (st.color w = true ∨ ∃ c ∈ done ++ todo, inSubtree hT r c w) →
            res.ans idx = treeLCA hT r v w) := by
      intro todo
      induction todo with
      | nil =>
        intro done _ _ _ _ _ acc hvr_a hcol_a heqv_a hrt_a hanc_u hanc_x hans_chg hans_val
        simp only [List.foldl_nil, List.append_nil]
        exact ⟨hvr_a, hcol_a, heqv_a, hrt_a, hanc_u, hanc_x, hans_chg, hans_val⟩
      | cons c todo ih =>
        intro done hnd_t hnd_d hdisj hdone htodo acc hvr_a hcol_a heqv_a hrt_a hanc_u hanc_x
          hans_chg hans_val
        simp only [List.foldl_cons]
        have hc_ch : c ∈ children u := htodo c List.mem_cons_self
        obtain ⟨huc, hdep_c⟩ := (hch u c).mp hc_ch
        have hc_not_done : c ∉ done := hdisj c List.mem_cons_self
        have hlt_c := treeDepth_lt_card hT r c
        have hc_fuel : n - treeDepth hT r c ≤ fuel := by omega
        have hc_sub_u : ∀ x : Fin n, inSubtree hT r c x → inSubtree hT r u x ∧ x ≠ u :=
          fun x hx ↦ inSubtree_child_disjoint_root hT huc hdep_c hx
        have hc_disj_done : ∀ x : Fin n, inSubtree hT r c x →
            ∀ c' ∈ done, ¬ inSubtree hT r c' x := by
          intro x hcx c' hc' hcx'
          have hne_c : c ≠ c' := by rintro rfl; exact hc_not_done hc'
          exact inSubtree_disjoint_of_ne_children hT hne_c ⟨huc, hdep_c⟩
            ((hch u c').mp (hdone c' hc')) hcx hcx'
        have hc_false : ∀ x : Fin n, inSubtree hT r c x → acc.color x = false := by
          intro x hcx
          rw [Bool.eq_false_iff]
          intro hxt
          rcases (hcol_a x).mp hxt with hst_x | ⟨c', hc', hcx'⟩
          · have hfalse := hsub_false x (hc_sub_u x hcx).1
            simp [hst_x] at hfalse
          · exact hc_disj_done x hcx c' hc' hcx'
        have hc_iso : ∀ x : Fin n, inSubtree hT r c x →
            ∀ y : Fin n, acc.uf.uf.Equiv x.1 y.1 → y = x := by
          intro x hcx y hxy
          have hx_not : ¬ (x = u ∨ ∃ c' ∈ done, inSubtree hT r c' x) := by
            rintro (rfl | ⟨c', hc', hcx'⟩)
            · exact (hc_sub_u x hcx).2 rfl
            · exact hc_disj_done x hcx c' hc' hcx'
          have hrt_x := hrt_a x hx_not
          have hy_not : ¬ (y = u ∨ ∃ c' ∈ done, inSubtree hT r c' y) := by
            intro hy_in
            exact ((heqv_a x).not.mpr hx_not) (hxy.trans ((heqv_a y).mpr hy_in))
          have hrt_y := hrt_a y hy_not
          have hst_eqv : st.uf.uf.Equiv x.1 y.1 := by
            simp only [Batteries.UnionFind.Equiv]
            exact hrt_x.symm.trans (Eq.trans hxy hrt_y)
          exact hsub_iso x (hc_sub_u x hcx).1 y hst_eqv
        have hc_anc : ∀ x : Fin n, acc.color x = true →
            acc.ancestor (tarjanRoot acc x) = treeLCA hT r c x := by
          intro x hx_col
          have hx_not_c : ¬ inSubtree hT r c x := fun hcx ↦ by
            have := hc_false x hcx; simp [hx_col] at this
          rcases (hcol_a x).mp hx_col with hst_x | ⟨c', hc', hcx'⟩
          · rw [hanc_x x hst_x]
            exact (treeLCA_child_eq_parent hT huc hdep_c hx_not_c).symm
          · have hxu : acc.uf.uf.Equiv x.1 u.1 := (heqv_a x).mpr (Or.inr ⟨c', hc', hcx'⟩)
            have hfin : tarjanRoot acc x = tarjanRoot acc u := by
              ext; exact hxu
            rw [hfin, hanc_u]
            have hux' : inSubtree hT r u x :=
              (inSubtree_child_disjoint_root hT ((hch u c').mp (hdone c' hc')).1
                ((hch u c').mp (hdone c' hc')).2 hcx').1
            rw [treeLCA_child_eq_parent hT huc hdep_c hx_not_c]
            exact (treeLCA_eq_of_inSubtree hT hux').symm
        have hrec := tarjanDFS_spec hT r children queries qs hch_nd hch hq hq_symm fuel c acc
          hc_fuel hvr_a hc_false hc_iso hc_anc
        set acc' := tarjanDFS children queries fuel c acc
        set acc'' := tarjanUnionAndSetAncestor acc' u c
        have hu_aux := tarjanUnionAndSetAncestor_aux acc' u c hrec.1
        have hnot_cu : ¬ inSubtree hT r c u := fun hcu ↦ (hc_sub_u u hcu).2 rfl
        have hrec_u_rt : acc'.uf.uf.rootD u.1 = acc.uf.uf.rootD u.1 :=
          hrec.2.2.2.2.1 u hnot_cu
        have hcol'' : ∀ x : Fin n, acc''.color x = true ↔
            st.color x = true ∨ ∃ c' ∈ c :: done, inSubtree hT r c' x := by
          intro x
          rw [hu_aux.2.2.2.2.2.2.1]
          by_cases hcx : inSubtree hT r c x
          · simp [hrec.2.1 x hcx, hcx]
          · rw [hrec.2.2.1 x hcx, hcol_a x]
            simp only [List.mem_cons]
            constructor
            · rintro (h | ⟨c', hc', hx'⟩)
              · exact Or.inl h
              · exact Or.inr ⟨c', Or.inr hc', hx'⟩
            · rintro (h | ⟨c', rfl | hc', hx'⟩)
              · exact Or.inl h
              · exact absurd hx' hcx
              · exact Or.inr ⟨c', hc', hx'⟩
        have heqv'' : ∀ x : Fin n, acc''.uf.uf.Equiv x.1 u.1 ↔
            x = u ∨ ∃ c' ∈ c :: done, inSubtree hT r c' x := by
          intro x
          rw [hu_aux.2.2.1 x, hrec.2.2.2.1 x]
          by_cases hcx : inSubtree hT r c x
          · simp [hcx]
          · have hrt_x : acc'.uf.uf.rootD x.1 = acc.uf.uf.rootD x.1 := hrec.2.2.2.2.1 x hcx
            have heqv_u : acc'.uf.uf.Equiv x.1 u.1 ↔ acc.uf.uf.Equiv x.1 u.1 := by
              simp only [Batteries.UnionFind.Equiv, hrt_x, hrec_u_rt]
            rw [heqv_u, heqv_a x]
            simp only [List.mem_cons]
            constructor
            · rintro ((rfl | ⟨c', hc', hx'⟩) | h)
              · exact Or.inl rfl
              · exact Or.inr ⟨c', Or.inr hc', hx'⟩
              · exact absurd h hcx
            · rintro (rfl | ⟨c', rfl | hc', hx'⟩)
              · exact Or.inl (Or.inl rfl)
              · exact absurd hx' hcx
              · exact Or.inl (Or.inr ⟨c', hc', hx'⟩)
        have hrt'' : ∀ x : Fin n, (¬ (x = u ∨ ∃ c' ∈ c :: done, inSubtree hT r c' x)) →
            acc''.uf.uf.rootD x.1 = st.uf.uf.rootD x.1 := by
          intro x hx_not
          have hnot_c : ¬ inSubtree hT r c x :=
            fun hcx ↦ hx_not (Or.inr ⟨c, List.mem_cons_self, hcx⟩)
          have hnot_done : ¬ (x = u ∨ ∃ c' ∈ done, inSubtree hT r c' x) := by
            rintro (rfl | ⟨c', hc', hcx'⟩)
            · exact hx_not (Or.inl rfl)
            · exact hx_not (Or.inr ⟨c', List.mem_cons_of_mem c hc', hcx'⟩)
          have hrt_x : acc'.uf.uf.rootD x.1 = acc.uf.uf.rootD x.1 := hrec.2.2.2.2.1 x hnot_c
          have hnot_eqv_u : ¬ acc'.uf.uf.Equiv x.1 u.1 := by
            intro hxu
            have : acc.uf.uf.Equiv x.1 u.1 := by
              simp only [Batteries.UnionFind.Equiv] at hxu ⊢
              exact hrt_x.symm.trans (hxu.trans hrec_u_rt)
            exact hnot_done ((heqv_a x).mp this)
          have hnot_eqv_c : ¬ acc'.uf.uf.Equiv x.1 c.1 :=
            fun hxc ↦ hnot_c ((hrec.2.2.2.1 x).mp hxc)
          exact (hu_aux.2.2.2.1 x.1 hnot_eqv_u hnot_eqv_c).trans (hrt_x.trans (hrt_a x hnot_done))
        have hanc_u'' : acc''.ancestor (tarjanRoot acc'' u) = u :=
          hu_aux.2.2.2.2.1 u Batteries.UnionFind.Equiv.rfl
        have hanc_x'' : ∀ x : Fin n, st.color x = true →
            acc''.ancestor (tarjanRoot acc'' x) = treeLCA hT r u x := by
          intro x hx_st
          have hx_not_u : ¬ inSubtree hT r u x := fun hux ↦ by
            have := hsub_false x hux; simp [hx_st] at this
          have hx_not_c : ¬ inSubtree hT r c x := fun hcx ↦ hx_not_u (hc_sub_u x hcx).1
          have hx_not_done : ¬ (x = u ∨ ∃ c' ∈ done, inSubtree hT r c' x) := by
            rintro (rfl | ⟨c', hc', hcx'⟩)
            · exact hx_not_u (inSubtree_self hT r x)
            · exact hx_not_u (inSubtree_child_disjoint_root hT ((hch u c').mp (hdone c' hc')).1
                ((hch u c').mp (hdone c' hc')).2 hcx').1
          have hrt_x : acc'.uf.uf.rootD x.1 = acc.uf.uf.rootD x.1 := hrec.2.2.2.2.1 x hx_not_c
          have hnot_eqv_u : ¬ acc'.uf.uf.Equiv x.1 u.1 := by
            intro hxu
            have : acc.uf.uf.Equiv x.1 u.1 := by
              simp only [Batteries.UnionFind.Equiv] at hxu ⊢
              exact hrt_x.symm.trans (hxu.trans hrec_u_rt)
            exact hx_not_done ((heqv_a x).mp this)
          have hnot_eqv_c : ¬ acc'.uf.uf.Equiv x.1 c.1 :=
            fun hxc ↦ hx_not_c ((hrec.2.2.2.1 x).mp hxc)
          have hx_acc : acc.color x = true := (hcol_a x).mpr (Or.inl hx_st)
          have hanc_eq := hu_aux.2.2.2.2.2.1 x hnot_eqv_u hnot_eqv_c
          change acc''.ancestor (tarjanRoot acc'' x) = acc'.ancestor (tarjanRoot acc' x) at hanc_eq
          rw [hanc_eq, hrec.2.2.2.2.2.2.1 x hx_acc]
          exact hanc_x x hx_st
        have hans_chg'' : ∀ idx, acc''.ans idx ≠ st.ans idx →
            ∃ v w, inSubtree hT r u v ∧ v ≠ u ∧ (idx, w) ∈ queries v := by
          intro idx hne
          rw [hu_aux.2.2.2.2.2.2.2] at hne
          by_cases heq : acc'.ans idx = acc.ans idx
          · rw [heq] at hne; exact hans_chg idx hne
          · obtain ⟨v, w, hcv, hqv⟩ := hrec.2.2.2.2.2.2.2.1 idx heq
            exact ⟨v, w, (hc_sub_u v hcv).1, (hc_sub_u v hcv).2, hqv⟩
        have hans_val'' : ∀ v w idx, (∃ c' ∈ c :: done, inSubtree hT r c' v) →
            (idx, w) ∈ queries v →
            (st.color w = true ∨ ∃ c' ∈ c :: done, inSubtree hT r c' w) →
            acc''.ans idx = treeLCA hT r v w := by
          intro v w idx hv_ex hqv hw_ex
          rw [hu_aux.2.2.2.2.2.2.2]
          rcases hv_ex with ⟨c₁, hc₁, hv₁⟩
          rw [List.mem_cons] at hc₁
          rcases hc₁ with rfl | hc₁
          · have hw_cond : inSubtree hT r c₁ w ∨ acc.color w = true := by
              rcases hw_ex with hw_st | ⟨c₂, hc₂, hw₂⟩
              · exact Or.inr ((hcol_a w).mpr (Or.inl hw_st))
              · rw [List.mem_cons] at hc₂
                rcases hc₂ with rfl | hc₂
                · exact Or.inl hw₂
                · exact Or.inr ((hcol_a w).mpr (Or.inr ⟨c₂, hc₂, hw₂⟩))
            exact hrec.2.2.2.2.2.2.2.2 v w idx hv₁ hqv hw_cond
          · rcases hw_ex with hw_st | ⟨c₂, hc₂, hw₂⟩
            · have hv_not_c : ¬ inSubtree hT r c v := fun h ↦ hc_disj_done v h c₁ hc₁ hv₁
              have hw_not_c : ¬ inSubtree hT r c w := fun hcw ↦ by
                have := hsub_false w (hc_sub_u w hcw).1; simp [hw_st] at this
              have heq_ans : acc'.ans idx = acc.ans idx := by
                by_contra hne_a
                obtain ⟨v', w', hcv', hqv'⟩ := hrec.2.2.2.2.2.2.2.1 idx hne_a
                obtain ⟨hlt1, hqs1⟩ := hq v idx w hqv
                obtain ⟨hlt2, hqs2⟩ := hq v' idx w' hqv'
                rcases hqs1 with h1 | h1 <;> rcases hqs2 with h2 | h2 <;>
                  rw [h1] at h2 <;> cases h2
                · exact hv_not_c hcv'
                · exact hw_not_c hcv'
                · exact hw_not_c hcv'
                · exact hv_not_c hcv'
              rw [heq_ans]
              exact hans_val v w idx ⟨c₁, hc₁, hv₁⟩ hqv (Or.inl hw_st)
            · rw [List.mem_cons] at hc₂
              rcases hc₂ with rfl | hc₂
              · have hv_acc : acc.color v = true :=
                  (hcol_a v).mpr (Or.inr ⟨c₁, hc₁, hv₁⟩)
                rw [treeLCA_symm]
                exact hrec.2.2.2.2.2.2.2.2 w v idx hw₂ (hq_symm v idx w hqv) (Or.inr hv_acc)
              · have hv_not_c : ¬ inSubtree hT r c v := fun h ↦ hc_disj_done v h c₁ hc₁ hv₁
                have hw_not_c : ¬ inSubtree hT r c w := fun h ↦ hc_disj_done w h c₂ hc₂ hw₂
                have heq_ans : acc'.ans idx = acc.ans idx := by
                  by_contra hne_a
                  obtain ⟨v', w', hcv', hqv'⟩ := hrec.2.2.2.2.2.2.2.1 idx hne_a
                  obtain ⟨hlt1, hqs1⟩ := hq v idx w hqv
                  obtain ⟨hlt2, hqs2⟩ := hq v' idx w' hqv'
                  rcases hqs1 with h1 | h1 <;> rcases hqs2 with h2 | h2 <;>
                    rw [h1] at h2 <;> cases h2
                  · exact hv_not_c hcv'
                  · exact hw_not_c hcv'
                  · exact hw_not_c hcv'
                  · exact hv_not_c hcv'
                rw [heq_ans]
                exact hans_val v w idx ⟨c₁, hc₁, hv₁⟩ hqv (Or.inr ⟨c₂, hc₂, hw₂⟩)
        have hih := ih (c :: done) (List.nodup_cons.mp hnd_t).2
          (List.nodup_cons.mpr ⟨hc_not_done, hnd_d⟩)
          (fun x hx hmem ↦ by
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact (List.nodup_cons.mp hnd_t).1 hx
            · exact hdisj x (List.mem_cons_of_mem c hx) hmem)
          (fun x hx ↦ by
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hc_ch
            · exact hdone x hx)
          (fun x hx ↦ htodo x (List.mem_cons_of_mem c hx))
          acc'' hu_aux.1 hcol'' heqv'' hrt'' hanc_u'' hanc_x'' hans_chg'' hans_val''
        have hmem_eq : ∀ c' : Fin n, c' ∈ (c :: done) ++ todo ↔ c' ∈ done ++ c :: todo := by
          intro c'
          simp only [List.mem_append, List.mem_cons]
          exact ⟨fun h ↦ by
              rcases h with (rfl | h) | h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inr h),
            fun h ↦ by
              rcases h with h | rfl | h
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr h⟩
        refine ⟨hih.1, ?_, ?_, ?_, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, ?_⟩
        · intro x; rw [hih.2.1 x]
          exact or_congr_right ⟨fun ⟨c', hc', hcx'⟩ ↦ ⟨c', (hmem_eq c').mp hc', hcx'⟩,
            fun ⟨c', hc', hcx'⟩ ↦ ⟨c', (hmem_eq c').mpr hc', hcx'⟩⟩
        · intro x; rw [hih.2.2.1 x]
          exact or_congr_right ⟨fun ⟨c', hc', hcx'⟩ ↦ ⟨c', (hmem_eq c').mp hc', hcx'⟩,
            fun ⟨c', hc', hcx'⟩ ↦ ⟨c', (hmem_eq c').mpr hc', hcx'⟩⟩
        · intro x hx
          have hx' : ¬ (x = u ∨ ∃ c' ∈ (c :: done) ++ todo, inSubtree hT r c' x) := by
            rintro (rfl | ⟨c', hc', hcx'⟩)
            · exact hx (Or.inl rfl)
            · exact hx (Or.inr ⟨c', (hmem_eq c').mp hc', hcx'⟩)
          exact hih.2.2.2.1 x hx'
        · intro v w idx ⟨c₁, hc₁, hv₁⟩ hqv hw
          have hw' : st.color w = true ∨ ∃ c' ∈ (c :: done) ++ todo, inSubtree hT r c' w := by
            rcases hw with hw_st | ⟨c₂, hc₂, hw₂⟩
            · exact Or.inl hw_st
            · exact Or.inr ⟨c₂, (hmem_eq c₂).mpr hc₂, hw₂⟩
          exact hih.2.2.2.2.2.2.2 v w idx ⟨c₁, (hmem_eq c₁).mpr hc₁, hv₁⟩ hqv hw'
    have hch_res := hloop (children u) [] (hch_nd u) List.nodup_nil (fun _ _ ↦ List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h) st0 hvr
      (fun x ↦ by simp [st0])
      (fun x ↦ by
        simp only [st0, List.not_mem_nil, false_and, exists_false, or_false]
        constructor
        · intro hxu; exact (hsub_iso u (inSubtree_self hT r u) x hxu.symm)
        · rintro rfl; exact Batteries.UnionFind.Equiv.rfl)
      (fun _ _ ↦ rfl)
      (by
        have hfin : tarjanRoot st0 u = u := by
          ext; exact hu_root
        rw [hfin]
        exact hst0_anc_u)
      hpre_anc0
      (fun _ h ↦ absurd rfl h)
      (fun _ _ _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil)
    set st1 := (children u).foldl (fun acc c ↦
      let acc' := tarjanDFS children queries fuel c acc
      tarjanUnionAndSetAncestor acc' u c) st0
    let st2 : TarjanState n :=
      { st1 with
        color := fun x ↦ if x = u then true else st1.color x
        steps := st1.steps + 1 }
    have hst2_col : ∀ x : Fin n, st2.color x = true ↔
        st.color x = true ∨ inSubtree hT r u x := by
      intro x
      simp only [st2]
      by_cases hxu : x = u
      · subst hxu; simp [inSubtree_self hT r x]
      · simp only [hxu, ↓reduceIte]
        rw [hch_res.2.1 x, List.nil_append, inSubtree_iff_eq_or_exists_child hT]
        simp only [hxu, false_or]
        constructor
        · rintro (h | ⟨c, hc, hcx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨c, (hch u c).mp hc, hcx⟩
        · rintro (h | ⟨c, hc, hcx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨c, (hch u c).mpr hc, hcx⟩
    have hst2_eqv : ∀ x : Fin n, st2.uf.uf.Equiv x.1 u.1 ↔ inSubtree hT r u x := by
      intro x
      change st1.uf.uf.Equiv x.1 u.1 ↔ inSubtree hT r u x
      rw [hch_res.2.2.1 x, List.nil_append, inSubtree_iff_eq_or_exists_child hT]
      constructor
      · rintro (rfl | ⟨c, hc, hcx⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨c, (hch u c).mp hc, hcx⟩
      · rintro (rfl | ⟨c, hc, hcx⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨c, (hch u c).mpr hc, hcx⟩
    -- Query loop at `u`:
    have hq_loop : ∀ (qs_u : List (ℕ × Fin n)) (acc : TarjanState n),
        (∀ q ∈ qs_u, q ∈ queries u) →
        UnionFind.ValidRank acc.uf.uf →
        acc.color = st2.color →
        acc.ancestor = st2.ancestor →
        (∀ x : Fin n, acc.uf.uf.rootD x.1 = st2.uf.uf.rootD x.1) →
        (∀ idx, acc.ans idx ≠ st.ans idx →
          ∃ v w, inSubtree hT r u v ∧ (idx, w) ∈ queries v) →
        (∀ v w idx, inSubtree hT r u v → v ≠ u → (idx, w) ∈ queries v →
          (inSubtree hT r u w ∨ st.color w = true) → w ≠ u →
          acc.ans idx = treeLCA hT r v w) →
        let res := qs_u.foldl (fun acc q ↦
          if acc.color q.2 then
            let res := tarjanFind acc q.2
            { res.1 with
              ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
              steps := res.1.steps + 1 }
          else
            { acc with steps := acc.steps + 1 }) acc
        UnionFind.ValidRank res.uf.uf ∧
        res.color = st2.color ∧
        res.ancestor = st2.ancestor ∧
        (∀ x : Fin n, res.uf.uf.rootD x.1 = st2.uf.uf.rootD x.1) ∧
        (∀ idx, res.ans idx ≠ st.ans idx →
          ∃ v w, inSubtree hT r u v ∧ (idx, w) ∈ queries v) ∧
        (∀ v w idx, inSubtree hT r u v → v ≠ u → (idx, w) ∈ queries v →
          (inSubtree hT r u w ∨ st.color w = true) → w ≠ u →
          res.ans idx = treeLCA hT r v w) ∧
        (∀ j, res.ans j ≠ acc.ans j → ∃ q ∈ qs_u, q.1 = j) ∧
        (∀ q ∈ qs_u, st2.color q.2 = true → res.ans q.1 = treeLCA hT r u q.2) := by
      intro qs_u
      induction qs_u with
      | nil =>
        intro acc _ hvr_a hcol_a hanc_a hrt_a hans_chg hans_sub
        exact ⟨hvr_a, hcol_a, hanc_a, hrt_a, hans_chg, hans_sub,
          fun _ h ↦ absurd rfl h, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons q qs_u ih =>
        intro acc hqs_mem hvr_a hcol_a hanc_a hrt_a hans_chg hans_sub
        rcases q with ⟨idx, w⟩
        simp only [List.foldl_cons]
        have hq_u : (idx, w) ∈ queries u := hqs_mem (idx, w) List.mem_cons_self
        have hcompute_anc : acc.color w = true →
            acc.ancestor (tarjanRoot acc w) = treeLCA hT r u w := by
          intro hcol_w
          rw [hcol_a, hst2_col w] at hcol_w
          rcases hcol_w with hst_w | huw
          · have hfin : tarjanRoot acc w = tarjanRoot st1 w := by
              ext; exact hrt_a w
            rw [hanc_a, show st2.ancestor = st1.ancestor from rfl, hfin]
            exact hch_res.2.2.2.2.2.1 w hst_w
          · have hweqv : st1.uf.uf.Equiv w.1 u.1 := hst2_eqv w |>.mpr huw
            have hfin : tarjanRoot acc w = tarjanRoot st1 u := by
              ext; exact (hrt_a w).trans hweqv
            rw [hanc_a, show st2.ancestor = st1.ancestor from rfl, hfin, hch_res.2.2.2.2.1]
            exact (treeLCA_eq_of_inSubtree hT huw).symm
        by_cases hcol_w : acc.color w = true
        · simp only [hcol_w, ↓reduceIte]
          set fr := tarjanFind acc w
          set acc' : TarjanState n :=
            { fr.1 with
              ans := fun j ↦ if j = idx then fr.1.ancestor fr.2 else fr.1.ans j
              steps := fr.1.steps + 1 }
          have hvr_f : UnionFind.ValidRank acc'.uf.uf := tarjanFind_validRank acc w hvr_a
          have hrt_f : ∀ x : Fin n, acc'.uf.uf.rootD x.1 = st2.uf.uf.rootD x.1 := fun x ↦
            (tarjanFind_rootD acc w x.1).trans (hrt_a x)
          have hchg_f : ∀ j, acc'.ans j ≠ st.ans j →
              ∃ v' w', inSubtree hT r u v' ∧ (j, w') ∈ queries v' := by
            intro j hj
            dsimp only [acc'] at hj
            split_ifs at hj with hj_eq
            · subst hj_eq; exact ⟨u, w, inSubtree_self hT r u, hq_u⟩
            · exact hans_chg j hj
          have hsub_f : ∀ v' w' j, inSubtree hT r u v' → v' ≠ u → (j, w') ∈ queries v' →
              (inSubtree hT r u w' ∨ st.color w' = true) → w' ≠ u →
              acc'.ans j = treeLCA hT r v' w' := by
            intro v' w' j hv' hvu' hqv' hw' hwu'
            dsimp only [acc']
            split_ifs with hj_eq
            · subst j
              obtain ⟨_, hqs1⟩ := hq u idx w hq_u
              obtain ⟨_, hqs2⟩ := hq v' idx w' hqv'
              rcases hqs1 with h1 | h1 <;> rcases hqs2 with h2 | h2 <;>
                rw [h1] at h2 <;> cases h2
              · exact absurd rfl hvu'
              · exact absurd rfl hwu'
              · exact absurd rfl hwu'
              · exact absurd rfl hvu'
            · exact hans_sub v' w' j hv' hvu' hqv' hw' hwu'
          have hacc'_idx : acc'.ans idx = treeLCA hT r u w := by
            dsimp only [acc', fr]
            simp only [↓reduceIte]
            have hfr2 : (tarjanFind acc w).2 = tarjanRoot acc w := by
              ext; exact tarjanFind_snd_val acc w
            rw [show (tarjanFind acc w).1.ancestor = acc.ancestor from rfl, hfr2]
            exact hcompute_anc hcol_w
          have hih := ih acc' (fun q' hq' ↦ hqs_mem q' (List.mem_cons_of_mem _ hq'))
            hvr_f hcol_a hanc_a hrt_f hchg_f hsub_f
          refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
            fun j hj ↦ ?_, fun q' hq' hcol_q' ↦ ?_⟩
          · by_cases hj_idx : j = idx
            · subst hj_idx; exact ⟨(j, w), List.mem_cons_self, rfl⟩
            · have hne'' : (qs_u.foldl (fun acc q ↦
                  if acc.color q.2 then
                    let res := tarjanFind acc q.2
                    { res.1 with
                      ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
                      steps := res.1.steps + 1 }
                  else
                    { acc with steps := acc.steps + 1 }) acc').ans j ≠ acc'.ans j := by
                intro heq
                apply hj
                rw [heq]
                dsimp only [acc']
                simp only [hj_idx, ↓reduceIte]
                rfl
              obtain ⟨q', hq', hq1⟩ := hih.2.2.2.2.2.2.1 j hne''
              exact ⟨q', List.mem_cons_of_mem _ hq', hq1⟩
          · rw [List.mem_cons] at hq'
            rcases hq' with rfl | hq'
            · by_cases heq : (qs_u.foldl (fun acc q ↦
                  if acc.color q.2 then
                    let res := tarjanFind acc q.2
                    { res.1 with
                      ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
                      steps := res.1.steps + 1 }
                  else
                    { acc with steps := acc.steps + 1 }) acc').ans idx = acc'.ans idx
              · exact heq.trans hacc'_idx
              · obtain ⟨⟨idx', w'⟩, hmem', hidx'⟩ := hih.2.2.2.2.2.2.1 idx heq
                dsimp only at hidx'
                subst hidx'
                have hw'_u : (idx', w') ∈ queries u :=
                  hqs_mem (idx', w') (List.mem_cons_of_mem _ hmem')
                obtain ⟨_, hqs1⟩ := hq u idx' w hq_u
                obtain ⟨_, hqs2⟩ := hq u idx' w' hw'_u
                have hw_eq : w' = w := by
                  rcases hqs1 with h1 | h1 <;> rcases hqs2 with h2 | h2
                  · rw [h1] at h2; exact (Prod.mk.inj h2).2.symm
                  · rw [h1] at h2; cases h2; rfl
                  · rw [h1] at h2; cases h2; rfl
                  · rw [h1] at h2; exact (Prod.mk.inj h2).1.symm
                rw [hih.2.2.2.2.2.2.2 (idx', w') hmem' (hw_eq ▸ hcol_q'), hw_eq]
            · exact hih.2.2.2.2.2.2.2 q' hq' hcol_q'
        · have hcol_wF : acc.color w = false := Bool.eq_false_iff.mpr hcol_w
          simp only [hcol_wF, Bool.false_eq_true, ↓reduceIte]
          have hih := ih { acc with steps := acc.steps + 1 }
            (fun q' hq' ↦ hqs_mem q' (List.mem_cons_of_mem _ hq'))
            hvr_a hcol_a hanc_a hrt_a hans_chg hans_sub
          refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, ?_, ?_⟩
          · intro j hj
            obtain ⟨q', hq', hq1⟩ := hih.2.2.2.2.2.2.1 j hj
            exact ⟨q', List.mem_cons_of_mem _ hq', hq1⟩
          · intro q' hq' hcol_q'
            rw [List.mem_cons] at hq'
            rcases hq' with rfl | hq'
            · exact absurd (hcol_a ▸ hcol_q') hcol_w
            · exact hih.2.2.2.2.2.2.2 q' hq' hcol_q'
    have hq_res := hq_loop (queries u) st2 (fun _ h ↦ h) hch_res.1 rfl rfl (fun _ ↦ rfl)
      (fun idx hne ↦ by
        obtain ⟨v, w, hv, _, hqv⟩ := hch_res.2.2.2.2.2.2.1 idx hne
        exact ⟨v, w, hv, hqv⟩)
      (fun v w idx hv hvu hqv hw hwu ↦ by
        have hv_ch : ∃ c ∈ children u, inSubtree hT r c v := by
          rcases (inSubtree_iff_eq_or_exists_child hT).mp hv with rfl | ⟨c, hc, hcv⟩
          · exact absurd rfl hvu
          · exact ⟨c, (hch u c).mpr hc, hcv⟩
        have hw_cond : st.color w = true ∨ ∃ c ∈ children u, inSubtree hT r c w := by
          rcases hw with hw_u | hw_st
          · rcases (inSubtree_iff_eq_or_exists_child hT).mp hw_u with rfl | ⟨c, hc, hcw⟩
            · exact absurd rfl hwu
            · exact Or.inr ⟨c, (hch u c).mpr hc, hcw⟩
          · exact Or.inl hw_st
        simpa [List.nil_append] using hch_res.2.2.2.2.2.2.2 v w idx
          (by simpa [List.nil_append] using hv_ch) hqv
          (by simpa [List.nil_append] using hw_cond))
    set st3 := (queries u).foldl (fun acc q ↦
      if acc.color q.2 then
        let res := tarjanFind acc q.2
        { res.1 with
          ans := fun idx ↦ if idx = q.1 then res.1.ancestor res.2 else res.1.ans idx
          steps := res.1.steps + 1 }
      else
        { acc with steps := acc.steps + 1 }) st2
    refine ⟨hq_res.1, ?_, ?_, ?_, ?_, ?_, ?_, hq_res.2.2.2.2.1, ?_⟩
    · intro x hux
      rw [hq_res.2.1, hst2_col x]
      exact Or.inr hux
    · intro x hx_not
      cases hstx : st.color x
      · rw [Bool.eq_false_iff, hq_res.2.1]
        intro hxt
        rcases (hst2_col x).mp hxt with h | h
        · simp [hstx] at h
        · exact hx_not h
      · rw [hq_res.2.1, hst2_col x]
        exact Or.inl hstx
    · intro x
      simpa [Batteries.UnionFind.Equiv, hq_res.2.2.2.1 x, hq_res.2.2.2.1 u] using hst2_eqv x
    · intro x hx_not
      rw [hq_res.2.2.2.1 x]
      refine hch_res.2.2.2.1 x ?_
      rw [List.nil_append]
      rintro (rfl | ⟨c, hc, hcx⟩)
      · exact hx_not (inSubtree_self hT r x)
      · exact hx_not (inSubtree_child_disjoint_root hT ((hch u c).mp hc).1
          ((hch u c).mp hc).2 hcx).1
    · have hfin : tarjanRoot st3 u = tarjanRoot st1 u := by
        ext; exact hq_res.2.2.2.1 u
      change st3.ancestor (tarjanRoot st3 u) = u
      rw [hq_res.2.2.1, show st2.ancestor = st1.ancestor from rfl, hfin]
      exact hch_res.2.2.2.2.1
    · intro x hx_st
      have hfin : tarjanRoot st3 x = tarjanRoot st1 x := by
        ext; exact hq_res.2.2.2.1 x
      change st3.ancestor (tarjanRoot st3 x) = st.ancestor (tarjanRoot st x)
      rw [hq_res.2.2.1, show st2.ancestor = st1.ancestor from rfl, hfin,
        hch_res.2.2.2.2.2.1 x hx_st]
      exact (hpre_anc x hx_st).symm
    · intro v w idx hv hqv hw
      by_cases hvu : v = u
      · subst hvu
        have hw_st2 : st2.color w = true := (hst2_col w).mpr hw.symm
        exact hq_res.2.2.2.2.2.2.2 (idx, w) hqv hw_st2
      · by_cases hwu : w = u
        · subst hwu
          have hv_st2 : st2.color v = true := (hst2_col v).mpr (Or.inr hv)
          rw [treeLCA_symm]
          exact hq_res.2.2.2.2.2.2.2 (idx, v) (hq_symm v idx w hqv) hv_st2
        · exact hq_res.2.2.2.2.2.1 v w idx hv hvu hqv hw hwu

/-- Exact functional correctness of `tarjanOfflineLCAAlg` (`alg:eval-tree`, `main.tex:826, 988`):
for any rooted spanning tree `T` with BFS `parent` pointers and any list of queries `(u, v)`,
every query index `i < qs.length` evaluates to `treeLCA hT r qs[i].1 qs[i].2`. -/
theorem tarjanOfflineLCAAlg_spec {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (parent : Fin n → Fin n) (r : Fin n)
    (hparent : ∀ v ≠ r, T.Adj (parent v) v ∧ treeDepth hT r (parent v) + 1 = treeDepth hT r v)
    (qs : List (Fin n × Fin n)) (i : ℕ) (hi : i < qs.length) :
    (tarjanOfflineLCAAlg n parent r qs).val i = treeLCA hT r qs[i].1 qs[i].2 := by
  rw [tarjanOfflineLCAAlg_def]
  dsimp only
  set chRes := buildChildren n parent r
  set qRes := buildQueryAdj qs
  set initSt : TarjanState n :=
    { uf := UnionFind.init n
      ancestor := id
      color := fun _ ↦ false
      ans := fun _ ↦ r
      steps := chRes.steps + qRes.steps }
  have hch_nd : ∀ u, (chRes.val u).Nodup := fun u ↦ buildChildren_nodup n parent r u
  have hch : ∀ u v, v ∈ chRes.val u ↔ T.Adj u v ∧ treeDepth hT r u + 1 = treeDepth hT r v :=
    fun u v ↦ mem_buildChildren_iff_adj hT parent r hparent u v
  have hq : ∀ u idx w, (idx, w) ∈ qRes.val u →
      ∃ h : idx < qs.length, qs[idx] = (u, w) ∨ qs[idx] = (w, u) :=
    fun u idx w hmem ↦ (mem_buildQueryAdj_iff qs u w idx).mp hmem
  have hq_symm : ∀ u idx w, (idx, w) ∈ qRes.val u → (idx, u) ∈ qRes.val w := by
    intro u idx w hmem
    obtain ⟨hlt, hor⟩ := hq u idx w hmem
    rw [mem_buildQueryAdj_iff]
    exact ⟨hlt, hor.symm⟩
  have hdfs := tarjanDFS_spec hT r chRes.val qRes.val qs hch_nd hch hq hq_symm n r initSt
    (by simp [treeDepth_self]) (UnionFind.ValidRank.ofSize n) (fun _ _ ↦ rfl)
    (fun x _ y hxy ↦ by
      have hrep := UnionFind.rep_init n
      have hrel := (hrep.rel_iff_equiv x y).mpr hxy
      exact (by simpa [Partition.discrete] using hrel : x = y).symm)
    (fun x hx ↦ by simp [initSt] at hx)
  have hr_u : inSubtree hT r r qs[i].1 := SimpleGraph.Walk.start_mem_support _
  have hr_v : inSubtree hT r r qs[i].2 := SimpleGraph.Walk.start_mem_support _
  have hq_mem : (i, qs[i].2) ∈ qRes.val qs[i].1 :=
    (mem_buildQueryAdj_iff qs qs[i].1 qs[i].2 i).mpr ⟨hi, Or.inl rfl⟩
  exact hdfs.2.2.2.2.2.2.2.2 qs[i].1 qs[i].2 i hr_u hq_mem (Or.inl hr_v)

end TarjanOfflineLCACorrectness

section Algorithm5EvaluateTree

/-- Priority-queue candidate record `(score, u, v, cycle_flow, cycle_length, parent, depth)`
pushed by **Algorithm 5 (`evaluate_tree`, `main.tex:825-833`)**. -/
structure CandidateEntry (n s : ℕ) where
  /-- Normalized cycle flow priority score. -/
  score : ℝ
  /-- First endpoint of the defining non-tree edge. -/
  u : Fin n
  /-- Second endpoint of the defining non-tree edge. -/
  v : Fin n
  /-- Total flow `P[u] - P[v] + F(u, v)` along the induced fundamental cycle. -/
  flow : Fin s → ℝ
  /-- Cycle length `d[u] + d[v] - 2 * d[lca(u, v)] + 1` (`main.tex:987`). -/
  length : ℕ
  /-- Spanning-tree parent pointers `p` passed to `cycle(p, u, v)` (`main.tex:759, 780, 831`). -/
  parent : Fin n → Fin n
  /-- Spanning-tree vertex depths `d` used to reconstruct `cycle(p, u, v)`. -/
  depth : Fin n → ℕ

/-- Max-heap comparator on `CandidateEntry` ordering by descending `score`. -/
@[expose] noncomputable def candidateGe {n s : ℕ} (a b : CandidateEntry n s) : Bool := by
  classical
  exact decide (b.score ≤ a.score)

theorem candidateGe_total {n s : ℕ} (a b : CandidateEntry n s) :
    candidateGe a b = true ∨ candidateGe b a = true := by
  classical
  simp only [candidateGe, decide_eq_true_eq]
  exact le_total b.score a.score

theorem candidateGe_trans {n s : ℕ} (a b c : CandidateEntry n s) :
    candidateGe a b = true → candidateGe b c = true → candidateGe a c = true := by
  classical
  simp only [candidateGe, decide_eq_true_eq]
  exact fun hab hbc ↦ hbc.trans hab

theorem candidateGe_refl {n s : ℕ} (a : CandidateEntry n s) :
    candidateGe a a = true := by
  classical
  change decide (a.score ≤ a.score) = true
  simp

theorem candidateGe_iff {n s : ℕ} (a b : CandidateEntry n s) :
    candidateGe a b = true ↔ b.score ≤ a.score := by
  classical
  simp [candidateGe]

/-- Executable **Algorithm 5 (`evaluate_tree`, `main.tex:825-833`)**: computes all offline LCAs via
`tarjanOfflineLCAAlg`, evaluates each non-tree edge's cycle flow `P[u] - P[v] + F(u, v)` and
repaired cycle length `d[u] + d[v] - 2 * d[lca(u, v)] + 1` (`main.tex:987`), and pushes each
candidate onto the `BraunHeap`. -/
@[expose] noncomputable def evaluateTreeAlg {n s : ℕ} {W : Type}
    (heap : BraunHeap (CandidateEntry n s))
    (parent : Fin n → Fin n) (depth : Fin n → ℕ) (pot : Fin n → Fin s → ℝ)
    (flowFn : Fin n → Fin n → Fin s → ℝ)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (r : Fin n)
    (otherEdges : List (WeightedEdge n W)) :
    Costed (BraunHeap (CandidateEntry n s)) :=
  let lcaRes := tarjanOfflineLCAAlg n parent r (otherEdges.map fun e ↦ (e.u, e.v))
  let init : Costed (BraunHeap (CandidateEntry n s)) × ℕ := (⟨heap, lcaRes.steps⟩, 0)
  (otherEdges.foldl (fun (acc, idx) e ↦
    let f : Fin s → ℝ := fun i ↦ pot e.u i - pot e.v i + flowFn e.u e.v i
    let l : ℕ := depth e.u + depth e.v - 2 * depth (lcaRes.val idx) + 1
    let cand : CandidateEntry n s :=
      { score := scoreFn f l, u := e.u, v := e.v, flow := f, length := l,
        parent := parent, depth := depth }
    let ins := BraunHeap.insertCosted candidateGe cand acc.val
    (⟨ins.val, acc.steps + ins.steps + 1⟩, idx + 1)) init).1

/-- Worst-case `O((n + m) log n + m log(|h| + m))` step bound for **Algorithm 5
(`evaluateTreeAlg`)**. -/
theorem evaluateTreeAlg_steps_le {n s : ℕ} {W : Type} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (heap : BraunHeap (CandidateEntry n s)) (hb : heap.IsBraun)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ) (pot : Fin n → Fin s → ℝ)
    (flowFn : Fin n → Fin n → Fin s → ℝ)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (r : Fin n)
    (hparent : ∀ v ≠ r, T.Adj (parent v) v ∧ treeDepth hT r (parent v) + 1 = treeDepth hT r v)
    (otherEdges : List (WeightedEdge n W)) :
    (evaluateTreeAlg heap parent depth pot flowFn scoreFn r otherEdges).steps ≤
      n + otherEdges.length + n * (3 * Nat.log 2 n + 5) +
        2 * otherEdges.length * (Nat.log 2 n + 2) +
        otherEdges.length * (Nat.log 2 (heap.size + otherEdges.length + 1) + 3) := by
  unfold evaluateTreeAlg
  dsimp only
  set lcaRes := tarjanOfflineLCAAlg n parent r (otherEdges.map fun e ↦ (e.u, e.v))
  have hlca_steps : lcaRes.steps ≤
      n + otherEdges.length + n * (3 * Nat.log 2 n + 5) +
        2 * otherEdges.length * (Nat.log 2 n + 2) := by
    simpa [lcaRes, List.length_map] using
      tarjanOfflineLCAAlg_steps_le hT parent r hparent (otherEdges.map fun e ↦ (e.u, e.v))
  have hfold : ∀ (es : List (WeightedEdge n W))
      (acc : Costed (BraunHeap (CandidateEntry n s))) (idx : ℕ),
      acc.val.IsBraun →
      let res := (es.foldl (fun (acc, idx) e ↦
        let f : Fin s → ℝ := fun i ↦ pot e.u i - pot e.v i + flowFn e.u e.v i
        let l : ℕ := depth e.u + depth e.v - 2 * depth (lcaRes.val idx) + 1
        let cand : CandidateEntry n s :=
          { score := scoreFn f l, u := e.u, v := e.v, flow := f, length := l,
            parent := parent, depth := depth }
        let ins := BraunHeap.insertCosted candidateGe cand acc.val
        (⟨ins.val, acc.steps + ins.steps + 1⟩, idx + 1)) (acc, idx)).1
      res.val.IsBraun ∧ res.val.size = acc.val.size + es.length ∧
      res.steps ≤ acc.steps + es.length * (Nat.log 2 (acc.val.size + es.length + 1) + 3) := by
    intro es
    induction es with
    | nil =>
      intro acc idx hb_a
      exact ⟨hb_a, by simp, by simp⟩
    | cons e es ih =>
      intro acc idx hb_a
      simp only [List.foldl_cons, List.length_cons]
      let f : Fin s → ℝ := fun i ↦ pot e.u i - pot e.v i + flowFn e.u e.v i
      let l : ℕ := depth e.u + depth e.v - 2 * depth (lcaRes.val idx) + 1
      let cand : CandidateEntry n s :=
        { score := scoreFn f l, u := e.u, v := e.v, flow := f, length := l,
          parent := parent, depth := depth }
      let ins := BraunHeap.insertCosted candidateGe cand acc.val
      have hb_ins : ins.val.IsBraun := BraunHeap.insertCosted_isBraun candidateGe cand hb_a
      have hsz_ins : ins.val.size = acc.val.size + 1 :=
        BraunHeap.insertCosted_size candidateGe cand acc.val
      have hst_ins : ins.steps ≤ Nat.log 2 (acc.val.size + 1) + 2 :=
        BraunHeap.insertCosted_steps_le candidateGe cand hb_a
      have hlog_mono : Nat.log 2 (acc.val.size + 1) ≤
          Nat.log 2 (acc.val.size + (es.length + 1) + 1) :=
        Nat.log_mono_right (by omega)
      have hih := ih ⟨ins.val, acc.steps + ins.steps + 1⟩ (idx + 1) hb_ins
      refine ⟨hih.1, ?_, ?_⟩
      · rw [hih.2.1, hsz_ins]; omega
      · have hsz_eq : ins.val.size + es.length + 1 = acc.val.size + (es.length + 1) + 1 := by
          omega
        rw [hsz_eq] at hih
        have hstep := hih.2.2
        dsimp only at hstep
        have h1 : ins.steps + 1 ≤ Nat.log 2 (acc.val.size + (es.length + 1) + 1) + 3 := by omega
        calc _
            ≤ (acc.steps + ins.steps + 1) +
                es.length * (Nat.log 2 (acc.val.size + (es.length + 1) + 1) + 3) := hstep
          _ ≤ acc.steps + (Nat.log 2 (acc.val.size + (es.length + 1) + 1) + 3) +
                es.length * (Nat.log 2 (acc.val.size + (es.length + 1) + 1) + 3) := by omega
          _ = acc.steps +
                (es.length + 1) * (Nat.log 2 (acc.val.size + (es.length + 1) + 1) + 3) := by ring
  have hf := hfold otherEdges ⟨heap, lcaRes.steps⟩ 0 hb
  have h1 := hf.2.2
  dsimp only at h1 ⊢
  omega

/-- Functional correctness of **Algorithm 5 (`evaluateTreeAlg`)**: preserves `BraunHeap`
structural and heap-order invariants and inserts every non-tree edge's exact fundamental cycle
flow `⟪F i, ∂₂(fundamentalCycle)⟫` (`main.tex:829, 985-986`) and repaired fundamental cycle length
`d(u) + d(v) - 2 * d(lca(u, v)) + 1` (`main.tex:987`). -/
theorem evaluateTreeAlg_spec {n s : ℕ} {W : Type} {G T : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (r : Fin n)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (heap : BraunHeap (CandidateEntry n s)) (hb : heap.IsBraun)
    (ho : heap.HeapOrdered candidateGe)
    (parent : Fin n → Fin n) (depth : Fin n → ℕ) (pot : Fin n → Fin s → ℝ)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ)
    (hbfs : ∀ v : Fin n,
      depth v = treeDepth hT r v ∧
      (∀ i, pot v i = flowPotential O hTG hT r (F i) v) ∧
      (v ≠ r → T.Adj (parent v) v ∧ treeDepth hT r (parent v) + 1 = treeDepth hT r v))
    (otherEdges : List (WeightedEdge n W))
    (hother : ∀ e ∈ otherEdges, G.Adj e.u e.v ∧ ¬ T.Adj e.u e.v) :
    let res := evaluateTreeAlg heap parent depth pot (edgeFlowFn G O F) scoreFn r otherEdges
    res.val.IsBraun ∧
    res.val.HeapOrdered candidateGe ∧
    res.val.size = heap.size + otherEdges.length ∧
    (∀ x ∈ res.val.toList, x ∈ heap.toList ∨
      ∃ e ∈ otherEdges, ∃ (huv : G.Adj e.u e.v) (hnotT : ¬ T.Adj e.u e.v),
        x.u = e.u ∧ x.v = e.v ∧
        (∀ i, x.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
        x.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
        x.score = scoreFn x.flow x.length ∧
        x.parent = parent ∧ x.depth = depth) ∧
    (∀ e ∈ otherEdges, ∃ (huv : G.Adj e.u e.v) (hnotT : ¬ T.Adj e.u e.v),
      ∃ x ∈ res.val.toList,
        x.u = e.u ∧ x.v = e.v ∧
        (∀ i, x.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
        x.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
        x.score = scoreFn x.flow x.length ∧
        x.parent = parent ∧ x.depth = depth) := by
  classical
  unfold evaluateTreeAlg
  dsimp only
  set lcaRes := tarjanOfflineLCAAlg n parent r (otherEdges.map fun e ↦ (e.u, e.v))
  have hparent : ∀ v ≠ r, T.Adj (parent v) v ∧ treeDepth hT r (parent v) + 1 = treeDepth hT r v :=
    fun v hv ↦ (hbfs v).2.2 hv
  have hlca : ∀ (k : ℕ) (hk : k < otherEdges.length),
      lcaRes.val k = treeLCA hT r otherEdges[k].u otherEdges[k].v := by
    intro k hk
    have hl := tarjanOfflineLCAAlg_spec hT parent r hparent (otherEdges.map fun e ↦ (e.u, e.v))
      k (by simp [hk])
    simpa [lcaRes] using hl
  have hfold : ∀ (es : List (WeightedEdge n W)) (idx0 : ℕ)
      (acc : Costed (BraunHeap (CandidateEntry n s))),
      (∀ e ∈ es, G.Adj e.u e.v ∧ ¬ T.Adj e.u e.v) →
      (∀ (k : ℕ) (hk : k < es.length), lcaRes.val (idx0 + k) = treeLCA hT r es[k].u es[k].v) →
      acc.val.IsBraun → acc.val.HeapOrdered candidateGe →
      let res := (es.foldl (fun (acc, idx) e ↦
        let f : Fin s → ℝ := fun i ↦ pot e.u i - pot e.v i + edgeFlowFn G O F e.u e.v i
        let l : ℕ := depth e.u + depth e.v - 2 * depth (lcaRes.val idx) + 1
        let cand : CandidateEntry n s :=
          { score := scoreFn f l, u := e.u, v := e.v, flow := f, length := l,
            parent := parent, depth := depth }
        let ins := BraunHeap.insertCosted candidateGe cand acc.val
        (⟨ins.val, acc.steps + ins.steps + 1⟩, idx + 1)) (acc, idx0)).1
      res.val.IsBraun ∧
      res.val.HeapOrdered candidateGe ∧
      res.val.size = acc.val.size + es.length ∧
      (∀ x ∈ res.val.toList, x ∈ acc.val.toList ∨
        ∃ e ∈ es, ∃ (huv : G.Adj e.u e.v) (hnotT : ¬ T.Adj e.u e.v),
          x.u = e.u ∧ x.v = e.v ∧
          (∀ i, x.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
          x.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
          x.score = scoreFn x.flow x.length ∧
          x.parent = parent ∧ x.depth = depth) ∧
      (∀ x ∈ acc.val.toList, x ∈ res.val.toList) ∧
      (∀ e ∈ es, ∃ (huv : G.Adj e.u e.v) (hnotT : ¬ T.Adj e.u e.v),
        ∃ x ∈ res.val.toList,
          x.u = e.u ∧ x.v = e.v ∧
          (∀ i, x.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
          x.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
          x.score = scoreFn x.flow x.length ∧
          x.parent = parent ∧ x.depth = depth) := by
    intro es
    induction es with
    | nil =>
      intro idx0 acc _ _ hb_a ho_a
      exact ⟨hb_a, ho_a, by simp, fun _ hx ↦ Or.inl hx, fun _ hx ↦ hx,
        fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons e es ih =>
      intro idx0 acc hes_adj hlca_es hb_a ho_a
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨huv, hnotT⟩ := hes_adj e List.mem_cons_self
      let f : Fin s → ℝ := fun i ↦ pot e.u i - pot e.v i + edgeFlowFn G O F e.u e.v i
      let l : ℕ := depth e.u + depth e.v - 2 * depth (lcaRes.val idx0) + 1
      let cand : CandidateEntry n s :=
        { score := scoreFn f l, u := e.u, v := e.v, flow := f, length := l,
          parent := parent, depth := depth }
      have hf_eq : ∀ i, cand.flow i =
          ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ := by
        intro i
        rw [inner_fundamentalCycle_boundaryVec O hTG hT r (F i) huv hnotT]
        have hfl : edgeFlowFn G O F e.u e.v i = directedFlow O (F i) e.u e.v huv := by
          change (if h : G.Adj e.u e.v then directedFlow O (F i) e.u e.v h else 0) = _
          split_ifs; rfl
        simp [cand, f, (hbfs e.u).2.1 i, (hbfs e.v).2.1 i, hfl]
      have hl_eq : cand.length = (fundamentalCycle hTG hT huv hnotT).verts.length := by
        have hl0 : lcaRes.val idx0 = treeLCA hT r e.u e.v := by
          simpa using hlca_es 0 (Nat.zero_lt_succ _)
        rw [fundamentalCycle_length_eq_lca hTG hT r huv hnotT]
        dsimp only [cand, l]
        rw [hl0, (hbfs e.u).1, (hbfs e.v).1, (hbfs (treeLCA hT r e.u e.v)).1]
      let ins := BraunHeap.insertCosted candidateGe cand acc.val
      have hb_ins := BraunHeap.insertCosted_isBraun candidateGe cand hb_a
      have ho_ins := BraunHeap.insertCosted_heapOrdered candidateGe candidateGe_total
        candidateGe_trans cand ho_a
      have hsz_ins := BraunHeap.insertCosted_size candidateGe cand acc.val
      have hperm_ins := BraunHeap.insertCosted_perm candidateGe cand acc.val
      have hih := ih (idx0 + 1) ⟨ins.val, acc.steps + ins.steps + 1⟩
        (fun e' he' ↦ hes_adj e' (List.mem_cons_of_mem e he'))
        (fun k hk ↦ by
          have hk' := hlca_es (k + 1) (Nat.succ_lt_succ hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk')
        hb_ins ho_ins
      refine ⟨hih.1, hih.2.1, ?_, ?_, ?_, ?_⟩
      · rw [hih.2.2.1, hsz_ins]; omega
      · intro x hx
        rcases hih.2.2.2.1 x hx with hx_ins | ⟨e', he', huv', hnotT', hrest⟩
        · have hx_mem := hperm_ins.mem_iff.mp hx_ins
          rw [List.mem_cons] at hx_mem
          rcases hx_mem with rfl | hx_acc
          · exact Or.inr ⟨e, List.mem_cons_self, huv, hnotT, rfl, rfl, hf_eq, hl_eq, rfl,
              rfl, rfl⟩
          · exact Or.inl hx_acc
        · exact Or.inr ⟨e', List.mem_cons_of_mem e he', huv', hnotT', hrest⟩
      · intro x hx
        exact hih.2.2.2.2.1 x (hperm_ins.mem_iff.mpr (List.mem_cons_of_mem _ hx))
      · intro e' he'
        rw [List.mem_cons] at he'
        rcases he' with rfl | he'
        · refine ⟨huv, hnotT, cand, ?_, rfl, rfl, hf_eq, hl_eq, rfl, rfl, rfl⟩
          exact hih.2.2.2.2.1 cand (hperm_ins.mem_iff.mpr List.mem_cons_self)
        · exact hih.2.2.2.2.2 e' he'
  have hres := hfold otherEdges 0 ⟨heap, lcaRes.steps⟩ hother (fun k hk ↦ by simpa using hlca k hk)
    hb ho
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2⟩

end Algorithm5EvaluateTree

end Papers.arxiv_2309_01632
