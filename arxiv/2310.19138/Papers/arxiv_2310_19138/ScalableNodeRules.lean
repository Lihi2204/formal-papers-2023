module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19138.ScalablePosteriors

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Scalable Factor-Graph Node Update Rules (Appendix D, Rules (a) and (c))

This module formalizes the distributive-law message update rules originating at the inflated node
factor $f'_i$ in `scalableClusterFG` ($G_{\Gamma'}$) from Appendix D
(`Sections/app_bpequations_2.tex`) of Khan, Mu, Moharrami, and Subramanian (`arXiv:2310.19138v1`)
under standard Lean axioms:

1. **Rule (a) (`eq:alg2:1:case1`–`eq:alg2:1:case3`)**:
   `rawSumProductFactorStep_scalable_node_case1`, `rawSumProductFactorStep_scalable_node_case2A`,
   `rawSumProductFactorStep_scalable_node_case2B`, and
   `rawSumProductFactorStep_scalable_node_case3` for $m_{f'_i \to v'_{j \to i}}$.
2. **Rule (c) (`eq:alg2:4`)**:
   `rawSumProductFactorStep_scalable_node_init` for $m_{f'_i \to v'_i}$.
-/

namespace Papers.arxiv_2310_19138

open ProbabilityTheory SimpleGraph

public section

/-! ### 1. Scope-Difference Equivalences and Distributive Reductions at $f'_i$ -/

private lemma scalable_init_other_factor_prod_eq_one {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    (i : V) [Fintype (ScalableFactor V G)] [DecidableRel (scalableClusterFG G eHat).adj]
    [DecidablePred (· ≠ (Sum.inr (.inl i) : ScalableFactor V G))]
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inr (.inl i)))) :
    (∏ g ∈ Finset.univ with (scalableClusterFG G eHat).adj g (.inr (.inl i)) ∧ g ≠ .inr (.inl i),
        m g (.inr (.inl i)) zv) = 1 := by
  refine Finset.prod_eq_one fun g hg ↦ ?_
  obtain ⟨hadj, hne⟩ := (Finset.mem_filter.mp hg).2
  rcases g with ⟨⟩ | j | u
  · exact absurd hadj (not_scalableClusterFG_adj_prior_inr G eHat _)
  · exact absurd (congrArg (Sum.inr ∘ Sum.inl)
      ((scalableClusterFG_adj_node_init G eHat j i).mp hadj).symm) hne
  · exact absurd hadj (not_scalableClusterFG_adj_edge_init G eHat u i)

private lemma scalable_node_dart_scopeDiff_mem_iff {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) {i : V} {e : G.Dart} (he : e.snd = i)
    (c : ScalableCoord V G) :
    c ∈ (scalableClusterFG G eHat).factorScope (.inr (.inl i)) \
        (scalableClusterFG G eHat).varScope (.inr (.inr e)) ↔
      c = .initNode i ∨
        ∃ d : G.Dart, ∃ I : CascadeProcess, d.snd = i ∧ d ≠ e ∧ c = .relSign d I := by
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨C | u | d, hv, hvc⟩, hnot⟩
    · exact absurd hv (not_scalableClusterFG_adj_node_inl G eHat i C)
    · have hui : u = i := (scalableClusterFG_adj_node_init G eHat i u).mp hv
      subst hui
      rcases c with _ | k | ⟨_, _⟩ | ⟨_, _⟩
      · exact absurd hvc (by simp)
      · exact Or.inl (congrArg ScalableCoord.initNode
          ((mem_varScope_scalableClusterFG_init_initNode G eHat u k).mp hvc))
      · exact absurd hvc (by simp)
      · exact absurd hvc (by simp)
    · have hdi : d.snd = i := (scalableClusterFG_adj_node_dart G eHat i d).mp hv
      rcases c with _ | k | ⟨j, I⟩ | ⟨d', I⟩
      · exact absurd (mem_varScope_scalableClusterFG_dart_obsW G eHat e) hnot
      · exact absurd hvc (not_mem_varScope_scalableClusterFG_dart_initNode G eHat d k)
      · have hji : j = d.snd := (mem_varScope_scalableClusterFG_dart_infTime G eHat d j I).mp hvc
        exact absurd ((mem_varScope_scalableClusterFG_dart_infTime G eHat e j I).mpr
          (hji.trans (hdi.trans he.symm))) hnot
      · have hde : d' = d := (mem_varScope_scalableClusterFG_dart_relSign G eHat d d' I).mp hvc
        subst hde
        exact Or.inr ⟨d', I, hdi, fun heq ↦ hnot
          ((mem_varScope_scalableClusterFG_dart_relSign G eHat e d' I).mpr heq), rfl⟩
  · rcases h with rfl | ⟨d, I, hd, hne, rfl⟩
    · exact ⟨⟨.inr (.inl i), (scalableClusterFG_adj_node_init G eHat i i).mpr rfl,
          (mem_varScope_scalableClusterFG_init_initNode G eHat i i).mpr rfl⟩,
        not_mem_varScope_scalableClusterFG_dart_initNode G eHat e i⟩
    · exact ⟨⟨.inr (.inr d), (scalableClusterFG_adj_node_dart G eHat i d).mpr hd,
          (mem_varScope_scalableClusterFG_dart_relSign G eHat d d I).mpr rfl⟩,
        fun hmem ↦ hne ((mem_varScope_scalableClusterFG_dart_relSign G eHat e d I).mp hmem)⟩

private noncomputable def scalableNodeDartScopeRestEquiv {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] (eHat : G.ConnectedComponent → G.edgeSet) {i : V} {e : G.Dart}
    (he : e.snd = i) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).factorScope (.inr (.inl i)) \
          (scalableClusterFG G eHat).varScope (.inr (.inr e))) ≃
      Finset CascadeProcess × ({e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2) where
  toFun zRest :=
    (zRest ⟨.initNode i, (scalable_node_dart_scopeDiff_mem_iff eHat he _).mpr (Or.inl rfl)⟩,
     fun e' I ↦ zRest ⟨.relSign e'.1 I, (scalable_node_dart_scopeDiff_mem_iff eHat he _).mpr
       (Or.inr ⟨e'.1, I, e'.2.1, e'.2.2, rfl⟩)⟩)
  invFun p c := match c with
    | ⟨.initNode _, _⟩ => p.1
    | ⟨.relSign d I, hc⟩ =>
        if hd : d.snd = i ∧ d ≠ e then p.2 ⟨d, hd⟩ I else False.elim (hd (by
          rcases (scalable_node_dart_scopeDiff_mem_iff eHat he (.relSign d I)).mp hc with
            h | ⟨_, _, h1, h2, h3⟩ <;> [cases h; exact (by cases h3; exact ⟨h1, h2⟩)]))
    | ⟨.obsW, hc⟩ | ⟨.infTime _ _, hc⟩ => False.elim (by
        rcases (scalable_node_dart_scopeDiff_mem_iff eHat he _).mp hc with
          h | ⟨_, _, _, _, h⟩ <;> cases h)
  left_inv zRest := by
    ext ⟨c, hc⟩; rcases (scalable_node_dart_scopeDiff_mem_iff eHat he c).mp hc with
      rfl | ⟨d, I, hd, hne, rfl⟩
    · rfl
    · simp [hd, hne]
  right_inv p := by
    rcases p with ⟨x0i, f⟩; refine Prod.ext rfl ?_; ext ⟨e', he'⟩ I; dsimp only; simp [he']

private def scalableNode_otherCluster_equiv {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) {i : V} {e : G.Dart} :
    {v' : ScalableVar V G // (scalableClusterFG G eHat).adj (.inr (.inl i)) v' ∧
        v' ≠ .inr (.inr e)} ≃ Unit ⊕ {e' : G.Dart // e'.snd = i ∧ e' ≠ e} where
  toFun
    | ⟨.inl C, h1, _⟩ => False.elim (not_scalableClusterFG_adj_node_inl G eHat i C h1)
    | ⟨.inr (.inl _), _, _⟩ => .inl ()
    | ⟨.inr (.inr e'), h1, h2⟩ => .inr ⟨e', (scalableClusterFG_adj_node_dart G eHat i e').mp h1,
        fun h ↦ h2 (congrArg (Sum.inr ∘ Sum.inr) h)⟩
  invFun
    | .inl () => ⟨.inr (.inl i), (scalableClusterFG_adj_node_init G eHat i i).mpr rfl, by simp⟩
    | .inr e' => ⟨.inr (.inr e'.1), (scalableClusterFG_adj_node_dart G eHat i e'.1).mpr e'.2.1,
        fun h ↦ e'.2.2 (Sum.inr.inj (Sum.inr.inj h))⟩
  left_inv
    | ⟨.inl C, h1, _⟩ => False.elim (not_scalableClusterFG_adj_node_inl G eHat i C h1)
    | ⟨.inr (.inl u), h1, _⟩ => by
        obtain rfl : u = i := (scalableClusterFG_adj_node_init G eHat i u).mp h1; rfl
    | ⟨.inr (.inr _), _, _⟩ => rfl
  right_inv | .inl () => rfl | .inr ⟨_, _, _⟩ => rfl

private lemma scalable_psiInProc_eq_one_or_diff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {i : V} {e : G.Dart} (he : e.snd = i) (tiI : ℕ∞)
    (se : CascadeProcess → Fin 2)
    (f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2) (I : CascadeProcess) :
    psiInProc G i tiI (fun d J ↦ if d = e then se J else
        if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ J else 0) I =
      (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) * (1 -
        (if se I = 1 then (1 : ℝ) else 0) *
          ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}, if f e' I = 1 then (1 : ℝ) else 0) := by
  classical
  rw [psiInProc_apply]; congr 3
  have hsplit : (Finset.univ.filter fun d : G.Dart ↦ d.snd = i) =
      insert e (Finset.univ.filter fun d : G.Dart ↦ d.snd = i ∧ d ≠ e) := by
    ext d; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hde : d = e <;> simp [hde, he]
  rw [hsplit, Finset.prod_insert (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.filter fun d : G.Dart ↦ d.snd = i ∧ d ≠ e)]
  let heqv : {d : G.Dart // d ∈ Finset.univ.filter fun d : G.Dart ↦ d.snd = i ∧ d ≠ e} ≃
      {e' : G.Dart // e'.snd = i ∧ e' ≠ e} :=
    Equiv.subtypeEquivRight fun d ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ d))
  rw [← heqv.symm.prod_comp]; refine Finset.prod_congr rfl fun ⟨d', hd', hne⟩ _ ↦ ?_
  have hd_true : d'.snd = i ∧ d' ≠ e := ⟨hd', hne⟩
  simp [heqv, hd_true]

private lemma scalable_psiInProc_full_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (i : V) (tiI : ℕ∞)
    (f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2) (I : CascadeProcess) :
    psiInProc G i tiI (fun d J ↦ if hd : d.snd = i then f ⟨d, hd⟩ J else 0) I =
      (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) * (1 -
        ∏ d : {d : G.Dart // d.snd = i}, if f d I = 1 then (1 : ℝ) else 0) := by
  classical
  rw [psiInProc_apply, ← Finset.prod_coe_sort (Finset.univ.filter fun d : G.Dart ↦ d.snd = i)]
  let heqv : {d : G.Dart // d ∈ Finset.univ.filter fun d : G.Dart ↦ d.snd = i} ≃
      {d : G.Dart // d.snd = i} :=
    Equiv.subtypeEquivRight fun d ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ d))
  congr 3; rw [← heqv.symm.prod_comp]
  refine Finset.prod_congr rfl fun ⟨d, hd⟩ _ ↦ by simp [heqv, hd]

private lemma scalable_node_init_scopeDiff_mem_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) (i : V)
    (c : ScalableCoord V G) :
    c ∈ (scalableClusterFG G eHat).factorScope (.inr (.inl i)) \
        (scalableClusterFG G eHat).varScope (.inr (.inl i)) ↔
      c = .obsW ∨ (∃ I : CascadeProcess, c = .infTime i I) ∨
        (∃ d : G.Dart, ∃ I : CascadeProcess, d.snd = i ∧ c = .relSign d I) := by
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  constructor
  · rintro ⟨⟨C | u | d, hv, hvc⟩, hnot⟩
    · exact absurd hv (not_scalableClusterFG_adj_node_inl G eHat i C)
    · have hui : u = i := (scalableClusterFG_adj_node_init G eHat i u).mp hv
      subst hui
      rcases c with _ | k | ⟨_, _⟩ | ⟨_, _⟩
      · exact absurd hvc (by simp)
      · exact absurd hvc hnot
      · exact absurd hvc (by simp)
      · exact absurd hvc (by simp)
    · have hdi : d.snd = i := (scalableClusterFG_adj_node_dart G eHat i d).mp hv
      rcases c with _ | k | ⟨j, I⟩ | ⟨d', I⟩
      · exact Or.inl rfl
      · exact absurd hvc (not_mem_varScope_scalableClusterFG_dart_initNode G eHat d k)
      · have hji : j = d.snd := (mem_varScope_scalableClusterFG_dart_infTime G eHat d j I).mp hvc
        exact Or.inr (Or.inl ⟨I, by rw [hji, hdi]⟩)
      · have hde : d' = d := (mem_varScope_scalableClusterFG_dart_relSign G eHat d d' I).mp hvc
        exact Or.inr (Or.inr ⟨d, I, hdi, congrArg (fun x ↦ ScalableCoord.relSign x I) hde⟩)
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i
    rintro (rfl | ⟨I, rfl⟩ | ⟨d, I, hd, rfl⟩)
    · exact ⟨⟨.inr (.inr e₀), (scalableClusterFG_adj_node_dart G eHat i e₀).mpr he₀,
          mem_varScope_scalableClusterFG_dart_obsW G eHat e₀⟩,
        not_mem_varScope_scalableClusterFG_init_obsW G eHat i⟩
    · exact ⟨⟨.inr (.inr e₀), (scalableClusterFG_adj_node_dart G eHat i e₀).mpr he₀,
          (mem_varScope_scalableClusterFG_dart_infTime G eHat e₀ i I).mpr he₀.symm⟩,
        not_mem_varScope_scalableClusterFG_init_infTime G eHat i i I⟩
    · exact ⟨⟨.inr (.inr d), (scalableClusterFG_adj_node_dart G eHat i d).mpr hd,
          (mem_varScope_scalableClusterFG_dart_relSign G eHat d d I).mpr rfl⟩,
        not_mem_varScope_scalableClusterFG_init_relSign G eHat i d I⟩

private noncomputable def scalableNodeInitScopeRestEquiv {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableEq V] (hG : HasNontrivialComponents G)
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (i : V) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).factorScope (.inr (.inl i)) \
          (scalableClusterFG G eHat).varScope (.inr (.inl i))) ≃
      TruncObsTime wMin wMax T_max × (CascadeProcess → TruncTime T_max) ×
        ({d : G.Dart // d.snd = i} → CascadeProcess → Fin 2) where
  toFun zRest :=
    (zRest ⟨.obsW, (scalable_node_init_scopeDiff_mem_iff hG eHat i _).mpr (Or.inl rfl)⟩,
     fun I ↦ zRest ⟨.infTime i I,
       (scalable_node_init_scopeDiff_mem_iff hG eHat i _).mpr (Or.inr (Or.inl ⟨I, rfl⟩))⟩,
     fun d I ↦ zRest ⟨.relSign d.1 I,
       (scalable_node_init_scopeDiff_mem_iff hG eHat i _).mpr (Or.inr (Or.inr ⟨d.1, I, d.2, rfl⟩))⟩)
  invFun p c := match c with
    | ⟨.obsW, _⟩ => p.1
    | ⟨.infTime _ I, _⟩ => p.2.1 I
    | ⟨.relSign d I, hc⟩ =>
        if hd : d.snd = i then p.2.2 ⟨d, hd⟩ I else False.elim (hd (by
          rcases (scalable_node_init_scopeDiff_mem_iff hG eHat i (.relSign d I)).mp hc with
            h | ⟨_, h⟩ | ⟨_, _, h1, h2⟩ <;> [cases h; cases h; exact (by cases h2; exact h1)]))
    | ⟨.initNode _, hc⟩ => False.elim (by
        rcases (scalable_node_init_scopeDiff_mem_iff hG eHat i _).mp hc with
          h | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h)
  left_inv zRest := by
    ext ⟨c, hc⟩; rcases (scalable_node_init_scopeDiff_mem_iff hG eHat i c).mp hc with
      rfl | ⟨I, rfl⟩ | ⟨d, I, hd, rfl⟩
    · rfl
    · rfl
    · simp [hd]
  right_inv p := by
    rcases p with ⟨w, ti, f⟩; refine Prod.ext rfl (Prod.ext rfl ?_)
    ext ⟨d, hd⟩ I; simp [hd]

private def scalableNodeInit_otherCluster_equiv {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (i : V) :
    {v' : ScalableVar V G // (scalableClusterFG G eHat).adj (.inr (.inl i)) v' ∧
        v' ≠ .inr (.inl i)} ≃ {d : G.Dart // d.snd = i} where
  toFun
    | ⟨.inl C, h1, _⟩ => False.elim (not_scalableClusterFG_adj_node_inl G eHat i C h1)
    | ⟨.inr (.inl u), h1, h2⟩ => False.elim (h2 (congrArg (Sum.inr ∘ Sum.inl)
        ((scalableClusterFG_adj_node_init G eHat i u).mp h1)))
    | ⟨.inr (.inr d), h1, _⟩ => ⟨d, (scalableClusterFG_adj_node_dart G eHat i d).mp h1⟩
  invFun d := ⟨.inr (.inr d.1), (scalableClusterFG_adj_node_dart G eHat i d.1).mpr d.2, by simp⟩
  left_inv
    | ⟨.inl C, h1, _⟩ => False.elim (not_scalableClusterFG_adj_node_inl G eHat i C h1)
    | ⟨.inr (.inl u), h1, h2⟩ => False.elim (h2 (congrArg (Sum.inr ∘ Sum.inl)
        ((scalableClusterFG_adj_node_init G eHat i u).mp h1)))
    | ⟨.inr (.inr _), _, _⟩ => rfl
  right_inv | ⟨_, _⟩ => rfl

private lemma sum_split4_ti {T : Type*} [Fintype T]
    (a b : T → ℕ∞) (F : T → ℝ) :
    (∑ ti : T, F ti) =
      (∑ ti, if a ti = 0 ∧ b ti = 0 then F ti else 0) +
      (∑ ti, if a ti = 0 ∧ 0 < b ti then F ti else 0) +
      (∑ ti, if b ti = 0 ∧ 0 < a ti then F ti else 0) +
      (∑ ti, if 0 < a ti ∧ 0 < b ti then F ti else 0) := by
  classical
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ti _ ↦ ?_
  rcases eq_zero_or_pos (a ti) with ha | ha <;> rcases eq_zero_or_pos (b ti) with hb | hb
  · simp [ha, hb]
  · simp [ha, hb, hb.ne']
  · simp [ha, hb, ha.ne']
  · simp [ha.ne', hb.ne', ha, hb]

private lemma scalable_psiIn_sum_prod_eq_cases {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    (i : V) (w : TruncObsTime wMin wMax T_max) (ti : CascadeProcess → TruncTime T_max)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (∑ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
          (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) *
        ∏ d : {d : G.Dart // d.snd = i},
          m (.inr (.inr ⟨d.1.edge, d.1.edge_mem⟩)) (.inr (.inr d.1))
            ((scalableDartScopeEquiv G eHat wMin wMax T_max d.1).symm (w, ti, f d))) =
      if BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0 then
        ∏ d : {d : G.Dart // d.snd = i},
          scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)
      else if BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB) then
        (∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) -
          ∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procB = 1)
      else if BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA) then
        (∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) -
          ∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procA = 1)
      else
        (∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) +
          (∏ d : {d : G.Dart // d.snd = i}, scalablePhi eHat wMin wMax T_max m d.1 w ti
            (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1)) -
          (∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procA = 1)) -
          (∏ d : {d : G.Dart // d.snd = i},
            scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procB = 1)) := by
  let g : {d : G.Dart // d.snd = i} → (CascadeProcess → Fin 2) → ℝ := fun d sk ↦
    m (.inr (.inr ⟨d.1.edge, d.1.edge_mem⟩)) (.inr (.inr d.1))
      ((scalableDartScopeEquiv G eHat wMin wMax T_max d.1).symm (w, ti, sk))
  have hpsi : ∀ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
          (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) =
        if BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0 then 1
        else if BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB) then
          1 - ∏ d, if f d .procB = 1 then (1 : ℝ) else 0
        else if BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA) then
          1 - ∏ d, if f d .procA = 1 then (1 : ℝ) else 0
        else 1 + (∏ d, if f d .procA = 1 ∧ f d .procB = 1 then (1 : ℝ) else 0) -
          (∏ d, if f d .procA = 1 then (1 : ℝ) else 0) -
          (∏ d, if f d .procB = 1 then (1 : ℝ) else 0) := fun f ↦ by
    rw [psiIn_apply, CascadeProcess.prod_univ, scalable_psiInProc_full_eq i _ f .procA,
      scalable_psiInProc_full_eq i _ f .procB]
    have hp : (∏ d : {d : G.Dart // d.snd = i},
        if f d .procA = 1 ∧ f d .procB = 1 then (1 : ℝ) else 0) =
        (∏ d, if f d .procA = 1 then (1 : ℝ) else 0) *
        (∏ d, if f d .procB = 1 then (1 : ℝ) else 0) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun d _ ↦ by
        by_cases ha : f d .procA = 1 <;> by_cases hb : f d .procB = 1 <;> simp [ha, hb]
    rcases eq_zero_or_pos (BoundedTime.toENat (ti .procA)) with hA | hA <;>
      rcases eq_zero_or_pos (BoundedTime.toENat (ti .procB)) with hB | hB
    · simp [hA, hB]
    · simp [hA, hB, hB.ne']
    · simp [hA, hB, hA.ne']
    · simp only [hA, hB, hA.ne', hB.ne', ↓reduceIte, one_mul, zero_add, and_self, false_and]
      rw [hp]; ring
  have hphi_true : (∑ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2, ∏ d, g d (f d)) =
      ∏ d : {d : G.Dart // d.snd = i},
        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True) := by
    rw [← Fintype.prod_sum g]; refine Finset.prod_congr rfl fun d _ ↦ ?_
    simp [scalablePhi_apply, g]
  have hphi_pred : ∀ (P : (CascadeProcess → Fin 2) → Prop) [DecidablePred P],
      (∑ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
        (∏ d, if P (f d) then (1 : ℝ) else 0) * ∏ d, g d (f d)) =
      ∏ d : {d : G.Dart // d.snd = i}, scalablePhi eHat wMin wMax T_max m d.1 w ti P := by
    intro P _; rw [scalable_distLaw_prod_sum_ite g P]
    refine Finset.prod_congr rfl fun d _ ↦ ?_; simp [scalablePhi_apply, g]
  rcases eq_zero_or_pos (BoundedTime.toENat (ti .procA)) with hA | hA <;>
    rcases eq_zero_or_pos (BoundedTime.toENat (ti .procB)) with hB | hB
  · have hc : BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0 := ⟨hA, hB⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    have hs : ∀ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
        psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
          (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) * ∏ d, g d (f d) =
          ∏ d, g d (f d) := fun f ↦ by
      rw [hpsi f, ite_eq_left_iff.mpr fun h ↦ absurd hc h, one_mul]
    rw [Finset.sum_congr rfl fun f _ ↦ hs f, hphi_true]
  · have hc1 : ¬ (BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0) :=
      fun h ↦ hB.ne' h.2
    have hc2 : BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB) := ⟨hA, hB⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
    have hs : ∀ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
        psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
          (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) * ∏ d, g d (f d) =
          ∏ d, g d (f d) - (∏ d, if f d .procB = 1 then (1 : ℝ) else 0) * ∏ d, g d (f d) :=
      fun f ↦ by
        rw [hpsi f, ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
          ite_eq_left_iff.mpr fun h ↦ absurd hc2 h, sub_mul, one_mul]
    rw [Finset.sum_congr rfl fun f _ ↦ hs f, Finset.sum_sub_distrib, hphi_true]
    exact congrArg (_ - ·) (hphi_pred fun sk ↦ sk .procB = 1)
  · have hc1 : ¬ (BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0) :=
      fun h ↦ hA.ne' h.1
    have hc2 : ¬ (BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB)) :=
      fun h ↦ hA.ne' h.1
    have hc3 : BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA) := ⟨hB, hA⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
      ite_eq_left_iff.mpr fun h ↦ absurd hc3 h]
    have hs : ∀ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
        psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
          (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) * ∏ d, g d (f d) =
          ∏ d, g d (f d) - (∏ d, if f d .procA = 1 then (1 : ℝ) else 0) * ∏ d, g d (f d) :=
      fun f ↦ by
        rw [hpsi f, ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
          ite_eq_left_iff.mpr fun h ↦ absurd hc3 h, sub_mul, one_mul]
    rw [Finset.sum_congr rfl fun f _ ↦ hs f, Finset.sum_sub_distrib, hphi_true]
    exact congrArg (_ - ·) (hphi_pred fun sk ↦ sk .procA = 1)
  · have hc1 : ¬ (BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0) :=
      fun h ↦ hA.ne' h.1
    have hc2 : ¬ (BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB)) :=
      fun h ↦ hA.ne' h.1
    have hc3 : ¬ (BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA)) :=
      fun h ↦ hB.ne' h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc3]
    have hs : ∀ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
        psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
          (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) * ∏ d, g d (f d) =
          ∏ d, g d (f d) +
            (∏ d, if f d .procA = 1 ∧ f d .procB = 1 then (1 : ℝ) else 0) * ∏ d, g d (f d) -
            (∏ d, if f d .procA = 1 then (1 : ℝ) else 0) * ∏ d, g d (f d) -
            (∏ d, if f d .procB = 1 then (1 : ℝ) else 0) * ∏ d, g d (f d) := fun f ↦ by
      rw [hpsi f, ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc3, sub_mul, sub_mul, add_mul, one_mul]
    rw [Finset.sum_congr rfl fun f _ ↦ hs f, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hphi_true]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· - ·)
        (congrArg (_ + ·) (hphi_pred fun sk ↦ sk .procA = 1 ∧ sk .procB = 1))
        (hphi_pred fun sk ↦ sk .procA = 1))
      (hphi_pred fun sk ↦ sk .procB = 1)

/-! ### 2. Appendix D Update Rules Originating at Node Factor $f'_i$ (Rules (a) and (c)) -/

section ScalableNodeUpdateRules
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ)
  (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
  (lam : G.Dart → CascadeProcess → Bool → ℝ)
  (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
  (xTilde : V → Finset CascadeProcess)
  (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
include hG

private lemma rawSumProductFactorStep_scalable_node_base [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : TruncObsTime wMin wMax T_max)
    (ti : CascadeProcess → TruncTime T_max) (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0i : Finset CascadeProcess,
        fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ∑ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
          psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
            (fun d I ↦ if d = e then se I else
              if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
                ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, f e')) := by
  classical
  let FG := scalableClusterFG G eHat
  rw [rawSumProductFactorStep_def,
    ← (scalableNodeDartScopeRestEquiv eHat he wMin wMax T_max).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (x0i : Finset CascadeProcess)
      (f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2),
      scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde (.inr (.inl i))
        (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
          ((scalableNodeDartScopeRestEquiv eHat he wMin wMax T_max).symm (x0i, f))) *
        (∏ v' : {v' : ScalableVar V G // FG.adj (.inr (.inl i)) v' ∧ v' ≠ .inr (.inr e)},
          ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inl i),
            m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
              (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
                ((scalableNodeDartScopeRestEquiv eHat he wMin wMax T_max).symm (x0i, f))))) =
      (fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
        reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        (psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) (fun d I ↦ if d = e then se I else
            if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) *
          ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
              ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, f e'))) := by
    intro x0i f
    let zRest := (scalableNodeDartScopeRestEquiv eHat he wMin wMax T_max).symm (x0i, f)
    let sFull : G.Dart → CascadeProcess → Fin 2 := fun d I ↦
      if d = e then se I else if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0
    let zFull := (scalableGlobalCfgEquiv V G wMin wMax T_max).symm
      (w, (fun _ ↦ x0i), (fun _ ↦ ti), sFull)
    have hphi : scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde
        (.inr (.inl i))
        (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) zRest) =
        truncNodeFactor G fX0_node fObs T_max xTilde i w x0i ti sFull := by
      rw [scalableFactorPotential_glue hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde
        (.inr (.inl i)) (.inr (.inr e)) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
      · simp [zFull]
      · rcases c with _ | u | ⟨j, I⟩ | ⟨d, I⟩
        · simp [zFull]
        · exact absurd hv (not_mem_varScope_scalableClusterFG_dart_initNode G eHat e u)
        · simp only [mem_varScope_scalableClusterFG_dart_infTime] at hv; subst hv; simp [zFull]
        · simp only [mem_varScope_scalableClusterFG_dart_relSign] at hv; subst hv
          simp [zFull, sFull]
      · rcases (scalable_node_dart_scopeDiff_mem_iff eHat he c).mp ⟨hf, hnv⟩ with
          rfl | ⟨d, I, hd, hne, rfl⟩
        · simp [zFull, zRest, scalableNodeDartScopeRestEquiv]
        · simp [zFull, sFull, zRest, scalableNodeDartScopeRestEquiv, hd, hne]
    have hprod :
        (∏ v' : {v' : ScalableVar V G // FG.adj (.inr (.inl i)) v' ∧ v' ≠ .inr (.inr e)},
          ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inl i),
            m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
              (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
                zRest))) =
        ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
          m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
            ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, f e')) := by
      rw [← (scalableNode_otherCluster_equiv eHat).symm.prod_comp, Fintype.prod_sum_type,
        Finset.univ_unique, Finset.prod_singleton]
      have hadj_i : FG.adj (.inr (.inl i)) (.inr (.inl i)) :=
        (scalableClusterFG_adj_node_init G eHat i i).mpr rfl
      have hinit : (∏ g ∈ Finset.univ with FG.adj g (.inr (.inl i)) ∧ g ≠ .inr (.inl i),
          m g (.inr (.inl i)) (subRestrictCfg (FG.varScope_subset_factorScope hadj_i)
            (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
              zRest))) = 1 :=
        scalable_init_other_factor_prod_eq_one eHat wMin wMax T_max m i _
      change (∏ g ∈ Finset.univ with FG.adj g (.inr (.inl i)) ∧ g ≠ .inr (.inl i),
          m g (.inr (.inl i)) (subRestrictCfg (FG.varScope_subset_factorScope hadj_i)
            (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
              zRest))) * _ = _
      rw [hinit, one_mul]; refine Finset.prod_congr rfl fun e' _ ↦ ?_
      dsimp only [scalableNode_otherCluster_equiv]
      exact scalable_dart_other_msg_eq eHat wMin wMax T_max m (f := .inr (.inl i))
        (g := .inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (d := e'.1)
        ((scalableClusterFG_adj_node_dart G eHat i e'.1).mpr e'.2.1)
        ((scalableClusterFG_adj_edge_dart G eHat _ e'.1).mpr rfl) (by simp)
        _ zRest w ti (f e') (by simp [glueCfg_mem])
        (fun _ ↦ by simp [glueCfg_mem, he, e'.2.1])
        (fun _ ↦ by simp [glueCfg_notMem, e'.2.2, zRest, scalableNodeDartScopeRestEquiv, e'.2.1])
    rw [hphi, hprod, truncNodeFactor_apply]; dsimp only [sFull]; ring
  rw [Finset.sum_congr rfl fun x0i _ ↦ Finset.sum_congr rfl fun f _ ↦ hterm x0i f]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  let A : Finset CascadeProcess → ℝ := fun x0i ↦
    (fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i)
  let B : ℝ := ∑ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
    psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
      (fun d I ↦ if d = e then se I else if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) *
      ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
        m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
          ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, f e'))
  change (∑ x0i, A x0i) * B = _
  dsimp only [A]; rw [← Finset.sum_mul]

/-- Rule (a) Case 1 (`0 = t_i^A = t_i^B`, `eq:alg2:1:case1`): efficient update of
$m_{f'_i \to v'_{j \to i}}$. -/
theorem rawSumProductFactorStep_scalable_node_case1 [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : TruncObsTime wMin wMax T_max) {ti : CascadeProcess → TruncTime T_max}
    (hA : BoundedTime.toENat (ti .procA) = 0) (hB : BoundedTime.toENat (ti .procB) = 0)
    (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0i : Finset CascadeProcess,
        fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
          scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun _ ↦ True) := by
  classical
  rw [rawSumProductFactorStep_scalable_node_base hG eHat fW wMin wMax T_max fX0_node lam fObs
    xTilde m he]
  have hpsi : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
        (fun d I ↦ if d = e then se I else if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) =
        1 := fun f ↦ by
    rw [psiIn_apply, CascadeProcess.prod_univ, scalable_psiInProc_eq_one_or_diff he _ se f .procA,
      scalable_psiInProc_eq_one_or_diff he _ se f .procB, hA, hB]; simp
  simp_rw [hpsi, one_mul, scalablePhi_apply, ite_true]; congr 1
  exact (Fintype.prod_sum fun (e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}) sk ↦
    m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
      ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, sk))).symm

private lemma rawSumProductFactorStep_scalable_node_onePos [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : TruncObsTime wMin wMax T_max) (ti : CascadeProcess → TruncTime T_max)
    (se : CascadeProcess → Fin 2) (Ipos : CascadeProcess)
    (h0 : BoundedTime.toENat (ti Ipos.other) = 0) (hpos : 0 < BoundedTime.toENat (ti Ipos)) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0i : Finset CascadeProcess,
        fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun _ ↦ True)) -
          (if se Ipos = 1 then (1 : ℝ) else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun sk ↦ sk Ipos = 1)) := by
  classical
  rw [rawSumProductFactorStep_scalable_node_base hG eHat fW wMin wMax T_max fX0_node lam fObs
    xTilde m he]; congr 1
  have hpsi : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
        (fun d I ↦ if d = e then se I else if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) =
        1 - (if se Ipos = 1 then (1 : ℝ) else 0) *
          ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}, if f e' Ipos = 1 then (1 : ℝ) else 0 :=
    fun f ↦ by
      rw [psiIn_apply, CascadeProcess.prod_univ, scalable_psiInProc_eq_one_or_diff he _ se f .procA,
        scalable_psiInProc_eq_one_or_diff he _ se f .procB]
      cases Ipos <;> simp_all [hpos.ne']
  simp_rw [hpsi, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    scalablePhi_apply, ite_true]
  let g : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → (CascadeProcess → Fin 2) → ℝ := fun e' sk ↦
    m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
      ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, sk))
  rw [(Fintype.prod_sum g).symm, scalable_distLaw_prod_sum_ite g (fun sk ↦ sk Ipos = 1)]

/-- Rule (a) Case 2A (`0 = t_i^A < t_i^B`, `eq:alg2:1:case2a`): efficient update of
$m_{f'_i \to v'_{j \to i}}$. -/
theorem rawSumProductFactorStep_scalable_node_case2A [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : TruncObsTime wMin wMax T_max) {ti : CascadeProcess → TruncTime T_max}
    (hA : BoundedTime.toENat (ti .procA) = 0) (hB : 0 < BoundedTime.toENat (ti .procB))
    (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0i : Finset CascadeProcess,
        fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun _ ↦ True)) -
          (if se .procB = 1 then (1 : ℝ) else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun sk ↦ sk .procB = 1)) :=
  rawSumProductFactorStep_scalable_node_onePos hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde
    m he w ti se .procB (by simpa using hA) hB

/-- Rule (a) Case 2B (`0 = t_i^B < t_i^A`, `eq:alg2:1:case2b`): efficient update of
$m_{f'_i \to v'_{j \to i}}$. -/
theorem rawSumProductFactorStep_scalable_node_case2B [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : TruncObsTime wMin wMax T_max) {ti : CascadeProcess → TruncTime T_max}
    (hA : 0 < BoundedTime.toENat (ti .procA)) (hB : BoundedTime.toENat (ti .procB) = 0)
    (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0i : Finset CascadeProcess,
        fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun _ ↦ True)) -
          (if se .procA = 1 then (1 : ℝ) else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun sk ↦ sk .procA = 1)) :=
  rawSumProductFactorStep_scalable_node_onePos hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde
    m he w ti se .procA (by simpa using hB) hA

/-- Rule (a) Case 3 (`0 < t_i^A, 0 < t_i^B`, `eq:alg2:1:case3`): efficient update of
$m_{f'_i \to v'_{j \to i}}$. -/
theorem rawSumProductFactorStep_scalable_node_case3 [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : TruncObsTime wMin wMax T_max) {ti : CascadeProcess → TruncTime T_max}
    (hA : 0 < BoundedTime.toENat (ti .procA)) (hB : 0 < BoundedTime.toENat (ti .procB))
    (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0i : Finset CascadeProcess,
        fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I))) *
      reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun _ ↦ True)) +
          (if se .procA = 1 ∧ se .procB = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              scalablePhi eHat wMin wMax T_max m e'.1 w ti
                (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1)) -
          (if se .procA = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun sk ↦ sk .procA = 1)) -
          (if se .procB = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              scalablePhi eHat wMin wMax T_max m e'.1 w ti (fun sk ↦ sk .procB = 1))) := by
  classical
  rw [rawSumProductFactorStep_scalable_node_base hG eHat fW wMin wMax T_max fX0_node lam fObs
    xTilde m he]; congr 1
  have hpsi : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
        (fun d I ↦ if d = e then se I else if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) =
        1 + (if se .procA = 1 ∧ se .procB = 1 then (1 : ℝ) else 0) *
          (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            if f e' .procA = 1 ∧ f e' .procB = 1 then (1 : ℝ) else 0) -
          (if se .procA = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              if f e' .procA = 1 then (1 : ℝ) else 0) -
          (if se .procB = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              if f e' .procB = 1 then (1 : ℝ) else 0) := fun f ↦ by
    rw [psiIn_apply, CascadeProcess.prod_univ, scalable_psiInProc_eq_one_or_diff he _ se f .procA,
      scalable_psiInProc_eq_one_or_diff he _ se f .procB]
    have hp : (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
        if f e' .procA = 1 ∧ f e' .procB = 1 then (1 : ℝ) else 0) =
        (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}, if f e' .procA = 1 then (1 : ℝ) else 0) *
        (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}, if f e' .procB = 1 then (1 : ℝ) else 0) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun e' _ ↦ by
        by_cases ha : f e' .procA = 1 <;> by_cases hb : f e' .procB = 1 <;> simp [ha, hb]
    have hs : (if se .procA = 1 ∧ se .procB = 1 then (1 : ℝ) else 0) =
        (if se .procA = 1 then 1 else 0) * (if se .procB = 1 then 1 else 0) := by
      by_cases ha : se .procA = 1 <;> by_cases hb : se .procB = 1 <;> simp [ha, hb]
    simp only [hA, hB, hA.ne', hB.ne', ↓reduceIte, one_mul, zero_add]; rw [hp, hs]; ring
  simp_rw [hpsi, sub_mul, add_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, scalablePhi_apply, ite_true]
  let g : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → (CascadeProcess → Fin 2) → ℝ := fun e' sk ↦
    m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr (.inr e'.1))
      ((scalableDartScopeEquiv G eHat wMin wMax T_max e'.1).symm (w, ti, sk))
  rw [(Fintype.prod_sum g).symm,
    scalable_distLaw_prod_sum_ite g (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1),
    scalable_distLaw_prod_sum_ite g (fun sk ↦ sk .procA = 1),
    scalable_distLaw_prod_sum_ite g (fun sk ↦ sk .procB = 1)]

/-- Rule (c): update rule of $m_{f'_i \to v'_i}$ decomposed into the four infection-time regimes
(`eq:alg2:4`). -/
theorem rawSumProductFactorStep_scalable_node_init [DecidableEq V]
    (i : V) (x0i : Finset CascadeProcess) :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inl i)) (.inr (.inl i))
        ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i) =
      fX0_node i x0i *
        ((∑ ti : CascadeProcess → TruncTime T_max,
            if BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0 then
              zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
                ∑ w : TruncObsTime wMin wMax T_max,
                  reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I))
                    (xTilde i) *
                    ∏ d : {d : G.Dart // d.snd = i},
                      scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)
            else 0) +
         (∑ ti : CascadeProcess → TruncTime T_max,
            if BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB) then
              zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
                ∑ w : TruncObsTime wMin wMax T_max,
                  reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I))
                    (xTilde i) *
                    ((∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) -
                      ∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procB = 1))
            else 0) +
         (∑ ti : CascadeProcess → TruncTime T_max,
            if BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA) then
              zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
                ∑ w : TruncObsTime wMin wMax T_max,
                  reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I))
                    (xTilde i) *
                    ((∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) -
                      ∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procA = 1))
            else 0) +
         (∑ ti : CascadeProcess → TruncTime T_max,
            if 0 < BoundedTime.toENat (ti .procA) ∧ 0 < BoundedTime.toENat (ti .procB) then
              zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
                ∑ w : TruncObsTime wMin wMax T_max,
                  reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I))
                    (xTilde i) *
                    ((∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) +
                      (∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti
                          (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1)) -
                      (∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procA = 1)) -
                      (∏ d : {d : G.Dart // d.snd = i},
                        scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procB = 1)))
            else 0)) := by
  classical
  let FG := scalableClusterFG G eHat
  rw [rawSumProductFactorStep_def,
    ← (scalableNodeInitScopeRestEquiv hG eHat wMin wMax T_max i).symm.sum_comp]
  have hinner : ∀ p : TruncObsTime wMin wMax T_max × (CascadeProcess → TruncTime T_max) ×
      ({d : G.Dart // d.snd = i} → CascadeProcess → Fin 2),
      scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde (.inr (.inl i))
        (glueCfg ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i)
          ((scalableNodeInitScopeRestEquiv hG eHat wMin wMax T_max i).symm p)) *
        (∏ v' : {v' : ScalableVar V G // FG.adj (.inr (.inl i)) v' ∧ v' ≠ .inr (.inl i)},
          ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inl i),
            m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
              (glueCfg ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i)
                ((scalableNodeInitScopeRestEquiv hG eHat wMin wMax T_max i).symm p)))) =
      fX0_node i x0i * (zetaNode x0i (fun I ↦ BoundedTime.toENat (p.2.1 I)) *
        (reducedGamma fObs (T_max + 1) i p.1 (fun I ↦ BoundedTime.toENat (p.2.1 I)) (xTilde i) *
          (psiIn G i (fun I ↦ BoundedTime.toENat (p.2.1 I))
              (fun d I ↦ if hd : d.snd = i then p.2.2 ⟨d, hd⟩ I else 0) *
            ∏ d : {d : G.Dart // d.snd = i},
              m (.inr (.inr ⟨d.1.edge, d.1.edge_mem⟩)) (.inr (.inr d.1))
                ((scalableDartScopeEquiv G eHat wMin wMax T_max d.1).symm
                  (p.1, p.2.1, p.2.2 d))))) := by
    rintro ⟨w, ti, f⟩
    let zRest := (scalableNodeInitScopeRestEquiv hG eHat wMin wMax T_max i).symm (w, ti, f)
    let sFull : G.Dart → CascadeProcess → Fin 2 :=
      fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0
    let zFull := (scalableGlobalCfgEquiv V G wMin wMax T_max).symm
      (w, (fun _ ↦ x0i), (fun _ ↦ ti), sFull)
    have hphi : scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde
        (.inr (.inl i))
        (glueCfg ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i) zRest) =
        truncNodeFactor G fX0_node fObs T_max xTilde i w x0i ti sFull := by
      rw [scalableFactorPotential_glue hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde
        (.inr (.inl i)) (.inr (.inl i)) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
      · simp [zFull]
      · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩
        · exact absurd hv (by simp)
        · have hui : u = i := (mem_varScope_scalableClusterFG_init_initNode G eHat i u).mp hv
          subst hui; simp [zFull]
        · exact absurd hv (by simp)
        · exact absurd hv (by simp)
      · rcases (scalable_node_init_scopeDiff_mem_iff hG eHat i c).mp ⟨hf, hnv⟩ with
          rfl | ⟨I, rfl⟩ | ⟨d, I, hd, rfl⟩
        · simp [zFull, zRest, scalableNodeInitScopeRestEquiv]
        · simp [zFull, zRest, scalableNodeInitScopeRestEquiv]
        · simp [zFull, sFull, zRest, scalableNodeInitScopeRestEquiv, hd]
    have hprod :
        (∏ v' : {v' : ScalableVar V G // FG.adj (.inr (.inl i)) v' ∧ v' ≠ .inr (.inl i)},
          ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inl i),
            m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
              (glueCfg ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i) zRest))) =
        ∏ d : {d : G.Dart // d.snd = i},
          m (.inr (.inr ⟨d.1.edge, d.1.edge_mem⟩)) (.inr (.inr d.1))
            ((scalableDartScopeEquiv G eHat wMin wMax T_max d.1).symm (w, ti, f d)) := by
      rw [← (scalableNodeInit_otherCluster_equiv eHat i).symm.prod_comp]
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      dsimp only [scalableNodeInit_otherCluster_equiv]
      exact scalable_dart_other_msg_eq eHat wMin wMax T_max m (f := .inr (.inl i))
        (g := .inr (.inr ⟨d.1.edge, d.1.edge_mem⟩)) (d := d.1)
        ((scalableClusterFG_adj_node_dart G eHat i d.1).mpr d.2)
        ((scalableClusterFG_adj_edge_dart G eHat _ d.1).mpr rfl) (by simp) _ zRest w ti
        (f d) (by simp [glueCfg_notMem, zRest, scalableNodeInitScopeRestEquiv])
        (fun _ ↦ by simp [glueCfg_notMem, d.2, zRest, scalableNodeInitScopeRestEquiv])
        (fun _ ↦ by simp [glueCfg_notMem, d.2, zRest, scalableNodeInitScopeRestEquiv])
    rw [hphi, hprod, truncNodeFactor_apply]; dsimp only [sFull]; ring
  rw [Finset.sum_congr rfl fun p _ ↦ hinner p]
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
  have hfac : (∑ ti : CascadeProcess → TruncTime T_max,
      ∑ w : TruncObsTime wMin wMax T_max,
        zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
          (reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
            ∑ f : {d : G.Dart // d.snd = i} → CascadeProcess → Fin 2,
              psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
                  (fun d I ↦ if hd : d.snd = i then f ⟨d, hd⟩ I else 0) *
                ∏ d : {d : G.Dart // d.snd = i},
                  m (.inr (.inr ⟨d.1.edge, d.1.edge_mem⟩)) (.inr (.inr d.1))
                    ((scalableDartScopeEquiv G eHat wMin wMax T_max d.1).symm (w, ti, f d)))) =
      ∑ ti : CascadeProcess → TruncTime T_max,
        zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
          ∑ w : TruncObsTime wMin wMax T_max,
            reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
              (if BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0 then
                ∏ d : {d : G.Dart // d.snd = i},
                  scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)
              else if BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB) then
                (∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) -
                  ∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procB = 1)
              else if BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA) then
                (∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) -
                  ∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procA = 1)
              else
                (∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun _ ↦ True)) +
                  (∏ d : {d : G.Dart // d.snd = i}, scalablePhi eHat wMin wMax T_max m d.1 w ti
                    (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1)) -
                  (∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procA = 1)) -
                  (∏ d : {d : G.Dart // d.snd = i},
                    scalablePhi eHat wMin wMax T_max m d.1 w ti (fun sk ↦ sk .procB = 1))) := by
    refine Finset.sum_congr rfl fun ti _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 1
    exact scalable_psiIn_sum_prod_eq_cases eHat wMin wMax T_max m i w ti
  rw [hfac, sum_split4_ti (fun ti ↦ BoundedTime.toENat (ti .procA))
    (fun ti ↦ BoundedTime.toENat (ti .procB))]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun ti _ ↦ ?_
    by_cases hreg : BoundedTime.toENat (ti .procA) = 0 ∧ BoundedTime.toENat (ti .procB) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hreg h, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
      exact congrArg (zetaNode x0i _ * ·) (Finset.sum_congr rfl fun w _ ↦
        congrArg (_ * ·) (ite_eq_left_iff.mpr fun h ↦ absurd hreg h))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreg, ite_eq_right_iff.mpr fun h ↦ absurd h hreg]
  · refine Finset.sum_congr rfl fun ti _ ↦ ?_
    by_cases hreg : BoundedTime.toENat (ti .procA) = 0 ∧ 0 < BoundedTime.toENat (ti .procB)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hreg h, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
      exact congrArg (zetaNode x0i _ * ·) (Finset.sum_congr rfl fun w _ ↦ congrArg (_ * ·) (by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hreg.2.ne' h'.2,
          ite_eq_left_iff.mpr fun h ↦ absurd hreg h]))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreg, ite_eq_right_iff.mpr fun h ↦ absurd h hreg]
  · refine Finset.sum_congr rfl fun ti _ ↦ ?_
    by_cases hreg : BoundedTime.toENat (ti .procB) = 0 ∧ 0 < BoundedTime.toENat (ti .procA)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hreg h, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
      exact congrArg (zetaNode x0i _ * ·) (Finset.sum_congr rfl fun w _ ↦ congrArg (_ * ·) (by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hreg.2.ne' h'.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hreg.2.ne' h'.1,
          ite_eq_left_iff.mpr fun h ↦ absurd hreg h]))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreg, ite_eq_right_iff.mpr fun h ↦ absurd h hreg]
  · refine Finset.sum_congr rfl fun ti _ ↦ ?_
    by_cases hreg : 0 < BoundedTime.toENat (ti .procA) ∧ 0 < BoundedTime.toENat (ti .procB)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hreg h, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
      exact congrArg (zetaNode x0i _ * ·) (Finset.sum_congr rfl fun w _ ↦ congrArg (_ * ·) (by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hreg.1.ne' h'.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hreg.1.ne' h'.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hreg.2.ne' h'.1]))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hreg, ite_eq_right_iff.mpr fun h ↦ absurd h hreg]

end ScalableNodeUpdateRules

end

end Papers.arxiv_2310_19138
