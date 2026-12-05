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

/-!
# Scalable Factor-Graph Edge and Prior Update Rules (Appendix D, Rules (b), (d), and (e))

This module formalizes the distributive-law message update rules originating at the undirected edge
factors $f'_{ij}$ and the observation prior factor $f'_W$ in `scalableClusterFG` ($G_{\Gamma'}$)
from Appendix D (`Sections/app_bpequations_2.tex`) of Khan, Mu, Moharrami, and Subramanian
(`arXiv:2310.19138v1`) under standard Lean axioms:

1. **Rule (b) (`eq:alg2:2:1`, `eq:alg2:2:2`)**:
   `rawSumProductFactorStep_scalable_edge_dart` for $m_{f'_{ij} \to v'_{j \to i}}$.
2. **Rule (d) (`eq:alg2:3`)**:
   `rawSumProductFactorStep_scalable_edge_comp` for $m_{f'_{\hat{e}^{(C)}} \to v'_C}$.
3. **Rule (e) (`eq:alg2:5`)**:
   `rawSumProductFactorStep_scalable_prior_comp` for $m_{f'_W \to v'_C}$.
-/

namespace Papers.arxiv_2310_19138

open ProbabilityTheory SimpleGraph

public section

/-! ### 1. Edge and Component Scope-Difference Equivalences -/

private lemma scalable_edge_scopeDiff_mem_iff {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (e : G.Dart) (c : ScalableCoord V G) :
    c ∈ (scalableClusterFG G eHat).factorScope (.inr (.inr ⟨e.edge, e.edge_mem⟩)) \
        (scalableClusterFG G eHat).varScope (.inr (.inr e)) ↔
      (∃ I : CascadeProcess, c = .infTime e.fst I) ∨
        (∃ I : CascadeProcess, c = .relSign e.symm I) := by
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨C | u | d, hv, hvc⟩, hnot⟩
    · rcases c with _ | u | ⟨j, I⟩ | ⟨d', I⟩ <;>
        first | exact absurd (mem_varScope_scalableClusterFG_dart_obsW G eHat e) hnot |
          exact absurd hvc (by simp)
    · exact absurd hv (not_scalableClusterFG_adj_edge_init G eHat _ u)
    · have hed : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = ⟨e.edge, e.edge_mem⟩ :=
        (scalableClusterFG_adj_edge_dart G eHat _ d).mp hv
      rcases (SimpleGraph.dart_edge_eq_iff d e).mp (congrArg Subtype.val hed) with rfl | rfl
      · rcases c with _ | u | ⟨j, I⟩ | ⟨d', I⟩ <;> exact absurd hvc hnot
      · rcases c with _ | u | ⟨j, I⟩ | ⟨d', I⟩
        · exact absurd (mem_varScope_scalableClusterFG_dart_obsW G eHat e) hnot
        · exact absurd hvc (not_mem_varScope_scalableClusterFG_dart_initNode G eHat e.symm u)
        · have hj : j = e.symm.snd :=
            (mem_varScope_scalableClusterFG_dart_infTime G eHat e.symm j I).mp hvc
          exact Or.inl ⟨I, by rw [hj]; rfl⟩
        · have hd' : d' = e.symm :=
            (mem_varScope_scalableClusterFG_dart_relSign G eHat e.symm d' I).mp hvc
          exact Or.inr ⟨I, by rw [hd']⟩
  · rcases h with ⟨I, rfl⟩ | ⟨I, rfl⟩
    · exact ⟨⟨.inr (.inr e.symm),
          (scalableClusterFG_adj_edge_dart G eHat _ e.symm).mpr (Subtype.ext e.edge_symm),
          (mem_varScope_scalableClusterFG_dart_infTime G eHat e.symm e.fst I).mpr rfl⟩,
        fun hmem ↦ (G.ne_of_adj e.adj)
          ((mem_varScope_scalableClusterFG_dart_infTime G eHat e e.fst I).mp hmem)⟩
    · exact ⟨⟨.inr (.inr e.symm),
          (scalableClusterFG_adj_edge_dart G eHat _ e.symm).mpr (Subtype.ext e.edge_symm),
          (mem_varScope_scalableClusterFG_dart_relSign G eHat e.symm e.symm I).mpr rfl⟩,
        fun hmem ↦ e.symm_ne
          ((mem_varScope_scalableClusterFG_dart_relSign G eHat e e.symm I).mp hmem)⟩

private noncomputable def scalableEdgeScopeRestEquiv {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (e : G.Dart) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).factorScope (.inr (.inr ⟨e.edge, e.edge_mem⟩)) \
          (scalableClusterFG G eHat).varScope (.inr (.inr e))) ≃
      (CascadeProcess → TruncTime T_max) × (CascadeProcess → Fin 2) where
  toFun zRest :=
    (fun I ↦ zRest ⟨.infTime e.fst I,
       (scalable_edge_scopeDiff_mem_iff eHat e _).mpr (Or.inl ⟨I, rfl⟩)⟩,
     fun I ↦ zRest ⟨.relSign e.symm I,
       (scalable_edge_scopeDiff_mem_iff eHat e _).mpr (Or.inr ⟨I, rfl⟩)⟩)
  invFun p c := match c with
    | ⟨.infTime _ I, _⟩ => p.1 I | ⟨.relSign _ I, _⟩ => p.2 I
    | ⟨.obsW, hc⟩ | ⟨.initNode _, hc⟩ => False.elim (by
        rcases (scalable_edge_scopeDiff_mem_iff eHat e _).mp hc with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  left_inv zRest := by
    ext ⟨c, hc⟩
    rcases (scalable_edge_scopeDiff_mem_iff eHat e c).mp hc with ⟨I, rfl⟩ | ⟨I, rfl⟩ <;> rfl
  right_inv p := by rcases p with ⟨tj, se'⟩; rfl

private lemma scalable_comp_scopeDiff_mem_iff {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) {C : G.ConnectedComponent} {i j : V}
    (hij : G.Adj i j) (hC : eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) (c : ScalableCoord V G) :
    c ∈ (scalableClusterFG G eHat).factorScope (.inr (.inr (eHat C))) \
        (scalableClusterFG G eHat).varScope (.inl C) ↔
      (∃ I : CascadeProcess, c = .infTime i I) ∨ (∃ I : CascadeProcess, c = .infTime j I) ∨
      (∃ I : CascadeProcess, c = .relSign ⟨(i, j), hij⟩ I) ∨
      (∃ I : CascadeProcess, c = .relSign ⟨(j, i), hij.symm⟩ I) := by
  let d₁ : G.Dart := ⟨(i, j), hij⟩; let d₂ : G.Dart := ⟨(j, i), hij.symm⟩
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  constructor
  · rintro ⟨⟨C' | u | d, hv, hvc⟩, hnot⟩
    · rcases c with _ | u | ⟨k, I⟩ | ⟨d', I⟩ <;>
        first | exact absurd (mem_varScope_scalableClusterFG_comp_obsW G eHat C) hnot |
          exact absurd hvc (by simp)
    · exact absurd hv (not_scalableClusterFG_adj_edge_init G eHat _ u)
    · have hde : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = eHat C :=
        (scalableClusterFG_adj_edge_dart G eHat _ d).mp hv
      have hed : d = d₁ ∨ d = d₂ :=
        (SimpleGraph.dart_edge_eq_mk'_iff.mp (congrArg Subtype.val (hde.trans hC))).imp
          (fun h ↦ Dart.ext _ _ h) (fun h ↦ Dart.ext _ _ h)
      rcases c with _ | u | ⟨k, I⟩ | ⟨d', I⟩
      · exact absurd (mem_varScope_scalableClusterFG_comp_obsW G eHat C) hnot
      · exact absurd hvc (not_mem_varScope_scalableClusterFG_dart_initNode G eHat d u)
      · have hkj : k = d.snd := (mem_varScope_scalableClusterFG_dart_infTime G eHat d k I).mp hvc
        subst hkj
        rcases hed with rfl | rfl <;> [exact Or.inr (Or.inl ⟨I, rfl⟩); exact Or.inl ⟨I, rfl⟩]
      · have hd' : d' = d := (mem_varScope_scalableClusterFG_dart_relSign G eHat d d' I).mp hvc
        subst hd'; rcases hed with rfl | rfl <;>
          [exact Or.inr (Or.inr (Or.inl ⟨I, rfl⟩)); exact Or.inr (Or.inr (Or.inr ⟨I, rfl⟩))]
  · have hd1 : (scalableClusterFG G eHat).adj (.inr (.inr (eHat C))) (.inr (.inr d₁)) :=
      (scalableClusterFG_adj_edge_dart G eHat _ d₁).mpr hC.symm
    have hd2 : (scalableClusterFG G eHat).adj (.inr (.inr (eHat C))) (.inr (.inr d₂)) :=
      (scalableClusterFG_adj_edge_dart G eHat _ d₂).mpr (hC.symm ▸ Subtype.ext Sym2.eq_swap)
    rintro (⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩)
    · exact ⟨⟨.inr (.inr d₂), hd2,
          (mem_varScope_scalableClusterFG_dart_infTime G eHat d₂ i I).mpr rfl⟩,
        not_mem_varScope_scalableClusterFG_comp_infTime G eHat C i I⟩
    · exact ⟨⟨.inr (.inr d₁), hd1,
          (mem_varScope_scalableClusterFG_dart_infTime G eHat d₁ j I).mpr rfl⟩,
        not_mem_varScope_scalableClusterFG_comp_infTime G eHat C j I⟩
    · exact ⟨⟨.inr (.inr d₁), hd1,
          (mem_varScope_scalableClusterFG_dart_relSign G eHat d₁ d₁ I).mpr rfl⟩,
        not_mem_varScope_scalableClusterFG_comp_relSign G eHat C d₁ I⟩
    · exact ⟨⟨.inr (.inr d₂), hd2,
          (mem_varScope_scalableClusterFG_dart_relSign G eHat d₂ d₂ I).mpr rfl⟩,
        not_mem_varScope_scalableClusterFG_comp_relSign G eHat C d₂ I⟩

private noncomputable def scalableCompEdgeScopeRestEquiv {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    {C : G.ConnectedComponent} {i j : V} (hij : G.Adj i j)
    (hC : eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).factorScope (.inr (.inr (eHat C))) \
          (scalableClusterFG G eHat).varScope (.inl C)) ≃
      (CascadeProcess → TruncTime T_max) × (CascadeProcess → Fin 2) ×
        (CascadeProcess → TruncTime T_max) × (CascadeProcess → Fin 2) where
  toFun zRest :=
    (fun I ↦ zRest ⟨.infTime i I,
       (scalable_comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inl ⟨I, rfl⟩)⟩,
     fun I ↦ zRest ⟨.relSign ⟨(j, i), hij.symm⟩ I,
       (scalable_comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inr (Or.inr (Or.inr ⟨I, rfl⟩)))⟩,
     fun I ↦ zRest ⟨.infTime j I,
       (scalable_comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inr (Or.inl ⟨I, rfl⟩))⟩,
     fun I ↦ zRest ⟨.relSign ⟨(i, j), hij⟩ I,
       (scalable_comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inr (Or.inr (Or.inl ⟨I, rfl⟩)))⟩)
  invFun p c := match c with
    | ⟨.infTime k I, _⟩ => if k = i then p.1 I else p.2.2.1 I
    | ⟨.relSign d I, _⟩ => if d = ⟨(j, i), hij.symm⟩ then p.2.1 I else p.2.2.2 I
    | ⟨.obsW, hc⟩ | ⟨.initNode _, hc⟩ => False.elim (by
        rcases (scalable_comp_scopeDiff_mem_iff eHat hij hC _).mp hc with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  left_inv zRest := by
    have hji : j ≠ i := (G.ne_of_adj hij).symm
    have hdne : (⟨(i, j), hij⟩ : G.Dart) ≠ ⟨(j, i), hij.symm⟩ := fun h ↦
      (G.ne_of_adj hij) (congrArg (fun d : G.Dart ↦ d.fst) h)
    ext ⟨c, hc⟩; rcases (scalable_comp_scopeDiff_mem_iff eHat hij hC c).mp hc with
      ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ <;> simp [hji, hdne]
  right_inv p := by
    have hji : j ≠ i := (G.ne_of_adj hij).symm
    have hdne : (⟨(i, j), hij⟩ : G.Dart) ≠ ⟨(j, i), hij.symm⟩ := fun h ↦
      (G.ne_of_adj hij) (congrArg (fun d : G.Dart ↦ d.fst) h)
    rcases p with ⟨ti, sji, tj, sij⟩; simp [hji, hdne]

/-! ### 2. Appendix D Update Rules at Edge and Prior Factors (Rules (b), (d), and (e)) -/

section ScalableEdgeUpdateRules
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ)
  (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
  (lam : G.Dart → CascadeProcess → Bool → ℝ)
  (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
  (xTilde : V → Finset CascadeProcess)
  (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
include hG

/-- Rule (b): update rule of $m_{f'_{ij} \to v'_{j \to i}}$ (`eq:alg2:2:1`, `eq:alg2:2:2`). -/
theorem rawSumProductFactorStep_scalable_edge_dart (heHat : IsScalableEdgeChoice G eHat)
    (e : G.Dart) (w : TruncObsTime wMin wMax T_max) (ti : CascadeProcess → TruncTime T_max)
    (se : CascadeProcess → Fin 2) [DecidableEq G.edgeSet] :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inr ⟨e.edge, e.edge_mem⟩)) (.inr (.inr e))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (if (⟨e.edge, e.edge_mem⟩ : G.edgeSet) =
            eHat (scalableEdgeComponent G ⟨e.edge, e.edge_mem⟩) then
          m (.inl ()) (.inl (scalableEdgeComponent G ⟨e.edge, e.edge_mem⟩))
            ((scalableCompScopeEquiv G eHat wMin wMax T_max
              (scalableEdgeComponent G ⟨e.edge, e.edge_mem⟩)).symm w)
        else 1) *
        ∑ tj : CascadeProcess → TruncTime T_max, ∑ se' : CascadeProcess → Fin 2,
          psiDir lam e (fun I ↦ BoundedTime.toENat (tj I)) se (fun I ↦ BoundedTime.toENat (ti I)) *
            psiDir lam e.symm (fun I ↦ BoundedTime.toENat (ti I)) se'
              (fun I ↦ BoundedTime.toENat (tj I)) *
            m (.inr (.inl e.fst)) (.inr (.inr e.symm))
              ((scalableDartScopeEquiv G eHat wMin wMax T_max e.symm).symm (w, tj, se')) := by
  classical
  let FG := scalableClusterFG G eHat; let C := scalableEdgeComponent G ⟨e.edge, e.edge_mem⟩
  let u : G.edgeSet := ⟨e.edge, e.edge_mem⟩
  rw [rawSumProductFactorStep_def,
    ← (scalableEdgeScopeRestEquiv eHat wMin wMax T_max e).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun tj _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun se' _ ↦ ?_
  let zRest := (scalableEdgeScopeRestEquiv eHat wMin wMax T_max e).symm (tj, se')
  let zFull := (scalableGlobalCfgEquiv V G wMin wMax T_max).symm
    (w, default, (fun k ↦ if k = e.snd then ti else tj), (fun d ↦ if d = e then se else se'))
  have hphi : scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde
      (.inr (.inr u))
      (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) zRest) =
      psiDir lam e (fun I ↦ BoundedTime.toENat (tj I)) se (fun I ↦ BoundedTime.toENat (ti I)) *
        psiDir lam e.symm (fun I ↦ BoundedTime.toENat (ti I)) se'
          (fun I ↦ BoundedTime.toENat (tj I)) := by
    rw [scalableFactorPotential_glue hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde
      (.inr (.inr u)) (.inr (.inr e)) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
    · rw [scalableRawFactor_edge, psiUndirEdge_dart]
      simp [zFull, G.ne_of_adj e.adj, e.symm_ne]
    · rcases c with _ | u' | ⟨j, I⟩ | ⟨d, I⟩
      · simp [zFull]
      · exact absurd hv (not_mem_varScope_scalableClusterFG_dart_initNode G eHat e u')
      · simp only [mem_varScope_scalableClusterFG_dart_infTime] at hv; subst hv; simp [zFull]
      · simp only [mem_varScope_scalableClusterFG_dart_relSign] at hv; subst hv; simp [zFull]
    · rcases (scalable_edge_scopeDiff_mem_iff eHat e c).mp ⟨hf, hnv⟩ with ⟨I, rfl⟩ | ⟨I, rfl⟩ <;>
        simp [zFull, G.ne_of_adj e.adj, e.symm_ne, zRest, scalableEdgeScopeRestEquiv]
  have hadjSymm : FG.adj (.inr (.inr u)) (.inr (.inr e.symm)) :=
    (scalableClusterFG_adj_edge_dart G eHat u e.symm).mpr (Subtype.ext e.edge_symm)
  have hm_symm : (∏ g ∈ Finset.univ with FG.adj g (.inr (.inr e.symm)) ∧ g ≠ .inr (.inr u),
        m g (.inr (.inr e.symm)) (subRestrictCfg (FG.varScope_subset_factorScope hadjSymm)
          (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) zRest))) =
      m (.inr (.inl e.fst)) (.inr (.inr e.symm))
        ((scalableDartScopeEquiv G eHat wMin wMax T_max e.symm).symm (w, tj, se')) :=
    scalable_dart_other_msg_eq eHat wMin wMax T_max m (f := .inr (.inr u))
      (g := .inr (.inl e.fst)) hadjSymm
      ((scalableClusterFG_adj_node_dart G eHat e.fst e.symm).mpr rfl) (by simp) _ zRest w tj se'
      (by simp [glueCfg_mem])
      (fun _ ↦ by simp [glueCfg_notMem, G.ne_of_adj e.adj, zRest, scalableEdgeScopeRestEquiv])
      (fun _ ↦ by simp [glueCfg_notMem, e.symm_ne, zRest, scalableEdgeScopeRestEquiv])
  have hprod_v :
      (∏ v' : {v' : ScalableVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr (.inr e)},
        ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inr u),
          m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
            (glueCfg ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
              zRest))) =
      (if u = eHat C then m (.inl ()) (.inl C)
          ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) else 1) *
        m (.inr (.inl e.fst)) (.inr (.inr e.symm))
          ((scalableDartScopeEquiv G eHat wMin wMax T_max e.symm).symm (w, tj, se')) := by
    let vsym : {v' : ScalableVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr (.inr e)} :=
      ⟨.inr (.inr e.symm), hadjSymm, fun h ↦ e.symm_ne (Sum.inr.inj (Sum.inr.inj h))⟩
    by_cases huC : u = eHat C
    · have hadjC : FG.adj (.inr (.inr u)) (.inl C) :=
        (scalableClusterFG_adj_edge_inl G eHat u C).mpr huC.symm
      let vC : {v' : ScalableVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr (.inr e)} :=
        ⟨.inl C, hadjC, by simp⟩
      have huniv : (Finset.univ :
          Finset {v' : ScalableVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr (.inr e)}) =
          {vC, vsym} := by
        ext ⟨C' | i' | d', h1, h2⟩ <;> simp only [Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_iff]
        · exact Or.inl (Subtype.ext (congrArg Sum.inl
            (heHat.eq_scalableEdgeComponent_of_eq ((scalableClusterFG_adj_edge_inl G eHat u C').mp
              h1))))
        · exact absurd h1 (not_scalableClusterFG_adj_edge_init G eHat u i')
        · refine Or.inr (Subtype.ext ?_)
          have h1' := (scalableClusterFG_adj_edge_dart G eHat u d').mp h1
          rcases (SimpleGraph.dart_edge_eq_iff d' e).mp (congrArg Subtype.val h1') with
            rfl | rfl <;> first | rfl | exact absurd rfl h2
      rw [huniv, Finset.prod_pair (by simp [vC, vsym]), ite_eq_left_iff.mpr fun h ↦ absurd huC h]
      exact congrArg₂ (· * ·) (scalable_comp_other_msg_eq eHat wMin wMax T_max m
        (f := .inr (.inr u)) (g := .inl ()) hadjC
        (scalableClusterFG_adj_prior_inl G eHat C) (by simp) _ zRest w
        (by simp [glueCfg_mem])) hm_symm
    · have huniv : (Finset.univ :
          Finset {v' : ScalableVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr (.inr e)}) =
          {vsym} := by
        ext ⟨C' | i' | d', h1, h2⟩ <;> simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        · have h1' := (scalableClusterFG_adj_edge_inl G eHat u C').mp h1
          exact absurd (heHat.eq_scalableEdgeComponent_of_eq h1' ▸ h1').symm huC
        · exact absurd h1 (not_scalableClusterFG_adj_edge_init G eHat u i')
        · ext1
          have h1' := (scalableClusterFG_adj_edge_dart G eHat u d').mp h1
          rcases (SimpleGraph.dart_edge_eq_iff d' e).mp (congrArg Subtype.val h1') with
            rfl | rfl <;> first | rfl | exact absurd rfl h2
      rw [huniv, Finset.prod_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h huC, one_mul]
      exact hm_symm
  rw [hphi, hprod_v]; ring

/-- Rule (d): update rule of $m_{f'_{\hat{e}^{(C)}} \to v'_C}$ (`eq:alg2:3`). -/
theorem rawSumProductFactorStep_scalable_edge_comp (heHat : IsScalableEdgeChoice G eHat)
    {C : G.ConnectedComponent} {i j : V} (hij : G.Adj i j)
    (hC : eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) (w : TruncObsTime wMin wMax T_max) :
    let d₁ : G.Dart := ⟨(i, j), hij⟩; let d₂ : G.Dart := ⟨(j, i), hij.symm⟩
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inr (.inr (eHat C))) (.inl C) ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) =
      ∑ ti : CascadeProcess → TruncTime T_max, ∑ sji : CascadeProcess → Fin 2,
        ∑ tj : CascadeProcess → TruncTime T_max, ∑ sij : CascadeProcess → Fin 2,
          psiDir lam d₁ (fun I ↦ BoundedTime.toENat (ti I)) sij
              (fun I ↦ BoundedTime.toENat (tj I)) *
            psiDir lam d₂ (fun I ↦ BoundedTime.toENat (tj I)) sji
              (fun I ↦ BoundedTime.toENat (ti I)) *
            m (.inr (.inl i)) (.inr (.inr d₂))
              ((scalableDartScopeEquiv G eHat wMin wMax T_max d₂).symm (w, ti, sji)) *
            m (.inr (.inl j)) (.inr (.inr d₁))
              ((scalableDartScopeEquiv G eHat wMin wMax T_max d₁).symm (w, tj, sij)) := by
  classical
  let d₁ : G.Dart := ⟨(i, j), hij⟩; let d₂ : G.Dart := ⟨(j, i), hij.symm⟩
  let FG := scalableClusterFG G eHat; have hij_ne : i ≠ j := G.ne_of_adj hij
  have hd_ne : d₁ ≠ d₂ := fun h ↦ hij_ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hd1 : FG.adj (.inr (.inr (eHat C))) (.inr (.inr d₁)) :=
    (scalableClusterFG_adj_edge_dart G eHat _ d₁).mpr hC.symm
  have hd2 : FG.adj (.inr (.inr (eHat C))) (.inr (.inr d₂)) :=
    (scalableClusterFG_adj_edge_dart G eHat _ d₂).mpr (hC.symm ▸ Subtype.ext Sym2.eq_swap)
  rw [rawSumProductFactorStep_def,
    ← (scalableCompEdgeScopeRestEquiv eHat wMin wMax T_max hij hC).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ti _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sji _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun tj _ ↦ Finset.sum_congr rfl fun sij _ ↦ ?_
  let zRest := (scalableCompEdgeScopeRestEquiv eHat wMin wMax T_max hij hC).symm (ti, sji, tj, sij)
  let zFull := (scalableGlobalCfgEquiv V G wMin wMax T_max).symm
    (w, default, (fun k ↦ if k = i then ti else tj), (fun d ↦ if d = d₂ then sji else sij))
  have hphi : scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde
      (.inr (.inr (eHat C)))
      (glueCfg ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) zRest) =
      psiDir lam d₁ (fun I ↦ BoundedTime.toENat (ti I)) sij (fun I ↦ BoundedTime.toENat (tj I)) *
        psiDir lam d₂ (fun I ↦ BoundedTime.toENat (tj I)) sji
          (fun I ↦ BoundedTime.toENat (ti I)) := by
    rw [scalableFactorPotential_glue hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde
      (.inr (.inr (eHat C))) (.inl C) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
    · rw [scalableRawFactor_edge, hC, psiUndirEdge_mk G lam _ _ hij]
      have hds1 : (⟨(i, j), hij⟩ : G.Dart) = d₁ := rfl
      have hds2 : (⟨(j, i), hij.symm⟩ : G.Dart) = d₂ := rfl
      rw [hds1, hds2]; simp [zFull, hij_ne.symm, hd_ne]
    · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩
      · simp [zFull]
      · exact absurd hv (by simp)
      · exact absurd hv (by simp)
      · exact absurd hv (by simp)
    · rcases (scalable_comp_scopeDiff_mem_iff eHat hij hC c).mp ⟨hf, hnv⟩ with
        ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩
      · simp [zFull, zRest, scalableCompEdgeScopeRestEquiv]
      · simp [zFull, zRest, scalableCompEdgeScopeRestEquiv, hij_ne.symm]
      · dsimp only [zFull, zRest, scalableCompEdgeScopeRestEquiv]
        rw [scalableGlobalCfgEquiv_symm_relSign, ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne).symm
      · simp [zFull, zRest, scalableCompEdgeScopeRestEquiv, d₂]
  have hprod :
      (∏ v' : {v' : ScalableVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C},
        ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inr (eHat C)),
          m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
            (glueCfg ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) zRest))) =
      m (.inr (.inl i)) (.inr (.inr d₂))
          ((scalableDartScopeEquiv G eHat wMin wMax T_max d₂).symm (w, ti, sji)) *
        m (.inr (.inl j)) (.inr (.inr d₁))
          ((scalableDartScopeEquiv G eHat wMin wMax T_max d₁).symm (w, tj, sij)) := by
    let v₂ : {v' : ScalableVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C} :=
      ⟨.inr (.inr d₂), hd2, by simp⟩
    let v₁ : {v' : ScalableVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C} :=
      ⟨.inr (.inr d₁), hd1, by simp⟩
    have huniv : (Finset.univ :
        Finset {v' : ScalableVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C}) =
        {v₂, v₁} := by
      ext ⟨C' | i' | d', h1, h2⟩ <;> simp only [Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_iff]
      · exact absurd (congrArg Sum.inl
          (heHat.injective ((scalableClusterFG_adj_edge_inl G eHat _ C').mp h1))) h2
      · exact absurd h1 (not_scalableClusterFG_adj_edge_init G eHat _ i')
      · have h1' := (scalableClusterFG_adj_edge_dart G eHat _ d').mp h1
        rcases (SimpleGraph.dart_edge_eq_mk'_iff.mp (congrArg Subtype.val (h1'.trans hC))) with
          h | h <;> [right; left] <;>
          exact Subtype.ext (congrArg (Sum.inr ∘ Sum.inr) (Dart.ext _ _ h))
    rw [huniv, Finset.prod_pair (fun h ↦
      hd_ne (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))).symm)]
    refine congrArg₂ (· * ·)
      (scalable_dart_other_msg_eq eHat wMin wMax T_max m (f := .inr (.inr (eHat C)))
        (g := .inr (.inl i)) hd2 ((scalableClusterFG_adj_node_dart G eHat i d₂).mpr rfl)
        (by simp) _ zRest w ti sji (by simp [glueCfg_mem])
        (fun _ ↦ by simp [glueCfg_notMem, zRest, scalableCompEdgeScopeRestEquiv, d₂])
        (fun _ ↦ by simp [glueCfg_notMem, zRest, scalableCompEdgeScopeRestEquiv, d₂]))
      (scalable_dart_other_msg_eq eHat wMin wMax T_max m (f := .inr (.inr (eHat C)))
        (g := .inr (.inl j)) hd1 ((scalableClusterFG_adj_node_dart G eHat j d₁).mpr rfl)
        (by simp) _ zRest w tj sij (by simp [glueCfg_mem])
        (fun _ ↦ by simp [glueCfg_notMem, zRest, scalableCompEdgeScopeRestEquiv, d₁, hij_ne.symm])
        (fun _ ↦ by rw [glueCfg_notMem _ _ (by simp)]
                    dsimp only [zRest, scalableCompEdgeScopeRestEquiv]
                    exact ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne))
  rw [hphi, hprod]; ring

/-- Rule (e): update rule of $m_{f'_W \to v'_C}$ (`eq:alg2:5`). -/
theorem rawSumProductFactorStep_scalable_prior_comp (C : G.ConnectedComponent)
    (w : TruncObsTime wMin wMax T_max) [DecidableEq G.ConnectedComponent] :
    rawSumProductFactorStep (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) m
        (.inl ()) (.inl C) ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) =
      reducedObsPrior fW wMin wMax (T_max + 1) w *
        ∏ C' ∈ Finset.univ.erase C,
          m (.inr (.inr (eHat C'))) (.inl C')
            ((scalableCompScopeEquiv G eHat wMin wMax T_max C').symm w) := by
  classical
  let FG := scalableClusterFG G eHat
  have hdiff : FG.factorScope (.inl ()) \ FG.varScope (.inl C) = ∅ := by
    ext c; simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨C' | i' | d, hv, hvc⟩ hnot
    · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩
      · exact absurd (mem_varScope_scalableClusterFG_comp_obsW G eHat C) hnot
      · exact absurd hvc (not_mem_varScope_scalableClusterFG_comp_initNode G eHat C' u)
      · exact absurd hvc (not_mem_varScope_scalableClusterFG_comp_infTime G eHat C' _ _)
      · exact absurd hvc (not_mem_varScope_scalableClusterFG_comp_relSign G eHat C' _ _)
    · exact absurd hv (not_scalableClusterFG_adj_prior_inr G eHat _)
    · exact absurd hv (not_scalableClusterFG_adj_prior_inr G eHat _)
  let zRest₀ : ScopedCfg (ScalableState V G wMin wMax T_max)
      (FG.factorScope (.inl ()) \ FG.varScope (.inl C)) := fun ⟨_, hc⟩ ↦
    False.elim (by rw [hdiff] at hc; exact hc)
  have _ : Unique (ScopedCfg (ScalableState V G wMin wMax T_max)
      (FG.factorScope (.inl ()) \ FG.varScope (.inl C))) :=
    ⟨⟨zRest₀⟩, fun _ ↦ funext fun ⟨_, hc⟩ ↦ False.elim (by rw [hdiff] at hc; exact hc)⟩
  rw [rawSumProductFactorStep_def, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : ScopedCfg (ScalableState V G wMin wMax T_max)
      (FG.factorScope (.inl ()) \ FG.varScope (.inl C))) = zRest₀ from Subsingleton.elim _ _]
  let zFull := (scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, default, default, default)
  have hphi : scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde (.inl ())
      (glueCfg ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) zRest₀) =
      reducedObsPrior fW wMin wMax (T_max + 1) w := by
    rw [scalableFactorPotential_glue hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde (.inl ())
      (.inl C) _ zRest₀ zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
    · simp [zFull]
    · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩ <;> simp [zFull] at hv ⊢
    · exact False.elim (by
        have hmem : c ∈ FG.factorScope (.inl ()) \ FG.varScope (.inl C) := ⟨hf, hnv⟩
        rw [hdiff] at hmem; exact hmem)
  have hprod :
      (∏ v' : {v' : ScalableVar V G // FG.adj (.inl ()) v' ∧ v' ≠ .inl C},
        ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inl (),
          m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
            (glueCfg ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) zRest₀))) =
      ∏ C' ∈ Finset.univ.erase C, m (.inr (.inr (eHat C'))) (.inl C')
        ((scalableCompScopeEquiv G eHat wMin wMax T_max C').symm w) := by
    let eqv : {v' : ScalableVar V G // FG.adj (.inl ()) v' ∧ v' ≠ .inl C} ≃
        {C' : G.ConnectedComponent // C' ∈ Finset.univ.erase C} :=
      { toFun := fun | ⟨.inl C', _, h2⟩ => ⟨C', Finset.mem_erase.mpr
                         ⟨fun h ↦ h2 (congrArg Sum.inl h), Finset.mem_univ _⟩⟩
                     | ⟨.inr v, h1, _⟩ => False.elim
                         (not_scalableClusterFG_adj_prior_inr G eHat v h1)
        invFun := fun C' ↦
          ⟨.inl C'.1, scalableClusterFG_adj_prior_inl G eHat C'.1,
            fun h ↦ (Finset.mem_erase.mp C'.2).1 (Sum.inl.inj h)⟩
        left_inv := fun | ⟨.inl _, _, _⟩ => rfl
                        | ⟨.inr v, h1, _⟩ => False.elim
                            (not_scalableClusterFG_adj_prior_inr G eHat v h1)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Finset.prod_coe_sort (Finset.univ.erase C), ← eqv.symm.prod_comp]
    refine Finset.prod_congr rfl fun C' _ ↦ ?_
    exact scalable_comp_other_msg_eq eHat wMin wMax T_max m (f := .inl ())
      (g := .inr (.inr (eHat C'.1))) (scalableClusterFG_adj_prior_inl G eHat C'.1)
      ((scalableClusterFG_adj_edge_inl G eHat _ C'.1).mpr rfl) (by simp) _ zRest₀ w
      (by simp [glueCfg_mem])
  rw [hphi, hprod]

end ScalableEdgeUpdateRules

end

end Papers.arxiv_2310_19138
