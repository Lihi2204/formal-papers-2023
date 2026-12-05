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

public import Papers.arxiv_2310_19138.ExactMarginalization
public import Papers.arxiv_2310_19138.ScalableFactorGraph

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Scalable Posterior Exactness, Resampled Measure Bridges, and Distributive Helpers

This module formalizes exact belief-propagation posterior recovery, mean-field product optimality,
conditional resampled-measure bridges, and shared Appendix D distributive helpers for
`scalableClusterFG` ($G_{\Gamma'}$) from Section V-D/E (`Sections/inference_2.tex`) and
Appendix D (`Sections/app_bpequations_2.tex`) of Khan, Mu, Moharrami, and Subramanian
(`arXiv:2310.19138v1`) under standard Lean axioms:

1. **Exact Finite-Step Posterior Recovery (`eq:posteriorbeliefs_2`)**:
   `clusterBelief_scalableClusterFG_init_eq`, `clusterBelief_scalableClusterFG_init_eq_msg`,
   `rawClusterBelief_scalableClusterFG_dart_eq_mul`, `clusterBelief_scalableClusterFG_dart_eq`,
   `marginal_clusterBelief_scalableClusterFG_dart_eq`, and the mean-field product maximizer
   characterization (`scalable_meanField_prod_max`, `scalable_meanField_prod_le`,
   `eq:x0meanfield2`).
2. **Conditional Resampled-Measure Bridges (`eq:p'xi0`, `eq:posteriorbeliefs_2`)**:
   `clusterBelief_scalableClusterFG_init_eq_cond_resampledMeasure` and
   `marginal_clusterBelief_scalableClusterFG_dart_eq_cond_resampledMeasure`.
3. **Shared Appendix D Helpers (`Sections/app_bpequations_2.tex`)**: `scalablePhi`,
   `scalablePhi_apply`, `scalableFactorPotential_glue`, `scalable_dart_other_msg_eq`,
   `scalable_comp_other_msg_eq`, and `scalable_distLaw_prod_sum_ite`.
-/

namespace Papers.arxiv_2310_19138

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

public section

/-! ### 1. Exact Posterior Beliefs and Mean-Field Product Maximizer -/

private lemma sum_scalableGlobalWeight_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess)
    [Fintype (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c)]
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → TruncTime T_max)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)]
    (g : (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) → Prop) [DecidablePred g] :
    (∑ z : (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c),
      if g z then globalFactorWeight (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) z else 0) =
      ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if g ((scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, x0, t, s)) then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0 := by
  classical
  have hsub : (∑ z : (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c),
      if g z then globalFactorWeight (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) z else 0) =
      ∑ p : TruncObsTime wMin wMax T_max × (V → Finset CascadeProcess) ×
          (V → CascadeProcess → TruncTime T_max) × (G.Dart → CascadeProcess → Fin 2),
        if g ((scalableGlobalCfgEquiv V G wMin wMax T_max).symm p) then
          globalFactorWeight (scalableClusterFG G eHat)
            (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde)
            ((scalableGlobalCfgEquiv V G wMin wMax T_max).symm p) else 0 := by
    convert ((scalableGlobalCfgEquiv V G wMin wMax T_max).symm.sum_comp _).symm
  rw [hsub, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun x0 _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [globalFactorWeight_scalableClusterFG_eq_globalGammaPrime hG,
    scalableGlobalCfgEquiv_symm_obsW, scalableGlobalCfgEquiv_symm_initNode,
    scalableGlobalCfgEquiv_symm_infTime, scalableGlobalCfgEquiv_symm_relSign]

private lemma clusterBelief_scalableClusterFG_aux {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G) (hAcyc : G.IsAcyclic)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsScalableEdgeChoice G eHat)
    {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    {fX0_node : V → Finset CascadeProcess → ℝ} (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    {lam : G.Dart → CascadeProcess → Bool → ℝ} (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ} (hfObs : ∀ i x y, 0 ≤ fObs i x y)
    (xTilde : V → Finset CascadeProcess)
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → TruncTime T_max)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)]
    (hZ : 0 < ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
      ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
        globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s)
    {k : ℕ} (hk : ((scalableClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (v : ScalableVar V G)
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max) ((scalableClusterFG G eHat).varScope v))
    (Q : TruncObsTime wMin wMax T_max → (V → Finset CascadeProcess) →
      (V → CascadeProcess → TruncTime T_max) → (G.Dart → CascadeProcess → Fin 2) → Prop)
    [∀ w x0 t s, Decidable (Q w x0 t s)]
    (hcond : ∀ w x0 t s,
      (restrictCfg ((scalableClusterFG G eHat).varScope v)
        ((scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, x0, t, s)) = zv) ↔ Q w x0 t s) :
    clusterBelief (scalableClusterFG G eHat)
        ((sumProductFactorStep (scalableClusterFG G eHat)
          (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde))^[k]
          unitFactorMessage) v zv =
      (∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if Q w x0 t s then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0) /
      (∑ w' : TruncObsTime wMin wMax T_max, ∑ x0' : V → Finset CascadeProcess,
        ∑ t' : V → CascadeProcess → TruncTime T_max, ∑ s' : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w' x0' t' s') := by
  classical
  have hZeq : (∑ z : (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c),
      globalFactorWeight (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) z) =
      ∑ w' : TruncObsTime wMin wMax T_max, ∑ x0' : V → Finset CascadeProcess,
        ∑ t' : V → CascadeProcess → TruncTime T_max, ∑ s' : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w' x0' t' s' := by
    simpa only [↓reduceIte] using sum_scalableGlobalWeight_eq hG eHat fW wMin wMax T_max fX0_node
      lam fObs xTilde (fun _ ↦ True)
  rw [clusterBelief_iterate_sumProductFactorStep_eq
    ((isTree_scalableClusterFG_iff_isAcyclic hG heHat).mpr hAcyc)
    (hasRunningIntersection_scalableClusterFG hG heHat) (varScope_cover_scalableClusterFG hG eHat)
    (scalableFactorPotential_nonneg G eHat hfW wMin wMax T_max hfX0 hlam hfObs xTilde) (hZeq ▸ hZ)
    hk v zv, hZeq]
  congr 1; rw [sum_scalableGlobalWeight_eq hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x0 _ ↦
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ if_congr (hcond w x0 t s) rfl rfl

/-- Exact finite-step recovery of the single-node initial-state marginal `q'_{x_i^(0)}` at leaf
cluster $v'_i$ of $G_{\Gamma'}$ when `G` is acyclic (`eq:posteriorbeliefs_2`). -/
theorem clusterBelief_scalableClusterFG_init_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (hAcyc : G.IsAcyclic) {eHat : G.ConnectedComponent → G.edgeSet}
    (heHat : IsScalableEdgeChoice G eHat) {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) {fX0_node : V → Finset CascadeProcess → ℝ}
    (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i) {lam : G.Dart → CascadeProcess → Bool → ℝ}
    (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (xTilde : V → Finset CascadeProcess)
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → TruncTime T_max)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)]
    (hZ : 0 < ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
      ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
        globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s)
    {k : ℕ} (hk : ((scalableClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (i : V) (x0i : Finset CascadeProcess) :
    clusterBelief (scalableClusterFG G eHat)
        ((sumProductFactorStep (scalableClusterFG G eHat)
          (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde))^[k]
          unitFactorMessage)
        (.inr (.inl i)) ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i) =
      (∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if x0 i = x0i then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0) /
      (∑ w' : TruncObsTime wMin wMax T_max, ∑ x0' : V → Finset CascadeProcess,
        ∑ t' : V → CascadeProcess → TruncTime T_max, ∑ s' : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w' x0' t' s') := by
  classical
  exact clusterBelief_scalableClusterFG_aux hG hAcyc heHat hfW wMin wMax T_max hfX0 hlam hfObs
    xTilde hZ hk (.inr (.inl i)) ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i)
    (fun _ x0 _ _ ↦ x0 i = x0i) fun w x0 t s ↦ by
      rw [(scalableInitScopeEquiv G eHat wMin wMax T_max i).eq_symm_apply,
        scalableInitScopeEquiv_restrictCfg, scalableGlobalCfgEquiv_symm_initNode]

/-- Because leaf cluster $v'_i$ is adjacent solely to factor $f'_i$, `clusterBelief` at $v'_i$
coincides with the normalized incoming message `m (.inr (.inl i)) (.inr (.inl i))`
(`eq:posteriorbeliefs_2`). -/
theorem clusterBelief_scalableClusterFG_init_eq_msg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (eHat : G.ConnectedComponent → G.edgeSet)
    (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    (i : V) [Fintype (ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inr (.inl i))))]
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inr (.inl i)))) :
    clusterBelief (scalableClusterFG G eHat) m (.inr (.inl i)) zv =
      normalizeTable (m (.inr (.inl i)) (.inr (.inl i))) zv := by
  classical
  have hraw : rawClusterBelief (scalableClusterFG G eHat) m (.inr (.inl i)) =
      m (.inr (.inl i)) (.inr (.inl i)) := by
    ext zv'; rw [rawClusterBelief_apply]
    refine Finset.prod_eq_single (Sum.inr (Sum.inl i)) (fun g hg hgne ↦ ?_)
      (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (scalableClusterFG_adj_node_init G eHat i i).mpr rfl⟩)))
    have hadj : (scalableClusterFG G eHat).adj g (.inr (.inl i)) := (Finset.mem_filter.mp hg).2
    rcases g with ⟨⟩ | j | u
    · exact absurd hadj (not_scalableClusterFG_adj_prior_inr G eHat _)
    · exact absurd (congrArg (Sum.inr ∘ Sum.inl)
        ((scalableClusterFG_adj_node_init G eHat j i).mp hadj).symm) hgne
    · exact absurd hadj (not_scalableClusterFG_adj_edge_init G eHat u i)
  rw [clusterBelief_def, hraw]

/-- Unnormalized belief at dart cluster $v'_{j \to i}$ equals the product of the two incoming
messages from $f'_i$ and $f'_{ij}$ (`eq:posteriorbeliefs_2`). -/
theorem rawClusterBelief_scalableClusterFG_dart_eq_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (eHat : G.ConnectedComponent → G.edgeSet)
    (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    (e : G.Dart)
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inr (.inr e)))) :
    rawClusterBelief (scalableClusterFG G eHat) m (.inr (.inr e)) zv =
      m (.inr (.inl e.snd)) (.inr (.inr e)) zv *
        m (.inr (.inr ⟨e.edge, e.edge_mem⟩)) (.inr (.inr e)) zv := by
  classical
  rw [rawClusterBelief_apply]
  have hfilt : (Finset.univ.filter fun f : ScalableFactor V G ↦
      (scalableClusterFG G eHat).adj f (.inr (.inr e))) =
      {.inr (.inl e.snd), .inr (.inr ⟨e.edge, e.edge_mem⟩)} := by
    ext (u₀ | j | u)
    · cases u₀; simp
    · simp [eq_comm]
    · simp [eq_comm]
  rw [hfilt, Finset.prod_pair (by simp)]

/-- Exact finite-step recovery of the `(w, t_i, s_{j → i})` posterior belief at any dart cluster
$v'_{j \to i}$ of $G_{\Gamma'}$ when `G` is acyclic (`eq:posteriorbeliefs_2`). -/
theorem clusterBelief_scalableClusterFG_dart_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (hAcyc : G.IsAcyclic) {eHat : G.ConnectedComponent → G.edgeSet}
    (heHat : IsScalableEdgeChoice G eHat) {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) {fX0_node : V → Finset CascadeProcess → ℝ}
    (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i) {lam : G.Dart → CascadeProcess → Bool → ℝ}
    (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (xTilde : V → Finset CascadeProcess)
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → TruncTime T_max)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)]
    (hZ : 0 < ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
      ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
        globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s)
    {k : ℕ} (hk : (scalableClusterFG G eHat).toSimpleGraph.diam ≤ k)
    (e : G.Dart) (w : TruncObsTime wMin wMax T_max)
    (ti : CascadeProcess → TruncTime T_max) (se : CascadeProcess → Fin 2) :
    clusterBelief (scalableClusterFG G eHat)
        ((sumProductFactorStep (scalableClusterFG G eHat)
          (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde))^[k]
          unitFactorMessage)
        (.inr (.inr e)) ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se)) =
      (∑ x0 : V → Finset CascadeProcess, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t e.snd = ti ∧ s e = se then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0) /
      (∑ w' : TruncObsTime wMin wMax T_max, ∑ x0' : V → Finset CascadeProcess,
        ∑ t' : V → CascadeProcess → TruncTime T_max, ∑ s' : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w' x0' t' s') := by
  classical
  have hk' : ((scalableClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k := by omega
  rw [clusterBelief_scalableClusterFG_aux hG hAcyc heHat hfW wMin wMax T_max hfX0 hlam hfObs
    xTilde hZ hk' (.inr (.inr e))
    ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se))
    (fun w' _ t' s' ↦ w' = w ∧ t' e.snd = ti ∧ s' e = se) fun w' x0' t' s' ↦ by
      rw [(scalableDartScopeEquiv G eHat wMin wMax T_max e).eq_symm_apply,
        scalableDartScopeEquiv_restrictCfg, scalableGlobalCfgEquiv_symm_obsW]
      simp [scalableGlobalCfgEquiv_symm_infTime, scalableGlobalCfgEquiv_symm_relSign]]
  congr 1
  have h1 : ∀ w' : TruncObsTime wMin wMax T_max,
      (∑ x0' : V → Finset CascadeProcess, ∑ t' : V → CascadeProcess → TruncTime T_max,
        ∑ s' : G.Dart → CascadeProcess → Fin 2,
          if w' = w ∧ t' e.snd = ti ∧ s' e = se then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w' x0' t' s' else 0) =
      if w' = w then ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t e.snd = ti ∧ s e = se then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0
      else 0 := fun w' ↦ by
    by_cases hw : w' = w
    · subst hw; simp
    · simp [hw]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left_iff.mpr fun h ↦ absurd True.intro h]

private lemma sum_swap23 {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] (F : A → B → C → D → E → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, F a b c d e := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ p : A × B, ∑ q : C × D × E, F p.1 p.2 q.1 q.2.1 q.2.2 := by simp_rw [Fintype.sum_prod_type]
  rw [h1, Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]

private lemma sum_ite_pair_collapse {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Prop) [Decidable P] (a₀ : α) (b₀ : β) (W : ℝ) :
    (∑ a : α, ∑ b : β, if P ∧ a = a₀ ∧ b = b₀ then W else 0) = if P then W else 0 := by
  by_cases hP : P
  · simp [hP, ite_and]
  · simp [hP]

/-- Exact finite-step recovery of the single-process infection-time posterior marginal
`q'_{t_i^I}` by marginalizing the dart belief at any incoming dart $e$ with $e.\mathrm{snd} = i$
over `(w, t_i^{I.other}, s_{j → i})` (`eq:posteriorbeliefs_2`). -/
theorem marginal_clusterBelief_scalableClusterFG_dart_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (hAcyc : G.IsAcyclic) {eHat : G.ConnectedComponent → G.edgeSet}
    (heHat : IsScalableEdgeChoice G eHat) {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) {fX0_node : V → Finset CascadeProcess → ℝ}
    (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i) {lam : G.Dart → CascadeProcess → Bool → ℝ}
    (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (xTilde : V → Finset CascadeProcess)
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → TruncTime T_max)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)]
    (hZ : 0 < ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
      ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
        globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s)
    {k : ℕ} (hk : (scalableClusterFG G eHat).toSimpleGraph.diam ≤ k)
    {i : V} {e : G.Dart} (he : e.snd = i) (I : CascadeProcess) (tau : TruncTime T_max) :
    (∑ w : TruncObsTime wMin wMax T_max, ∑ tOther : TruncTime T_max,
      ∑ se : CascadeProcess → Fin 2,
        clusterBelief (scalableClusterFG G eHat)
          ((sumProductFactorStep (scalableClusterFG G eHat)
            (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde))^[k]
            unitFactorMessage)
          (.inr (.inr e)) ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm
            (w, (fun J ↦ if J = I then tau else tOther), se))) =
      (∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tau then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0) /
      (∑ w' : TruncObsTime wMin wMax T_max, ∑ x0' : V → Finset CascadeProcess,
        ∑ t' : V → CascadeProcess → TruncTime T_max, ∑ s' : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w' x0' t' s') := by
  classical
  simp_rw [clusterBelief_scalableClusterFG_dart_eq hG hAcyc heHat hfW wMin wMax T_max hfX0 hlam
    hfObs xTilde hZ hk e, ← Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hin : ∀ (tO : TruncTime T_max) (se : CascadeProcess → Fin 2),
      (∑ x0 : V → Finset CascadeProcess, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t e.snd = (fun J ↦ if J = I then tau else tO) ∧ s e = se then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0) =
      ∑ x0 : V → Finset CascadeProcess, ∑ t : V → CascadeProcess → TruncTime T_max,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tau ∧ tO = t e.snd I.other ∧ se = s e then
            globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s else 0 := by
    intro tO se
    refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun s _ ↦ if_congr ?_ rfl rfl
    subst he; constructor
    · rintro ⟨ht, hs⟩
      exact ⟨by simpa using congrFun ht I, by simpa using (congrFun ht I.other).symm, hs.symm⟩
    · rintro ⟨hI, hO, hs⟩; refine ⟨funext fun J ↦ ?_, hs.symm⟩
      by_cases hJI : J = I
      · subst hJI; simp [hI]
      · have hJO : I.other = J := by cases J <;> cases I <;> first | exact absurd rfl hJI | simp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJI, ← hJO, hO]
  simp_rw [hin]
  rw [sum_swap23]
  refine Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ sum_ite_pair_collapse (t i I = tau) (t e.snd I.other) (s e) _

/-- Mean-field product maximizer characterization (`eq:x0meanfield2`): if each `xHat0 i` maximizes
the nonnegative marginal `q' i`, then `xHat0` maximizes the product `∏ i, q' i (x0 i)`;
conversely, whenever `0 < ∏ i, q' i (xHat0 i)`, `xHat0` maximizes the product iff each `xHat0 i`
maximizes `q' i`. -/
theorem scalable_meanField_prod_max {V : Type*} [Fintype V]
    {q' : V → Finset CascadeProcess → ℝ} (hq : ∀ i x0i, 0 ≤ q' i x0i)
    (xHat0 : V → Finset CascadeProcess) (hpos : 0 < ∏ i : V, q' i (xHat0 i)) :
    (∀ i x0i, q' i x0i ≤ q' i (xHat0 i)) ↔
      ∀ x0 : V → Finset CascadeProcess, ∏ i : V, q' i (x0 i) ≤ ∏ i : V, q' i (xHat0 i) := by
  classical
  refine ⟨fun hmax x0 ↦ Finset.prod_le_prod₀ (fun i _ ↦ hq i (x0 i)) (fun i _ ↦ hmax i (x0 i)),
    fun hprod i x0i ↦ ?_⟩
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, q' j (xHat0 j) := Finset.prod_pos fun j _ ↦
    lt_of_le_of_ne (hq j (xHat0 j)) (Ne.symm fun hj0 ↦ hpos.ne'
      (Finset.prod_eq_zero (Finset.mem_univ j) hj0))
  let x0' : V → Finset CascadeProcess := fun j ↦ if j = i then x0i else xHat0 j
  have hle := hprod x0'
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ q' j (xHat0 j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ q' j (x0' j)) (Finset.mem_univ i)] at hle
  have hrest_eq : (∏ j ∈ Finset.univ.erase i, q' j (x0' j)) =
      ∏ j ∈ Finset.univ.erase i, q' j (xHat0 j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [x0', (Finset.mem_erase.mp hj).1]
  rw [hrest_eq, show x0' i = x0i by simp [x0']] at hle; exact le_of_mul_le_mul_right hle hrest_pos

/-- Forward mean-field product monotonicity without positivity assumption (`eq:x0meanfield2`). -/
theorem scalable_meanField_prod_le {V : Type*} [Fintype V]
    {q' : V → Finset CascadeProcess → ℝ} (hq : ∀ i x0i, 0 ≤ q' i x0i)
    (xHat0 : V → Finset CascadeProcess) (hmax : ∀ i x0i, q' i x0i ≤ q' i (xHat0 i))
    (x0 : V → Finset CascadeProcess) :
    ∏ i : V, q' i (x0 i) ≤ ∏ i : V, q' i (xHat0 i) :=
  Finset.prod_le_prod₀ (fun i _ ↦ hq i (x0 i)) (fun i _ ↦ hmax i (x0 i))

/-! ### 2. Conditional Resampled-Measure Bridges -/

private lemma toReal_obsEvent_tmaxEvent_pos_of_resampledMeasure
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G) (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
    (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
    (xTilde : V → Finset CascadeProcess)
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
        ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
          ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
            globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
              (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s ∧
      0 < ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
            (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s := by
  have hZeq : (diffusionMeasure G P_X0 P_W lam hlam P_obs
        (obsEvent xTilde ∩ tmaxEvent G T_max)).toReal =
      ∑ w : TruncObsTime wMin wMax T_max, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → TruncTime T_max, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGammaPrime G (fun u ↦ (P_W u).toReal) wMin wMax T_max fX0_node lam
            (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s := by
    rw [toReal_diffusionMeasure_obsEvent_tmaxEvent_eq_sum_globalGammaPrime hG P_X0 P_W hPW lam hlam
      P_obs T_max fX0_node hX0 xTilde, Finset.sum_comm]
  have hobs_ne : diffusionMeasure G P_X0 P_W lam hlam P_obs
      (obsEvent xTilde ∩ tmaxEvent G T_max) ≠ 0 := fun hzero ↦ hobs <| by
    rw [resampledMeasure_def, ProbabilityTheory.cond_apply (s := tmaxEvent G T_max) trivial,
      Set.inter_comm, hzero, mul_zero]
  refine ⟨hZeq, hZeq ▸ ENNReal.toReal_pos hobs_ne
    (measure_ne_top (diffusionMeasure G P_X0 P_W lam hlam P_obs) _)⟩

/-- Direct measure-bridge theorem connecting `clusterBelief` at leaf cluster $v'_i$ to the
`T_max`-resampled single-node initial-state posterior
$\mathbb{P}'(X_i^{(0)} = x_i^{(0)} \mid \mathcal{O}_n)$ (`eq:posteriorbeliefs_2`, `eq:p'xi0`). -/
theorem clusterBelief_scalableClusterFG_init_eq_cond_resampledMeasure
    {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G) (hAcyc : G.IsAcyclic)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsScalableEdgeChoice G eHat)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (fW : ℕ → ℝ) (hfW : ∀ u, fW u = (P_W u).toReal)
    (fX0_node : V → Finset CascadeProcess → ℝ) (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (hfObs : ∀ j y x, fObs j y x = (P_obs j x y).toReal)
    (xTilde : V → Finset CascadeProcess)
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0)
    {k : ℕ} (hk : ((scalableClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (i : V) (x0i : Finset CascadeProcess) :
    clusterBelief (scalableClusterFG G eHat)
        ((sumProductFactorStep (scalableClusterFG G eHat)
          (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde))^[k]
          unitFactorMessage)
        (.inr (.inl i)) ((scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i) =
      (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde) {ω | ω.init i = x0i}).toReal := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  have hfW_eq : fW = fun u ↦ (P_W u).toReal := funext hfW
  have hfObs_eq : fObs = fun j y x ↦ (P_obs j x y).toReal := by ext j y x; exact hfObs j y x
  subst hfW_eq hfObs_eq
  obtain ⟨hZeq, hZpos⟩ := toReal_obsEvent_tmaxEvent_pos_of_resampledMeasure hG P_X0 P_W hPW lam
    hlam P_obs T_max fX0_node hX0 xTilde hobs
  rw [clusterBelief_scalableClusterFG_init_eq hG hAcyc heHat (fun _ ↦ ENNReal.toReal_nonneg) wMin
    wMax T_max hfX0 hlam (fun _ _ _ ↦ ENNReal.toReal_nonneg) xTilde hZpos hk i x0i,
    cond_resampledMeasure_nodeInit_eq_div_sum_globalGammaPrime hG P_X0 P_W hPW lam hlam P_obs
      T_max fX0_node hX0 xTilde i x0i hobs, hZeq]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  by_cases hx : x0 i = x0i <;> simp [hx]

/-- Direct measure-bridge theorem connecting the marginalized dart-cluster `clusterBelief` at
$v'_{j \to i}$ to the `T_max`-resampled single-process infection-time posterior
$\mathbb{P}'(T_i^I = \tau \mid \mathcal{O}_n)$ (`eq:posteriorbeliefs_2`). -/
theorem marginal_clusterBelief_scalableClusterFG_dart_eq_cond_resampledMeasure
    {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasNontrivialComponents G) (hAcyc : G.IsAcyclic)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsScalableEdgeChoice G eHat)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    {wMin : ℕ} {wMax : ℕ∞}
    (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) (fW : ℕ → ℝ) (hfW : ∀ u, fW u = (P_W u).toReal)
    (fX0_node : V → Finset CascadeProcess → ℝ) (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    (hX0 : ∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (hfObs : ∀ j y x, fObs j y x = (P_obs j x y).toReal)
    (xTilde : V → Finset CascadeProcess)
    (hobs : resampledMeasure G P_X0 P_W lam hlam P_obs T_max (obsEvent xTilde) ≠ 0)
    {k : ℕ} (hk : (scalableClusterFG G eHat).toSimpleGraph.diam ≤ k)
    {i : V} {e : G.Dart} (he : e.snd = i) (I : CascadeProcess) (tau : TruncTime T_max) :
    (∑ w : TruncObsTime wMin wMax T_max, ∑ tOther : TruncTime T_max,
      ∑ se : CascadeProcess → Fin 2,
        clusterBelief (scalableClusterFG G eHat)
          ((sumProductFactorStep (scalableClusterFG G eHat)
            (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde))^[k]
            unitFactorMessage)
          (.inr (.inr e)) ((scalableDartScopeEquiv G eHat wMin wMax T_max e).symm
            (w, (fun J ↦ if J = I then tau else tOther), se))) =
      (ProbabilityTheory.cond (resampledMeasure G P_X0 P_W lam hlam P_obs T_max)
        (obsEvent xTilde) {ω | infectionTime G ω.init ω.delays i I = tau.toENat}).toReal := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  have hfW_eq : fW = fun u ↦ (P_W u).toReal := funext hfW
  have hfObs_eq : fObs = fun j y x ↦ (P_obs j x y).toReal := by ext j y x; exact hfObs j y x
  subst hfW_eq hfObs_eq
  obtain ⟨hZeq, hZpos⟩ := toReal_obsEvent_tmaxEvent_pos_of_resampledMeasure hG P_X0 P_W hPW lam
    hlam P_obs T_max fX0_node hX0 xTilde hobs
  rw [marginal_clusterBelief_scalableClusterFG_dart_eq hG hAcyc heHat
      (fun _ ↦ ENNReal.toReal_nonneg) wMin wMax T_max hfX0 hlam
      (fun _ _ _ ↦ ENNReal.toReal_nonneg) xTilde hZpos hk he I tau,
    cond_resampledMeasure_infectionTime_eq_div_sum_globalGammaPrime hG P_X0 P_W hPW lam hlam P_obs
      T_max fX0_node hX0 xTilde i I tau hobs, hZeq]
  congr 1; exact Finset.sum_comm

/-! ### 3. Shared Distributive-Law Helpers for Appendix D Message Updates -/

/-- Restricted incoming message marginalization $\Phi_{k \to i}(w, t_i \mid P)$ summing
$m_{f'_{ik} \to v'_{k \to i}}(w, t_i, s_{k \to i})$ over `sk : CascadeProcess → Fin 2`
satisfying `P` (`Sections/app_bpequations_2.tex:9`). -/
noncomputable def scalablePhi {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    (e' : G.Dart) (w : TruncObsTime wMin wMax T_max) (ti : CascadeProcess → TruncTime T_max)
    (P : (CascadeProcess → Fin 2) → Prop) : ℝ := by
  classical
  exact ∑ sk : CascadeProcess → Fin 2, if P sk then m (.inr (.inr ⟨e'.edge, e'.edge_mem⟩))
    (.inr (.inr e')) ((scalableDartScopeEquiv G eHat wMin wMax T_max e').symm (w, ti, sk)) else 0

/-- Evaluation of `scalablePhi` under an arbitrary `DecidablePred P` instance. -/
@[simp] theorem scalablePhi_apply {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    (e' : G.Dart) (w : TruncObsTime wMin wMax T_max) (ti : CascadeProcess → TruncTime T_max)
    (P : (CascadeProcess → Fin 2) → Prop) [DecidablePred P] :
    scalablePhi eHat wMin wMax T_max m e' w ti P =
      ∑ sk : CascadeProcess → Fin 2, if P sk then m (.inr (.inr ⟨e'.edge, e'.edge_mem⟩))
        (.inr (.inr e')) ((scalableDartScopeEquiv G eHat wMin wMax T_max e').symm (w, ti, sk))
      else 0 := by
  dsimp only [scalablePhi]; exact Finset.sum_congr rfl fun sk _ ↦ by by_cases h : P sk <;> simp [h]

/-- Evaluates `scalableFactorPotential` on `glueCfg zv zRest` via a global configuration `zFull`
matching `zv` on `varScope v` and `zRest` on `factorScope f \ varScope v`. -/
theorem scalableFactorPotential_glue {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ)
    (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (f : ScalableFactor V G) (v : ScalableVar V G)
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max) ((scalableClusterFG G eHat).varScope v))
    (zRest : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).factorScope f \ (scalableClusterFG G eHat).varScope v))
    (zFull : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c)
    (hz : ∀ c ∈ (scalableClusterFG G eHat).factorScope f,
      (∀ hv : c ∈ (scalableClusterFG G eHat).varScope v, zFull c = zv ⟨c, hv⟩) ∧
      (∀ hnv : c ∉ (scalableClusterFG G eHat).varScope v,
        ∀ hf : c ∈ (scalableClusterFG G eHat).factorScope f, zFull c = zRest ⟨c, hf, hnv⟩)) :
    scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde f
        (glueCfg zv zRest) =
      scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde f zFull := by
  have hsub : glueCfg zv zRest = restrictCfg ((scalableClusterFG G eHat).factorScope f) zFull := by
    ext ⟨c, hc⟩; by_cases hv : c ∈ (scalableClusterFG G eHat).varScope v
    · rw [glueCfg_mem _ _ hv, restrictCfg_apply, (hz c hc).1 hv]
    · rw [glueCfg_notMem _ _ hv, restrictCfg_apply, (hz c hc).2 hv hc]
  rw [hsub, scalableFactorPotential_apply]
  exact liftSupported_restrictCfg
    (isSupportedOn_scalableRawFactor hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde f) zFull

/-- Collapses the product over factors other than `f` adjacent to dart cluster `v'_{d}` to the
unique remaining factor message `m g (.inr (.inr d))`. -/
theorem scalable_dart_other_msg_eq {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    {f g : ScalableFactor V G} {v : ScalableVar V G} {d : G.Dart}
    (hfd : (scalableClusterFG G eHat).adj f (.inr (.inr d)))
    (hgd : (scalableClusterFG G eHat).adj g (.inr (.inr d))) (hgf : g ≠ f)
    [Fintype (ScalableFactor V G)] [DecidableRel (scalableClusterFG G eHat).adj]
    [DecidablePred (· ≠ f)]
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max) ((scalableClusterFG G eHat).varScope v))
    (zRest : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).factorScope f \ (scalableClusterFG G eHat).varScope v))
    (w : TruncObsTime wMin wMax T_max) (td : CascadeProcess → TruncTime T_max)
    (sd : CascadeProcess → Fin 2)
    (hw : glueCfg zv zRest ⟨.obsW, ClusterFactorGraph.varScope_subset_factorScope hfd
      (mem_varScope_scalableClusterFG_dart_obsW G eHat d)⟩ = w)
    (ht : ∀ I, glueCfg zv zRest ⟨.infTime d.snd I,
      ClusterFactorGraph.varScope_subset_factorScope hfd
        ((mem_varScope_scalableClusterFG_dart_infTime G eHat d _ I).mpr rfl)⟩ = td I)
    (hs : ∀ I, glueCfg zv zRest ⟨.relSign d I, ClusterFactorGraph.varScope_subset_factorScope hfd
      ((mem_varScope_scalableClusterFG_dart_relSign G eHat d d I).mpr rfl)⟩ = sd I) :
    (∏ g' ∈ Finset.univ with (scalableClusterFG G eHat).adj g' (.inr (.inr d)) ∧ g' ≠ f,
        m g' (.inr (.inr d)) (subRestrictCfg
          ((scalableClusterFG G eHat).varScope_subset_factorScope hfd) (glueCfg zv zRest))) =
      m g (.inr (.inr d)) ((scalableDartScopeEquiv G eHat wMin wMax T_max d).symm (w, td, sd)) := by
  have hadj : ∀ g' : ScalableFactor V G, (scalableClusterFG G eHat).adj g' (.inr (.inr d)) ↔
      g' = .inr (.inl d.snd) ∨ g' = .inr (.inr ⟨d.edge, d.edge_mem⟩) := by
    rintro (u₀ | j | u)
    · cases u₀; simp
    · simp [eq_comm]
    · simp [eq_comm]
  rw [Finset.prod_eq_single g
    (fun g' hg' hne ↦ by
      rcases (hadj g').mp (Finset.mem_filter.mp hg').2.1 with rfl | rfl <;>
        rcases (hadj f).mp hfd with rfl | rfl <;> rcases (hadj g).mp hgd with rfl | rfl <;>
        first | exact absurd rfl hne | exact absurd rfl (Finset.mem_filter.mp hg').2.2 |
          exact absurd rfl hgf)
    (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgd, hgf⟩)))]
  congr 1; apply (scalableDartScopeEquiv G eHat wMin wMax T_max d).injective
  rw [Equiv.apply_symm_apply, scalableDartScopeEquiv_apply]; simp only [subRestrictCfg_apply]
  exact Prod.ext hw (Prod.ext (funext ht) (funext hs))

/-- Collapses the product over factors other than `f` adjacent to component cluster `v'_C` to the
unique remaining factor message `m g (.inl C)`. -/
theorem scalable_comp_other_msg_eq {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (m : FactorMessage (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max))
    {f g : ScalableFactor V G} {v : ScalableVar V G} {C : G.ConnectedComponent}
    (hfC : (scalableClusterFG G eHat).adj f (.inl C))
    (hgC : (scalableClusterFG G eHat).adj g (.inl C)) (hgf : g ≠ f)
    [Fintype (ScalableFactor V G)] [DecidableRel (scalableClusterFG G eHat).adj]
    [DecidablePred (· ≠ f)]
    (zv : ScopedCfg (ScalableState V G wMin wMax T_max) ((scalableClusterFG G eHat).varScope v))
    (zRest : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).factorScope f \ (scalableClusterFG G eHat).varScope v))
    (w : TruncObsTime wMin wMax T_max)
    (hw : glueCfg zv zRest ⟨.obsW, ClusterFactorGraph.varScope_subset_factorScope hfC
      (mem_varScope_scalableClusterFG_comp_obsW G eHat C)⟩ = w) :
    (∏ g' ∈ Finset.univ with (scalableClusterFG G eHat).adj g' (.inl C) ∧ g' ≠ f,
        m g' (.inl C) (subRestrictCfg
          ((scalableClusterFG G eHat).varScope_subset_factorScope hfC) (glueCfg zv zRest))) =
      m g (.inl C) ((scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w) := by
  have hadj : ∀ g' : ScalableFactor V G, (scalableClusterFG G eHat).adj g' (.inl C) ↔
      g' = .inl () ∨ g' = .inr (.inr (eHat C)) := by
    rintro (u₀ | j | u)
    · cases u₀; simp
    · simp [eq_comm]
    · simp [eq_comm]
  rw [Finset.prod_eq_single g
    (fun g' hg' hne ↦ by
      rcases (hadj g').mp (Finset.mem_filter.mp hg').2.1 with rfl | rfl <;>
        rcases (hadj f).mp hfC with rfl | rfl <;> rcases (hadj g).mp hgC with rfl | rfl <;>
        first | exact absurd rfl hne | exact absurd rfl (Finset.mem_filter.mp hg').2.2 |
          exact absurd rfl hgf)
    (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgC, hgf⟩)))]
  congr 1; apply (scalableCompScopeEquiv G eHat wMin wMax T_max C).injective
  rw [Equiv.apply_symm_apply, scalableCompScopeEquiv_apply]; exact subRestrictCfg_apply .. ▸ hw

/-- Distributive-law exchange between sum over products of constrained binary assignments and
product of constrained sums over `CascadeProcess → Fin 2`. -/
theorem scalable_distLaw_prod_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → (CascadeProcess → Fin 2) → ℝ) (P : (CascadeProcess → Fin 2) → Prop)
    [DecidablePred P] :
    (∑ f : ι → CascadeProcess → Fin 2,
      (∏ k : ι, if P (f k) then (1 : ℝ) else 0) * ∏ k : ι, g k (f k)) =
      ∏ k : ι, ∑ sk : CascadeProcess → Fin 2, if P sk then g k sk else 0 := by
  have h1 : ∀ f : ι → CascadeProcess → Fin 2,
      ((∏ k : ι, if P (f k) then (1 : ℝ) else 0) * ∏ k : ι, g k (f k)) =
        ∏ k : ι, (if P (f k) then g k (f k) else 0) := fun f ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by by_cases h : P (f k) <;> simp [h]
  simp_rw [h1]; exact (Fintype.prod_sum fun k sk ↦ if P sk then g k sk else 0).symm

end

end Papers.arxiv_2310_19138
