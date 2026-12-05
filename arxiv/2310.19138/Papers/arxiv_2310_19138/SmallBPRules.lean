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

public import Papers.arxiv_2310_19138.SmallFactorGraph

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Distributive-Law Message-Passing Update Rules for $G_\Gamma$ (Appendix C)

This module formalizes the restricted incoming-message marginalization `smallPhi` and all four
distributive-law factor-to-variable message update families of Algorithm 1 on the clustered factor
graph $G_\Gamma$ (`Papers.arxiv_2310_19138.SmallFactorGraph`), proved under standard Lean
axioms.

## Main definitions and results

* `Papers.arxiv_2310_19138.smallPhi`, `Papers.arxiv_2310_19138.smallPhi_apply`:
  restricted incoming edge-message marginalization $\Phi_{k \to i}(w, x^{(0)}, t_i \mid P)$.
* `Papers.arxiv_2310_19138.rawSumProductFactorStep_node_case1A`,
  `Papers.arxiv_2310_19138.rawSumProductFactorStep_node_case2A`,
  `Papers.arxiv_2310_19138.rawSumProductFactorStep_node_case2B`,
  `Papers.arxiv_2310_19138.rawSumProductFactorStep_node_case3`: distributive-law node-to-dart
  updates $m_{f_i \to v_{j \to i}}$.
* `Papers.arxiv_2310_19138.rawSumProductFactorStep_edge_dart`,
  `Papers.arxiv_2310_19138.rawSumProductFactorStep_edge_comp`,
  `Papers.arxiv_2310_19138.rawSumProductFactorStep_prior_comp`: edge-to-dart, representative
  edge-to-component, and joint prior-to-component message updates on $G_\Gamma$.

## Source correspondence

* Appendix `app:messageupdaterules-1`: `smallPhi` and exact update identities for
  `eq:fitovji`, `eq:alg1:1:case1a`, `eq:alg1:1:case2a`, `eq:alg1:1:case2b`, `eq:alg1:1:case3`,
  `eq:alg1:2:1`, `eq:alg1:2:2`, `eq:alg1:4`, and `eq:alg2:5`.
-/

namespace Papers.arxiv_2310_19138

open ProbabilityTheory SimpleGraph

public section

/-! ### Distributive-Law Message Update Rules for $G_\Gamma$ (Appendix C) -/

/-- Restricted incoming message marginalization $\Phi_{k \to i}(w, x^{(0)}, t_i \mid P)$ summing
$m_{f_{ik} \to v_{k \to i}}(w, x^{(0)}, t_i, s_{k \to i})$ over realizations
`sk : CascadeProcess → Fin 2` satisfying `P` (`Sections/app_bpequations_1.tex:9`). -/
noncomputable def smallPhi {V : Type*} [Fintype V] {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞)
    (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax))
    (e' : G.Dart) (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (P : (CascadeProcess → Fin 2) → Prop) : ℝ := by
  classical
  exact ∑ sk : CascadeProcess → Fin 2, if P sk then m (.inr (.inr ⟨e'.edge, e'.edge_mem⟩))
    (.inr e') ((dartScopeEquiv G eHat wMin wMax e').symm (w, x0, ti, sk)) else 0

/-- Evaluation formula for `smallPhi`. -/
@[simp] theorem smallPhi_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞)
    (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax))
    (e' : G.Dart) (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (P : (CascadeProcess → Fin 2) → Prop) [DecidablePred P] :
    smallPhi eHat wMin wMax m e' w x0 ti P = ∑ sk : CascadeProcess → Fin 2, if P sk then
      m (.inr (.inr ⟨e'.edge, e'.edge_mem⟩)) (.inr e')
        ((dartScopeEquiv G eHat wMin wMax e').symm (w, x0, ti, sk)) else 0 := by
  dsimp only [smallPhi]; exact Finset.sum_congr rfl fun sk _ ↦ by by_cases h : P sk <;> simp [h]

private lemma smallFactorPotential_glue {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ)
    (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (f : SmallFactor V G) (v : SmallVar V G)
    (zv : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope v))
    (zRest : ScopedCfg (SmallState V G wMin wMax)
      ((smallClusterFG G eHat).factorScope f \ (smallClusterFG G eHat).varScope v))
    (zFull : ∀ c : SmallCoord V G, SmallState V G wMin wMax c)
    (hz : ∀ c ∈ (smallClusterFG G eHat).factorScope f,
      (∀ hv : c ∈ (smallClusterFG G eHat).varScope v, zFull c = zv ⟨c, hv⟩) ∧
      (∀ hnv : c ∉ (smallClusterFG G eHat).varScope v,
        ∀ hf : c ∈ (smallClusterFG G eHat).factorScope f, zFull c = zRest ⟨c, hf, hnv⟩)) :
    smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde f (glueCfg zv zRest) =
      smallRawFactor G fW wMin wMax fX0 lam fObs xTilde f zFull := by
  have hsub : glueCfg zv zRest = restrictCfg ((smallClusterFG G eHat).factorScope f) zFull := by
    ext ⟨c, hc⟩; by_cases hv : c ∈ (smallClusterFG G eHat).varScope v
    · rw [glueCfg_mem _ _ hv, restrictCfg_apply, (hz c hc).1 hv]
    · rw [glueCfg_notMem _ _ hv, restrictCfg_apply, (hz c hc).2 hv hc]
  rw [hsub, smallFactorPotential_apply]
  exact liftSupported_restrictCfg
    (isSupportedOn_smallRawFactor hG eHat fW wMin wMax fX0 lam fObs xTilde f) zFull

private lemma dart_other_msg_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞)
    (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax))
    {f g : SmallFactor V G} {v : SmallVar V G} {d : G.Dart}
    (hfd : (smallClusterFG G eHat).adj f (.inr d))
    (hgd : (smallClusterFG G eHat).adj g (.inr d)) (hgf : g ≠ f)
    [Fintype (SmallFactor V G)] [DecidableRel (smallClusterFG G eHat).adj]
    [DecidablePred (· ≠ f)]
    (zv : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope v))
    (zRest : ScopedCfg (SmallState V G wMin wMax)
      ((smallClusterFG G eHat).factorScope f \ (smallClusterFG G eHat).varScope v))
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (td : CascadeProcess → SmallTime V) (sd : CascadeProcess → Fin 2)
    (hw : glueCfg zv zRest ⟨.obsW, ClusterFactorGraph.varScope_subset_factorScope hfd
      (mem_varScope_smallClusterFG_obsW G eHat (.inr d))⟩ = w)
    (hx0 : ∀ u, glueCfg zv zRest ⟨.initNode u, ClusterFactorGraph.varScope_subset_factorScope hfd
      (mem_varScope_smallClusterFG_initNode G eHat (.inr d) u)⟩ = x0 u)
    (ht : ∀ I, glueCfg zv zRest ⟨.infTime d.snd I,
      ClusterFactorGraph.varScope_subset_factorScope hfd
        ((mem_varScope_smallClusterFG_inr_infTime G eHat d _ I).mpr rfl)⟩ = td I)
    (hs : ∀ I, glueCfg zv zRest ⟨.relSign d I, ClusterFactorGraph.varScope_subset_factorScope hfd
      ((mem_varScope_smallClusterFG_inr_relSign G eHat d d I).mpr rfl)⟩ = sd I) :
    (∏ g' ∈ Finset.univ with (smallClusterFG G eHat).adj g' (.inr d) ∧ g' ≠ f, m g' (.inr d)
        (subRestrictCfg ((smallClusterFG G eHat).varScope_subset_factorScope hfd)
          (glueCfg zv zRest))) =
      m g (.inr d) ((dartScopeEquiv G eHat wMin wMax d).symm (w, x0, td, sd)) := by
  have hadj : ∀ g' : SmallFactor V G, (smallClusterFG G eHat).adj g' (.inr d) ↔
      g' = .inr (.inl d.snd) ∨ g' = .inr (.inr ⟨d.edge, d.edge_mem⟩) := by
    rintro (⟨⟨⟩⟩ | j | u) <;> simp [eq_comm]
  rw [Finset.prod_eq_single g (fun g' hg' hne ↦ by
      rcases (hadj g').mp (Finset.mem_filter.mp hg').2.1 with rfl | rfl <;>
        rcases (hadj f).mp hfd with rfl | rfl <;> rcases (hadj g).mp hgd with rfl | rfl <;>
        first | exact absurd rfl hne | exact absurd rfl (Finset.mem_filter.mp hg').2.2 |
          exact absurd rfl hgf)
    (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgd, hgf⟩)))]
  congr 1; apply (dartScopeEquiv G eHat wMin wMax d).injective
  rw [Equiv.apply_symm_apply, dartScopeEquiv_apply]; simp only [subRestrictCfg_apply]
  exact Prod.ext hw (Prod.ext (funext hx0) (Prod.ext (funext ht) (funext hs)))

private lemma comp_other_msg_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞)
    (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax))
    {f g : SmallFactor V G} {v : SmallVar V G} {C : G.ConnectedComponent}
    (hfC : (smallClusterFG G eHat).adj f (.inl C))
    (hgC : (smallClusterFG G eHat).adj g (.inl C)) (hgf : g ≠ f)
    [Fintype (SmallFactor V G)] [DecidableRel (smallClusterFG G eHat).adj]
    [DecidablePred (· ≠ f)]
    (zv : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope v))
    (zRest : ScopedCfg (SmallState V G wMin wMax)
      ((smallClusterFG G eHat).factorScope f \ (smallClusterFG G eHat).varScope v))
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (hw : glueCfg zv zRest ⟨.obsW, ClusterFactorGraph.varScope_subset_factorScope hfC
      (mem_varScope_smallClusterFG_obsW G eHat (.inl C))⟩ = w)
    (hx0 : ∀ u, glueCfg zv zRest ⟨.initNode u, ClusterFactorGraph.varScope_subset_factorScope hfC
      (mem_varScope_smallClusterFG_initNode G eHat (.inl C) u)⟩ = x0 u) :
    (∏ g' ∈ Finset.univ with (smallClusterFG G eHat).adj g' (.inl C) ∧ g' ≠ f, m g' (.inl C)
        (subRestrictCfg ((smallClusterFG G eHat).varScope_subset_factorScope hfC)
          (glueCfg zv zRest))) =
      m g (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) := by
  have hadj : ∀ g' : SmallFactor V G, (smallClusterFG G eHat).adj g' (.inl C) ↔
      g' = .inl () ∨ g' = .inr (.inr (eHat C)) := by
    rintro (⟨⟨⟩⟩ | j | u) <;> simp [eq_comm]
  rw [Finset.prod_eq_single g (fun g' hg' hne ↦ by
      rcases (hadj g').mp (Finset.mem_filter.mp hg').2.1 with rfl | rfl <;>
        rcases (hadj f).mp hfC with rfl | rfl <;> rcases (hadj g).mp hgC with rfl | rfl <;>
        first | exact absurd rfl hne | exact absurd rfl (Finset.mem_filter.mp hg').2.2 |
          exact absurd rfl hgf)
    (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgC, hgf⟩)))]
  congr 1; apply (compScopeEquiv G eHat wMin wMax C).injective
  rw [Equiv.apply_symm_apply, compScopeEquiv_apply]; simp only [subRestrictCfg_apply]
  exact Prod.ext hw (funext hx0)

private lemma node_scopeDiff_mem_iff {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) {i : V} {e : G.Dart} (he : e.snd = i)
    (c : SmallCoord V G) :
    c ∈ (smallClusterFG G eHat).factorScope (.inr (.inl i)) \
        (smallClusterFG G eHat).varScope (.inr e) ↔
      ∃ d : G.Dart, ∃ I : CascadeProcess, d.snd = i ∧ d ≠ e ∧ c = .relSign d I := by
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  refine ⟨?_, fun ⟨d, I, hd, hne, h⟩ ↦ h ▸ ⟨⟨.inr d,
    (smallClusterFG_adj_node_inr G eHat i d).mpr hd, by simp⟩, by simp [hne]⟩⟩
  rintro ⟨⟨C | d, hv, hvc⟩, hnot⟩
  · exact absurd hv (not_smallClusterFG_adj_node_inl G eHat i C)
  · simp only [smallClusterFG_adj_node_inr] at hv
    rcases c with _ | u | ⟨j, I⟩ | ⟨d', I⟩
    · exact absurd (mem_varScope_smallClusterFG_obsW G eHat (.inr e)) hnot
    · exact absurd (mem_varScope_smallClusterFG_initNode G eHat (.inr e) u) hnot
    · simp only [mem_varScope_smallClusterFG_inr_infTime] at hvc hnot
      exact absurd (hvc.trans (hv.trans he.symm)) hnot
    · simp only [mem_varScope_smallClusterFG_inr_relSign] at hvc hnot
      subst hvc; exact ⟨d', I, hv, hnot, rfl⟩

private noncomputable def nodeScopeRestEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] (eHat : G.ConnectedComponent → G.edgeSet) {i : V} {e : G.Dart}
    (he : e.snd = i) (wMin : ℕ) (wMax : ℕ∞) :
    ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).factorScope (.inr (.inl i)) \
      (smallClusterFG G eHat).varScope (.inr e)) ≃
      ({e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2) where
  toFun zRest e' I :=
    zRest ⟨.relSign e'.1 I, (node_scopeDiff_mem_iff eHat he _).mpr ⟨e'.1, I, e'.2.1, e'.2.2, rfl⟩⟩
  invFun f
    | ⟨.relSign d I, hc⟩ => if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else False.elim (hd (by
        obtain ⟨_, _, h1, h2, h3⟩ := (node_scopeDiff_mem_iff eHat he _).mp hc
        cases h3; exact ⟨h1, h2⟩))
    | ⟨.obsW, hc⟩ | ⟨.initNode _, hc⟩ | ⟨.infTime _ _, hc⟩ => False.elim (by
        obtain ⟨_, _, _, _, h⟩ := (node_scopeDiff_mem_iff eHat he _).mp hc; cases h)
  left_inv zRest := by
    ext ⟨c, hc⟩
    obtain ⟨d, I, hd, hne, rfl⟩ := (node_scopeDiff_mem_iff eHat he c).mp hc
    simp [hd, hne]
  right_inv f := by ext ⟨e', he'⟩ I; dsimp only; simp [he']

private def nodeScope_otherCluster_equiv {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) {i : V} {e : G.Dart} :
    {v' : SmallVar V G // (smallClusterFG G eHat).adj (.inr (.inl i)) v' ∧ v' ≠ .inr e} ≃
      {e' : G.Dart // e'.snd = i ∧ e' ≠ e} where
  toFun | ⟨.inr e', h1, h2⟩ =>
            ⟨e', (smallClusterFG_adj_node_inr G eHat i e').mp h1, fun h ↦ h2 (congrArg Sum.inr h)⟩
        | ⟨.inl C, h1, _⟩ => absurd h1 (not_smallClusterFG_adj_node_inl G eHat i C)
  invFun e' := ⟨.inr e'.1, (smallClusterFG_adj_node_inr G eHat i e'.1).mpr e'.2.1,
    fun h ↦ e'.2.2 (Sum.inr.inj h)⟩
  left_inv
    | ⟨.inl C, h1, _⟩ => absurd h1 (not_smallClusterFG_adj_node_inl G eHat i C)
    | ⟨.inr _, _, _⟩ => rfl
  right_inv | ⟨_, _, _⟩ => rfl

private lemma psiInProc_eq_one_or_diff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i : V} {e : G.Dart} (he : e.snd = i) (tiI : ℕ∞)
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
  have hd_true : d'.snd = i ∧ d' ≠ e := ⟨hd', hne⟩; simp [heqv, hd_true]

private lemma distLaw_prod_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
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

private lemma edge_scopeDiff_mem_iff {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (e : G.Dart) (c : SmallCoord V G) :
    c ∈ (smallClusterFG G eHat).factorScope (.inr (.inr ⟨e.edge, e.edge_mem⟩)) \
        (smallClusterFG G eHat).varScope (.inr e) ↔
      (∃ I : CascadeProcess, c = .infTime e.fst I) ∨
        (∃ I : CascadeProcess, c = .relSign e.symm I) := by
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨C | d, hv, hvc⟩, hnot⟩
    · rcases c with _ | u | ⟨j, I⟩ | ⟨d', I⟩
      · exact absurd (mem_varScope_smallClusterFG_obsW G eHat (.inr e)) hnot
      · exact absurd (mem_varScope_smallClusterFG_initNode G eHat (.inr e) u) hnot
      · exact absurd hvc (not_mem_varScope_smallClusterFG_inl_infTime G eHat C j I)
      · exact absurd hvc (not_mem_varScope_smallClusterFG_inl_relSign G eHat C d' I)
    · simp only [smallClusterFG_adj_edge_inr] at hv
      rcases (SimpleGraph.dart_edge_eq_iff d e).mp (congrArg Subtype.val hv) with rfl | rfl
      · exact False.elim (hnot hvc)
      · rcases c with _ | u | ⟨j, I⟩ | ⟨d', I⟩
        · exact absurd (mem_varScope_smallClusterFG_obsW G eHat (.inr e)) hnot
        · exact absurd (mem_varScope_smallClusterFG_initNode G eHat (.inr e) u) hnot
        · simp only [mem_varScope_smallClusterFG_inr_infTime] at hvc
          exact Or.inl ⟨I, by simp only [hvc, Dart.symm_toProd, Prod.snd_swap]⟩
        · simp only [mem_varScope_smallClusterFG_inr_relSign] at hvc
          exact Or.inr ⟨I, by rw [hvc]⟩
  · rintro (⟨I, rfl⟩ | ⟨I, rfl⟩)
    · exact ⟨⟨.inr e.symm, (smallClusterFG_adj_edge_inr G eHat _ e.symm).mpr
        (Subtype.ext e.edge_symm), by simp⟩, by simp [G.ne_of_adj e.adj]⟩
    · exact ⟨⟨.inr e.symm, (smallClusterFG_adj_edge_inr G eHat _ e.symm).mpr
        (Subtype.ext e.edge_symm), by simp⟩, by simp [e.symm_ne]⟩

private noncomputable def edgeScopeRestEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (e : G.Dart) :
    ScopedCfg (SmallState V G wMin wMax)
        ((smallClusterFG G eHat).factorScope (.inr (.inr ⟨e.edge, e.edge_mem⟩)) \
          (smallClusterFG G eHat).varScope (.inr e)) ≃
      (CascadeProcess → SmallTime V) × (CascadeProcess → Fin 2) where
  toFun zRest :=
    (fun I ↦ zRest ⟨.infTime e.fst I, (edge_scopeDiff_mem_iff eHat e _).mpr (Or.inl ⟨I, rfl⟩)⟩,
     fun I ↦ zRest ⟨.relSign e.symm I, (edge_scopeDiff_mem_iff eHat e _).mpr (Or.inr ⟨I, rfl⟩)⟩)
  invFun p
    | ⟨.infTime _ I, _⟩ => p.1 I | ⟨.relSign _ I, _⟩ => p.2 I
    | ⟨.obsW, hc⟩ | ⟨.initNode _, hc⟩ => False.elim (by
        rcases (edge_scopeDiff_mem_iff eHat e _).mp hc with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  left_inv zRest := by
    ext ⟨c, hc⟩; rcases (edge_scopeDiff_mem_iff eHat e c).mp hc with ⟨I, rfl⟩ | ⟨I, rfl⟩ <;> rfl
  right_inv | ⟨_, _⟩ => rfl

private lemma comp_scopeDiff_mem_iff {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) {C : G.ConnectedComponent} {i j : V}
    (hij : G.Adj i j) (hC : eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) (c : SmallCoord V G) :
    c ∈ (smallClusterFG G eHat).factorScope (.inr (.inr (eHat C))) \
        (smallClusterFG G eHat).varScope (.inl C) ↔
      (∃ I : CascadeProcess, c = .infTime i I) ∨ (∃ I : CascadeProcess, c = .infTime j I) ∨
      (∃ I : CascadeProcess, c = .relSign ⟨(i, j), hij⟩ I) ∨
      (∃ I : CascadeProcess, c = .relSign ⟨(j, i), hij.symm⟩ I) := by
  let d₁ : G.Dart := ⟨(i, j), hij⟩; let d₂ : G.Dart := ⟨(j, i), hij.symm⟩
  simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨C' | d, hv, hvc⟩, hnot⟩
    · rcases c with _ | u | ⟨k, I⟩ | ⟨d', I⟩
      · exact absurd (mem_varScope_smallClusterFG_obsW G eHat (.inl C)) hnot
      · exact absurd (mem_varScope_smallClusterFG_initNode G eHat (.inl C) u) hnot
      · exact absurd hvc (not_mem_varScope_smallClusterFG_inl_infTime G eHat C' k I)
      · exact absurd hvc (not_mem_varScope_smallClusterFG_inl_relSign G eHat C' d' I)
    · simp only [smallClusterFG_adj_edge_inr] at hv
      have hed : d = d₁ ∨ d = d₂ :=
        (SimpleGraph.dart_edge_eq_mk'_iff.mp (congrArg Subtype.val (hv.trans hC))).imp
          (fun h ↦ Dart.ext _ _ h) (fun h ↦ Dart.ext _ _ h)
      rcases c with _ | u | ⟨k, I⟩ | ⟨d', I⟩
      · exact absurd (mem_varScope_smallClusterFG_obsW G eHat (.inl C)) hnot
      · exact absurd (mem_varScope_smallClusterFG_initNode G eHat (.inl C) u) hnot
      · simp only [mem_varScope_smallClusterFG_inr_infTime] at hvc
        subst hvc; rcases hed with rfl | rfl <;>
          [exact Or.inr (Or.inl ⟨I, rfl⟩); exact Or.inl ⟨I, rfl⟩]
      · simp only [mem_varScope_smallClusterFG_inr_relSign] at hvc
        subst hvc; rcases hed with rfl | rfl <;>
          [exact Or.inr (Or.inr (Or.inl ⟨I, rfl⟩)); exact Or.inr (Or.inr (Or.inr ⟨I, rfl⟩))]
  · have hd1 : (smallClusterFG G eHat).adj (.inr (.inr (eHat C))) (.inr d₁) :=
      (smallClusterFG_adj_edge_inr G eHat (eHat C) d₁).mpr hC.symm
    have hd2 : (smallClusterFG G eHat).adj (.inr (.inr (eHat C))) (.inr d₂) :=
      (smallClusterFG_adj_edge_inr G eHat (eHat C) d₂).mpr (hC.symm ▸ Subtype.ext Sym2.eq_swap)
    rintro (⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩)
    · exact ⟨⟨.inr d₂, hd2, (mem_varScope_smallClusterFG_inr_infTime G eHat d₂ i I).mpr rfl⟩,
        not_mem_varScope_smallClusterFG_inl_infTime G eHat C i I⟩
    · exact ⟨⟨.inr d₁, hd1, (mem_varScope_smallClusterFG_inr_infTime G eHat d₁ j I).mpr rfl⟩,
        not_mem_varScope_smallClusterFG_inl_infTime G eHat C j I⟩
    · exact ⟨⟨.inr d₁, hd1, (mem_varScope_smallClusterFG_inr_relSign G eHat d₁ d₁ I).mpr rfl⟩,
        not_mem_varScope_smallClusterFG_inl_relSign G eHat C d₁ I⟩
    · exact ⟨⟨.inr d₂, hd2, (mem_varScope_smallClusterFG_inr_relSign G eHat d₂ d₂ I).mpr rfl⟩,
        not_mem_varScope_smallClusterFG_inl_relSign G eHat C d₂ I⟩

private noncomputable def compEdgeScopeRestEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞)
    {C : G.ConnectedComponent} {i j : V} (hij : G.Adj i j)
    (hC : eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩) :
    ScopedCfg (SmallState V G wMin wMax)
        ((smallClusterFG G eHat).factorScope (.inr (.inr (eHat C))) \
          (smallClusterFG G eHat).varScope (.inl C)) ≃
      (CascadeProcess → SmallTime V) × (CascadeProcess → Fin 2) ×
        (CascadeProcess → SmallTime V) × (CascadeProcess → Fin 2) where
  toFun zRest :=
    (fun I ↦ zRest ⟨.infTime i I, (comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inl ⟨I, rfl⟩)⟩,
     fun I ↦ zRest ⟨.relSign ⟨(j, i), hij.symm⟩ I,
        (comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inr (Or.inr (Or.inr ⟨I, rfl⟩)))⟩,
     fun I ↦ zRest ⟨.infTime j I,
        (comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inr (Or.inl ⟨I, rfl⟩))⟩,
     fun I ↦ zRest ⟨.relSign ⟨(i, j), hij⟩ I,
        (comp_scopeDiff_mem_iff eHat hij hC _).mpr (Or.inr (Or.inr (Or.inl ⟨I, rfl⟩)))⟩)
  invFun p
    | ⟨.infTime k I, _⟩ => if k = i then p.1 I else p.2.2.1 I
    | ⟨.relSign d I, _⟩ => if d = ⟨(j, i), hij.symm⟩ then p.2.1 I else p.2.2.2 I
    | ⟨.obsW, hc⟩ | ⟨.initNode _, hc⟩ => False.elim (by
        rcases (comp_scopeDiff_mem_iff eHat hij hC _).mp hc with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  left_inv zRest := by
    have hji : j ≠ i := (G.ne_of_adj hij).symm
    have hdne : (⟨(i, j), hij⟩ : G.Dart) ≠ ⟨(j, i), hij.symm⟩ := fun h ↦
      (G.ne_of_adj hij) (congrArg (fun d : G.Dart ↦ d.fst) h)
    ext ⟨c, hc⟩; rcases (comp_scopeDiff_mem_iff eHat hij hC c).mp hc with
      ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ <;> simp [hji, hdne]
  right_inv p := by
    have hji : j ≠ i := (G.ne_of_adj hij).symm
    have hdne : (⟨(i, j), hij⟩ : G.Dart) ≠ ⟨(j, i), hij.symm⟩ := fun h ↦
      (G.ne_of_adj hij) (congrArg (fun d : G.Dart ↦ d.fst) h)
    rcases p with ⟨ti, sji, tj, sij⟩; simp [hji, hdne]

section UpdateRules
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ)
  (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
  (lam : G.Dart → CascadeProcess → Bool → ℝ)
  (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
  (xTilde : V → Finset CascadeProcess)
  (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax))
include hG

private lemma rawSumProductFactorStep_node_base [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inl i)) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ∑ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
          psiIn G i (fun I ↦ BoundedTime.toENat (ti I))
            (fun d I ↦ if d = e then se I else
              if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr e'.1)
                ((dartScopeEquiv G eHat wMin wMax e'.1).symm (w, x0, ti, f e')) := by
  classical
  let FG := smallClusterFG G eHat
  rw [rawSumProductFactorStep_def, ← (nodeScopeRestEquiv eHat he wMin wMax).symm.sum_comp]
  have hterm : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inl i))
        (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se))
          ((nodeScopeRestEquiv eHat he wMin wMax).symm f)) *
        (∏ v' : {v' : SmallVar V G // FG.adj (.inr (.inl i)) v' ∧ v' ≠ .inr e},
          ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inl i),
            m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
              (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se))
                ((nodeScopeRestEquiv eHat he wMin wMax).symm f)))) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        (psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) (fun d I ↦ if d = e then se I else
            if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) *
          ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr e'.1)
              ((dartScopeEquiv G eHat wMin wMax e'.1).symm (w, x0, ti, f e'))) := by
    intro f
    let zRest := (nodeScopeRestEquiv eHat he wMin wMax).symm f
    let sFull : G.Dart → CascadeProcess → Fin 2 := fun d I ↦
      if d = e then se I else if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0
    let zFull := (smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, (fun _ ↦ ti), sFull)
    have hphi : smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inl i))
        (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) zRest) =
        smallRawFactor G fW wMin wMax fX0 lam fObs xTilde (.inr (.inl i)) zFull := by
      refine smallFactorPotential_glue hG eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inl i))
        (.inr e) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩
      · rcases c with _ | u | ⟨j, I⟩ | ⟨d, I⟩
        · simp [zFull]
        · simp [zFull]
        · simp [zFull]
        · simp only [mem_varScope_smallClusterFG_inr_relSign] at hv
          subst hv; simp [zFull, sFull]
      · obtain ⟨d, I, hd, hne, rfl⟩ := (node_scopeDiff_mem_iff eHat he c).mp ⟨hf, hnv⟩
        simp [zFull, sFull, zRest, nodeScopeRestEquiv, hd, hne]
    have hprod : (∏ v' : {v' : SmallVar V G // FG.adj (.inr (.inl i)) v' ∧ v' ≠ .inr e},
          ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inl i),
            m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
              (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) zRest))) =
        ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
          m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr e'.1)
            ((dartScopeEquiv G eHat wMin wMax e'.1).symm (w, x0, ti, f e')) := by
      rw [← (nodeScope_otherCluster_equiv eHat).symm.prod_comp]
      refine Finset.prod_congr rfl fun e' _ ↦ dart_other_msg_eq eHat wMin wMax m
        (f := .inr (.inl i)) (g := .inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (d := e'.1)
        ((smallClusterFG_adj_node_inr G eHat i e'.1).mpr e'.2.1)
        ((smallClusterFG_adj_edge_inr G eHat _ e'.1).mpr rfl) (by simp) _ zRest w x0 ti (f e')
        (by simp [glueCfg_mem]) (fun _ ↦ by simp [glueCfg_mem])
        (fun _ ↦ by simp [glueCfg_mem, he, e'.2.1])
        (fun _ ↦ by simp [glueCfg_notMem, e'.2.2, zRest, nodeScopeRestEquiv, e'.2.1])
    rw [hphi, hprod, smallRawFactor_node, smallNodeFactor_apply]
    simp only [zFull, smallGlobalCfgEquiv_symm_obsW, smallGlobalCfgEquiv_symm_initNode,
      smallGlobalCfgEquiv_symm_infTime, smallGlobalCfgEquiv_symm_relSign, sFull]; ring
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f, ← Finset.mul_sum]

/-- Case 1A (`0 = t_i^A = t_i^B`, `eq:alg1:1:case1a`): efficient update of
`m_{f_i → v_{j → i}}`. -/
theorem rawSumProductFactorStep_node_case1A [DecidableEq V] {i : V} {e : G.Dart} (he : e.snd = i)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    {ti : CascadeProcess → SmallTime V} (hA : BoundedTime.toENat (ti .procA) = 0)
    (hB : BoundedTime.toENat (ti .procB) = 0) (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inl i)) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
          smallPhi eHat wMin wMax m e'.1 w x0 ti (fun _ ↦ True) := by
  classical
  rw [rawSumProductFactorStep_node_base hG eHat fW wMin wMax fX0 lam fObs xTilde m he]
  have hpsi : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) (fun d I ↦ if d = e then se I else
        if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) = 1 := fun f ↦ by
    rw [psiIn_apply, CascadeProcess.prod_univ, psiInProc_eq_one_or_diff he _ se f .procA,
      psiInProc_eq_one_or_diff he _ se f .procB, hA, hB]; simp
  simp_rw [hpsi, one_mul, smallPhi_apply, ite_true]; congr 2
  exact (Fintype.prod_sum fun (e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}) sk ↦
    m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr e'.1)
      ((dartScopeEquiv G eHat wMin wMax e'.1).symm (w, x0, ti, sk))).symm

private lemma rawSumProductFactorStep_node_onePos [DecidableEq V] {i : V} {e : G.Dart}
    (he : e.snd = i) (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (se : CascadeProcess → Fin 2) (Ipos : CascadeProcess)
    (h0 : BoundedTime.toENat (ti Ipos.other) = 0)
    (hpos : 0 < BoundedTime.toENat (ti Ipos)) :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inl i)) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            smallPhi eHat wMin wMax m e'.1 w x0 ti (fun _ ↦ True)) -
          (if se Ipos = 1 then (1 : ℝ) else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              smallPhi eHat wMin wMax m e'.1 w x0 ti (fun sk ↦ sk Ipos = 1)) := by
  classical
  rw [rawSumProductFactorStep_node_base hG eHat fW wMin wMax fX0 lam fObs xTilde m he]; congr 1
  have hpsi : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) (fun d I ↦ if d = e then se I else
        if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) =
        1 - (if se Ipos = 1 then (1 : ℝ) else 0) *
          ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}, if f e' Ipos = 1 then (1 : ℝ) else 0 :=
    fun f ↦ by
      rw [psiIn_apply, CascadeProcess.prod_univ, psiInProc_eq_one_or_diff he _ se f .procA,
        psiInProc_eq_one_or_diff he _ se f .procB]
      cases Ipos <;> simp_all [hpos.ne']
  simp_rw [hpsi, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    smallPhi_apply, ite_true]
  let g : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → (CascadeProcess → Fin 2) → ℝ := fun e' sk ↦
    m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr e'.1)
      ((dartScopeEquiv G eHat wMin wMax e'.1).symm (w, x0, ti, sk))
  rw [(Fintype.prod_sum g).symm, distLaw_prod_sum_ite g (fun sk ↦ sk Ipos = 1)]

/-- Case 2A (`0 = t_i^A < t_i^B`, `eq:alg1:1:case2a`): efficient update of
`m_{f_i → v_{j → i}}`. -/
theorem rawSumProductFactorStep_node_case2A [DecidableEq V] {i : V} {e : G.Dart} (he : e.snd = i)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    {ti : CascadeProcess → SmallTime V} (hA : BoundedTime.toENat (ti .procA) = 0)
    (hB : 0 < BoundedTime.toENat (ti .procB)) (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inl i)) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            smallPhi eHat wMin wMax m e'.1 w x0 ti (fun _ ↦ True)) -
          (if se .procB = 1 then (1 : ℝ) else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              smallPhi eHat wMin wMax m e'.1 w x0 ti (fun sk ↦ sk .procB = 1)) :=
  rawSumProductFactorStep_node_onePos hG eHat fW wMin wMax fX0 lam fObs xTilde m he w x0 ti se
    .procB (by simpa using hA) hB

/-- Case 2B (`0 = t_i^B < t_i^A`, `eq:alg1:1:case2b`): efficient update of
`m_{f_i → v_{j → i}}`. -/
theorem rawSumProductFactorStep_node_case2B [DecidableEq V] {i : V} {e : G.Dart} (he : e.snd = i)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    {ti : CascadeProcess → SmallTime V} (hA : 0 < BoundedTime.toENat (ti .procA))
    (hB : BoundedTime.toENat (ti .procB) = 0) (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inl i)) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            smallPhi eHat wMin wMax m e'.1 w x0 ti (fun _ ↦ True)) -
          (if se .procA = 1 then (1 : ℝ) else 0) *
            ∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              smallPhi eHat wMin wMax m e'.1 w x0 ti (fun sk ↦ sk .procA = 1)) :=
  rawSumProductFactorStep_node_onePos hG eHat fW wMin wMax fX0 lam fObs xTilde m he w x0 ti se
    .procA (by simpa using hB) hA

/-- Case 3 (`0 < t_i^A, 0 < t_i^B`, `eq:alg1:1:case3`): efficient update of
`m_{f_i → v_{j → i}}`. -/
theorem rawSumProductFactorStep_node_case3 [DecidableEq V] {i : V} {e : G.Dart} (he : e.snd = i)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    {ti : CascadeProcess → SmallTime V} (hA : 0 < BoundedTime.toENat (ti .procA))
    (hB : 0 < BoundedTime.toENat (ti .procB)) (se : CascadeProcess → Fin 2) :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inl i)) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      zetaNode (x0 i) (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        ((∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            smallPhi eHat wMin wMax m e'.1 w x0 ti (fun _ ↦ True)) +
          (if se .procA = 1 ∧ se .procB = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              smallPhi eHat wMin wMax m e'.1 w x0 ti (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1)) -
          (if se .procA = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              smallPhi eHat wMin wMax m e'.1 w x0 ti (fun sk ↦ sk .procA = 1)) -
          (if se .procB = 1 then (1 : ℝ) else 0) *
            (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
              smallPhi eHat wMin wMax m e'.1 w x0 ti (fun sk ↦ sk .procB = 1))) := by
  classical
  rw [rawSumProductFactorStep_node_base hG eHat fW wMin wMax fX0 lam fObs xTilde m he]; congr 1
  have hpsi : ∀ f : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → CascadeProcess → Fin 2,
      psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) (fun d I ↦ if d = e then se I else
        if hd : d.snd = i ∧ d ≠ e then f ⟨d, hd⟩ I else 0) =
        1 + (if se .procA = 1 ∧ se .procB = 1 then (1 : ℝ) else 0) *
          (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            if f e' .procA = 1 ∧ f e' .procB = 1 then (1 : ℝ) else 0) -
          (if se .procA = 1 then (1 : ℝ) else 0) * (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            if f e' .procA = 1 then (1 : ℝ) else 0) -
          (if se .procB = 1 then (1 : ℝ) else 0) * (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
            if f e' .procB = 1 then (1 : ℝ) else 0) := fun f ↦ by
    rw [psiIn_apply, CascadeProcess.prod_univ, psiInProc_eq_one_or_diff he _ se f .procA,
      psiInProc_eq_one_or_diff he _ se f .procB]
    have hp : (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
        if f e' .procA = 1 ∧ f e' .procB = 1 then (1 : ℝ) else 0) =
        (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e}, if f e' .procA = 1 then (1 : ℝ) else 0) *
        (∏ e' : {e' : G.Dart // e'.snd = i ∧ e' ≠ e},
          if f e' .procB = 1 then (1 : ℝ) else 0) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun e' _ ↦ by
        by_cases ha : f e' .procA = 1 <;> by_cases hb : f e' .procB = 1 <;> simp [ha, hb]
    have hs : (if se .procA = 1 ∧ se .procB = 1 then (1 : ℝ) else 0) =
        (if se .procA = 1 then 1 else 0) * (if se .procB = 1 then 1 else 0) := by
      by_cases ha : se .procA = 1 <;> by_cases hb : se .procB = 1 <;> simp [ha, hb]
    simp only [hA, hB, hA.ne', hB.ne', ↓reduceIte, one_mul, zero_add]; rw [hp, hs]; ring
  simp_rw [hpsi, sub_mul, add_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, smallPhi_apply, ite_true]
  let g : {e' : G.Dart // e'.snd = i ∧ e' ≠ e} → (CascadeProcess → Fin 2) → ℝ := fun e' sk ↦
    m (.inr (.inr ⟨e'.1.edge, e'.1.edge_mem⟩)) (.inr e'.1)
      ((dartScopeEquiv G eHat wMin wMax e'.1).symm (w, x0, ti, sk))
  rw [(Fintype.prod_sum g).symm, distLaw_prod_sum_ite g (fun sk ↦ sk .procA = 1 ∧ sk .procB = 1),
    distLaw_prod_sum_ite g (fun sk ↦ sk .procA = 1),
    distLaw_prod_sum_ite g (fun sk ↦ sk .procB = 1)]

/-- Update rule of $m_{f_{ij} \to v_{j \to i}}$ (`eq:alg1:2:1`, `eq:alg1:2:2`). -/
theorem rawSumProductFactorStep_edge_dart (heHat : IsComponentEdgeChoice G eHat) (e : G.Dart)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (se : CascadeProcess → Fin 2) [DecidableEq G.edgeSet] :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inr ⟨e.edge, e.edge_mem⟩)) (.inr e)
        ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      (if (⟨e.edge, e.edge_mem⟩ : G.edgeSet) = eHat (edgeComponent G ⟨e.edge, e.edge_mem⟩) then
          m (.inl ()) (.inl (edgeComponent G ⟨e.edge, e.edge_mem⟩))
            ((compScopeEquiv G eHat wMin wMax (edgeComponent G ⟨e.edge, e.edge_mem⟩)).symm
              (w, x0))
        else 1) *
        ∑ tj : CascadeProcess → SmallTime V, ∑ se' : CascadeProcess → Fin 2,
          psiDir lam e (fun I ↦ BoundedTime.toENat (tj I)) se
              (fun I ↦ BoundedTime.toENat (ti I)) *
            psiDir lam e.symm (fun I ↦ BoundedTime.toENat (ti I)) se'
              (fun I ↦ BoundedTime.toENat (tj I)) *
            m (.inr (.inl e.fst)) (.inr e.symm)
              ((dartScopeEquiv G eHat wMin wMax e.symm).symm (w, x0, tj, se')) := by
  classical
  let FG := smallClusterFG G eHat
  let C := edgeComponent G ⟨e.edge, e.edge_mem⟩; let u : G.edgeSet := ⟨e.edge, e.edge_mem⟩
  rw [rawSumProductFactorStep_def, ← (edgeScopeRestEquiv eHat wMin wMax e).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun tj _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun se' _ ↦ ?_
  let zRest := (edgeScopeRestEquiv eHat wMin wMax e).symm (tj, se')
  let zFull := (smallGlobalCfgEquiv V G wMin wMax).symm
    (w, x0, (fun k ↦ if k = e.snd then ti else tj), (fun d ↦ if d = e then se else se'))
  have hphi : smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inr u))
      (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) zRest) =
      psiDir lam e (fun I ↦ BoundedTime.toENat (tj I)) se (fun I ↦ BoundedTime.toENat (ti I)) *
        psiDir lam e.symm (fun I ↦ BoundedTime.toENat (ti I)) se'
          (fun I ↦ BoundedTime.toENat (tj I)) := by
    rw [smallFactorPotential_glue hG eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inr u))
      (.inr e) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
    · rw [smallRawFactor_edge]; dsimp only [u]; rw [psiUndirEdge_dart]
      simp [zFull, G.ne_of_adj e.adj, e.symm_ne]
    · rcases c with _ | u | ⟨j, I⟩ | ⟨d, I⟩
      · simp [zFull]
      · simp [zFull]
      · simp only [mem_varScope_smallClusterFG_inr_infTime] at hv; subst hv; simp [zFull]
      · simp only [mem_varScope_smallClusterFG_inr_relSign] at hv; subst hv; simp [zFull]
    · rcases (edge_scopeDiff_mem_iff eHat e c).mp ⟨hf, hnv⟩ with ⟨I, rfl⟩ | ⟨I, rfl⟩ <;>
        simp [zFull, G.ne_of_adj e.adj, e.symm_ne, zRest, edgeScopeRestEquiv]
  have hadjSymm : FG.adj (.inr (.inr u)) (.inr e.symm) :=
    (smallClusterFG_adj_edge_inr G eHat u e.symm).mpr (Subtype.ext e.edge_symm)
  have hm_symm : (∏ g ∈ Finset.univ with FG.adj g (.inr e.symm) ∧ g ≠ .inr (.inr u),
        m g (.inr e.symm) (subRestrictCfg (FG.varScope_subset_factorScope hadjSymm)
          (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) zRest))) =
      m (.inr (.inl e.fst)) (.inr e.symm)
        ((dartScopeEquiv G eHat wMin wMax e.symm).symm (w, x0, tj, se')) :=
    dart_other_msg_eq eHat wMin wMax m (f := .inr (.inr u)) (g := .inr (.inl e.fst))
      hadjSymm ((smallClusterFG_adj_node_inr G eHat e.fst e.symm).mpr rfl) (by simp) _ zRest
      w x0 tj se' (by simp [glueCfg_mem]) (fun _ ↦ by simp [glueCfg_mem])
      (fun _ ↦ by simp [glueCfg_notMem, G.ne_of_adj e.adj, zRest, edgeScopeRestEquiv])
      (fun _ ↦ by simp [glueCfg_notMem, e.symm_ne, zRest, edgeScopeRestEquiv])
  have hprod_v : (∏ v' : {v' : SmallVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr e},
        ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inr u),
          m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
            (glueCfg ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) zRest))) =
      (if u = eHat C then m (.inl ()) (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0))
        else 1) * m (.inr (.inl e.fst)) (.inr e.symm)
          ((dartScopeEquiv G eHat wMin wMax e.symm).symm (w, x0, tj, se')) := by
    let vsym : {v' : SmallVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr e} :=
      ⟨.inr e.symm, hadjSymm, fun h ↦ e.symm_ne (Sum.inr.inj h)⟩
    by_cases huC : u = eHat C
    · have hadjC : FG.adj (.inr (.inr u)) (.inl C) :=
        (smallClusterFG_adj_edge_inl G eHat u C).mpr huC.symm
      let vC : {v' : SmallVar V G // FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr e} :=
        ⟨.inl C, hadjC, by simp⟩
      have huniv : (Finset.univ : Finset {v' : SmallVar V G //
          FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr e}) = {vC, vsym} := by
        ext ⟨C' | d', h1, h2⟩ <;> simp only [Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_iff]
        · exact Or.inl (Subtype.ext (congrArg Sum.inl
            (heHat.eq_edgeComponent_of_eq ((smallClusterFG_adj_edge_inl G eHat u C').mp h1))))
        · refine Or.inr (Subtype.ext ?_)
          have h1' := (smallClusterFG_adj_edge_inr G eHat u d').mp h1
          rcases (SimpleGraph.dart_edge_eq_iff d' e).mp (congrArg Subtype.val h1') with
            rfl | rfl <;> first | rfl | exact absurd rfl h2
      rw [huniv, Finset.prod_pair (by simp [vC, vsym]), ite_eq_left_iff.mpr fun h ↦ absurd huC h]
      exact congrArg₂ (· * ·) (comp_other_msg_eq eHat wMin wMax m (f := .inr (.inr u))
        (g := .inl ()) hadjC (smallClusterFG_adj_prior_inl G eHat C) (by simp) _ zRest w x0
        (by simp [glueCfg_mem]) (fun _ ↦ by simp [glueCfg_mem])) hm_symm
    · have huniv : (Finset.univ : Finset {v' : SmallVar V G //
          FG.adj (.inr (.inr u)) v' ∧ v' ≠ .inr e}) = {vsym} := by
        ext ⟨C' | d', h1, h2⟩ <;> simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        · have h1' := (smallClusterFG_adj_edge_inl G eHat u C').mp h1
          exact absurd (heHat.eq_edgeComponent_of_eq h1' ▸ h1').symm huC
        · ext1
          have h1' := (smallClusterFG_adj_edge_inr G eHat u d').mp h1
          rcases (SimpleGraph.dart_edge_eq_iff d' e).mp (congrArg Subtype.val h1') with
            rfl | rfl <;> first | rfl | exact absurd rfl h2
      rw [huniv, Finset.prod_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h huC, one_mul]
      exact hm_symm
  rw [hphi, hprod_v]; ring

/-- Update rule of $m_{f_{\hat{e}^{(C)}} \to v_C}$ (`eq:alg1:4`). -/
theorem rawSumProductFactorStep_edge_comp (heHat : IsComponentEdgeChoice G eHat)
    {C : G.ConnectedComponent} {i j : V} (hij : G.Adj i j)
    (hC : eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess) :
    let d₁ : G.Dart := ⟨(i, j), hij⟩; let d₂ : G.Dart := ⟨(j, i), hij.symm⟩
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inr (.inr (eHat C))) (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) =
      ∑ ti : CascadeProcess → SmallTime V, ∑ sji : CascadeProcess → Fin 2,
        ∑ tj : CascadeProcess → SmallTime V, ∑ sij : CascadeProcess → Fin 2,
          psiDir lam d₁ (fun I ↦ BoundedTime.toENat (ti I)) sij
              (fun I ↦ BoundedTime.toENat (tj I)) *
            psiDir lam d₂ (fun I ↦ BoundedTime.toENat (tj I)) sji
              (fun I ↦ BoundedTime.toENat (ti I)) *
            m (.inr (.inl i)) (.inr d₂)
              ((dartScopeEquiv G eHat wMin wMax d₂).symm (w, x0, ti, sji)) *
            m (.inr (.inl j)) (.inr d₁)
              ((dartScopeEquiv G eHat wMin wMax d₁).symm (w, x0, tj, sij)) := by
  classical
  let FG := smallClusterFG G eHat
  let d₁ : G.Dart := ⟨(i, j), hij⟩; let d₂ : G.Dart := ⟨(j, i), hij.symm⟩
  have hij_ne : i ≠ j := G.ne_of_adj hij
  have hd_ne : d₁ ≠ d₂ := fun h ↦ hij_ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hd1 : FG.adj (.inr (.inr (eHat C))) (.inr d₁) :=
    (smallClusterFG_adj_edge_inr G eHat (eHat C) d₁).mpr hC.symm
  have hd2 : FG.adj (.inr (.inr (eHat C))) (.inr d₂) :=
    (smallClusterFG_adj_edge_inr G eHat (eHat C) d₂).mpr (hC.symm ▸ Subtype.ext Sym2.eq_swap)
  rw [rawSumProductFactorStep_def,
    ← (compEdgeScopeRestEquiv eHat wMin wMax hij hC).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ti _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sji _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun tj _ ↦ Finset.sum_congr rfl fun sij _ ↦ ?_
  let zRest := (compEdgeScopeRestEquiv eHat wMin wMax hij hC).symm (ti, sji, tj, sij)
  let zFull := (smallGlobalCfgEquiv V G wMin wMax).symm
    (w, x0, (fun k ↦ if k = i then ti else tj), (fun d ↦ if d = d₂ then sji else sij))
  have hphi : smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inr (eHat C)))
      (glueCfg ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) zRest) =
      psiDir lam d₁ (fun I ↦ BoundedTime.toENat (ti I)) sij (fun I ↦ BoundedTime.toENat (tj I)) *
        psiDir lam d₂ (fun I ↦ BoundedTime.toENat (tj I)) sji
          (fun I ↦ BoundedTime.toENat (ti I)) := by
    rw [smallFactorPotential_glue hG eHat fW wMin wMax fX0 lam fObs xTilde (.inr (.inr (eHat C)))
      (.inl C) _ zRest zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ ?_⟩]
    · rw [smallRawFactor_edge, hC, psiUndirEdge_mk G lam _ _ hij]
      have hds1 : (⟨(i, j), hij⟩ : G.Dart) = d₁ := rfl
      have hds2 : (⟨(j, i), hij.symm⟩ : G.Dart) = d₂ := rfl
      rw [hds1, hds2]; simp [zFull, hij_ne.symm, hd_ne]
    · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩
      · simp [zFull]
      · simp [zFull]
      · exact absurd hv (not_mem_varScope_smallClusterFG_inl_infTime G eHat C _ _)
      · exact absurd hv (not_mem_varScope_smallClusterFG_inl_relSign G eHat C _ _)
    · rcases (comp_scopeDiff_mem_iff eHat hij hC c).mp ⟨hf, hnv⟩ with
        ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩ | ⟨I, rfl⟩
      · simp [zFull, zRest, compEdgeScopeRestEquiv]
      · simp [zFull, zRest, compEdgeScopeRestEquiv, hij_ne.symm]
      · dsimp only [zFull, zRest, compEdgeScopeRestEquiv]
        rw [smallGlobalCfgEquiv_symm_relSign, ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne).symm
      · simp [zFull, zRest, compEdgeScopeRestEquiv, d₂]
  have hprod : (∏ v' : {v' : SmallVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C},
        ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inr (.inr (eHat C)),
          m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
            (glueCfg ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) zRest))) =
      m (.inr (.inl i)) (.inr d₂) ((dartScopeEquiv G eHat wMin wMax d₂).symm (w, x0, ti, sji)) *
        m (.inr (.inl j)) (.inr d₁)
          ((dartScopeEquiv G eHat wMin wMax d₁).symm (w, x0, tj, sij)) := by
    let v₂ : {v' : SmallVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C} :=
      ⟨.inr d₂, hd2, by simp⟩
    let v₁ : {v' : SmallVar V G // FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C} :=
      ⟨.inr d₁, hd1, by simp⟩
    have huniv : (Finset.univ : Finset {v' : SmallVar V G //
        FG.adj (.inr (.inr (eHat C))) v' ∧ v' ≠ .inl C}) = {v₂, v₁} := by
      ext ⟨C' | d', h1, h2⟩ <;> simp only [Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_iff]
      · exact absurd (congrArg Sum.inl
          (heHat.injective ((smallClusterFG_adj_edge_inl G eHat (eHat C) C').mp h1))) h2
      · have h1' := (smallClusterFG_adj_edge_inr G eHat (eHat C) d').mp h1
        rcases SimpleGraph.dart_edge_eq_mk'_iff.mp (congrArg Subtype.val (h1'.trans hC)) with
          h | h <;> [right; left] <;> exact Subtype.ext (congrArg Sum.inr (Dart.ext _ _ h))
    rw [huniv, Finset.prod_pair (fun h ↦ hd_ne (Sum.inr.inj (congrArg Subtype.val h)).symm)]
    refine congrArg₂ (· * ·)
      (dart_other_msg_eq eHat wMin wMax m (f := .inr (.inr (eHat C))) (g := .inr (.inl i)) hd2
        ((smallClusterFG_adj_node_inr G eHat i d₂).mpr rfl) (by simp) _ zRest w x0 ti sji
        (by simp [glueCfg_mem]) (fun _ ↦ by simp [glueCfg_mem])
        (fun _ ↦ by simp [glueCfg_notMem, zRest, compEdgeScopeRestEquiv, d₂])
        (fun _ ↦ by simp [glueCfg_notMem, zRest, compEdgeScopeRestEquiv, d₂]))
      (dart_other_msg_eq eHat wMin wMax m (f := .inr (.inr (eHat C))) (g := .inr (.inl j)) hd1
        ((smallClusterFG_adj_node_inr G eHat j d₁).mpr rfl) (by simp) _ zRest w x0 tj sij
        (by simp [glueCfg_mem]) (fun _ ↦ by simp [glueCfg_mem])
        (fun _ ↦ by simp [glueCfg_notMem, zRest, compEdgeScopeRestEquiv, d₁, hij_ne.symm])
        (fun _ ↦ by
          rw [glueCfg_notMem _ _ (by simp)]; dsimp only [zRest, compEdgeScopeRestEquiv]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne))
  rw [hphi, hprod]; ring

/-- Update rule of $m_{\underline{f}_{W, X^{(0)}} \to v_C}$ (`eq:alg2:5`). -/
theorem rawSumProductFactorStep_prior_comp (C : G.ConnectedComponent)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    [DecidableEq G.ConnectedComponent] :
    rawSumProductFactorStep (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) m
        (.inl ()) (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) =
      reducedObsPrior fW wMin wMax (Fintype.card V) w * fX0 x0 *
        ∏ C' ∈ Finset.univ.erase C,
          m (.inr (.inr (eHat C'))) (.inl C')
            ((compScopeEquiv G eHat wMin wMax C').symm (w, x0)) := by
  classical
  let FG := smallClusterFG G eHat
  have hdiff : FG.factorScope (.inl ()) \ FG.varScope (.inl C) = ∅ := by
    ext c; simp only [Set.mem_sdiff, ClusterFactorGraph.mem_factorScope_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    rintro ⟨C' | d, hv, hvc⟩
    · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩
      · exact mem_varScope_smallClusterFG_obsW G eHat (.inl C)
      · exact mem_varScope_smallClusterFG_initNode G eHat (.inl C) u
      · exact absurd hvc (not_mem_varScope_smallClusterFG_inl_infTime G eHat C' _ _)
      · exact absurd hvc (not_mem_varScope_smallClusterFG_inl_relSign G eHat C' _ _)
    · exact absurd hv (not_smallClusterFG_adj_prior_inr G eHat d)
  let zRest₀ : ScopedCfg (SmallState V G wMin wMax)
      (FG.factorScope (.inl ()) \ FG.varScope (.inl C)) :=
    fun ⟨_, hc⟩ ↦ False.elim (by rw [hdiff] at hc; exact hc)
  have _ : Unique (ScopedCfg (SmallState V G wMin wMax)
      (FG.factorScope (.inl ()) \ FG.varScope (.inl C))) :=
    ⟨⟨zRest₀⟩, fun _ ↦ funext fun ⟨_, hc⟩ ↦ False.elim (by rw [hdiff] at hc; exact hc)⟩
  rw [rawSumProductFactorStep_def, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : ScopedCfg (SmallState V G wMin wMax)
      (FG.factorScope (.inl ()) \ FG.varScope (.inl C))) = zRest₀ from Subsingleton.elim _ _]
  let zFull := (smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, default, default)
  have hphi : smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde (.inl ())
      (glueCfg ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) zRest₀) =
      reducedObsPrior fW wMin wMax (Fintype.card V) w * fX0 x0 := by
    rw [smallFactorPotential_glue hG eHat fW wMin wMax fX0 lam fObs xTilde (.inl ()) (.inl C)
      _ zRest₀ zFull fun c _ ↦ ⟨fun hv ↦ ?_, fun hnv hf ↦ by
        have hs : c ∈ FG.factorScope (.inl ()) \ FG.varScope (.inl C) := ⟨hf, hnv⟩
        rw [hdiff] at hs; exact False.elim hs⟩]
    · rw [smallRawFactor_prior]
      simp only [zFull, smallGlobalCfgEquiv_symm_obsW, smallGlobalCfgEquiv_symm_initNode]
    · rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩ <;> simp [zFull] at hv ⊢
  have hprod : (∏ v' : {v' : SmallVar V G // FG.adj (.inl ()) v' ∧ v' ≠ .inl C},
        ∏ g ∈ Finset.univ with FG.adj g v'.1 ∧ g ≠ .inl (),
          m g v'.1 (subRestrictCfg (FG.varScope_subset_factorScope v'.2.1)
            (glueCfg ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) zRest₀))) =
      ∏ C' ∈ Finset.univ.erase C, m (.inr (.inr (eHat C'))) (.inl C')
        ((compScopeEquiv G eHat wMin wMax C').symm (w, x0)) := by
    let eqv : {v' : SmallVar V G // FG.adj (.inl ()) v' ∧ v' ≠ .inl C} ≃
        {C' : G.ConnectedComponent // C' ∈ Finset.univ.erase C} :=
      { toFun := fun | ⟨.inl C', _, h2⟩ => ⟨C', Finset.mem_erase.mpr
                         ⟨fun h ↦ h2 (congrArg Sum.inl h), Finset.mem_univ _⟩⟩
                     | ⟨.inr d, h1, _⟩ => absurd h1 (not_smallClusterFG_adj_prior_inr G eHat d)
        invFun := fun C' ↦
          ⟨.inl C'.1, smallClusterFG_adj_prior_inl G eHat C'.1,
            fun h ↦ (Finset.mem_erase.mp C'.2).1 (Sum.inl.inj h)⟩
        left_inv := fun
          | ⟨.inl _, _, _⟩ => rfl
          | ⟨.inr d, h1, _⟩ => absurd h1 (not_smallClusterFG_adj_prior_inr G eHat d)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Finset.prod_coe_sort (Finset.univ.erase C), ← eqv.symm.prod_comp]
    refine Finset.prod_congr rfl fun C' _ ↦ ?_
    exact comp_other_msg_eq eHat wMin wMax m (f := .inl ()) (g := .inr (.inr (eHat C'.1)))
      (smallClusterFG_adj_prior_inl G eHat C'.1)
      ((smallClusterFG_adj_edge_inl G eHat (eHat C'.1) C'.1).mpr rfl) (by simp) _ zRest₀ w x0
      (by simp [glueCfg_mem]) (fun _ ↦ by simp [glueCfg_mem])
  rw [hphi, hprod]

end UpdateRules

end

end Papers.arxiv_2310_19138
