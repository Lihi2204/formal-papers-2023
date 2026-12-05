module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.DegRemovalHypergeometric
public import Papers.arxiv_2303_16596.GiantRemoved

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exploded-Model Regularity, Red-Leaf Concentration, and Component Bounds

Reindexing invariance, hypergeometric red-leaf concentration in the largest exploded component,
exact finite-graph component and edge correspondence for `removedGraph` and `maxComponentEdges`,
and weak `rSetWeak` regularity of the exploded configuration model from Remco van der Hofstad and
Manish Pandey, *Connectivity of random graphs after centrality-based vertex removal*
(`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `redInCompConfig`, `redInLargestConfig`, `largestComponentDegVertices_reindexVerts_of_lt`,
  `largestComponentEdges_reindexVerts_of_lt`, `configProb_redInLargest_diff_le`:
  reindexing invariance of the largest exploded component and hypergeometric concentration of red
  degree-`1` vertices inside it.
- `removedGraph_component_eq_surviving`, `survivingInComp_eq_component`,
  `maxComponentVertices_le_largest`, `largestSub_le_maxComponentVertices`,
  `maxComponentVertices_le_max`, `maxComponentVertices_eq_of_second_lt`,
  `explodedVertEquiv_of_isDegRemovalSet`: finite-graph vertex bounds and canonical
  reindexing equivalence across degree removal sets.
- `rSetWeak`, `tendsto_redCount_div`, `tendsto_card_explodedVert_div`,
  `isRegularDegreeSeq_explodedDeg`, `canon_exploded_regular`, `configProb_tie_tendsto`:
  weak `rSetWeak` regularity of the exploded configuration model and vanishing tie probability.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`):
  `\label{giant component condition and the proportion of giant}` and Section 3.1 (lines
  212–286, 684–780).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology Finset ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal Graph Sym2

universe u

/-! ### 1. Reindexing Invariance and Red-Leaf Concentration -/

section ExplodedBridge

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Number of red vertices in component `K` of a configuration `C'` on `ExplodedVert d S`. -/
noncomputable def redInCompConfig (S : Finset V) {C' : Configuration (explodedDeg d S)}
    (K : C'.toSimpleGraph.ConnectedComponent) : ℕ :=
  #((componentVertFinset C' K).filter fun x ↦ isRedVert d S x)

theorem redInCompConfig_def (S : Finset V) {C' : Configuration (explodedDeg d S)}
    (K : C'.toSimpleGraph.ConnectedComponent) :
    redInCompConfig S K = #((componentVertFinset C' K).filter fun x ↦ isRedVert d S x) := by
  unfold redInCompConfig; rfl

/-- Number of red vertices in the selected largest component of
`C' : Configuration (explodedDeg d S)`. -/
noncomputable def redInLargestConfig (S : Finset V)
    (C' : Configuration (explodedDeg d S)) : ℕ :=
  match C'.largestComponentOpt with | some K => redInCompConfig S K | none => 0

theorem redInLargestConfig_def (S : Finset V) (C' : Configuration (explodedDeg d S)) :
    redInLargestConfig S C' =
      match C'.largestComponentOpt with | some K => redInCompConfig S K | none => 0 := by
  unfold redInLargestConfig; rfl

theorem redInComp_eq_redInCompConfig (C : Configuration d) (S : Finset V)
    (K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent) :
    redInComp C S K = redInCompConfig S K := by
  rw [redInComp_def, redInCompConfig_def]

theorem redInLargestConfig_le_largest (S : Finset V) (C' : Configuration (explodedDeg d S)) :
    redInLargestConfig S C' ≤ C'.largestComponentVertices := by
  rw [redInLargestConfig_def]
  rcases h : C'.largestComponentOpt with _ | K
  · simp
  · dsimp only; rw [redInCompConfig_def]
    exact (Finset.card_filter_le _ _).trans (C'.card_componentVertFinset_le_largest K)

theorem nonempty_of_second_lt {V₁ : Type*} [Fintype V₁] {d₁ : V₁ → ℕ}
    {C : Configuration d₁} (hlt : C.secondComponentVertices < C.largestComponentVertices) :
    Nonempty V₁ := by
  by_contra hem; rw [not_nonempty_iff] at hem
  have hsum := C.sum_largestComponentDegVertices
  rw [Finset.univ_eq_empty, Finset.image_empty, Finset.sum_empty] at hsum; omega

private noncomputable def reindexSimpleIso' {V₁ V₂ : Type*} {d₁ : V₁ → ℕ} {d₂ : V₂ → ℕ}
    (e : V₁ ≃ V₂) (hd : ∀ v, d₁ v = d₂ (e v)) (C : Configuration d₁) :
    C.toSimpleGraph ≃g (Configuration.reindexVerts e hd C).toSimpleGraph where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [Configuration.toSimpleGraph_adj, ne_eq, e.injective.eq_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hs1 : ((Configuration.stubReindex e hd).symm ⟨e u, j⟩).1 = u :=
        (Configuration.stubReindex_symm_fst e hd ⟨e u, j⟩).trans (e.symm_apply_apply u)
      rcases hs : (Configuration.stubReindex e hd).symm ⟨e u, j⟩ with ⟨w, i⟩
      have hw : w = u := (congrArg Sigma.fst hs).symm.trans hs1
      subst hw; refine ⟨i, e.injective ?_⟩
      rw [← hs, ← Configuration.stubReindex_fst e hd (C _), ← Configuration.apply_reindexVerts]
      exact hj
    · rcases hs' : Configuration.stubReindex e hd ⟨u, i⟩ with ⟨w, j⟩
      have hw : w = e u := (congrArg Sigma.fst hs').symm.trans
        (Configuration.stubReindex_fst e hd ⟨u, i⟩)
      subst hw; refine ⟨j, ?_⟩
      rw [← hs', Configuration.apply_reindexVerts, Equiv.symm_apply_apply,
        Configuration.stubReindex_fst, hi]

theorem mem_componentVertFinset_reindex_of_lt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {d₁ : V₁ → ℕ} {d₂ : V₂ → ℕ} (e : V₁ ≃ V₂) (hd : ∀ v, d₁ v = d₂ (e v))
    (C : Configuration d₁) (hlt : C.secondComponentVertices < C.largestComponentVertices)
    {K : C.toSimpleGraph.ConnectedComponent}
    (hK : #(componentVertFinset C K) = C.largestComponentVertices) (w : V₂) :
    w ∈ componentVertFinset (Configuration.reindexVerts e hd C)
        ((C.reindexSimpleIso e hd).connectedComponentEquiv K) ↔
      e.symm w ∈ componentVertFinset C K := by
  let φ := reindexSimpleIso' e hd C; let C' := Configuration.reindexVerts e hd C
  have hm (v : V₁) : e v ∈ (φ.connectedComponentEquiv K).supp ↔ v ∈ K.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.Iso.connectedComponentEquiv_apply]
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := φ) (v := v) (C := K)
  have hcard2 : #(componentVertFinset C' (φ.connectedComponentEquiv K)) =
      C'.largestComponentVertices := by
    rw [Configuration.largestComponentVertices_reindexVerts, ← hK]
    refine Finset.card_bij (fun u _ ↦ e.symm u) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
    · rw [mem_componentVertFinset] at hu ⊢; rwa [← hm, e.apply_symm_apply]
    · rw [mem_componentVertFinset] at hv ⊢; rwa [hm]
  have hlt' : C'.secondComponentVertices < C'.largestComponentVertices := by
    rwa [Configuration.secondComponentVertices_reindexVerts,
      Configuration.largestComponentVertices_reindexVerts]
  have heq : (C.reindexSimpleIso e hd).connectedComponentEquiv K = φ.connectedComponentEquiv K :=
    (C'.existsUnique_largestComponent_of_lt hlt').unique
      (by rw [Configuration.card_componentVertFinset_reindex,
        Configuration.largestComponentVertices_reindexVerts, hK]) hcard2
  rw [heq, mem_componentVertFinset, mem_componentVertFinset, ← hm (e.symm w), e.apply_symm_apply]

theorem largestComponentDegVertices_reindexVerts_of_lt {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {d₁ : V₁ → ℕ} {d₂ : V₂ → ℕ} (e : V₁ ≃ V₂)
    (hd : ∀ v, d₁ v = d₂ (e v)) (C : Configuration d₁)
    (hlt : C.secondComponentVertices < C.largestComponentVertices) (j : ℕ) :
    (Configuration.reindexVerts e hd C).largestComponentDegVertices j =
      C.largestComponentDegVertices j := by
  have := nonempty_of_second_lt hlt; obtain ⟨K, hopt, hK⟩ := C.exists_largestComponentOpt
  have hopt' := Configuration.largestComponentOpt_reindexVerts_of_lt e hd C hlt
  rw [hopt, Option.map_some] at hopt'
  rw [Configuration.largestComponentDegVertices_of_some _ hopt',
    Configuration.largestComponentDegVertices_of_some _ hopt,
    componentDegCount_eq_card_filter, componentDegCount_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
  · rw [Finset.mem_filter] at hw ⊢
    exact ⟨(mem_componentVertFinset_reindex_of_lt e hd C hlt hK w).mp hw.1,
      by rw [hd, e.apply_symm_apply]; exact hw.2⟩
  · rw [Finset.mem_filter] at hv ⊢
    exact ⟨(mem_componentVertFinset_reindex_of_lt e hd C hlt hK (e v)).mpr (by simpa using hv.1),
      (hd v).symm.trans hv.2⟩

theorem largestComponentEdges_reindexVerts_of_lt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {d₁ : V₁ → ℕ} {d₂ : V₂ → ℕ} (e : V₁ ≃ V₂) (hd : ∀ v, d₁ v = d₂ (e v))
    (C : Configuration d₁) (hlt : C.secondComponentVertices < C.largestComponentVertices) :
    (Configuration.reindexVerts e hd C).largestComponentEdges = C.largestComponentEdges := by
  have := nonempty_of_second_lt hlt; obtain ⟨K, hopt, hK⟩ := C.exists_largestComponentOpt
  have hopt' := Configuration.largestComponentOpt_reindexVerts_of_lt e hd C hlt
  rw [hopt, Option.map_some] at hopt'
  rw [Configuration.largestComponentEdges_of_some _ hopt',
    Configuration.largestComponentEdges_of_some _ hopt]
  have h2a := two_mul_componentEdgeCount (Configuration.reindexVerts e hd C)
    ((C.reindexSimpleIso e hd).connectedComponentEquiv K)
  have h2b := two_mul_componentEdgeCount C K
  have hsum : ∑ w ∈ componentVertFinset (Configuration.reindexVerts e hd C)
        ((C.reindexSimpleIso e hd).connectedComponentEquiv K), d₂ w =
      ∑ v ∈ componentVertFinset C K, d₁ v :=
    Finset.sum_bij (fun w _ ↦ e.symm w)
      (fun w hw ↦ (mem_componentVertFinset_reindex_of_lt e hd C hlt hK w).mp hw)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, (mem_componentVertFinset_reindex_of_lt e hd C hlt hK (e v)).mpr
        (by simpa using hv), e.symm_apply_apply v⟩)
      (fun w _ ↦ by rw [hd, e.apply_symm_apply])
  omega

private def extPermDegOne {W : Type*} (d' : W → ℕ) [DecidablePred (fun x ↦ d' x = 1)]
    (π : Equiv.Perm {x : W // d' x = 1}) : Equiv.Perm W where
  toFun x := if hx : d' x = 1 then (π ⟨x, hx⟩).1 else x
  invFun x := if hx : d' x = 1 then (π.symm ⟨x, hx⟩).1 else x
  left_inv x := by by_cases hx : d' x = 1 <;> simp [hx, (π ⟨x, _⟩).2]
  right_inv x := by by_cases hx : d' x = 1 <;> simp [hx, (π.symm ⟨x, _⟩).2]

theorem configProb_redInLargest_diff_le (d : V → ℕ) (S : Finset V) {t : ℝ} (ht : 0 < t) :
    configProb (explodedDeg d S) (fun C' ↦ t ≤ |(redInLargestConfig S C' : ℝ) -
        (redCount d S : ℝ) * (C'.largestComponentDegVertices 1 : ℝ) /
          (degreeCount (explodedDeg d S) 1 : ℝ)|) ≤
      (degreeCount (explodedDeg d S) 1 : ℝ) / (4 * t ^ 2) +
        configProb (explodedDeg d S)
          (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices) := by
  classical
  let d' := explodedDeg d S
  let bad (C' : Configuration d') : Prop :=
    t ≤ |(redInLargestConfig S C' : ℝ) -
      (redCount d S : ℝ) * (C'.largestComponentDegVertices 1 : ℝ) / (degreeCount d' 1 : ℝ)|
  let Egood (C' : Configuration d') : Prop :=
    C'.secondComponentVertices < C'.largestComponentVertices ∧ bad C'
  have hmono : configProb d' bad ≤ configProb d' Egood +
      configProb d' (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices) :=
    (configProb_mono fun C' hC' ↦ by
      by_cases hlt : C'.secondComponentVertices < C'.largestComponentVertices
      · exact .inl ⟨hlt, hC'⟩
      · exact .inr (not_lt.mp hlt)).trans (configProb_union_le d' _ _)
  refine hmono.trans (add_le_add ?_ (configProb_congr_iff fun _ ↦ Iff.rfl).le)
  rcases Nat.eq_zero_or_pos (Fintype.card (Configuration d')) with hM0 | hMpos
  · simp only [configProb_def, hM0, Nat.cast_zero, div_zero]; positivity
  let U := {x : ExplodedVert d S // d' x = 1}
  let A : Finset U := Finset.univ.filter fun u ↦ isRedVert d S u.1
  have hU_card : Fintype.card U = degreeCount d' 1 := by rw [Fintype.card_subtype, degreeCount_def]
  have hA_card : #A = redCount d S := by
    rw [← card_redVert d S]; symm
    exact Finset.card_bij (fun w _ ↦ ⟨.inr w, explodedDeg_inr d S w⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h))
      (fun ⟨w, _⟩ hu ↦ match w with
        | .inl _ => False.elim (by simp [A] at hu)
        | .inr w => ⟨w, Finset.mem_univ _, rfl⟩)
  have hext_deg (π : Equiv.Perm U) (x : ExplodedVert d S) : d' x = d' (extPermDegOne d' π x) := by
    dsimp [extPermDegOne]; split_ifs with hx; exacts [hx.trans (π ⟨x, hx⟩).2.symm, rfl]
  let goodC := Finset.univ.filter fun C' : Configuration d' ↦
    C'.secondComponentVertices < C'.largestComponentVertices
  have hinv_sum (π : Equiv.Perm U) : #(Finset.univ.filter Egood) = ∑ C' ∈ goodC,
      if bad (Configuration.reindexVerts (extPermDegOne d' π) (hext_deg π) C') then 1 else 0 := by
    have hp := Configuration.configProb_reindexVerts (extPermDegOne d' π) (hext_deg π) Egood
    rw [configProb_def, configProb_def] at hp
    have hce := Nat.cast_injective (R := ℝ) ((div_left_inj₀ (Nat.cast_ne_zero.mpr hMpos.ne')).mp hp)
    rw [← hce, ← Finset.card_filter]; refine congrArg Finset.card (Finset.ext fun C' ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Egood, goodC,
      Configuration.secondComponentVertices_reindexVerts,
      Configuration.largestComponentVertices_reindexVerts]
  have hMperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm U) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (Fintype.card (Equiv.Perm U) : ℝ) * #(Finset.univ.filter Egood) = ∑ C' ∈ goodC,
      (#(Finset.univ.filter fun π : Equiv.Perm U ↦
        bad (Configuration.reindexVerts (extPermDegOne d' π) (hext_deg π) C')) : ℝ) := by
    norm_cast; rw [← Finset.card_univ (α := Equiv.Perm U), ← smul_eq_mul, ← Finset.sum_const,
      Finset.sum_congr rfl fun π _ ↦ hinv_sum π, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  have hcheb : ∀ C' ∈ goodC, (#(Finset.univ.filter fun π : Equiv.Perm U ↦
        bad (Configuration.reindexVerts (extPermDegOne d' π) (hext_deg π) C')) : ℝ) ≤
      (Fintype.card (Equiv.Perm U) : ℝ) * (degreeCount d' 1 : ℝ) / (4 * t ^ 2) := by
    intro C' hC'; have hlt := (Finset.mem_filter.mp hC').2; have := nonempty_of_second_lt hlt
    obtain ⟨K, hKopt, hK⟩ := C'.exists_largestComponentOpt
    let B : Finset U := Finset.univ.filter fun u ↦ u.1 ∈ componentVertFinset C' K
    have hB_card : #B = C'.largestComponentDegVertices 1 := by
      rw [Configuration.largestComponentDegVertices_of_some _ hKopt,
        componentDegCount_eq_card_filter]
      exact Finset.card_bij (fun u _ ↦ u.1)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, u.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩)
    have hred_eq (π : Equiv.Perm U) :
        redInLargestConfig S
            (Configuration.reindexVerts (extPermDegOne d' π) (hext_deg π) C') =
          #(B.filter fun u ↦ π u ∈ A) := by
      have hopt' := Configuration.largestComponentOpt_reindexVerts_of_lt
        (extPermDegOne d' π) (hext_deg π) C' hlt
      rw [hKopt, Option.map_some] at hopt'
      rw [redInLargestConfig_def, hopt']; dsimp only; rw [redInCompConfig_def]
      symm; refine Finset.card_bij (fun u _ ↦ (π u).1) (fun u hu ↦ ?_)
        (fun _ _ _ _ h ↦ π.injective (Subtype.ext h)) (fun y hy ↦ ?_)
      · obtain ⟨huB, huA⟩ := Finset.mem_filter.mp hu
        have hmem := (mem_componentVertFinset_reindex_of_lt (extPermDegOne d' π) (hext_deg π)
          C' hlt hK (extPermDegOne d' π u.1)).mpr (by simpa using (Finset.mem_filter.mp huB).2)
        exact Finset.mem_filter.mpr
          ⟨(by simp [extPermDegOne, u.2] : extPermDegOne d' π u.1 = (π u).1) ▸ hmem,
            (Finset.mem_filter.mp huA).2⟩
      · obtain ⟨hyK, hyRed⟩ := Finset.mem_filter.mp hy
        have hy1 : d' y = 1 := by
          rcases y with _ | _ <;> [simp at hyRed; exact explodedDeg_inr d S _]
        let u : U := π.symm ⟨y, hy1⟩
        have hext_u : extPermDegOne d' π u.1 = y := by
          have h1 : extPermDegOne d' π u.1 = (π u).1 := by dsimp [extPermDegOne]; simp [u.2]
          simp [h1, u]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [u] using hyRed⟩⟩, by simp [u]⟩
        have hback := (mem_componentVertFinset_reindex_of_lt
          (extPermDegOne d' π) (hext_deg π) C' hlt hK y).mp hyK
        rwa [← (extPermDegOne d' π).symm_apply_eq.mpr hext_u.symm]
    have hflt_eq : (Finset.univ.filter fun π : Equiv.Perm U ↦
          bad (Configuration.reindexVerts (extPermDegOne d' π) (hext_deg π) C')) =
        Finset.univ.filter fun π : Equiv.Perm U ↦ t ≤ |(#(B.filter fun u ↦ π u ∈ A) : ℝ) -
          (#A : ℝ) * (#B : ℝ) / (Fintype.card U : ℝ)| :=
      Finset.filter_congr fun π _ ↦ by
        simp only [bad, largestComponentDegVertices_reindexVerts_of_lt _ _ C' hlt 1, hred_eq,
          hA_card, hB_card, hU_card]
    rw [hflt_eq]
    refine ((div_le_iff₀ hMperm_pos).mp (hypergeometric_perm_chebyshev A B ht)).trans ?_
    rw [hU_card]; exact le_of_eq (by ring)
  have hle_sum : (Fintype.card (Equiv.Perm U) : ℝ) * #(Finset.univ.filter Egood) ≤
      (Fintype.card (Equiv.Perm U) : ℝ) *
        ((degreeCount d' 1 : ℝ) / (4 * t ^ 2) * (Fintype.card (Configuration d') : ℝ)) := by
    rw [havg]; refine (Finset.sum_le_sum hcheb).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodC)
      fun _ _ _ ↦ by positivity).trans_eq (by simp [Finset.sum_const]; ring)
  rw [configProb_def, div_le_iff₀ (Nat.cast_pos.mpr hMpos)]
  exact le_of_mul_le_mul_left hle_sum hMperm_pos

end ExplodedBridge

/-! ### 2. Finite-Graph Component Inequalities and Canonical Equivalence -/

section FiniteGraphBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

private lemma walk_subset_pair_of_deg_one {W : Type*} {d' : W → ℕ} {C' : Configuration d'}
    {a b : W} (ha : d' a = 1) (hb : d' b = 1) (hab : (C' ⟨a, ⟨0, ha ▸ Nat.zero_lt_one⟩⟩).1 = b) :
    ∀ {x y : W} (_ : C'.toSimpleGraph.Walk x y),
      x ∈ ({a, b} : Set W) → y ∈ ({a, b} : Set W) := by
  have hba : (C' ⟨b, ⟨0, hb ▸ Nat.zero_lt_one⟩⟩).1 = a := by
    rcases hs : C' ⟨a, ⟨0, ha ▸ Nat.zero_lt_one⟩⟩ with ⟨w, i⟩
    have hw : w = b := (congrArg Sigma.fst hs).symm.trans hab; subst hw
    have hi0 : i = ⟨0, hb ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi0; rw [← hs, C'.apply_apply]
  intro x y p; induction p with
  | nil => exact id
  | @cons x z _ hxz _ ih =>
    intro hx; obtain ⟨_, s, hs⟩ := (Configuration.toSimpleGraph_adj C' x z).mp hxz
    rcases hx with rfl | rfl
    · have hs0 : s = ⟨0, ha ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := s.isLt; omega)
      rw [hs0] at hs; exact ih (.inr (hs.symm.trans hab))
    · have hs0 : s = ⟨0, hb ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := s.isLt; omega)
      rw [hs0] at hs; exact ih (.inl (hs.symm.trans hba))

private lemma sym2_pair_eq_iff_exploded {W : Type*} {d' : W → ℕ} (C' : Configuration d')
    (a b : Stub d') : s(a, C' a) = s(b, C' b) ↔ a = b ∨ a = C' b := by
  rw [Sym2.eq_iff]; refine ⟨fun h ↦ h.elim (.inl ·.1) (.inr ·.1), ?_⟩
  rintro (rfl | rfl) <;> [exact .inl ⟨rfl, rfl⟩; exact .inr ⟨rfl, C'.apply_apply b⟩]

theorem removedGraph_component_eq_surviving (C : Configuration d) (S : Finset V)
    (M : (removedGraph C S).ConnectedComponent) :
    ∃ K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent,
      (survivingInComp C S K).Nonempty ∧
      (V(M.1) : Set V) = (survivingInComp C S K : Set V) ∧
      V(M.1).ncard = #(componentVertFinset (explodeConfigEquiv d S C) K) - redInComp C S K ∧
      E(M.1).ncard = componentEdgeCount (explodeConfigEquiv d S C) K - redInComp C S K ∧
      redInComp C S K ≤ #(componentVertFinset (explodeConfigEquiv d S C) K) ∧
      redInComp C S K ≤ componentEdgeCount (explodeConfigEquiv d S C) K := by
  classical
  let C' := explodeConfigEquiv d S C
  obtain ⟨v₀, hv₀M⟩ := M.property.nonempty
  have hv₀G : v₀ ∈ V(removedGraph C S) := M.property.le.vertexSet_mono hv₀M
  have hv₀_ns : v₀ ∉ S := by
    simpa [removedGraph_def, Graph.vertexSet_deleteVerts] using hv₀G
  let K := C'.toSimpleGraph.connectedComponentMk (.inl ⟨v₀, hv₀_ns⟩)
  have hv₀K : v₀ ∈ survivingInComp C S K :=
    (mem_survivingInComp C S K v₀).mpr
      ⟨hv₀_ns, (SimpleGraph.ConnectedComponent.mem_supp_iff K _).mpr rfl⟩
  obtain ⟨hreach, _, _, hcard⟩ := survivingInComp_eq_component_and_edges C S K hv₀K
  have hV : (V(M.1) : Set V) = (survivingInComp C S K : Set V) := by
    ext v; rw [Graph.ConnectedComponent.eq_connectedComponentOf hv₀M,
      Graph.mem_vertexSet_connectedComponentOf_iff hv₀G, Finset.mem_coe, hreach v]
  have hred_vert : redInComp C S K ≤ #(componentVertFinset C' K) := by
    rw [redInComp_def]; exact Finset.card_filter_le _ _
  have hred_edge : redInComp C S K ≤ componentEdgeCount C' K :=
    (componentEdgeCount_survivingInComp C S K ⟨v₀, hv₀K⟩).2
  let A : Finset (Stub (explodedDeg d S)) :=
    Finset.univ.filter fun s' ↦ s'.1 ∈ componentVertFinset C' K
  let Asurv := A.filter fun s' ↦ ¬ isRedVert d S s'.1 ∧ ¬ isRedVert d S (C' s').1
  let Ared := A.filter fun s' ↦ isRedVert d S s'.1
  let Atgt := A.filter fun s' ↦ ¬ isRedVert d S s'.1 ∧ isRedVert d S (C' s').1
  have hC'_mem {s' : Stub (explodedDeg d S)} (hs' : s' ∈ A) : C' s' ∈ A := by
    rw [Finset.mem_filter, mem_componentVertFinset] at hs' ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hne : (C' s').1 = s'.1
    · exact hne ▸ hs'.2
    · exact K.mem_supp_of_adj_mem_supp hs'.2
        ((Configuration.toSimpleGraph_adj C' s'.1 (C' s').1).mpr ⟨Ne.symm hne, s'.2, rfl⟩)
  have hred_to_nored {s' : Stub (explodedDeg d S)} (hs' : s' ∈ Ared) :
      ¬ isRedVert d S (C' s').1 := by
    intro hred2; obtain ⟨hsA, hs1⟩ := Finset.mem_filter.mp hs'
    rcases s' with ⟨_ | u₁, i⟩; · simp at hs1
    rcases hy : (C' ⟨.inr u₁, i⟩).1 with _ | u₂; · simp [hy] at hred2
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
    have hab : (C' ⟨.inr u₁, ⟨0, Nat.zero_lt_one⟩⟩).1 = .inr u₂ := by rwa [← hi0]
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
      (((SimpleGraph.ConnectedComponent.mem_supp_iff K (.inr u₁)).mp
        ((mem_componentVertFinset C' K _).mp (Finset.mem_filter.mp hsA).2)).trans rfl)
    rcases walk_subset_pair_of_deg_one (explodedDeg_inr d S u₁) (explodedDeg_inr d S u₂)
      hab p (.inl rfl) with h | h <;> cases h
  have hAred_card : #Ared = redInComp C S K := by
    rw [redInComp_def]; refine Finset.card_bij (fun s' _ ↦ s'.1)
      (fun s' hs' ↦ let ⟨hsA, hs1⟩ := Finset.mem_filter.mp hs'
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsA).2, hs1⟩)
      (fun ⟨w₁, i₁⟩ hs₁ ⟨w₂, i₂⟩ _ hfst ↦ by
        rcases w₁ with _ | u₁; · simp [Ared] at hs₁
        rcases w₂ with _ | u₂; · cases hfst
        cases hfst; simp only [Fin.eq_zero i₁, Fin.eq_zero i₂])
      (fun x hx ↦ by
        obtain ⟨hxK, hx1⟩ := Finset.mem_filter.mp hx
        rcases x with _ | u; · simp at hx1
        exact ⟨⟨.inr u, ⟨0, Nat.zero_lt_one⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩, hx1⟩, rfl⟩)
  have hAtgt_card : #Atgt = #Ared :=
    Finset.card_bij (fun s' _ ↦ C' s')
      (fun s' hs' ↦ Finset.mem_filter.mpr ⟨hC'_mem (Finset.mem_filter.mp hs').1,
        (Finset.mem_filter.mp hs').2.2⟩)
      (fun _ _ _ _ h ↦ C'.injective h)
      (fun s' hs' ↦ ⟨C' s', Finset.mem_filter.mpr ⟨hC'_mem (Finset.mem_filter.mp hs').1,
        hred_to_nored hs', by simpa using (Finset.mem_filter.mp hs').2⟩, C'.apply_apply s'⟩)
  have hAsurv_card : #Asurv = 2 * (componentEdgeCount C' K - redInComp C S K) := by
    have hA_card : #A = 2 * componentEdgeCount C' K := by
      rw [two_mul_componentEdgeCount C' K, card_filter_stub_fst_mem]
    have hp1 := (Finset.card_filter_add_card_filter_not (s := A) (fun s' ↦ isRedVert d S s'.1)).symm
    have hp2 := (Finset.card_filter_add_card_filter_not
      (s := A.filter fun s' ↦ ¬ isRedVert d S s'.1) (fun s' ↦ isRedVert d S (C' s').1)).symm
    have h1 : (A.filter fun s' ↦ ¬ isRedVert d S s'.1).filter
        (fun s' ↦ isRedVert d S (C' s').1) = Atgt := Finset.filter_filter _ _ _
    have h2 : (A.filter fun s' ↦ ¬ isRedVert d S s'.1).filter
        (fun s' ↦ ¬ isRedVert d S (C' s').1) = Asurv := Finset.filter_filter _ _ _
    rw [h1, h2] at hp2; change #A = #Ared + _ at hp1; omega
  have hM1 : M.1 = (removedGraph C S).connectedComponentSubgraph M.toSimple := by
    rw [← Graph.ConnectedComponent.coe_ofSimple M.toSimple,
      Graph.ConnectedComponent.ofSimple_toSimple]
  have hE_fin : (E(M.1) : Set (Sym2 (Stub d))).Finite := by
    refine Set.Finite.subset (Finset.univ.image (fun s : Stub d ↦ s(s, C s))).finite_toSet
      fun e he ↦ ?_
    rw [hM1, Graph.edgeSet_connectedComponentSubgraph] at he; obtain ⟨_, _, hlink, _, _⟩ := he
    rw [removedGraph_def, Graph.deleteVerts_isLink, Configuration.toGraph_isLink] at hlink
    obtain ⟨s, hs, _⟩ := hlink.1
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs.symm⟩)
  let Efin : Finset (Sym2 (Stub d)) := hE_fin.toFinset
  have hE_mem (e : Sym2 (Stub d)) : e ∈ Efin ↔
      ∃ x y, (removedGraph C S).IsLink e x y ∧ x ∈ V(M.1) ∧ y ∈ V(M.1) := by
    rw [Set.Finite.mem_toFinset, hM1, Graph.edgeSet_connectedComponentSubgraph,
      Graph.vertexSet_connectedComponentSubgraph]; rfl
  let f : Stub (explodedDeg d S) → Sym2 (Stub d) := fun s' ↦
    s((explodeStubEquiv d S).symm s', C ((explodeStubEquiv d S).symm s'))
  have hsymm_inl (v : {v : V // v ∉ S}) (k : Fin (explodedDeg d S (.inl v))) :
      ((explodeStubEquiv d S).symm ⟨.inl v, k⟩).1 = v.1 :=
    let k' : Fin (d v.1) := k; congrArg Sigma.fst (explodeStubEquiv_symm_inl d S v k')
  have hf_mem : ∀ s' ∈ Asurv, f s' ∈ Efin := fun s' hs' ↦ by
    obtain ⟨hsA, hs1, hs2⟩ := Finset.mem_filter.mp hs'; have hC'A := hC'_mem hsA
    rcases s' with ⟨v₁ | _, i⟩; swap; · simp at hs1
    rcases hcs : C' ⟨.inl v₁, i⟩ with ⟨v₂ | _, j⟩; swap; · simp [hcs] at hs2
    let s : Stub d := (explodeStubEquiv d S).symm ⟨.inl v₁, i⟩
    have hCs_fst : (C s).1 = v₂.1 := by
      have hce : C s = (explodeStubEquiv d S).symm (C' ⟨.inl v₁, i⟩) := by
        simp [C', s, explodeConfigEquiv_apply]
      rw [hce, hcs]; exact hsymm_inl v₂ j
    refine (hE_mem (f ⟨.inl v₁, i⟩)).mpr ⟨v₁.1, v₂.1, ?_, ?_, ?_⟩
    · rw [removedGraph_def, Graph.deleteVerts_isLink, Configuration.toGraph_isLink]
      exact ⟨⟨s, rfl, .inl ⟨hsymm_inl v₁ i, hCs_fst⟩⟩, v₁.2, v₂.2⟩
    · rw [hV, Finset.mem_coe, mem_survivingInComp]
      exact ⟨v₁.2, (mem_componentVertFinset C' K _).mp (Finset.mem_filter.mp hsA).2⟩
    · rw [hV, Finset.mem_coe, mem_survivingInComp]
      refine ⟨v₂.2, ?_⟩
      have hmem := (mem_componentVertFinset C' K _).mp (Finset.mem_filter.mp hC'A).2
      rw [hcs] at hmem
      exact hmem
  have hAsurv_fib := Finset.card_eq_sum_card_fiberwise (f := f) (s := Asurv) (t := Efin) hf_mem
  have hfib_two : ∀ e ∈ Efin, #(Asurv.filter fun s' ↦ f s' = e) = 2 := by
    intro e he; obtain ⟨x, y, hlink, hxM, hyM⟩ := (hE_mem e).mp he
    rw [removedGraph_def, Graph.deleteVerts_isLink, Configuration.toGraph_isLink] at hlink
    obtain ⟨s, rfl, hs_end⟩ := hlink.1; let s₀ := explodeStubEquiv d S s
    have hfs0 : f s₀ = s(s, C s) := by simp [f, s₀]
    have hs_in_M : s.1 ∈ V(M.1) ∧ (C s).1 ∈ V(M.1) := by
      rcases hs_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hxM, h2 ▸ hyM⟩
      · exact ⟨h1 ▸ hyM, h2 ▸ hxM⟩
    have hs0_surv : s₀ ∈ Asurv := by
      obtain ⟨hns1, hsup1⟩ := (mem_survivingInComp C S K s.1).mp (by simpa [hV] using hs_in_M.1)
      obtain ⟨hns2, hsup2⟩ :=
        (mem_survivingInComp C S K (C s).1).mp (by simpa [hV] using hs_in_M.2)
      have h1 : s₀.1 = .inl ⟨s.1, hns1⟩ := by dsimp [s₀]; rw [explodeStubEquiv_inl d S s.1 hns1 s.2]
      have h2 : (C' s₀).1 = .inl ⟨(C s).1, hns2⟩ := by
        dsimp [C', s₀]; rw [explodeConfigEquiv_apply, Equiv.symm_apply_apply,
          explodeStubEquiv_inl d S (C s).1 hns2 (C s).2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_componentVertFinset C' K _).mpr (h1 ▸ hsup1)⟩, by simp [h1], by simp [h2]⟩
    have hCs0_surv : C' s₀ ∈ Asurv := Finset.mem_filter.mpr
      ⟨hC'_mem (Finset.mem_filter.mp hs0_surv).1, (Finset.mem_filter.mp hs0_surv).2.2,
        by simpa using (Finset.mem_filter.mp hs0_surv).2.1⟩
    have hset : Asurv.filter (fun s' ↦ f s' = s(s, C s)) = {s₀, C' s₀} := by
      ext s'; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro ⟨_, hfe⟩
        rcases (sym2_pair_eq_iff_exploded C _ _).mp (hfe.trans hfs0.symm) with h1 | h2
        · left; exact (explodeStubEquiv d S).symm.injective h1
        · right; apply (explodeStubEquiv d S).symm.injective
          simpa [C', s₀, explodeConfigEquiv_apply] using h2
      · rintro (rfl | rfl) <;> [exact ⟨hs0_surv, hfs0⟩;
          exact ⟨hCs0_surv, by simp [f, C', s₀, explodeConfigEquiv_apply, Sym2.eq_swap]⟩]
    rw [hset, Finset.card_pair (C'.apply_ne_self s₀).symm]
  rw [Finset.sum_congr rfl hfib_two, Finset.sum_const, smul_eq_mul] at hAsurv_fib
  dsimp only [C'] at hAsurv_card
  have hE_eq : E(M.1).ncard = #Efin := by rw [← Set.ncard_coe_finset Efin]; simp [Efin]
  exact ⟨K, ⟨v₀, hv₀K⟩, hV, by rw [hV, Set.ncard_coe_finset, hcard], by rw [hE_eq]; omega,
    hred_vert, hred_edge⟩

theorem survivingInComp_eq_component {C : Configuration d} {S : Finset V}
    {K : (explodeConfigEquiv d S C).toSimpleGraph.ConnectedComponent}
    (hne : (survivingInComp C S K).Nonempty) :
    ∃ M : (removedGraph C S).ConnectedComponent,
      (V(M.1) : Set V) = (survivingInComp C S K : Set V) ∧
      V(M.1).ncard = #(componentVertFinset (explodeConfigEquiv d S C) K) - redInComp C S K ∧
      E(M.1).ncard = componentEdgeCount (explodeConfigEquiv d S C) K - redInComp C S K := by
  obtain ⟨v₀, hv₀⟩ := hne; obtain ⟨hv₀_ns, _⟩ := (mem_survivingInComp C S K v₀).mp hv₀
  have hv₀G : v₀ ∈ V(removedGraph C S) := by
    simpa [removedGraph_def, Graph.vertexSet_deleteVerts] using hv₀_ns
  let M := (removedGraph C S).connectedComponentOf v₀ hv₀G
  obtain ⟨hreach, _, _, hcard⟩ := survivingInComp_eq_component_and_edges C S K hv₀
  have hV : (V(M.1) : Set V) = (survivingInComp C S K : Set V) := by
    ext v; rw [Graph.mem_vertexSet_connectedComponentOf_iff hv₀G, Finset.mem_coe, hreach v]
  obtain ⟨K', _, hVK', _, hEK', _, _⟩ := removedGraph_component_eq_surviving C S M
  have hKK' : K' = K := ((SimpleGraph.ConnectedComponent.mem_supp_iff K' _).mp
    ((mem_survivingInComp C S K' v₀).mp
      (by rw [← Finset.mem_coe, ← hVK', hV]; exact hv₀)).2).symm.trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).mp
      ((mem_survivingInComp C S K v₀).mp hv₀).2)
  exact ⟨M, hV, by rw [hV, Set.ncard_coe_finset, hcard], hKK' ▸ hEK'⟩

theorem maxComponentVertices_le_largest (C : Configuration d) (S : Finset V) :
    maxComponentVertices C S ≤ (explodeConfigEquiv d S C).largestComponentVertices := by
  rw [maxComponentVertices_def]
  rcases Set.eq_empty_or_nonempty V(removedGraph C S) with hem | hne
  · rw [Graph.maxComponentCard_eq_zero_iff.mpr hem]; exact Nat.zero_le _
  obtain ⟨M, hM⟩ := Graph.exists_connectedComponent_ncard_eq_maxComponentCard hne
  obtain ⟨K, _, _, hV, _, _, _⟩ := removedGraph_component_eq_surviving C S M
  rw [← hM, hV]
  exact (Nat.sub_le _ _).trans ((explodeConfigEquiv d S C).card_componentVertFinset_le_largest K)

theorem largestSub_le_maxComponentVertices (C : Configuration d) (S : Finset V) :
    (explodeConfigEquiv d S C).largestComponentVertices -
        redInLargestConfig S (explodeConfigEquiv d S C) ≤ maxComponentVertices C S := by
  let C' := explodeConfigEquiv d S C
  rcases isEmpty_or_nonempty (ExplodedVert d S) with _ | _
  · have hsum := C'.sum_largestComponentDegVertices
    rw [Finset.univ_eq_empty, Finset.image_empty, Finset.sum_empty] at hsum; rw [← hsum]; simp
  obtain ⟨K, hKopt, hKcard⟩ := C'.exists_largestComponentOpt
  rw [redInLargestConfig_def, hKopt]; dsimp only
  rw [← redInComp_eq_redInCompConfig, ← hKcard, ← card_survivingInComp C S K]
  rcases (survivingInComp C S K).eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨M, hV, _, _⟩ := survivingInComp_eq_component hne
  rw [← Set.ncard_coe_finset, ← hV, maxComponentVertices_def]
  exact Graph.ncard_connectedComponent_le_maxComponentCard M

theorem maxComponentVertices_le_max (C : Configuration d) (S : Finset V) :
    maxComponentVertices C S ≤
      max ((explodeConfigEquiv d S C).largestComponentVertices -
          redInLargestConfig S (explodeConfigEquiv d S C))
        (explodeConfigEquiv d S C).secondComponentVertices := by
  let C' := explodeConfigEquiv d S C
  rcases Set.eq_empty_or_nonempty V(removedGraph C S) with hem | hne
  · rw [maxComponentVertices_def, Graph.maxComponentCard_eq_zero_iff.mpr hem]; exact Nat.zero_le _
  have : Nonempty (ExplodedVert d S) := let ⟨v, hv⟩ := hne
    ⟨.inl ⟨v, by simpa [removedGraph_def, Graph.vertexSet_deleteVerts] using hv⟩⟩
  obtain ⟨K₀, hK₀opt, hK₀card⟩ := C'.exists_largestComponentOpt
  obtain ⟨M, hM⟩ := Graph.exists_connectedComponent_ncard_eq_maxComponentCard hne
  obtain ⟨K, _, _, hV, _, _, _⟩ := removedGraph_component_eq_surviving C S M
  rw [maxComponentVertices_def, ← hM, hV]
  by_cases hKK₀ : K = K₀
  · subst hKK₀; rw [hK₀card, redInLargestConfig_def, hK₀opt]; dsimp only
    rw [redInComp_eq_redInCompConfig]; exact le_max_left _ _
  · exact ((Nat.sub_le _ _).trans
      (C'.card_componentVertFinset_le_second (Ne.symm hKK₀) hK₀card)).trans (le_max_right _ _)

theorem maxComponentVertices_eq_of_second_lt (C : Configuration d) (S : Finset V)
    (hlt : (explodeConfigEquiv d S C).secondComponentVertices <
      (explodeConfigEquiv d S C).largestComponentVertices -
        redInLargestConfig S (explodeConfigEquiv d S C)) :
    maxComponentVertices C S =
        (explodeConfigEquiv d S C).largestComponentVertices -
          redInLargestConfig S (explodeConfigEquiv d S C) ∧
      redInLargestConfig S (explodeConfigEquiv d S C) ≤
        (explodeConfigEquiv d S C).largestComponentVertices := by
  have hle := maxComponentVertices_le_max C S; rw [max_eq_left hlt.le] at hle
  exact ⟨le_antisymm hle (largestSub_le_maxComponentVertices C S), by omega⟩

omit [DecidableEq V] in
theorem exists_equiv_of_degreeCount_eq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (d₁ : W₁ → ℕ) (d₂ : W₂ → ℕ) (h : ∀ j : ℕ, degreeCount d₁ j = degreeCount d₂ j) :
    ∃ e : W₁ ≃ W₂, ∀ x : W₁, d₁ x = d₂ (e x) := by
  classical
  have hc (j : ℕ) : Fintype.card {x : W₁ // d₁ x = j} = Fintype.card {y : W₂ // d₂ y = j} := by
    simpa [Fintype.card_subtype, degreeCount_def] using h j
  let φ (j : ℕ) : {x : W₁ // d₁ x = j} ≃ {y : W₂ // d₂ y = j} := Fintype.equivOfCardEq (hc j)
  refine ⟨(Equiv.sigmaFiberEquiv d₁).symm.trans ((Equiv.sigmaCongrRight φ).trans
    (Equiv.sigmaFiberEquiv d₂)), fun x ↦ (φ (d₁ x) ⟨x, rfl⟩).2.symm⟩

omit [DecidableEq V] in
theorem explodedVertEquiv_of_isDegRemovalSet (d : V → ℕ) {r : ℕ → ℝ} {S₁ S₂ : Finset V}
    (hS₁ : IsDegRemovalSet d r S₁) (hS₂ : IsDegRemovalSet d r S₂) :
    ∃ e : ExplodedVert d S₁ ≃ ExplodedVert d S₂,
      ∀ x : ExplodedVert d S₁, explodedDeg d S₁ x = explodedDeg d S₂ (e x) := by
  classical
  refine exists_equiv_of_degreeCount_eq (explodedDeg d S₁) (explodedDeg d S₂) fun j ↦ ?_
  by_cases hj1 : j = 1
  · subst hj1; rw [degreeCount_explodedDeg_one, degreeCount_explodedDeg_one,
      redCount_isDegRemovalSet hS₁, redCount_isDegRemovalSet hS₂,
      card_filter_isDegRemovalSet hS₁ le_rfl, card_filter_isDegRemovalSet hS₂ le_rfl]
  · rw [degreeCount_explodedDeg_of_ne_one d S₁ hj1, degreeCount_explodedDeg_of_ne_one d S₂ hj1]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [card_filter_zero_isDegRemovalSet hS₁, card_filter_zero_isDegRemovalSet hS₂]
    · rw [card_filter_isDegRemovalSet hS₁ hjpos, card_filter_isDegRemovalSet hS₂ hjpos]

end FiniteGraphBounds

/-! ### 3. Weak $\boldsymbol{r}$-Set Regularity of the Exploded Configuration Model -/

section ExplodedRegularity

/-- Weak $\boldsymbol{r}$-set requiring componentwise convergence `rn n j → r j` at positive-mass
degrees `1 ≤ j` with `0 < (p j).toReal`. -/
def rSetWeak (p : PMF ℕ) (r : ℕ → ℝ) : Set (ℕ → ℕ → ℝ) :=
  {rn | (∀ n, IsRemovalSeq (rn n)) ∧
    ∀ j : ℕ, 1 ≤ j → 0 < (p j).toReal → Tendsto (fun n ↦ rn n j) atTop (𝓝 (r j))}

@[simp] theorem mem_rSetWeak_iff {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ} :
    rn ∈ rSetWeak p r ↔ (∀ n, IsRemovalSeq (rn n)) ∧
      ∀ j : ℕ, 1 ≤ j → 0 < (p j).toReal → Tendsto (fun n ↦ rn n j) atTop (𝓝 (r j)) := by
  unfold rSetWeak; rfl

theorem rSet_subset_rSetWeak (p : PMF ℕ) (r : ℕ → ℝ) : rSet r ⊆ rSetWeak p r :=
  fun _ hr ↦ mem_rSetWeak_iff.mpr
    ⟨(mem_rSet_iff.mp hr).1, fun j hj _ ↦ (mem_rSet_iff.mp hr).2 j hj⟩

private lemma tendsto_floor_deg_prop_div {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hrn : rn ∈ rSetWeak p r) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun n ↦ (Nat.floor ((degreeCount (d n) j : ℝ) * rn n j) : ℝ) /
      (Fintype.card (V n) : ℝ)) atTop (𝓝 ((p j).toReal * r j)) := by
  have hle (n : ℕ) : (Nat.floor ((degreeCount (d n) j : ℝ) * rn n j) : ℝ) /
      (Fintype.card (V n) : ℝ) ≤ empiricalDegreeProp (d n) j := by
    rw [empiricalDegreeProp_def]
    exact div_le_div_of_nonneg_right
      ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg _)
        (((mem_rSetWeak_iff.mp hrn).1 n).nonneg hj))).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _)
          (((mem_rSetWeak_iff.mp hrn).1 n).le_one hj)))
      (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p j)) with hpj0 | hpj_pos
  · rw [← hpj0, zero_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [hpj0] using hc.tendsto_prop j hj) (fun _ ↦ by positivity) hle
  · have hinv0 : Tendsto (fun n ↦ (1 : ℝ) / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcard)
    have hprod := (hc.tendsto_prop j hj).mul ((mem_rSetWeak_iff.mp hrn).2 j hj hpj_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hprod.sub hinv0) hprod ?_ ?_
    · filter_upwards [hc.eventually_card_pos] with n hn
      have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hn
      have hlt := Nat.lt_floor_add_one ((degreeCount (d n) j : ℝ) * rn n j)
      have hsub : empiricalDegreeProp (d n) j * rn n j - (Fintype.card (V n) : ℝ)⁻¹ =
          ((degreeCount (d n) j : ℝ) * rn n j - 1) / (Fintype.card (V n) : ℝ) := by
        rw [empiricalDegreeProp_def]; field_simp [hV.ne']
      rw [hsub]; exact div_le_div_of_nonneg_right (by linarith) hV.le
    · filter_upwards with n
      rw [empiricalDegreeProp_def, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _)
        (((mem_rSetWeak_iff.mp hrn).1 n).nonneg hj))) (Nat.cast_nonneg _)

private lemma tendsto_weighted_floor_div {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hrn : rn ∈ rSetWeak p r) (w : ℕ → ℝ) (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : Summable (fun j : ℕ ↦ w j * (p j).toReal))
    (hw_tend : Tendsto (fun n ↦ ∑' j : ℕ, w j * empiricalDegreeProp (d n) j) atTop
      (𝓝 (∑' j : ℕ, w j * (p j).toReal))) :
    Tendsto (fun n ↦ (∑ j ∈ (Finset.univ.image (d n)).erase 0,
        w j * (Nat.floor ((degreeCount (d n) j : ℝ) * rn n j) : ℝ)) / (Fintype.card (V n) : ℝ))
      atTop (𝓝 (∑' j : ℕ, w j * (if 1 ≤ j then (p j).toReal * r j else 0))) := by
  let a (n j : ℕ) : ℝ := if 1 ≤ j then
    (Nat.floor ((degreeCount (d n) j : ℝ) * rn n j) : ℝ) / (Fintype.card (V n) : ℝ) else 0
  let b (n j : ℕ) : ℝ := if 1 ≤ j then empiricalDegreeProp (d n) j else 0
  let l (j : ℕ) : ℝ := if 1 ≤ j then (p j).toReal * r j else 0
  let m (j : ℕ) : ℝ := if 1 ≤ j then (p j).toReal else 0
  have ha_sum (n : ℕ) : Summable (fun j ↦ w j * a n j) :=
    summable_of_ne_finset_zero (s := Finset.univ.image (d n)) fun j hj ↦ by
      dsimp only [a]; split_ifs <;> simp [degreeCount_eq_zero_of_notMem (d n) hj]
  have hb_sum (n : ℕ) : Summable (fun j ↦ w j * b n j) :=
    summable_of_ne_finset_zero (s := Finset.univ.image (d n)) fun j hj ↦ by
      dsimp only [b]; split_ifs <;> simp [empiricalDegreeProp_def,
        degreeCount_eq_zero_of_notMem (d n) hj]
  have hm_sum : Summable (fun j ↦ w j * m j) := Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (hw_nn j) (by dsimp only [m]; split_ifs <;> positivity))
    (fun j ↦ mul_le_mul_of_nonneg_left
      (by dsimp only [m]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (hw_nn j)) hw_sum
  have hl_bounds (j : ℕ) : 0 ≤ l j ∧ l j ≤ m j := by
    dsimp [l, m]; split_ifs with hj1
    · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p j)) with hp0 | hppos
      · simp [← hp0]
      · have ht := (mem_rSetWeak_iff.mp hrn).2 j hj1 hppos
        exact ⟨mul_nonneg hppos.le (ge_of_tendsto ht (Eventually.of_forall fun n ↦
          ((mem_rSetWeak_iff.mp hrn).1 n).nonneg hj1)), mul_le_of_le_one_right hppos.le
          (le_of_tendsto ht (Eventually.of_forall fun n ↦
            ((mem_rSetWeak_iff.mp hrn).1 n).le_one hj1))⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hl_sum : Summable (fun j ↦ w j * l j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j) (hl_bounds j).1)
      (fun j ↦ mul_le_mul_of_nonneg_left (hl_bounds j).2 (hw_nn j)) hm_sum
  have hf_eq (n : ℕ) : (∑ j ∈ (Finset.univ.image (d n)).erase 0,
      w j * (Nat.floor ((degreeCount (d n) j : ℝ) * rn n j) : ℝ)) / (Fintype.card (V n) : ℝ) =
      ∑' j : ℕ, w j * a n j := by
    rw [tsum_eq_sum (s := (Finset.univ.image (d n)).erase 0) fun j hj ↦ by
      by_cases hj0 : j = 0; · subst hj0; simp [a]
      · have hnd : j ∉ Finset.univ.image (d n) := fun hm ↦ hj (Finset.mem_erase.mpr ⟨hj0, hm⟩)
        simp [a, degreeCount_eq_zero_of_notMem (d n) hnd], Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [a, Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj), ↓reduceIte]; ring
  simp_rw [hf_eq]; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hm_sum.hasSum.tendsto_sum_nat) (ε / 4) (by linarith)
  have htail_m : (∑' j : ℕ, w j * m j) - ∑ j ∈ Finset.range N, w j * m j < ε / 4 := by
    have hd := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hd; linarith
  have htail_l : (∑' j : ℕ, w j * l j) - ∑ j ∈ Finset.range N, w j * l j < ε / 4 := by
    rw [← hl_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [← hm_sum.sum_add_tsum_nat_add N, add_sub_cancel_left] at htail_m
    linarith [((summable_nat_add_iff N).mpr hl_sum).tsum_le_tsum
      (fun i ↦ mul_le_mul_of_nonneg_left (hl_bounds _).2 (hw_nn _))
      ((summable_nat_add_iff N).mpr hm_sum)]
  have ha_tend (j : ℕ) : Tendsto (fun n ↦ w j * a n j) atTop (𝓝 (w j * l j)) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp [a, l]
    · simpa [a, l, (by omega : 1 ≤ j)] using
        (tendsto_floor_deg_prop_div hc hcard hrn (by omega : 1 ≤ j)).const_mul (w j)
  have hb_tend (j : ℕ) : Tendsto (fun n ↦ w j * b n j) atTop (𝓝 (w j * m j)) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp [b, m]
    · simpa [b, m, (by omega : 1 ≤ j)] using (hc.tendsto_prop j (by omega)).const_mul (w j)
  have hbtot_tend : Tendsto (fun n ↦ ∑' j : ℕ, w j * b n j) atTop (𝓝 (∑' j : ℕ, w j * m j)) := by
    have hbn (n : ℕ) : (∑' j : ℕ, w j * b n j) =
        (∑' j : ℕ, w j * empiricalDegreeProp (d n) j) - w 0 * empiricalDegreeProp (d n) 0 := by
      rw [(summable_mul_empiricalDegreeProp (d n) w).tsum_eq_zero_add, (hb_sum n).tsum_eq_zero_add]
      have h0 : w 0 * b n 0 = 0 := by simp [b]
      have htail : (∑' j : ℕ, w (j + 1) * b n (j + 1)) =
          ∑' j : ℕ, w (j + 1) * empiricalDegreeProp (d n) (j + 1) := tsum_congr fun j ↦ by simp [b]
      rw [h0, zero_add, htail]; ring
    have hm_eq : (∑' j : ℕ, w j * m j) =
        (∑' j : ℕ, w j * (p j).toReal) - w 0 * (p 0).toReal := by
      rw [hw_sum.tsum_eq_zero_add, hm_sum.tsum_eq_zero_add]
      have h0 : w 0 * m 0 = 0 := by simp [m]
      have htail : (∑' j : ℕ, w (j + 1) * m (j + 1)) =
          ∑' j : ℕ, w (j + 1) * (p (j + 1)).toReal := tsum_congr fun j ↦ by simp [m]
      rw [h0, zero_add, htail]; ring
    simp_rw [hbn, hm_eq]; exact hw_tend.sub ((hc.tendsto_prop_all 0).const_mul (w 0))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (((tendsto_finsetSum (Finset.range N) fun j _ ↦ ha_tend j).eventually
      (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))).and
      ((hbtot_tend.sub (tendsto_finsetSum (Finset.range N) fun j _ ↦ hb_tend j)).eventually
        (gt_mem_nhds htail_m)))
  refine ⟨M, fun n hn ↦ ?_⟩; rcases hM n hn with ⟨hdist, htb⟩
  have hsplit_a := (ha_sum n).sum_add_tsum_nat_add N
  have hsplit_b := (hb_sum n).sum_add_tsum_nat_add N
  have htail_nn : 0 ≤ ∑' i : ℕ, w (i + N) * a n (i + N) := tsum_nonneg fun i ↦
    mul_nonneg (hw_nn _) (by dsimp [a]; split_ifs <;> positivity)
  have htail_l_nn : 0 ≤ ∑' i : ℕ, w (i + N) * l (i + N) :=
    tsum_nonneg fun i ↦ mul_nonneg (hw_nn _) (hl_bounds _).1
  have htail_le : (∑' i : ℕ, w (i + N) * a n (i + N)) ≤ ∑' i : ℕ, w (i + N) * b n (i + N) := by
    refine ((summable_nat_add_iff N).mpr (ha_sum n)).tsum_le_tsum (fun i ↦ ?_)
      ((summable_nat_add_iff N).mpr (hb_sum n))
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn _); dsimp [a, b]; split_ifs with h1
    · rw [empiricalDegreeProp_def]
      exact div_le_div_of_nonneg_right ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg _)
        (((mem_rSetWeak_iff.mp hrn).1 n).nonneg h1))).trans (mul_le_of_le_one_right
        (Nat.cast_nonneg _) (((mem_rSetWeak_iff.mp hrn).1 n).le_one h1))) (Nat.cast_nonneg _)
    · exact le_rfl
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  constructor <;> linarith [hl_sum.sum_add_tsum_nat_add N]

theorem tendsto_redCount_div {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hrn : rn ∈ rSetWeak p r) (S : ∀ n, Finset (V n))
    (hS : ∀ᶠ n in atTop, IsDegRemovalSet (d n) (rn n) (S n)) :
    Tendsto (fun n ↦ (redCount (d n) (S n) : ℝ) / (Fintype.card (V n) : ℝ)) atTop
      (𝓝 (expectedDegRemoval p r)) := by
  have ht := tendsto_weighted_floor_div hc hcard hrn (fun j ↦ (j : ℝ)) Nat.cast_nonneg
    hc.summable_mean (by simpa [pmfMean_def] using hc.tendsto_mean)
  have hlim : (∑' j : ℕ, (j : ℝ) * if 1 ≤ j then (p j).toReal * r j else 0) =
      expectedDegRemoval p r := by
    rw [expectedDegRemoval_def]; refine tsum_congr fun j ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; simp [(by omega : 1 ≤ j), mul_assoc]]
  rw [hlim] at ht; refine ht.congr' ?_
  filter_upwards [hS] with n hn; rw [redCount_isDegRemovalSet hn]; push_cast; rfl

theorem tendsto_card_explodedVert_div {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hrn : rn ∈ rSetWeak p r) (S : ∀ n, Finset (V n))
    (hS : ∀ᶠ n in atTop, IsDegRemovalSet (d n) (rn n) (S n)) :
    Tendsto (fun n ↦ (Fintype.card (ExplodedVert (d n) (S n)) : ℝ) / (Fintype.card (V n) : ℝ))
      atTop (𝓝 (betaParam p r)) := by
  have h1_tend : Tendsto (fun n ↦ ∑' j : ℕ, (1 : ℝ) * empiricalDegreeProp (d n) j) atTop
      (𝓝 (∑' j : ℕ, (1 : ℝ) * (p j).toReal)) := by
    simp only [one_mul, tsum_pmf_toReal p]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually_card_pos] with n hn
    have : Nonempty (V n) := Fintype.card_pos_iff.mp hn
    exact (tsum_empiricalDegreeProp (d n)).symm
  have hS_tend := tendsto_weighted_floor_div hc hcard hrn (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (by simpa using summable_pmf_toReal p) h1_tend
  have hlim : (∑' j : ℕ, (1 : ℝ) * if 1 ≤ j then (p j).toReal * r j else 0) =
      expectedRemoval p r := by
    rw [expectedRemoval_def]; refine tsum_congr fun j ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp [hc.p_zero]; simp [(by omega : 1 ≤ j)]]
  rw [hlim] at hS_tend
  have hcard_S : Tendsto (fun n ↦ (#(S n) : ℝ) / (Fintype.card (V n) : ℝ)) atTop
      (𝓝 (expectedRemoval p r)) := hS_tend.congr' <| by
    filter_upwards [hS] with n hn
    rw [card_isDegRemovalSet hn]; push_cast; simp only [one_mul]
  have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcard_S).add
    (tendsto_redCount_div hc hcard hrn S hS)
  rw [show (1 : ℝ) - expectedRemoval p r + expectedDegRemoval p r = betaParam p r by
    rw [betaParam_def]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hS, hc.eventually_card_pos] with n hn hpos
  rw [(card_explodedVert_isDegRemovalSet hn).1, Nat.cast_add,
    Nat.cast_sub (Finset.card_le_univ _), add_div, sub_div,
    div_self (Nat.cast_ne_zero.mpr hpos.ne')]

theorem isRegularDegreeSeq_explodedDeg {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsRemovalSeq r)
    (hrn : rn ∈ rSetWeak p r) (S : ∀ n, Finset (V n))
    (hS : ∀ᶠ n in atTop, IsDegRemovalSet (d n) (rn n) (S n)) :
    IsRegularDegreeSeq (fun n ↦ explodedDeg (d n) (S n))
      (explodedPMF p r hc.p_zero hc.summable_mean hr) := by
  have hb_pos : 0 < betaParam p r := betaParam_pos hc.p_zero hc.summable_mean hr
  have hbeta := tendsto_card_explodedVert_div hc hcard hrn S hS
  refine
    { tendsto_card := tendsto_atTop_atTop.mpr fun b ↦
        eventually_atTop.mp (((hcard.eventually (eventually_ge_atTop b)).and hS).mono
          fun n ⟨hn, hSn⟩ ↦ hn.trans (card_explodedVert_isDegRemovalSet hSn).2)
      eventually_even := by filter_upwards [heven] with n hn; rwa [degreeSequenceSum_explodedDeg]
      summable_mean := summable_pmfMean_explodedPMF hc.p_zero hc.summable_mean hr
      tendsto_prop := fun j ↦ ?_
      tendsto_mean := ?_ }
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h0 : Tendsto (fun n ↦ empiricalDegreeProp (d n) 0) atTop (𝓝 0) := by
        simpa [hc.p_zero] using hc.tendsto_prop_all 0
      have hnum : Tendsto (fun n ↦ (degreeCount (explodedDeg (d n) (S n)) 0 : ℝ) /
          (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := h0.congr' <| by
        filter_upwards [hS] with n hn
        rw [degreeCount_explodedDeg_of_ne_one _ _ zero_ne_one, card_filter_zero_isDegRemovalSet hn,
          Nat.sub_zero, empiricalDegreeProp_def]
      have hdiv := hnum.div hbeta hb_pos.ne'
      rw [zero_div, ← ENNReal.toReal_zero, ← explodedPMF_apply_zero hc.p_zero hc.summable_mean hr]
        at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hc.eventually_card_pos] with n hpos
      exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr hpos).ne' _ _
    · have hfl := tendsto_floor_deg_prop_div hc hcard hrn hj1
      have hle_dc (n : ℕ) : #((S n).filter fun x ↦ d n x = j) ≤ degreeCount (d n) j := by
        rw [degreeCount_def]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      by_cases hj_one : j = 1
      · subst hj_one
        have hdiv := ((tendsto_redCount_div hc hcard hrn S hS).add
          ((hc.tendsto_prop 1 le_rfl).sub hfl)).div hbeta hb_pos.ne'
        rw [show (expectedDegRemoval p r + ((p 1).toReal - (p 1).toReal * r 1)) /
            betaParam p r = (explodedPMF p r hc.p_zero hc.summable_mean hr 1).toReal by
          rw [toReal_explodedPMF_one]; ring] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hS, hc.eventually_card_pos] with n hn hpos
        rw [degreeCount_explodedDeg_one, Nat.cast_add, Nat.cast_sub (hle_dc n),
          card_filter_isDegRemovalSet hn le_rfl, Pi.div_apply, empiricalDegreeProp_def,
          ← sub_div, ← add_div]
        exact div_div_div_cancel_right₀ ((Nat.cast_pos (α := ℝ)).mpr hpos).ne' _ _
      · have hdiv := ((hc.tendsto_prop j hj1).sub hfl).div hbeta hb_pos.ne'
        rw [show ((p j).toReal - (p j).toReal * r j) / betaParam p r =
            (explodedPMF p r hc.p_zero hc.summable_mean hr j).toReal by
          rw [toReal_explodedPMF_of_ne_one _ _ _ hj_one]; ring] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hS, hc.eventually_card_pos] with n hn hpos
        rw [degreeCount_explodedDeg_of_ne_one _ _ hj_one, Nat.cast_sub (hle_dc n),
          card_filter_isDegRemovalSet hn hj1, Pi.div_apply, empiricalDegreeProp_def, ← sub_div]
        exact div_div_div_cancel_right₀ ((Nat.cast_pos (α := ℝ)).mpr hpos).ne' _ _
  · have hnum : Tendsto (fun n ↦ (degreeSequenceSum (explodedDeg (d n) (S n)) : ℝ) /
        (Fintype.card (V n) : ℝ)) atTop (𝓝 (pmfMean p)) :=
      hc.tendsto_mean.congr' (Eventually.of_forall fun n ↦ by
        dsimp only; rw [tsum_mul_empiricalDegreeProp (d n), degreeSequenceSum_explodedDeg])
    have hdiv := hnum.div hbeta hb_pos.ne'
    rw [← pmfMean_explodedPMF hc.p_zero hc.summable_mean hr, pmfMean_def] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hc.eventually_card_pos] with n hpos
    exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr hpos).ne' _ _

/-- Canonical degree-removal set chosen for index `n` when `rn ∈ rSetWeak p r`. -/
noncomputable def canonRemovalSet {V : ℕ → Type u} [∀ n, Fintype (V n)]
    (d : ∀ n, V n → ℕ) {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hrn : rn ∈ rSetWeak p r) (n : ℕ) : Finset (V n) :=
  (exists_isDegRemovalSet (d n) ((mem_rSetWeak_iff.mp hrn).1 n)).choose

theorem canonRemovalSet_spec {V : ℕ → Type u} [∀ n, Fintype (V n)]
    (d : ∀ n, V n → ℕ) {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hrn : rn ∈ rSetWeak p r) (n : ℕ) :
    IsDegRemovalSet (d n) (rn n) (canonRemovalSet d hrn n) :=
  (exists_isDegRemovalSet (d n) ((mem_rSetWeak_iff.mp hrn).1 n)).choose_spec

theorem configProb_explode_eq_of_reindex {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {r : ℕ → ℝ} {S₁ S₂ : Finset V}
    (hS₁ : IsDegRemovalSet d r S₁) (hS₂ : IsDegRemovalSet d r S₂)
    (P₁ : Configuration (explodedDeg d S₁) → Prop)
    (P₂ : Configuration (explodedDeg d S₂) → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hinv : ∀ (e : ExplodedVert d S₁ ≃ ExplodedVert d S₂)
      (hd : ∀ x, explodedDeg d S₁ x = explodedDeg d S₂ (e x))
      (C : Configuration (explodedDeg d S₁)), P₁ C ↔ P₂ (Configuration.reindexVerts e hd C)) :
    configProb (explodedDeg d S₁) P₁ = configProb (explodedDeg d S₂) P₂ := by
  classical obtain ⟨e, hd⟩ := explodedVertEquiv_of_isDegRemovalSet d hS₁ hS₂
  rw [← Configuration.configProb_reindexVerts e hd P₂]; exact configProb_congr_iff (hinv e hd)

theorem tendstoInConfigProb_mul_det {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {Y : ∀ n, Configuration (d n) → ℝ} {c b : ℝ}
    {a : ℕ → ℝ} (hY : TendstoInConfigProb d Y c) (ha : Tendsto a atTop (𝓝 b)) :
    TendstoInConfigProb d (fun n C ↦ a n * Y n C) (b * c) := by
  rw [tendstoInConfigProb_iff] at hY ⊢; intro ε hε; classical
  have hb_pos : 0 < |b| + 1 := by positivity
  have h1 := hY (ε / (2 * (|b| + 1))) (by positivity)
  have h2 : Tendsto (fun n ↦ |a n - b| * |c|) atTop (𝓝 0) := by
    simpa using (ha.sub_const b).abs.mul_const |c|
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h1.eventually (Metric.ball_mem_nhds 0 hδ)).and
    ((h2.eventually (gt_mem_nhds (half_pos hε))).and
      (ha.abs.eventually (gt_mem_nhds (by linarith : |b| < |b| + 1)))))
  refine ⟨N, fun n hn ↦ ?_⟩; rcases hN n hn with ⟨hp, hbc, ha_lt⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (configProb_nonneg _ _)] at hp ⊢
  refine (configProb_mono fun C hC ↦ ?_).trans_lt hp
  have htri : |a n * Y n C - b * c| ≤ |a n| * |Y n C - c| + |a n - b| * |c| := by
    rw [show a n * Y n C - b * c = a n * (Y n C - c) + (a n - b) * c by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  by_contra! hlt
  have hm : |a n| * |Y n C - c| < (|b| + 1) * (ε / (2 * (|b| + 1))) :=
    mul_lt_mul' ha_lt.le hlt (abs_nonneg _) hb_pos
  have hhalf : (|b| + 1) * (ε / (2 * (|b| + 1))) = ε / 2 := by field_simp [hb_pos.ne']
  linarith

theorem tendstoInConfigProb_scale_V {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hrn : rn ∈ rSetWeak p r)
    {f : ∀ n, Configuration (explodedDeg (d n) (canonRemovalSet d hrn n)) → ℕ} {c : ℝ}
    (hf : TendstoInConfigProb (fun n ↦ explodedDeg (d n) (canonRemovalSet d hrn n))
      (fun n C' ↦
        (f n C' : ℝ) / (Fintype.card (ExplodedVert (d n) (canonRemovalSet d hrn n)) : ℝ)) c) :
    TendstoInConfigProb (fun n ↦ explodedDeg (d n) (canonRemovalSet d hrn n))
      (fun n C' ↦ (f n C' : ℝ) / (Fintype.card (V n) : ℝ)) (betaParam p r * c) := by
  have hm := tendstoInConfigProb_mul_det hf (tendsto_card_explodedVert_div hc hcard hrn
    (canonRemovalSet d hrn) (Eventually.of_forall (canonRemovalSet_spec d hrn)))
  rw [tendstoInConfigProb_iff] at hm ⊢; intro ε hε; refine (hm ε hε).congr' ?_
  filter_upwards [hc.eventually_card_pos] with n hpos
  have hV' : (0 : ℝ) < Fintype.card (ExplodedVert (d n) (canonRemovalSet d hrn n)) :=
    Nat.cast_pos.mpr
      (lt_of_lt_of_le hpos (card_explodedVert_isDegRemovalSet (canonRemovalSet_spec d hrn n)).2)
  exact configProb_congr_iff fun C' ↦ by rw [mul_comm ((_ : ℝ) / _), div_mul_div_cancel₀ hV'.ne']

theorem canon_exploded_regular {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) :
    IsRegularDegreeSeq (fun n ↦ explodedDeg (d n) (canonRemovalSet d hrn n))
        (explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq) ∧
      0 < explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq 1 :=
  ⟨isRegularDegreeSeq_explodedDeg hc hcard heven hr.isRemovalSeq hrn (canonRemovalSet d hrn)
      (Eventually.of_forall (canonRemovalSet_spec d hrn)),
    explodedPMF_one_pos hc.p_zero hc.summable_mean hr.isRemovalSeq
      (hr.expectedRemoval_eq ▸ hr.alpha_pos)⟩

theorem configProb_tie_tendsto {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    Tendsto (fun n ↦ configProb (explodedDeg (d n) (canonRemovalSet d hrn n))
        (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices))
      atTop (𝓝 0) := by
  let S₀ := canonRemovalSet d hrn
  let q := explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hsup := (one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
    hc.p_zero hc.summable_mean hr.isRemovalSeq).mp hnu
  have hpos : 0 < 1 - pmfPGF q (halfEdgeExtinction q) := by
    have hgp := (hr.giantVertexProp_pos_iff hc.p_zero hc.summable_mean).mpr hnu
    have hge := giantVertexProp_eq_pmfPGF_explodedPMF hc.p_zero hc.summable_mean hr.isRemovalSeq
      (hr.expectedRemoval_eq ▸ hr.alpha_pos)
    have hη := halfEdgeExtinction_mem_Ioo_of_supercritical
      (summable_pmfMean_explodedPMF hc.p_zero hc.summable_mean hr.isRemovalSeq) hq1 hsup
    have hed := expectedDegRemoval_nonneg hc.p_zero hc.summable_mean hr.isRemovalSeq
    have hbp := betaParam_pos hc.p_zero hc.summable_mean hr.isRemovalSeq
    exact (mul_pos_iff_of_pos_left hbp).mp (by nlinarith [sub_nonneg.mpr hη.2.le])
  set η₀ := (1 - pmfPGF q (halfEdgeExtinction q)) / 3
  have hsum := ((tendstoInConfigProb_iff _ _ _).mp
    (tendsto_largestComponentVertices_of_supercritical hreg hq1 hsup) η₀ (by positivity)).add
    ((tendstoInConfigProb_iff _ _ _).mp ((janson_luczak_giant_component hreg hq1).1 hsup).2 η₀
      (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ configProb_nonneg _ _) ?_
  filter_upwards [hreg.tendsto_card.eventually (eventually_ge_atTop 1)] with n hn
  have hc_pos : (0 : ℝ) < Fintype.card (ExplodedVert (d n) (S₀ n)) := Nat.cast_pos.mpr hn
  refine (configProb_mono fun C' hle ↦ ?_).trans (configProb_union_le _ _ _)
  by_contra! hnot; rcases hnot with ⟨h1, h2⟩
  rw [abs_lt] at h1; rw [sub_zero, abs_of_nonneg (by positivity)] at h2
  have hltR : (C'.secondComponentVertices : ℝ) / Fintype.card (ExplodedVert (d n) (S₀ n)) <
      (C'.largestComponentVertices : ℝ) / Fintype.card (ExplodedVert (d n) (S₀ n)) := by
    dsimp [η₀] at h1 h2; linarith
  have hlt : C'.secondComponentVertices < C'.largestComponentVertices := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hc_pos).mp hltR
  omega

theorem two_mul_largestComponentEdges_le_cutoff {W : Type*} [Fintype W] {d' : W → ℕ}
    (C' : Configuration d') (M : ℕ) :
    2 * C'.largestComponentEdges ≤
      M * C'.largestComponentVertices + ∑ x : W, if M ≤ d' x then d' x else 0 := by
  classical
  have h1 : 2 * C'.largestComponentEdges ≤
      ∑ j ∈ Finset.univ.image d',
        (M * C'.largestComponentDegVertices j + if M ≤ j then j * degreeCount d' j else 0) := by
    rw [← C'.sum_mul_largestComponentDegVertices]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : M ≤ j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      exact Nat.le_add_left_of_le
        (Nat.mul_le_mul_left j (largestComponentDegVertices_le_degreeCount C' j))
    · exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (le_of_not_ge hj))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, C'.sum_largestComponentDegVertices] at h1
  refine h1.trans (Nat.add_le_add_left ?_ _)
  have hfib : (∑ j ∈ Finset.univ.image d',
      ∑ x ∈ Finset.univ.filter (d' · = j), (if M ≤ d' x then d' x else 0)) =
      ∑ x : W, if M ≤ d' x then d' x else 0 :=
    Finset.sum_fiberwise_of_maps_to
      (fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) _
  rw [← hfib]; refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hin : ∑ x ∈ Finset.univ.filter (d' · = j), (if M ≤ d' x then d' x else 0) =
      ∑ _ ∈ Finset.univ.filter (d' · = j), (if M ≤ j then j else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hin, Finset.sum_const, smul_eq_mul, ← degreeCount_def]
  split_ifs <;> [rw [mul_comm]; simp]

end ExplodedRegularity

end Papers.arxiv_2303_16596

end
