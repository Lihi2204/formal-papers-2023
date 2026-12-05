module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.MaxCutRegular

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Spectral Radius Degree-Sum Bound, Isomorphism Transport, and `2`-Regular Classification

Shared graph-theoretic and spectral infrastructure supporting Appendix B
and Theorem 4.1 of Braida–Martiel–Todinca (`arXiv:2304.12872`).

## Main results

* `Papers.arxiv_2304_12872.adjSpectralRadius_le_of_sum_degree_neighborFinset_le`: second-power
  degree-sum spectral radius bound `ρ(H) ≤ C` whenever `∀ u, ∑_{v ~ u} deg(v) ≤ C²`.
* `Papers.arxiv_2304_12872.uncutCard_comp_iso`,
  `Papers.arxiv_2304_12872.firstExcitedGap_eq_of_iso`,
  `Papers.arxiv_2304_12872.maxCutLocGraphIsoOfIso`,
  `Papers.arxiv_2304_12872.lambdaLoc_maxCutFixedEnergy_eq_of_iso`: invariance of MaxCut
  parameters and `G_loc` under graph isomorphisms.
* `Papers.arxiv_2304_12872.nonempty_iso_cycleGraph_of_connected_regular_two`: every finite
  connected `2`-regular graph on `V` is isomorphic to `cycleGraph |V|` sending `v₀ ↦ 0`.
-/

public section

open Finset SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2304_12872

/-! ### Spectral Helpers and Isomorphism Transport -/

section SpectralAndIso

/-- **Second-power degree-sum spectral radius bound**: if a finite simple graph `H` satisfies
`∑_{v ~ u} deg_H(v) ≤ C²` for every vertex `u` (with `0 ≤ C`), then `H.adjSpectralRadius ≤ C`. -/
theorem adjSpectralRadius_le_of_sum_degree_neighborFinset_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ u : W, (∑ v ∈ H.neighborFinset u, (H.degree v : ℝ)) ≤ C ^ 2) :
    H.adjSpectralRadius ≤ C := by
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [adjSpectralRadius_isEmpty]; exact hC
  · obtain ⟨x, hx_nn, hx_dot, hx_eig⟩ := exists_unit_nonneg_eigenvector_adjSpectralRadius H
    obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hu₀_pos : 0 < x u₀ := by
      by_contra hle
      push Not at hle
      have hx0 : ∀ u : W, x u = 0 := fun u ↦
        le_antisymm ((hu₀_max u (mem_univ u)).trans hle) (hx_nn u)
      have hdot0 : x ⬝ᵥ x = 0 := by simp [dotProduct, hx0]
      linarith
    have hmul_apply : ∀ u : W, H.adjSpectralRadius * x u = ∑ v ∈ H.neighborFinset u, x v := by
      intro u
      have h := congrFun hx_eig u
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [← h, Matrix.mulVec, dotProduct]
      classical
      simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext w; simp [mem_neighborFinset]) fun _ _ ↦ rfl
    have hstep1 : ∀ v : W, H.adjSpectralRadius * x v ≤ (H.degree v : ℝ) * x u₀ := by
      intro v
      rw [hmul_apply v]
      calc
        ∑ w ∈ H.neighborFinset v, x w ≤ ∑ _w ∈ H.neighborFinset v, x u₀ :=
          Finset.sum_le_sum fun w _ ↦ hu₀_max w (mem_univ w)
        _ = (H.degree v : ℝ) * x u₀ := by
          rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
    have hsq : H.adjSpectralRadius ^ 2 * x u₀ ≤ C ^ 2 * x u₀ := by
      calc
        H.adjSpectralRadius ^ 2 * x u₀
            = H.adjSpectralRadius * (H.adjSpectralRadius * x u₀) := by ring
        _ = H.adjSpectralRadius * ∑ v ∈ H.neighborFinset u₀, x v := by rw [hmul_apply u₀]
        _ = ∑ v ∈ H.neighborFinset u₀, (H.adjSpectralRadius * x v) := Finset.mul_sum _ _ _
        _ ≤ ∑ v ∈ H.neighborFinset u₀, ((H.degree v : ℝ) * x u₀) :=
          Finset.sum_le_sum fun v _ ↦ hstep1 v
        _ = (∑ v ∈ H.neighborFinset u₀, (H.degree v : ℝ)) * x u₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ C ^ 2 * x u₀ := mul_le_mul_of_nonneg_right (hsum u₀) hu₀_pos.le
    have hrho_sq : H.adjSpectralRadius ^ 2 ≤ C ^ 2 := le_of_mul_le_mul_right hsq hu₀_pos
    have hnn : 0 ≤ H.adjSpectralRadius := adjSpectralRadius_nonneg H
    nlinarith

/-- Pulling back a Boolean configuration along a graph isomorphism `e : G ≃g H` preserves
`uncutCard`. -/
theorem uncutCard_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x : W → Bool) :
    uncutCard G (x ∘ e) = uncutCard H x := by
  classical
  rw [uncutCard_eq, uncutCard_eq]
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a) ?_ ?_ ?_
  · intro a ha
    rw [mem_uncutEdges_iff, mem_edgeFinset] at ha
    rw [mem_uncutEdges_iff, mem_edgeFinset]
    induction a using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, isCutEdge_mk, Function.comp_apply] at ha
      simpa only [Sym2.map_mk, mem_edgeSet, isCutEdge_mk] using ⟨e.map_rel_iff.mpr ha.1, ha.2⟩
  · intro a₁ _ a₂ _ heq
    exact Sym2.map.injective e.injective heq
  · intro b hb
    rw [mem_uncutEdges_iff, mem_edgeFinset] at hb
    induction b using Sym2.ind with
    | _ u v =>
      refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
      · rw [mem_uncutEdges_iff, mem_edgeFinset]
        simp only [mem_edgeSet, isCutEdge_mk, Function.comp_apply, RelIso.apply_symm_apply] at hb ⊢
        exact ⟨e.symm.map_rel_iff.mpr hb.1, hb.2⟩
      · simp

/-- Graph isomorphisms preserve `edgeFinset.card`. -/
theorem card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun a _ ↦ Sym2.map e a) ?_ ?_ ?_
  · intro a ha
    rw [mem_edgeFinset] at ha ⊢
    induction a using Sym2.ind with
    | _ u v => simpa using e.map_rel_iff.mpr ha
  · intro a₁ _ a₂ _ heq
    exact Sym2.map.injective e.injective heq
  · intro b hb
    rw [mem_edgeFinset] at hb
    induction b using Sym2.ind with
    | _ u v =>
      refine ⟨s(e.symm u, e.symm v), mem_edgeFinset.mpr (e.symm.map_rel_iff.mpr hb), ?_⟩
      simp

/-- Graph isomorphisms preserve `firstExcitedGap` on graphs with at least one edge. -/
theorem firstExcitedGap_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hE : 0 < G.edgeFinset.card) :
    firstExcitedGap G = firstExcitedGap H := by
  have hEH : 0 < H.edgeFinset.card := by rwa [← card_edgeFinset_eq_of_iso e]
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_uncutCard_eq_firstExcitedGap hEH
    have hpos : 0 < uncutCard G (x ∘ e) := by
      rw [uncutCard_comp_iso e x, hx]
      exact firstExcitedGap_pos hEH
    have hle := firstExcitedGap_le_of_pos hpos
    rwa [uncutCard_comp_iso e x, hx] at hle
  · obtain ⟨x, hx⟩ := exists_uncutCard_eq_firstExcitedGap hE
    have hpos : 0 < uncutCard H (x ∘ e.symm) := by
      rw [uncutCard_comp_iso e.symm x, hx]
      exact firstExcitedGap_pos hE
    have hle := firstExcitedGap_le_of_pos hpos
    rwa [uncutCard_comp_iso e.symm x, hx] at hle

/-- Graph isomorphisms preserve `maxCutFirstExcitedEnergy` on graphs with at least one edge. -/
theorem maxCutFirstExcitedEnergy_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hE : 0 < G.edgeFinset.card) :
    maxCutFirstExcitedEnergy G = maxCutFirstExcitedEnergy H := by
  rw [maxCutFirstExcitedEnergy_eq, maxCutFirstExcitedEnergy_eq,
    card_edgeFinset_eq_of_iso e, firstExcitedGap_eq_of_iso e hE]

/-- A graph isomorphism `e : G ≃g H` (with at least one edge) induces a graph isomorphism
`maxCutLocGraph G v₀ ≃g maxCutLocGraph H (e v₀)`. -/
noncomputable def maxCutLocGraphIsoOfIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hE : 0 < G.edgeFinset.card) (v₀ : V) :
    maxCutLocGraph G v₀ ≃g maxCutLocGraph H (e v₀) := by
  let subEq : {v : V // v ≠ v₀} ≃ {w : W // w ≠ e v₀} :=
    { toFun := fun v ↦ ⟨e v.1, fun h ↦ v.2 (e.injective h)⟩
      invFun := fun w ↦ ⟨e.symm w.1, fun h ↦ w.2 (by rw [← e.apply_symm_apply w.1, h])⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  let cfgEq : FixedConfig v₀ ≃ FixedConfig (e v₀) := Equiv.arrowCongr subEq (Equiv.refl Bool)
  have hcfg_ext : ∀ y : FixedConfig v₀,
      extendFixed (e v₀) (cfgEq y) ∘ e = extendFixed v₀ y := by
    intro y
    funext v
    by_cases hv : v = v₀
    · subst hv
      simp [Function.comp_apply]
    · have hev : e v ≠ e v₀ := fun h ↦ hv (e.injective h)
      rw [Function.comp_apply, extendFixed_of_ne (e v₀) _ hev, extendFixed_of_ne v₀ _ hv]
      change y (subEq.symm ⟨e v, hev⟩) = y ⟨v, hv⟩
      congr 1
      exact Subtype.ext (e.symm_apply_apply v)
  have hmem : ∀ y : FixedConfig v₀,
      y ∈ locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ↔
        cfgEq y ∈ locSet (maxCutFixedEnergy H (e v₀)) (maxCutFirstExcitedEnergy H) := by
    intro y
    rw [mem_maxCutLocSet_iff, mem_maxCutLocSet_iff, firstExcitedGap_eq_of_iso e hE,
      ← uncutCard_comp_iso e, hcfg_ext y]
  have hadj : ∀ y₁ y₂ : FixedConfig v₀,
      (indexedHypercubeGraph {v : V // v ≠ v₀}).Adj y₁ y₂ ↔
        (indexedHypercubeGraph {w : W // w ≠ e v₀}).Adj (cfgEq y₁) (cfgEq y₂) := by
    intro y₁ y₂
    rw [indexedHypercubeGraph_adj_iff_exists_update_not,
      indexedHypercubeGraph_adj_iff_exists_update_not]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨subEq i, ?_⟩
      funext w
      by_cases hw : w = subEq i
      · subst hw
        simp [cfgEq, hi]
      · have hne : subEq.symm w ≠ i := fun h ↦ hw (by rw [← h, subEq.apply_symm_apply])
        simp [cfgEq, hi, Function.update_of_ne hw, Function.update_of_ne hne]
    · rintro ⟨j, hj⟩
      refine ⟨subEq.symm j, ?_⟩
      funext v
      have hval := congrFun hj (subEq v)
      by_cases hv : v = subEq.symm j
      · subst hv
        simpa [cfgEq] using hval
      · have hne : subEq v ≠ j := fun h ↦ hv (by rw [← h, subEq.symm_apply_apply])
        simpa [cfgEq, Function.update_of_ne hv, Function.update_of_ne hne] using hval
  exact
    { toFun := fun y ↦ ⟨cfgEq y.1, (hmem y.1).mp y.2⟩
      invFun := fun z ↦ ⟨cfgEq.symm z.1, (hmem (cfgEq.symm z.1)).mpr (by simp [z.2])⟩
      left_inv := fun y ↦ Subtype.ext (cfgEq.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (cfgEq.apply_symm_apply z.1)
      map_rel_iff' := fun {y₁ y₂} ↦ by
        rw [maxCutLocGraph_adj, maxCutLocGraph_adj]
        exact (hadj y₁.1 y₂.1).symm }

/-- Graph isomorphisms preserve `lambdaLoc` of symmetry-broken MaxCut. -/
theorem lambdaLoc_maxCutFixedEnergy_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hE : 0 < G.edgeFinset.card) (v₀ : V) :
    lambdaLoc (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) =
      lambdaLoc (maxCutFixedEnergy H (e v₀)) (maxCutFirstExcitedEnergy H) := by
  classical
  rw [lambdaLoc_eq_adjSpectralRadius, lambdaLoc_eq_adjSpectralRadius]
  exact (maxCutLocGraphIsoOfIso e hE v₀).adjSpectralRadius_eq

end SpectralAndIso

/-! ### Classification of Finite Connected `2`-Regular Graphs -/

section ConnectedRegularTwo

private def cycleGraphCongr {a b : ℕ} (h : a = b) : cycleGraph a ≃g cycleGraph b := by
  subst h
  exact RelIso.refl _

/-- Every finite connected `2`-regular graph `G` on `V` is isomorphic to
`cycleGraph (Fintype.card V)` via an isomorphism mapping any chosen vertex `v₀` to `0`. -/
theorem nonempty_iso_cycleGraph_of_connected_regular_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) (v₀ : V) :
    ∃ (hn : 3 ≤ Fintype.card V) (e : G ≃g cycleGraph (Fintype.card V)),
      e v₀ = ⟨0, by omega⟩ := by
  classical
  have hdeg2 : ∀ v : V, (G.neighborFinset v).card = 2 := fun v ↦ by
    rw [card_neighborFinset_eq_degree]; exact hreg v
  have hother_exists : ∀ v u : V, G.Adj v u →
      ∃! w : V, G.Adj v w ∧ w ≠ u := by
    intro v u huv
    have hcard : ((G.neighborFinset v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv), hdeg2 v]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
    refine ⟨w, ?_, ?_⟩
    · have hw_mem : w ∈ (G.neighborFinset v).erase u := by
        rw [hw_eq]; exact mem_singleton_self w
      rw [mem_erase, mem_neighborFinset] at hw_mem
      exact ⟨hw_mem.2, hw_mem.1⟩
    · intro w' ⟨hw'_adj, hw'_ne⟩
      have hw'_mem : w' ∈ (G.neighborFinset v).erase u :=
        mem_erase.mpr ⟨hw'_ne, (mem_neighborFinset G v w').mpr hw'_adj⟩
      rw [hw_eq, mem_singleton] at hw'_mem
      exact hw'_mem
  let other : ∀ v u : V, G.Adj v u → V := fun v u h ↦ Classical.choose (hother_exists v u h)
  have hother_spec : ∀ v u (h : G.Adj v u),
      G.Adj v (other v u h) ∧ other v u h ≠ u :=
    fun v u h ↦ (Classical.choose_spec (hother_exists v u h)).1
  have hother_unique : ∀ v u (h : G.Adj v u) w,
      G.Adj v w → w ≠ u → w = other v u h :=
    fun v u h w hw hne ↦ (Classical.choose_spec (hother_exists v u h)).2 w ⟨hw, hne⟩
  let D := {p : V × V // G.Adj p.1 p.2}
  let step : D → D := fun d ↦
    ⟨(d.1.2, other d.1.2 d.1.1 d.2.symm), (hother_spec d.1.2 d.1.1 d.2.symm).1⟩
  have hstep_inj : Function.Injective step := by
    intro d₁ d₂ h
    have hv : d₁.1.2 = d₂.1.2 := congrArg (fun x : D ↦ x.1.1) h
    have hw : other d₁.1.2 d₁.1.1 d₁.2.symm = other d₂.1.2 d₂.1.1 d₂.2.symm :=
      congrArg (fun x : D ↦ x.1.2) h
    have hu : d₁.1.1 = d₂.1.1 := by
      have h1 : G.Adj d₁.1.2 d₁.1.1 := d₁.2.symm
      have h2 : G.Adj d₁.1.2 d₂.1.1 := hv ▸ d₂.2.symm
      have hne1 : d₁.1.1 ≠ other d₁.1.2 d₁.1.1 d₁.2.symm :=
        (hother_spec d₁.1.2 d₁.1.1 d₁.2.symm).2.symm
      have hne2 : d₂.1.1 ≠ other d₁.1.2 d₁.1.1 d₁.2.symm := by
        rw [hw]; exact (hother_spec d₂.1.2 d₂.1.1 d₂.2.symm).2.symm
      have hother_adj : G.Adj d₁.1.2 (other d₁.1.2 d₁.1.1 d₁.2.symm) :=
        (hother_spec d₁.1.2 d₁.1.1 d₁.2.symm).1
      have h1' := hother_unique d₁.1.2 (other d₁.1.2 d₁.1.1 d₁.2.symm) hother_adj d₁.1.1 h1 hne1
      have h2' := hother_unique d₁.1.2 (other d₁.1.2 d₁.1.1 d₁.2.symm) hother_adj d₂.1.1 h2 hne2
      exact h1'.trans h2'.symm
    exact Subtype.ext (Prod.ext hu hv)
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by rw [hdeg2 v₀]; omega : 0 < (G.neighborFinset v₀).card)
  have hv₀₁ : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp hv₁
  let d₀ : D := ⟨(v₀, v₁), hv₀₁⟩
  let seq : ℕ → D := fun k ↦ step^[k] d₀
  let g : ℕ → V := fun k ↦ (seq k).1.1
  have hg0 : g 0 = v₀ := rfl
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = step (seq k) := fun k ↦
    Function.iterate_succ_apply' step k d₀
  have hseq_snd : ∀ k : ℕ, (seq k).1.2 = g (k + 1) := by
    intro k
    have h := congrArg (fun x : D ↦ x.1.1) (hseq_succ k)
    simpa [g, step] using h.symm
  have hg_adj : ∀ k : ℕ, G.Adj (g k) (g (k + 1)) := by
    intro k
    rw [← hseq_snd k]
    exact (seq k).2
  have hg_ne2 : ∀ k : ℕ, g (k + 2) ≠ g k := by
    intro k
    have h1 : g (k + 2) = (seq (k + 1)).1.2 := (hseq_snd (k + 1)).symm
    have h2 : (seq (k + 1)).1.2 = other (seq k).1.2 (seq k).1.1 (seq k).2.symm :=
      congrArg (fun x : D ↦ x.1.2) (hseq_succ k)
    rw [h1, h2]
    exact (hother_spec (seq k).1.2 (seq k).1.1 (seq k).2.symm).2
  have hex_return : ∃ k : ℕ, 0 < k ∧ g k = v₀ := by
    have hnot_inj : ¬ Function.Injective seq := fun hinj ↦
      not_finite_iff_infinite.mpr (Infinite.of_injective seq hinj) inferInstance
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    wlog hlt : i < j generalizing i j
    · exact this j i hij_eq.symm hij_ne.symm (by omega)
    have hback : ∀ t : ℕ, t ≤ i → seq (i - t) = seq (j - t) := by
      intro t ht
      induction t with
      | zero => simpa using hij_eq
      | succ t ih =>
        have h1 : i - t = (i - (t + 1)) + 1 := by omega
        have h2 : j - t = (j - (t + 1)) + 1 := by omega
        have ih' := ih (by omega)
        rw [h1, h2, hseq_succ, hseq_succ] at ih'
        exact hstep_inj ih'
    have h0 := hback i le_rfl
    rw [Nat.sub_self] at h0
    exact ⟨j - i, by omega, by simpa [g, hg0] using congrArg (fun x : D ↦ x.1.1) h0.symm⟩
  let p := Nat.find hex_return
  have hp_pos : 0 < p := (Nat.find_spec hex_return).1
  have hp_eq : g p = v₀ := (Nat.find_spec hex_return).2
  have hp_min : ∀ k : ℕ, 0 < k → k < p → g k ≠ v₀ := fun k hk hlt heq ↦
    Nat.find_min hex_return hlt ⟨hk, heq⟩
  have hp_ge3 : 3 ≤ p := by
    by_contra hlt
    have hp_cases : p = 1 ∨ p = 2 := by omega
    rcases hp_cases with h1 | h2
    · have hadj0 : G.Adj (g 0) (g 1) := hg_adj 0
      rw [hg0, ← h1, hp_eq] at hadj0
      exact G.loopless.irrefl v₀ hadj0
    · exact hg_ne2 0 (by simpa [hg0, h2] using hp_eq)
  have hg_inj : ∀ i j : ℕ, i < p → j < p → g i = g j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      exact hp_min j (by omega) hj (heq.symm.trans hg0)
    · have hi_pos : 0 < i := by omega
      have hnb_i : G.Adj (g i) (g (i - 1)) := by
        have := (hg_adj (i - 1)).symm
        rwa [Nat.sub_add_cancel hi_pos] at this
      have hnb_i' : G.Adj (g i) (g (i + 1)) := hg_adj i
      have hne_nb : g (i + 1) ≠ g (i - 1) := by
        have := hg_ne2 (i - 1)
        rwa [show i - 1 + 2 = i + 1 by omega] at this
      have hnb_j : G.Adj (g i) (g (j - 1)) := by
        rw [heq]
        have := (hg_adj (j - 1)).symm
        rwa [Nat.sub_add_cancel (by omega : 0 < j)] at this
      have hpair : G.neighborFinset (g i) = {g (i - 1), g (i + 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (mem_neighborFinset _ _ _).mpr hnb_i
          · exact (mem_neighborFinset _ _ _).mpr hnb_i'
        · rw [hdeg2 (g i), Finset.card_pair hne_nb.symm]
      have hjm_mem : g (j - 1) ∈ ({g (i - 1), g (i + 1)} : Finset V) := by
        rw [← hpair]; exact (mem_neighborFinset _ _ _).mpr hnb_j
      simp only [mem_insert, mem_singleton] at hjm_mem
      rcases hjm_mem with hsame | hrev
      · have hseq_eq : seq (i - 1) = seq (j - 1) := by
          apply Subtype.ext; apply Prod.ext
          · exact hsame.symm
          · rw [hseq_snd, hseq_snd, Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel (by omega)]
            exact heq
        have hback : ∀ t : ℕ, t ≤ i - 1 → seq (i - 1 - t) = seq (j - 1 - t) := by
          intro t ht
          induction t with
          | zero => simpa using hseq_eq
          | succ t ih =>
            have h1 : i - 1 - t = (i - 1 - (t + 1)) + 1 := by omega
            have h2 : j - 1 - t = (j - 1 - (t + 1)) + 1 := by omega
            have ih' := ih (by omega)
            rw [h1, h2, hseq_succ, hseq_succ] at ih'
            exact hstep_inj ih'
        have h0 := hback (i - 1) le_rfl
        have hsub : j - 1 - (i - 1) = j - i := by omega
        rw [Nat.sub_self, hsub] at h0
        have hg_ji : g (j - i) = v₀ := by
          simpa [g, hg0] using congrArg (fun x : D ↦ x.1.1) h0.symm
        exact hp_min (j - i) (by omega) (by omega) hg_ji
      · have hmirror : ∀ m : ℕ, m ≤ j - i → g (i + m) = g (j - m) := by
          intro m hm
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            match m with
            | 0 => simpa using heq
            | 1 => simpa using hrev.symm
            | m + 2 =>
              have hprev : g (i + m + 1) = g (j - (m + 1)) := ih (m + 1) (by omega) (by omega)
              have hprev2 : g (i + m) = g (j - m) := ih m (by omega) (by omega)
              have hadj1 : G.Adj (g (i + m + 1)) (g (i + m + 2)) := hg_adj (i + m + 1)
              have hadj2 : G.Adj (g (i + m + 1)) (g (j - (m + 2))) := by
                rw [hprev]
                have := (hg_adj (j - (m + 2))).symm
                rwa [show j - (m + 2) + 1 = j - (m + 1) by omega] at this
              have hadj0 : G.Adj (g (i + m + 1)) (g (i + m)) := (hg_adj (i + m)).symm
              have hne1 : g (i + m + 2) ≠ g (i + m) := hg_ne2 (i + m)
              have hne2 : g (j - (m + 2)) ≠ g (i + m) := by
                rw [hprev2]
                have := (hg_ne2 (j - (m + 2))).symm
                rwa [show j - (m + 2) + 2 = j - m by omega] at this
              have hu1 := hother_unique _ _ hadj0 _ hadj1 hne1
              have hu2 := hother_unique _ _ hadj0 _ hadj2 hne2
              exact hu1.trans hu2.symm
        let t := (j - i) / 2
        by_cases heven : (j - i) % 2 = 0
        · have h1 := hmirror (t - 1) (by omega)
          have h2 : j - (t - 1) = i + t + 1 := by omega
          rw [h2] at h1
          have h3 : i + (t - 1) + 2 = i + t + 1 := by omega
          exact hg_ne2 (i + (t - 1)) (by rw [h3]; exact h1.symm)
        · have h1 := hmirror t (by omega)
          have h2 : j - t = i + t + 1 := by omega
          rw [h2] at h1
          have hadj_loop : G.Adj (g (i + t)) (g (i + t)) := by
            have := hg_adj (i + t)
            rwa [← h1] at this
          exact G.loopless.irrefl _ hadj_loop
  let S : Set V := {v : V | ∃ k < p, g k = v}
  have hS_closed : ∀ u v : V, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v ⟨k, hk, hku⟩ huv
    subst hku
    by_cases hk0 : k = 0
    · subst hk0
      have hnb1 : G.Adj (g 0) (g 1) := hg_adj 0
      have hnb2 : G.Adj (g 0) (g (p - 1)) := by
        have := (hg_adj (p - 1)).symm
        rwa [Nat.sub_add_cancel hp_pos, hp_eq, ← hg0] at this
      have hne12 : g 1 ≠ g (p - 1) := fun h ↦ by
        have := hg_inj 1 (p - 1) (by omega) (by omega) h; omega
      have hpair : G.neighborFinset (g 0) = {g 1, g (p - 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (mem_neighborFinset _ _ _).mpr hnb1
          · exact (mem_neighborFinset _ _ _).mpr hnb2
        · rw [hdeg2 (g 0), Finset.card_pair hne12]
      have hv_mem : v ∈ ({g 1, g (p - 1)} : Finset V) := by
        rw [← hpair]; exact (mem_neighborFinset _ _ _).mpr huv
      simp only [mem_insert, mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨p - 1, by omega, rfl⟩
    · have hk_pos : 0 < k := by omega
      have hnb1 : G.Adj (g k) (g (k - 1)) := by
        have := (hg_adj (k - 1)).symm
        rwa [Nat.sub_add_cancel hk_pos] at this
      have hnb2 : G.Adj (g k) (g (k + 1)) := hg_adj k
      have hne12 : g (k - 1) ≠ g (k + 1) := by
        have := (hg_ne2 (k - 1)).symm
        rwa [show k - 1 + 2 = k + 1 by omega] at this
      have hpair : G.neighborFinset (g k) = {g (k - 1), g (k + 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (mem_neighborFinset _ _ _).mpr hnb1
          · exact (mem_neighborFinset _ _ _).mpr hnb2
        · rw [hdeg2 (g k), Finset.card_pair hne12]
      have hv_mem : v ∈ ({g (k - 1), g (k + 1)} : Finset V) := by
        rw [← hpair]; exact (mem_neighborFinset _ _ _).mpr huv
      simp only [mem_insert, mem_singleton] at hv_mem
      rcases hv_mem with rfl | rfl
      · exact ⟨k - 1, by omega, rfl⟩
      · by_cases hkp : k + 1 = p
        · exact ⟨0, hp_pos, by rw [hg0, ← hp_eq, hkp]⟩
        · exact ⟨k + 1, by omega, rfl⟩
  have hS_univ : ∀ v : V, v ∈ S := by
    intro v
    obtain ⟨w⟩ := hconn v₀ v
    have h0S : v₀ ∈ S := ⟨0, hp_pos, hg0⟩
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ _ ha hadj)
    exact hwalk w h0S
  let f : Fin p → V := fun i ↦ g i.1
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ Fin.ext (hg_inj i.1 j.1 i.2 j.2 h), fun v ↦ ?_⟩
    obtain ⟨k, hk, hkv⟩ := hS_univ v
    exact ⟨⟨k, hk⟩, hkv⟩
  let eqv : Fin p ≃ V := Equiv.ofBijective f hf_bij
  have hp_card : p = Fintype.card V := by
    have := Fintype.card_congr eqv
    simpa using this
  have hn3 : 3 ≤ Fintype.card V := by omega
  have : NeZero p := ⟨by omega⟩
  have hval_one : (1 : Fin p).1 = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hfin_adj : ∀ i j : Fin p, G.Adj (f i) (f j) ↔ (cycleGraph p).Adj i j := by
    have hstep_fin : ∀ i : Fin p, G.Adj (f i) (f (i + 1)) := by
      intro i
      by_cases hi : i.1 + 1 < p
      · have hval : (i + 1 : Fin p).1 = i.1 + 1 := by
          rw [Fin.val_add, hval_one, Nat.mod_eq_of_lt hi]
        simpa [f, hval] using hg_adj i.1
      · have hi_eq : i.1 = p - 1 := by omega
        have hval : (i + 1 : Fin p).1 = 0 := by
          rw [Fin.val_add, hval_one, show i.1 + 1 = p by omega, Nat.mod_self]
        have hlast : G.Adj (g (p - 1)) (g 0) := by
          have := hg_adj (p - 1)
          rwa [Nat.sub_add_cancel hp_pos, hp_eq, ← hg0] at this
        simpa [f, hi_eq, hval] using hlast
    intro i j
    have hcyc_iff : (cycleGraph p).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
      rw [cycleGraph_adj']
      constructor
      · rintro (h | h)
        · right
          have h1 : i - j = 1 := Fin.ext (by rw [h, hval_one])
          rw [add_comm]
          exact eq_add_of_sub_eq h1
        · left
          have h1 : j - i = 1 := Fin.ext (by rw [h, hval_one])
          rw [add_comm]
          exact eq_add_of_sub_eq h1
      · rintro (rfl | rfl)
        · right; rw [add_sub_cancel_left]; exact hval_one
        · left; rw [add_sub_cancel_left]; exact hval_one
    rw [hcyc_iff]
    constructor
    · intro hadj
      have hnb1 : G.Adj (f i) (f (i + 1)) := hstep_fin i
      have hnb2 : G.Adj (f i) (f (i - 1)) := by
        have := (hstep_fin (i - 1)).symm
        rwa [sub_add_cancel] at this
      have hne_i : i + 1 ≠ i - 1 := by
        intro h
        have h' : i + ((1 : Fin p) + 1) = i + 0 := by
          rw [← add_assoc, h, sub_add_cancel, add_zero]
        have h2 : (1 : Fin p) + 1 = 0 := add_left_cancel h'
        have hval := congrArg Fin.val h2
        rw [Fin.val_add, hval_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hne_f : f (i + 1) ≠ f (i - 1) := fun h ↦ hne_i (hf_bij.1 h)
      have hpair : G.neighborFinset (f i) = {f (i + 1), f (i - 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (mem_neighborFinset _ _ _).mpr hnb1
          · exact (mem_neighborFinset _ _ _).mpr hnb2
        · rw [hdeg2 (f i), Finset.card_pair hne_f]
      have hfj_mem : f j ∈ ({f (i + 1), f (i - 1)} : Finset V) := by
        rw [← hpair]; exact (mem_neighborFinset _ _ _).mpr hadj
      simp only [mem_insert, mem_singleton] at hfj_mem
      rcases hfj_mem with h1 | h2
      · exact Or.inl (hf_bij.1 h1)
      · right
        have hj_eq : j = i - 1 := hf_bij.1 h2
        rw [hj_eq, sub_add_cancel]
    · rintro (rfl | rfl)
      · exact hstep_fin i
      · exact (hstep_fin j).symm
  let e₁ : G ≃g cycleGraph p :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {u v} ↦ by
        have hu : f (eqv.symm u) = u := eqv.apply_symm_apply u
        have hv : f (eqv.symm v) = v := eqv.apply_symm_apply v
        exact (hfin_adj (eqv.symm u) (eqv.symm v)).symm.trans (by rw [hu, hv]) }
  let castIso : cycleGraph p ≃g cycleGraph (Fintype.card V) := cycleGraphCongr hp_card
  refine ⟨hn3, e₁.trans castIso, ?_⟩
  have he1_v₀ : e₁ v₀ = ⟨0, hp_pos⟩ := by
    apply eqv.injective
    change eqv (eqv.symm v₀) = f ⟨0, hp_pos⟩
    rw [eqv.apply_symm_apply]
    exact hg0.symm
  have hcast0 : ∀ {a b : ℕ} (h : a = b) (ha : 0 < a),
      (cycleGraphCongr h ⟨0, ha⟩).1 = 0 := by
    rintro a _ rfl _; rfl
  apply Fin.ext
  change (castIso (e₁ v₀)).1 = 0
  rw [he1_v₀]
  exact hcast0 hp_card hp_pos

end ConnectedRegularTwo

end Papers.arxiv_2304_12872
