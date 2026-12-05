module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.TreeAutomorphism

/-!
# The Invariant Locally Finite Borel Measure on the Space of Lines

This module formalizes Section 1 (`\label{sec:mu}`) and Proposition 1 (`\label{prop:mu}`) of
Guillaume Blanc (arXiv:2310.09286v1):

- Construction of the unnormalized Borel measure $\mu_0$ on $\mathbb{L}$ via
  $$\int_{\mathbb{L}} \varphi(\ell)\,\mathrm{d}\mu_0(\ell) =
    \mathbb{E}\!\left[\frac{\varphi(\Lambda(X, Y))}{d(X, Y)^2}\right]$$
  for two independent non-backtracking random walks $X, Y$ starting at $\varnothing$, and proof
  that $\mu_0\langle x, y \rangle = \frac{8}{9} \cdot 2^{-d(x, y)}$ for all $x \neq y \in
  \mathbb{T}$ (`\eqref{eq:constructmu}`).
- Automorphism invariance and local finiteness of $\mu_0$ via Claim 1 (`\label{claimpisystem}`)
  and Dynkin's $\pi$-$\lambda$ theorem.
- Uniqueness up to a multiplicative constant: every locally finite invariant Borel measure $\mu$
  on $\mathbb{L}$ satisfies $\mu\langle x, y \rangle = c \cdot 2^{-d(x, y)}$ for all $x \neq y$,
  with $c > 0$ whenever $\mu \neq 0$.
- The normalized invariant Borel measure `lineMeasure` ($\mu = \frac{9}{8}\mu_0$) satisfying
  $\mu\langle x, y \rangle = 2^{-d(x, y)}$ for $x \neq y$ (`\eqref{eq:munorm}`) and
  $\mu\langle x \rangle = \frac{3}{4}$ for all $x \in \mathbb{T}$.

## Main declarations

- `Papers.«arxiv-2310.09286».IsLocallyFiniteLineMeasure`,
  `Papers.«arxiv-2310.09286».IsInvariantLineMeasure`: local finiteness and graph-automorphism
  invariance of a Borel measure on `Line3`.
- `Papers.«arxiv-2310.09286».unnormLineMeasure`,
  `Papers.«arxiv-2310.09286».unnormLineMeasure_linePassesBoth`: the unnormalized boundary-pair
  measure $\mu_0$ with $\mu_0\langle x, y \rangle = \frac{8}{9} \cdot 2^{-d(x, y)}$.
- `Papers.«arxiv-2310.09286».proposition_1_invariant_line_measure`: Proposition 1
  (`\label{prop:mu}`).
- `Papers.«arxiv-2310.09286».lineMeasure`, `Papers.«arxiv-2310.09286».lineMeasure_linePassesBoth`,
  `Papers.«arxiv-2310.09286».lineMeasure_linePasses`,
  `Papers.«arxiv-2310.09286».lineMeasure_unique`:
  the normalized measure $\mu\langle x, y \rangle = 2^{-d(x, y)}$ and uniqueness.

## Source correspondence

- `3_1.tex`, Section 1 (`\label{sec:mu}`):
  - Proposition 1 (`\label{prop:mu}`), `\eqref{eq:constructmu}`, and `\eqref{eq:munorm}`.
-/

@[expose] public section

open MeasureTheory SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2310_09286

/-! ### 1. Local Finiteness and Automorphism Invariance Predicates -/

section MeasureDefinitions

/-- A Borel measure $\mu$ on $\mathbb{L}$ is *locally finite* if $\mu\langle x, y \rangle < \infty$
for all $x \neq y \in \mathbb{T}$. -/
def IsLocallyFiniteLineMeasure (μ : Measure Line3) : Prop :=
  ∀ x y : Tree3, x ≠ y → μ (linePassesBoth x y) < ⊤

/-- A Borel measure $\mu$ on $\mathbb{L}$ is *invariant* if $\phi_*\mu = \mu$ for every graph
automorphism $\phi : \mathbb{T} \simeq_g \mathbb{T}$. -/
def IsInvariantLineMeasure (μ : Measure Line3) : Prop :=
  ∀ φ : tree3 ≃g tree3, Measure.map (autLine φ) μ = μ

theorem nonempty_offDiagBoundary3 : Nonempty OffDiagBoundary3 := by
  classical
  have hcard : (isTree_tree3.childrenFinset root3 root3).card = 3 := card_childrenFinset_root3
  obtain ⟨w₁, w₂, _, hw12, _, _, hfin_eq⟩ := Finset.card_eq_three.mp hcard
  have hw₁_mem : w₁ ∈ isTree_tree3.childrenFinset root3 root3 :=
    hfin_eq ▸ Finset.mem_insert_self w₁ {w₂, _}
  have hw₂_mem : w₂ ∈ isTree_tree3.childrenFinset root3 root3 :=
    hfin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _)
  have hw₁_child : isTree_tree3.IsChild root3 root3 w₁ :=
    (isTree_tree3.mem_childrenFinset_iff).mp hw₁_mem
  have hw₂_child : isTree_tree3.IsChild root3 root3 w₂ :=
    (isTree_tree3.mem_childrenFinset_iff).mp hw₂_mem
  have hpos₁ : 0 < boundaryProb (isTree_tree3.boundarySector root3 w₁) := by
    rw [boundaryProb_sector_ne_root hw₁_child.ne_root]
    positivity
  have hpos₂ : 0 < boundaryProb (isTree_tree3.boundarySector root3 w₂) := by
    rw [boundaryProb_sector_ne_root hw₂_child.ne_root]
    positivity
  have hne₁ : (isTree_tree3.boundarySector root3 w₁).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hpos₁
    simp only [measure_empty, lt_self_iff_false] at hpos₁
  have hne₂ : (isTree_tree3.boundarySector root3 w₂).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hpos₂
    simp only [measure_empty, lt_self_iff_false] at hpos₂
  obtain ⟨ξ₁, hξ₁⟩ := hne₁
  obtain ⟨ξ₂, hξ₂⟩ := hne₂
  have hdisj :=
    isTree_tree3.disjoint_boundarySector_of_not_isAncestor (o := root3) (u := w₁) (v := w₂)
    (fun h ↦ by
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₁_child).2
      have h2 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₂_child).2
      have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp h
      have hpos := isTree_tree3.connected.pos_dist_of_ne hw12
      rw [SimpleGraph.dist_self] at h1 h2
      omega)
    (fun h ↦ by
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₁_child).2
      have h2 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₂_child).2
      have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp h
      have hpos := isTree_tree3.connected.pos_dist_of_ne hw12.symm
      rw [SimpleGraph.dist_self] at h1 h2
      omega)
  exact ⟨⟨(ξ₁, ξ₂), fun h ↦
    Set.disjoint_left.mp hdisj hξ₁ ((show ξ₁ = ξ₂ from h) ▸ hξ₂)⟩⟩

/-- Extension of `lineOfRays` to `Boundary3 × Boundary3` (taking a default off-diagonal pair on the
zero-density diagonal). -/
noncomputable def lineOfRaysPair (p : Boundary3 × Boundary3) : Line3 := by
  classical
  exact if h : p.1 ≠ p.2 then lineOfRays ⟨p, h⟩
    else lineOfRays (Classical.choice nonempty_offDiagBoundary3)

theorem measurable_lineOfRaysPair : Measurable lineOfRaysPair := by
  classical
  have hdiag : MeasurableSet {p : Boundary3 × Boundary3 | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hsub : Measurable (fun p : OffDiagBoundary3 ↦ lineOfRays p) := measurable_lineOfRays
  refine Measurable.dite (hsub.comp measurable_id) measurable_const hdiag

/-- The boundary-pair density $d(\xi, \eta)^{-2} \mathbf{1}_{\xi \neq \eta}$ with respect to
$\mathbb{P} \otimes \mathbb{P}$ (vanishing automatically on the diagonal since $0^{-1} = 0$). -/
noncomputable def boundaryPairDensity (p : Boundary3 × Boundary3) : ℝ≥0∞ :=
  ENNReal.ofReal ((boundaryDist p.1 p.2)⁻¹ ^ 2)

theorem measurable_boundaryPairDensity : Measurable boundaryPairDensity :=
  ENNReal.measurable_ofReal.comp ((measurable_boundaryDist.inv).pow_const 2)

/-- The unnormalized Borel measure $\mu_0$ on $\mathbb{L}$ defined by
$\int_{\mathbb{L}} \varphi(\ell)\,\mathrm{d}\mu_0(\ell) =
\mathbb{E}[\varphi(\Lambda(X, Y)) / d(X, Y)^2]$ for independent uniform boundary rays $X, Y$. -/
noncomputable def unnormLineMeasure : Measure Line3 :=
  ((boundaryProb.prod boundaryProb).withDensity boundaryPairDensity).map lineOfRaysPair

theorem lintegral_unnormLineMeasure {f : Line3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ℓ, f ℓ ∂unnormLineMeasure =
      ∫⁻ p, f (lineOfRaysPair p) * boundaryPairDensity p ∂(boundaryProb.prod boundaryProb) := by
  rw [unnormLineMeasure, lintegral_map hf measurable_lineOfRaysPair]
  have hmul := lintegral_withDensity_eq_lintegral_mul (boundaryProb.prod boundaryProb)
    measurable_boundaryPairDensity (hf.comp measurable_lineOfRaysPair)
  refine hmul.trans (lintegral_congr fun p ↦ ?_)
  rw [Pi.mul_apply, mul_comm]
  rfl

end MeasureDefinitions

/-! ### 2. Cylinder Mass Formula `\eqref{eq:constructmu}` for $\mu_0$ -/

section ConstructMuFormula

private lemma unnormLineMeasure_linePassesBoth_nonDescendant {x y : Tree3}
    (hxy : ¬ isTree_tree3.IsAncestor root3 x y)
    (hyx : ¬ isTree_tree3.IsAncestor root3 y x) :
    unnormLineMeasure (linePassesBoth x y) =
      ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  classical
  have hxy_ne : x ≠ y := fun h ↦ hxy (h ▸ isTree_tree3.isAncestor_refl root3 y)
  have hmeas : MeasurableSet (linePassesBoth x y) :=
    (isClopen_linePassesBoth hxy_ne).isOpen.measurableSet
  rw [unnormLineMeasure, Measure.map_apply measurable_lineOfRaysPair hmeas,
    withDensity_apply _ (measurable_lineOfRaysPair hmeas)]
  let S₁ := isTree_tree3.boundarySector root3 x ×ˢ isTree_tree3.boundarySector root3 y
  let S₂ := isTree_tree3.boundarySector root3 y ×ˢ isTree_tree3.boundarySector root3 x
  have hS₁_meas : MeasurableSet S₁ :=
    (isTree_tree3.measurableSet_boundarySector root3 x).prod
      (isTree_tree3.measurableSet_boundarySector root3 y)
  have hS₂_meas : MeasurableSet S₂ :=
    (isTree_tree3.measurableSet_boundarySector root3 y).prod
      (isTree_tree3.measurableSet_boundarySector root3 x)
  have hdisj_sec := isTree_tree3.disjoint_boundarySector_of_not_isAncestor (o := root3) hxy hyx
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨ξ, η⟩ ⟨hξx, _⟩ ⟨hξy, _⟩
    exact Set.disjoint_left.mp hdisj_sec hξx hξy
  have h_eqOn_pre : Set.EqOn boundaryPairDensity
      ((S₁ ∪ S₂).indicator boundaryPairDensity)
      (lineOfRaysPair ⁻¹' linePassesBoth x y) := by
    intro p hp
    by_cases hne : p.1 ≠ p.2
    · have hp_sub : lineOfRays ⟨p, hne⟩ ∈ linePassesBoth x y := by
        simpa [lineOfRaysPair, hne] using hp
      have hmem : ⟨p, hne⟩ ∈ lineOfRays ⁻¹' linePassesBoth x y := hp_sub
      rw [preimage_linePassesBoth_nonDescendant hxy hyx] at hmem
      have hp_union : p ∈ S₁ ∪ S₂ := by
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      rw [Set.indicator_of_mem hp_union]
    · push Not at hne
      have hp_not_mem : p ∉ S₁ ∪ S₂ := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Set.disjoint_left.mp hdisj_sec h1 (hne ▸ h2)
        · exact Set.disjoint_left.mp hdisj_sec h2 (hne ▸ h1)
      rw [Set.indicator_of_notMem hp_not_mem]
      simp [boundaryPairDensity, boundaryDist_self, hne]
  have hsub_pre : ∀ p ∈ S₁ ∪ S₂, p ∈ lineOfRaysPair ⁻¹' linePassesBoth x y := by
    rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨hne, _⟩ := rayMeetDepth_nonDescendant hxy hyx h1 h2
      have hmem : ⟨p, hne⟩ ∈ lineOfRays ⁻¹' linePassesBoth x y := by
        rw [preimage_linePassesBoth_nonDescendant hxy hyx]
        exact Or.inl ⟨h1, h2⟩
      change lineOfRaysPair p ∈ linePassesBoth x y
      rw [lineOfRaysPair, dite_eq_left hne]
      exact hmem
    · obtain ⟨hne, _⟩ := rayMeetDepth_nonDescendant hyx hxy h1 h2
      have hmem : ⟨p, hne⟩ ∈ lineOfRays ⁻¹' linePassesBoth x y := by
        rw [preimage_linePassesBoth_nonDescendant hxy hyx]
        exact Or.inr ⟨h1, h2⟩
      change lineOfRaysPair p ∈ linePassesBoth x y
      rw [lineOfRaysPair, dite_eq_left hne]
      exact hmem
  have hint_eq : ∫⁻ p in lineOfRaysPair ⁻¹' linePassesBoth x y, boundaryPairDensity p
      ∂(boundaryProb.prod boundaryProb) =
      ∫⁻ p in S₁ ∪ S₂, boundaryPairDensity p ∂(boundaryProb.prod boundaryProb) := by
    refine (setLIntegral_congr_fun (measurable_lineOfRaysPair hmeas) h_eqOn_pre).trans ?_
    rw [setLIntegral_indicator (hS₁_meas.union hS₂_meas), Set.inter_eq_left.mpr hsub_pre]
  rw [hint_eq, lintegral_union hS₂_meas hdisj]
  have h_on_S₁ : Set.EqOn boundaryPairDensity
      (fun p ↦ ENNReal.ofReal ((boundaryDist p.1 p.2)⁻¹ ^ 2)) S₁ := fun _ _ ↦ rfl
  have h_on_S₂ : Set.EqOn boundaryPairDensity
      (fun p ↦ ENNReal.ofReal ((boundaryDist p.1 p.2)⁻¹ ^ 2)) S₂ := fun _ _ ↦ rfl
  rw [setLIntegral_congr_fun hS₁_meas h_on_S₁,
    setLIntegral_congr_fun hS₂_meas h_on_S₂,
    nonDescendant_sector_lintegral hxy hyx,
    nonDescendant_sector_lintegral hyx hxy,
    SimpleGraph.dist_comm (G := tree3) (u := y) (v := x),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma exists_unique_offPath_neighbor {u v w : Tree3}
    (huv : tree3.Adj u v) (huw : tree3.Adj u w) (hvw : v ≠ w) :
    ∃! z : Tree3, tree3.Adj u z ∧ z ≠ v ∧ z ≠ w := by
  have hcard : (tree3.neighborFinset u).card = 3 := isRegularOfDegree_tree3 u
  have hv_mem : v ∈ tree3.neighborFinset u := (tree3.mem_neighborFinset u v).mpr huv
  have hw_mem : w ∈ tree3.neighborFinset u := (tree3.mem_neighborFinset u w).mpr huw
  let S := (tree3.neighborFinset u).erase v
  have hS_card : S.card = 2 := by
    rw [Finset.card_erase_of_mem hv_mem, hcard]
  have hw_S : w ∈ S := Finset.mem_erase.mpr ⟨hvw.symm, hw_mem⟩
  let S' := S.erase w
  have hS'_card : S'.card = 1 := by
    rw [Finset.card_erase_of_mem hw_S, hS_card]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hS'_card
  refine ⟨z, ?_, ?_⟩
  · have hz_mem : z ∈ S' := hz_eq ▸ Finset.mem_singleton_self z
    simp only [S', S, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz_mem
    exact ⟨hz_mem.2.2, hz_mem.2.1, hz_mem.1⟩
  · rintro z' ⟨huz', hz'v, hz'w⟩
    have hz'_mem : z' ∈ S' := by
      simp only [S', S, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hz'w, hz'v, huz'⟩
    rw [hz_eq, Finset.mem_singleton] at hz'_mem
    exact hz'_mem

private lemma not_mem_lineVerts_third_neighbor {ℓ : Line3} {u v w z : Tree3}
    (hu : u ∈ lineVerts ℓ) (hv : v ∈ lineVerts ℓ) (hw : w ∈ lineVerts ℓ)
    (huv : tree3.Adj u v) (huw : tree3.Adj u w) (huz : tree3.Adj u z)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    z ∉ lineVerts ℓ := by
  intro hz
  obtain ⟨x, hx_geo, hrange⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  rw [hrange] at hu hv hw hz
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  obtain ⟨d, hd⟩ := hz
  have hdb : (a - b).natAbs = 1 := by
    rw [← hx_geo, ha, hb, tree3.dist_eq_one_iff_adj.mpr huv]
  have hdc : (a - c).natAbs = 1 := by
    rw [← hx_geo, ha, hc, tree3.dist_eq_one_iff_adj.mpr huw]
  have hdd : (a - d).natAbs = 1 := by
    rw [← hx_geo, ha, hd, tree3.dist_eq_one_iff_adj.mpr huz]
  have hbc : b ≠ c := fun h ↦ hvw (hb.symm.trans ((congrArg x h).trans hc))
  have hbd : b ≠ d := fun h ↦ hvz (hb.symm.trans ((congrArg x h).trans hd))
  have hcd : c ≠ d := fun h ↦ hwz (hc.symm.trans ((congrArg x h).trans hd))
  omega

private lemma exists_other_neighbor_in_lineVerts {ℓ : Line3} {u v : Tree3}
    (hu : u ∈ lineVerts ℓ) (hv : v ∈ lineVerts ℓ) (huv : tree3.Adj u v) :
    ∃ w : Tree3, tree3.Adj u w ∧ w ≠ v ∧ w ∈ lineVerts ℓ := by
  obtain ⟨x, hx_geo, hrange⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  rw [hrange] at hu hv ⊢
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, hb⟩ := hv
  have hdist1 : (a - b).natAbs = 1 := by
    rw [← hx_geo, hb, tree3.dist_eq_one_iff_adj.mpr huv]
  rcases (by omega : b = a + 1 ∨ b = a - 1) with rfl | rfl
  · refine ⟨x (a - 1), ?_, ?_, ⟨a - 1, rfl⟩⟩
    · rw [← tree3.dist_eq_one_iff_adj, hx_geo]
      omega
    · intro heq
      have h0 : tree3.dist (x (a - 1)) (x (a + 1)) = 0 := by
        rw [heq, hb, SimpleGraph.dist_self]
      rw [hx_geo] at h0
      omega
  · refine ⟨x (a + 1), ?_, ?_, ⟨a + 1, rfl⟩⟩
    · rw [← tree3.dist_eq_one_iff_adj, hx_geo]
      omega
    · intro heq
      have h0 : tree3.dist (x (a + 1)) (x (a - 1)) = 0 := by
        rw [heq, hb, SimpleGraph.dist_self]
      rw [hx_geo] at h0
      omega

private lemma walk_getVert_eq_support_getElem {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.support.length) :
    p.getVert i = p.support[i] := by
  induction p generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp at hi
  | cons h q ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private lemma uniquePath_root3_getVert_dist (y : Tree3) (n : ℕ)
    (hn_eq : tree3.dist root3 y = n) (k : ℕ) (hk : k ≤ n) :
    tree3.dist root3 ((isTree_tree3.uniquePath root3 y).getVert k) = k := by
  let p := isTree_tree3.uniquePath root3 y
  have hp_len : p.length = n := (isTree_tree3.uniquePath_length_eq_dist root3 y).trans hn_eq
  have hmem := p.getVert_mem_support k
  have hsum := (isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem).trans hn_eq
  have hlen_prefix : ∀ j ≤ n, tree3.dist root3 (p.getVert j) ≤ j := by
    intro j hj
    induction j with
    | zero => rw [p.getVert_zero, SimpleGraph.dist_self]
    | succ j ih =>
      have htri : tree3.dist root3 (p.getVert (j + 1)) ≤
          tree3.dist root3 (p.getVert j) + tree3.dist (p.getVert j) (p.getVert (j + 1)) :=
        isTree_tree3.connected.dist_triangle
      have hadj1 : tree3.dist (p.getVert j) (p.getVert (j + 1)) = 1 :=
        tree3.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have ih' := ih (by omega)
      omega
  have hlen_suffix : ∀ r ≤ n, tree3.dist (p.getVert (n - r)) y ≤ r := by
    intro r hr
    induction r with
    | zero =>
      have hend : p.getVert n = y := by rw [← hp_len]; exact p.getVert_length
      rw [Nat.sub_zero, hend, SimpleGraph.dist_self]
    | succ r ih =>
      have htri : tree3.dist (p.getVert (n - (r + 1))) y ≤
          tree3.dist (p.getVert (n - (r + 1))) (p.getVert (n - r)) +
            tree3.dist (p.getVert (n - r)) y :=
        isTree_tree3.connected.dist_triangle
      have hstep_idx : n - (r + 1) + 1 = n - r := by omega
      have hadj1 : tree3.dist (p.getVert (n - (r + 1))) (p.getVert (n - r)) = 1 := by
        rw [← hstep_idx]
        exact tree3.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have ih' := ih (by omega)
      omega
  have hle1 := hlen_prefix k hk
  have hle2 : tree3.dist (p.getVert k) y ≤ n - k := by
    simpa [Nat.sub_sub_self hk] using hlen_suffix (n - k) (Nat.sub_le n k)
  change tree3.dist root3 (p.getVert k) = k
  omega

private lemma geom_pow_two_sum (n m : ℕ) (hmn : m ≤ n) :
    (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) +
      (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) +
      ∑ k ∈ Finset.Icc 1 m, (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ)) =
    (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := by
  have hgeom : ∀ r : ℕ, r ≤ m →
      (2 : ℝ) ^ (-((n : ℕ) : ℝ)) +
        ∑ k ∈ Finset.Icc 1 r, (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-((n - r : ℕ) : ℝ)) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero, Nat.sub_zero]
    | succ r ih =>
      have hr_le : r ≤ m := by omega
      have hr1_not_mem : r + 1 ∉ Finset.Icc 1 r := by simp
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert hr1_not_mem, ← add_assoc, add_comm ((2 : ℝ) ^ _),
        add_assoc, ih hr_le]
      have hsub_eq : n - (r + 1) + 1 = n - r := by omega
      rw [hsub_eq, ← two_mul]
      conv_lhs =>
        enter [1]
        rw [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hcast : ((n - r : ℕ) : ℝ) = ((n - (r + 1) : ℕ) : ℝ) + 1 := by
        have : n - r = (n - (r + 1)) + 1 := by omega
        exact_mod_cast this
      linarith
  have htwo : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-((n : ℕ) : ℝ)) := by
    rw [← two_mul]
    conv_lhs =>
      enter [1]
      rw [← Real.rpow_one 2]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  calc
    (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) +
        (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.Icc 1 m, (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ))
      = (8 / 9 : ℝ) * ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) +
          ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum]
        ring
    _ = (8 / 9 : ℝ) * ((2 : ℝ) ^ (-((n : ℕ) : ℝ)) +
          ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ))) := by
        rw [htwo]
    _ = (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - m : ℕ) : ℝ)) := by
        rw [hgeom m le_rfl]

private lemma unnormLineMeasure_linePassesBoth_of_isAncestor_aux {x y : Tree3}
    (hxy : isTree_tree3.IsAncestor root3 x y) (hne : x ≠ y)
    (n m : ℕ) (hn_eq : tree3.dist root3 y = n) (hm_eq : tree3.dist root3 x = m) :
    unnormLineMeasure (linePassesBoth x y) =
      ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  have hmn : m < n := by
    rw [← hm_eq, ← hn_eq, ← vertexLength_root3, ← vertexLength_root3]
    exact isTree_tree3.vertexLength_lt_of_isAncestor_ne hxy hne
  let p := isTree_tree3.uniquePath root3 y
  have hp_len : p.length = n := (isTree_tree3.uniquePath_length_eq_dist root3 y).trans hn_eq
  have hz_dist : ∀ k ≤ n, tree3.dist root3 (p.getVert k) = k :=
    uniquePath_root3_getVert_dist y n hn_eq
  have hz_anc_y : ∀ k ≤ n, isTree_tree3.IsAncestor root3 (p.getVert k) y := by
    intro k hk
    rw [IsTree.isAncestor_def]
    exact p.getVert_mem_support k
  have hzm_eq : p.getVert m = x := by
    have hw_mem : x ∈ p.support := hxy
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hw_mem
    rw [← walk_getVert_eq_support_getElem p idx hidx] at hget
    have hd := hz_dist idx (by rw [Walk.length_support] at hidx; omega)
    rw [hget, hm_eq] at hd
    rw [hd, hget]
  have hzk_between : ∀ k ≤ n, p.getVert k ∈ (isTree_tree3.uniquePath root3 y).support :=
    fun k _ ↦ p.getVert_mem_support k
  have hzk_le_anc : ∀ j k : ℕ, j ≤ k → k ≤ n →
      isTree_tree3.IsAncestor root3 (p.getVert j) (p.getVert k) := by
    intro j k hjk hkn
    have hmem_j := p.getVert_mem_support j
    have hmem_k := p.getVert_mem_support k
    have hsum_j := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem_j
    have hsum_k := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem_k
    have hdist_jk : tree3.dist (p.getVert j) (p.getVert k) ≤ k - j := by
      have hlen_seg : ∀ r ≤ k - j, tree3.dist (p.getVert j) (p.getVert (j + r)) ≤ r := by
        intro r hr
        induction r with
        | zero => simp only [Nat.add_zero, SimpleGraph.dist_self, le_refl]
        | succ r ih =>
          have htri : tree3.dist (p.getVert j) (p.getVert (j + (r + 1))) ≤
              tree3.dist (p.getVert j) (p.getVert (j + r)) +
                tree3.dist (p.getVert (j + r)) (p.getVert (j + (r + 1))) :=
            isTree_tree3.connected.dist_triangle
          have hadj1 : tree3.dist (p.getVert (j + r)) (p.getVert (j + (r + 1))) = 1 :=
            tree3.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
          have ih' := ih (by omega)
          omega
      simpa [Nat.add_sub_of_le hjk] using hlen_seg (k - j) le_rfl
    rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq, hz_dist j (by omega), hz_dist k hkn]
    rw [hz_dist j (by omega)] at hsum_j
    rw [hz_dist k hkn] at hsum_k
    have htri : tree3.dist (p.getVert j) y ≤
        tree3.dist (p.getVert j) (p.getVert k) + tree3.dist (p.getVert k) y :=
      isTree_tree3.connected.dist_triangle
    omega
  have hzk_on_xy : ∀ k : ℕ, m ≤ k → k ≤ n →
      p.getVert k ∈ (isTree_tree3.uniquePath x y).support := by
    intro k hmk hkn
    rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq, ← hzm_eq]
    have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hzk_le_anc m k hmk hkn)
    have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y k hkn)
    have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y m hmn.le)
    omega
  have hp_getVert_dist : ∀ {w : Tree3}, isTree_tree3.IsAncestor root3 w y →
      p.getVert (tree3.dist root3 w) = w := by
    intro w hw
    have hw_mem : w ∈ p.support := hw
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hw_mem
    rw [← walk_getVert_eq_support_getElem p idx hidx] at hget
    have hd := hz_dist idx (by rw [Walk.length_support] at hidx; omega)
    rw [hget] at hd
    rw [hd, hget]
  have huniq_anc : ∀ {u v : Tree3},
      isTree_tree3.IsAncestor root3 u y → isTree_tree3.IsAncestor root3 v y →
      tree3.dist root3 u = tree3.dist root3 v → u = v := by
    intro u v hu hv hduv
    rw [← hp_getVert_dist hu, ← hp_getVert_dist hv, hduv]
  let z1 := p.getVert 1
  have hz1_adj : tree3.Adj root3 z1 := by
    have h := p.adj_getVert_succ (by omega : 0 < p.length)
    rw [p.getVert_zero] at h
    exact h
  have hz1_child : isTree_tree3.IsChild root3 root3 z1 :=
    isTree_tree3.isChild_iff_adj_and_dist_eq.mpr
      ⟨hz1_adj, by rw [tree3.dist_eq_one_iff_adj.mpr hz1_adj, SimpleGraph.dist_self]⟩
  let R₀ := (isTree_tree3.childrenFinset root3 root3).erase z1
  have hR₀_card : R₀.card = 2 := by
    rw [Finset.card_erase_of_mem ((isTree_tree3.mem_childrenFinset_iff).mpr hz1_child),
      card_childrenFinset_root3]
  have hadj_prev_k : ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      tree3.Adj (p.getVert k) (p.getVert (k - 1)) := by
    intro k hk1 hkm
    simpa [Nat.sub_add_cancel hk1] using
      (p.adj_getVert_succ (by omega : k - 1 < p.length)).symm
  have hadj_next_k : ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      tree3.Adj (p.getVert k) (p.getVert (k + 1)) := fun k _ hkm ↦
    p.adj_getVert_succ (by omega : k < p.length)
  have hprev_ne_next_k : ∀ (k : ℕ), 1 ≤ k → k ≤ m →
      p.getVert (k - 1) ≠ p.getVert (k + 1) := by
    intro k hk1 hkm h
    have h1 := hz_dist (k - 1) (by omega)
    have h2 := hz_dist (k + 1) (by omega)
    rw [h] at h1
    omega
  let offVert (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) : Tree3 :=
    (exists_unique_offPath_neighbor
      (hadj_prev_k k hk1 hkm) (hadj_next_k k hk1 hkm) (hprev_ne_next_k k hk1 hkm)).choose
  have hoffVert_spec (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      tree3.Adj (p.getVert k) (offVert k hk1 hkm) ∧
        offVert k hk1 hkm ≠ p.getVert (k - 1) ∧
        offVert k hk1 hkm ≠ p.getVert (k + 1) :=
    (exists_unique_offPath_neighbor
      (hadj_prev_k k hk1 hkm) (hadj_next_k k hk1 hkm) (hprev_ne_next_k k hk1 hkm)).choose_spec.1
  have hoffVert_uniq (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) {w : Tree3}
      (hadj : tree3.Adj (p.getVert k) w)
      (hne1 : w ≠ p.getVert (k - 1)) (hne2 : w ≠ p.getVert (k + 1)) :
      w = offVert k hk1 hkm :=
    (exists_unique_offPath_neighbor
      (hadj_prev_k k hk1 hkm) (hadj_next_k k hk1 hkm) (hprev_ne_next_k k hk1 hkm)).choose_spec.2
      w ⟨hadj, hne1, hne2⟩
  have hoffVert_child (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      isTree_tree3.IsChild root3 (p.getVert k) (offVert k hk1 hkm) := by
    obtain ⟨hadj, hne_prev, _⟩ := hoffVert_spec k hk1 hkm
    have hd_k := hz_dist k (by omega)
    rcases hadj.diff_dist_adj (u := root3) with heq | hplus | hminus
    · exfalso
      have hmem := isTree_tree3.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (isTree_tree3.uniquePath_isPath root3 (p.getVert k))
        (isTree_tree3.uniquePath_isPath root3 (offVert k hk1 hkm))
        hadj
      by_cases hanc : isTree_tree3.IsAncestor root3 (p.getVert k) (offVert k hk1 hkm)
      · have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc
        rw [tree3.dist_eq_one_iff_adj.mpr hadj] at hadd
        omega
      · have hmem' := hmem hanc
        have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hmem'
        rw [tree3.dist_eq_one_iff_adj.mpr hadj.symm] at hadd
        omega
    · exact isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by omega⟩
    · exfalso
      have hchild_prev : isTree_tree3.IsChild root3 (p.getVert (k - 1)) (p.getVert k) := by
        refine isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨(hadj_prev_k k hk1 hkm).symm, ?_⟩
        rw [hz_dist (k - 1) (by omega)]
        omega
      have hchild_off : isTree_tree3.IsChild root3 (offVert k hk1 hkm) (p.getVert k) :=
        isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨hadj.symm, by omega⟩
      exact hne_prev (hchild_off.unique_parent hchild_prev)
  have hoffVert_nonDesc (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      ¬ isTree_tree3.IsAncestor root3 (offVert k hk1 hkm) y ∧
        ¬ isTree_tree3.IsAncestor root3 y (offVert k hk1 hkm) := by
    have hc := hoffVert_child k hk1 hkm
    have hd_off : tree3.dist root3 (offVert k hk1 hkm) = k + 1 := by
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hc).2
      rw [hz_dist k (by omega)] at h1
      exact h1
    refine ⟨fun hanc ↦ ?_, fun hanc ↦ ?_⟩
    · have heq := huniq_anc hanc (hz_anc_y (k + 1) (by omega))
        (by rw [hd_off, hz_dist (k + 1) (by omega)])
      exact (hoffVert_spec k hk1 hkm).2.2 heq
    · have hlt : tree3.dist root3 y < tree3.dist root3 (offVert k hk1 hkm) := by
        rw [← vertexLength_root3, ← vertexLength_root3]
        exact isTree_tree3.vertexLength_lt_of_isAncestor_ne hanc
          (fun h ↦ by
            rw [← h, hn_eq] at hd_off
            have hy_end : p.getVert (k + 1) = y := by
              have hlen : p.length = k + 1 := hp_len.trans hd_off
              rw [← hlen]
              exact p.getVert_length
            exact (hoffVert_spec k hk1 hkm).2.2 (h.symm.trans hy_end.symm))
      omega
  have hoffVert_dist (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      tree3.dist (offVert k hk1 hkm) y = n - k + 1 := by
    have hc := hoffVert_child k hk1 hkm
    have hd_off : tree3.dist root3 (offVert k hk1 hkm) = k + 1 := by
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hc).2
      rw [hz_dist k (by omega)] at h1
      exact h1
    have hanc_zk : isTree_tree3.IsAncestor root3 (p.getVert k) (offVert k hk1 hkm) :=
      hc.isAncestor
    have hsum1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc_zk
    have hsum2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y k (by omega))
    have hmem_zk : p.getVert k ∈ (isTree_tree3.uniquePath (offVert k hk1 hkm) y).support := by
      let q₁ := (isTree_tree3.uniquePath (p.getVert k) (offVert k hk1 hkm)).reverse
      let q₂ := isTree_tree3.uniquePath (p.getVert k) y
      have hnodup : (q₁.append q₂).support.Nodup := by
        rw [Walk.support_append, List.nodup_append]
        refine ⟨(isTree_tree3.uniquePath_isPath _ _).reverse.support_nodup,
          (isTree_tree3.uniquePath_isPath _ _).support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at ha
        have hb' : b ∈ q₂.support := List.mem_of_mem_tail hb
        have ha' : a ∈ q₂.support := hab ▸ hb'
        have ha_anc_off : isTree_tree3.IsAncestor (p.getVert k) a (offVert k hk1 hkm) := ha
        have ha_anc_y : isTree_tree3.IsAncestor (p.getVert k) a y := ha'
        have ha_ne : a ≠ p.getVert k := by
          intro heq
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hb
          rw [List.getElem_tail] at hget
          have h0 : q₂.support[0]'(List.length_pos_of_ne_nil (Walk.support_ne_nil q₂)) =
              p.getVert k := by
            rw [← List.head_eq_getElem_zero]
            exact Walk.head_support q₂
          have hinj := (isTree_tree3.uniquePath_isPath _ _).support_nodup.getElem_inj_iff.mp
            (h0.trans (heq.symm.trans (hab.trans hget.symm)))
          omega
        have hadj_off : tree3.Adj (p.getVert k) (offVert k hk1 hkm) :=
          (hoffVert_spec k hk1 hkm).1
        have ha_eq1 : a = offVert k hk1 hkm := by
          have hs := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp ha_anc_off
          rw [tree3.dist_eq_one_iff_adj.mpr hadj_off] at hs
          have hpos := isTree_tree3.connected.pos_dist_of_ne ha_ne.symm
          exact isTree_tree3.connected.dist_eq_zero_iff.mp (by omega)
        have ha_eq2 : a = p.getVert (k + 1) := by
          have ha_root : isTree_tree3.IsAncestor root3 a y := by
            rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq]
            have h_rk := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y k (by omega))
            have h_ka := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp ha_anc_y
            have htri1 : tree3.dist root3 y ≤ tree3.dist root3 a + tree3.dist a y :=
              isTree_tree3.connected.dist_triangle
            have htri2 : tree3.dist root3 a ≤ tree3.dist root3 (p.getVert k) +
                tree3.dist (p.getVert k) a :=
              isTree_tree3.connected.dist_triangle
            rw [hz_dist k (by omega), hn_eq] at h_rk
            rw [hz_dist k (by omega)] at htri2
            rw [hn_eq] at htri1
            omega
          have hd_a : tree3.dist root3 a = k + 1 := by
            rw [ha_eq1]
            exact hd_off
          have hk1n : k + 1 ≤ n := lt_of_le_of_lt hkm hmn
          exact huniq_anc ha_root (hz_anc_y (k + 1) hk1n)
            (by rw [hd_a, hz_dist (k + 1) hk1n])
        exact (hoffVert_spec k hk1 hkm).2.2 (ha_eq1.symm.trans ha_eq2)
      rw [← isTree_tree3.uniquePath_eq_of_isPath (Walk.IsPath.mk' hnodup),
        Walk.support_append, List.mem_append]
      exact Or.inl q₁.end_mem_support
    have hsum3 := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem_zk
    rw [SimpleGraph.dist_comm (G := tree3) (u := offVert k hk1 hkm)] at hsum3
    rw [hz_dist k (by omega), hd_off] at hsum1
    rw [hz_dist k (by omega), hn_eq] at hsum2
    rw [tree3.dist_eq_one_iff_adj.mpr (hoffVert_spec k hk1 hkm).1] at hsum3
    omega
  have hoffVert_zk_on_path : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
      p.getVert k ∈ (isTree_tree3.uniquePath (offVert k hk1 hkm) y).support := by
    intro k hk1 hkm
    have hd_off := hoffVert_dist k hk1 hkm
    have hsum2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y k (by omega))
    rw [hz_dist k (by omega), hn_eq] at hsum2
    rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq,
      SimpleGraph.dist_comm (G := tree3) (u := offVert k hk1 hkm),
      tree3.dist_eq_one_iff_adj.mpr (hoffVert_spec k hk1 hkm).1]
    omega
  have hR₀_props : ∀ w ∈ R₀,
      ¬ isTree_tree3.IsAncestor root3 w y ∧ ¬ isTree_tree3.IsAncestor root3 y w ∧
        tree3.dist w y = n + 1 ∧
        root3 ∈ (isTree_tree3.uniquePath w y).support := by
    intro w hw
    simp only [R₀, Finset.mem_erase, isTree_tree3.mem_childrenFinset_iff] at hw
    obtain ⟨hw_ne, hw_child⟩ := hw
    have hw_adj := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw_child).1
    have hw_d : tree3.dist root3 w = 1 := by
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw_child).2
      rw [SimpleGraph.dist_self] at h1
      exact h1
    have hnot1 : ¬ isTree_tree3.IsAncestor root3 w y := fun hanc ↦
      hw_ne (huniq_anc hanc (hz_anc_y 1 (by omega)) (by rw [hw_d, hz_dist 1 (by omega)]))
    have hnot2 : ¬ isTree_tree3.IsAncestor root3 y w := by
      intro hanc
      have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc
      rw [hw_d, hn_eq] at hadd
      have hne_yw : y ≠ w := by
        intro h
        subst h
        rw [hn_eq] at hw_d
        have hy_end : p.getVert n = y := by rw [← hp_len]; exact p.getVert_length
        rw [hw_d] at hy_end
        exact hw_ne hy_end.symm
      have hpos_yw : 0 < tree3.dist y w := isTree_tree3.connected.pos_dist_of_ne hne_yw
      omega
    have hd_yr : tree3.dist y root3 = n :=
      (SimpleGraph.dist_comm (G := tree3) (u := y) (v := root3)).trans hn_eq
    have hmem_r : root3 ∈ (isTree_tree3.uniquePath w y).support := by
      rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
      rcases hw_adj.diff_dist_adj (u := y) with heq | hplus | hminus
      · exfalso
        rw [hd_yr] at heq
        have hmem := isTree_tree3.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (isTree_tree3.uniquePath_isPath y root3) (isTree_tree3.uniquePath_isPath y w) hw_adj
        by_cases hanc_yr : isTree_tree3.IsAncestor y root3 w
        · have ha := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hanc_yr
          rw [tree3.dist_eq_one_iff_adj.mpr hw_adj, hd_yr] at ha
          omega
        · have ha := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hmem hanc_yr)
          rw [tree3.dist_eq_one_iff_adj.mpr hw_adj.symm, hd_yr] at ha
          omega
      · rw [hd_yr] at hplus
        rw [SimpleGraph.dist_comm (G := tree3) (u := w) (v := root3), hw_d,
          SimpleGraph.dist_comm (G := tree3) (u := root3) (v := y),
          SimpleGraph.dist_comm (G := tree3) (u := w) (v := y), hd_yr]
        omega
      · exfalso
        rw [hd_yr] at hminus
        have hanc_wy : isTree_tree3.IsAncestor root3 w y := by
          rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq, hw_d,
            SimpleGraph.dist_comm (G := tree3) (u := w) (v := y),
            SimpleGraph.dist_comm (G := tree3) (u := root3) (v := y), hd_yr]
          omega
        exact hnot1 hanc_wy
    have hs := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem_r
    rw [SimpleGraph.dist_comm (G := tree3) (u := w) (v := root3), hw_d, hn_eq] at hs
    exact ⟨hnot1, hnot2, by omega, hmem_r⟩
  let KFin := {k : ℕ // k ∈ Finset.Icc 1 m}
  have hkfin_bounds : ∀ k : KFin, 1 ≤ k.1 ∧ k.1 ≤ m := fun k ↦ Finset.mem_Icc.mp k.2
  let S_off : Finset Tree3 :=
    R₀ ∪ Finset.image (fun k : KFin ↦ offVert k.1 (hkfin_bounds k).1 (hkfin_bounds k).2)
      (Finset.Icc 1 m).attach
  have hS_off_props : ∀ w ∈ S_off,
      ¬ isTree_tree3.IsAncestor root3 w y ∧ ¬ isTree_tree3.IsAncestor root3 y w := by
    intro w hw
    simp only [S_off, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with hwR | ⟨k, _, rfl⟩
    · exact ⟨(hR₀_props w hwR).1, (hR₀_props w hwR).2.1⟩
    · exact hoffVert_nonDesc k.1 (hkfin_bounds k).1 (hkfin_bounds k).2
  have hpartition : linePassesBoth x y = ⋃ w ∈ S_off, linePassesBoth w y := by
    classical
    ext ℓ
    simp only [Set.mem_iUnion, mem_linePassesBoth_iff]
    constructor
    · rintro ⟨hxℓ, hyℓ⟩
      have hseg_ℓ : ∀ k : ℕ, m ≤ k → k ≤ n → p.getVert k ∈ lineVerts ℓ :=
        fun k hmk hkn ↦ mem_lineVerts_of_mem_uniquePath hxℓ hyℓ (hzk_on_xy k hmk hkn)
      let S_idx := (Finset.range (m + 1)).filter (fun k ↦ p.getVert k ∈ lineVerts ℓ)
      have hm_S : m ∈ S_idx := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), show p.getVert m ∈ lineVerts ℓ by rw [hzm_eq]; exact hxℓ⟩
      obtain ⟨r, hr_mem, hr_min⟩ : ∃ r ∈ S_idx, ∀ s ∈ S_idx, r ≤ s :=
        ⟨S_idx.min' ⟨m, hm_S⟩, Finset.min'_mem _ _, fun s hs ↦ Finset.min'_le _ _ hs⟩
      have hr_le_m : r ≤ m :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
      have hr_ℓ : p.getVert r ∈ lineVerts ℓ := (Finset.mem_filter.mp hr_mem).2
      have hr1_ℓ : p.getVert (r + 1) ∈ lineVerts ℓ := by
        by_cases hrm : r < m
        · have hmem_r1 : p.getVert (r + 1) ∈
              (isTree_tree3.uniquePath (p.getVert r) y).support := by
            rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
            have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
              (hzk_le_anc r (r + 1) (by omega) (by omega))
            have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y (r + 1) (by omega))
            have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y r (by omega))
            omega
          exact mem_lineVerts_of_mem_uniquePath hr_ℓ hyℓ hmem_r1
        · have hreq : r = m := by omega
          rw [hreq]
          exact hseg_ℓ (m + 1) (by omega) (by omega)
      by_cases hr0 : r = 0
      · have hroot_ℓ : root3 ∈ lineVerts ℓ := by
          rw [← p.getVert_zero, ← hr0]
          exact hr_ℓ
        have hz1_ℓ : z1 ∈ lineVerts ℓ := by
          have h := hr1_ℓ
          rw [hr0, zero_add] at h
          exact h
        obtain ⟨w, hroot_w, hw_ne_z1, hw_ℓ⟩ :=
          exists_other_neighbor_in_lineVerts hroot_ℓ hz1_ℓ hz1_adj
        have hw_child : isTree_tree3.IsChild root3 root3 w :=
          isTree_tree3.isChild_iff_adj_and_dist_eq.mpr
            ⟨hroot_w, by rw [tree3.dist_eq_one_iff_adj.mpr hroot_w, SimpleGraph.dist_self]⟩
        have hw_S : w ∈ S_off := by
          apply Finset.mem_union_left
          exact Finset.mem_erase.mpr
            ⟨hw_ne_z1, (isTree_tree3.mem_childrenFinset_iff).mpr hw_child⟩
        exact ⟨w, hw_S, hw_ℓ, hyℓ⟩
      · have hr1_pos : 1 ≤ r := by omega
        have hr_prev_not_ℓ : p.getVert (r - 1) ∉ lineVerts ℓ := by
          intro hprev
          have hprev_S : r - 1 ∈ S_idx :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev⟩
          have hle := hr_min (r - 1) hprev_S
          omega
        obtain ⟨w, hr_w, hw_ne_r1, hw_ℓ⟩ :=
          exists_other_neighbor_in_lineVerts hr_ℓ hr1_ℓ (hadj_next_k r hr1_pos hr_le_m)
        have hw_ne_prev : w ≠ p.getVert (r - 1) := fun h ↦ hr_prev_not_ℓ (h ▸ hw_ℓ)
        have hw_eq := hoffVert_uniq r hr1_pos hr_le_m hr_w hw_ne_prev hw_ne_r1
        have hw_S : w ∈ S_off := by
          apply Finset.mem_union_right
          rw [hw_eq]
          exact Finset.mem_image.mpr
            ⟨⟨r, Finset.mem_Icc.mpr ⟨hr1_pos, hr_le_m⟩⟩, Finset.mem_attach _ _, rfl⟩
        exact ⟨w, hw_S, hw_ℓ, hyℓ⟩
    · rintro ⟨w, hwS, hwℓ, hyℓ⟩
      refine ⟨?_, hyℓ⟩
      simp only [S_off, Finset.mem_union, Finset.mem_image] at hwS
      rcases hwS with hwR | ⟨k, _, rfl⟩
      · have hroot_ℓ : root3 ∈ lineVerts ℓ :=
          mem_lineVerts_of_mem_uniquePath hwℓ hyℓ (hR₀_props w hwR).2.2.2
        exact mem_lineVerts_of_mem_uniquePath hroot_ℓ hyℓ hxy
      · have hzk_ℓ : p.getVert k.1 ∈ lineVerts ℓ :=
          mem_lineVerts_of_mem_uniquePath hwℓ hyℓ
            (hoffVert_zk_on_path k.1 (hkfin_bounds k).1 (hkfin_bounds k).2)
        have hk1m : k.1 ≤ m := (hkfin_bounds k).2
        have hx_on_ky : x ∈ (isTree_tree3.uniquePath (p.getVert k.1) y).support := by
          rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq, ← hzm_eq]
          have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
            (hzk_le_anc k.1 m hk1m (by omega))
          have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y m (by omega))
          have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
            (hz_anc_y k.1 (by omega))
          rw [hn_eq] at h2 h3
          omega
        exact mem_lineVerts_of_mem_uniquePath hzk_ℓ hyℓ hx_on_ky
  have hpairwise : (S_off : Set Tree3).PairwiseDisjoint (fun w ↦ linePassesBoth w y) := by
    intro w₁ hw₁ w₂ hw₂ hne_w
    change Disjoint (linePassesBoth w₁ y) (linePassesBoth w₂ y)
    rw [Set.disjoint_left]
    rintro ℓ ⟨hw₁_ℓ, hyℓ⟩ ⟨hw₂_ℓ, _⟩
    simp only [S_off, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hw₁ hw₂
    have hzk_in_ℓ : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
        offVert k hk1 hkm ∈ lineVerts ℓ →
        ∀ j : ℕ, k ≤ j → j ≤ n → p.getVert j ∈ lineVerts ℓ := by
      intro k hk1 hkm hoff_ℓ j hkj hjn
      have hzk_ℓ := mem_lineVerts_of_mem_uniquePath hoff_ℓ hyℓ (hoffVert_zk_on_path k hk1 hkm)
      have hmem_j : p.getVert j ∈ (isTree_tree3.uniquePath (p.getVert k) y).support := by
        rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
        have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hzk_le_anc k j hkj hjn)
        have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y j hjn)
        have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp (hz_anc_y k (by omega))
        omega
      exact mem_lineVerts_of_mem_uniquePath hzk_ℓ hyℓ hmem_j
    have hR₀_in_ℓ : ∀ w ∈ R₀, w ∈ lineVerts ℓ →
        ∀ j : ℕ, j ≤ n → p.getVert j ∈ lineVerts ℓ := by
      intro w hwR hw_ℓ j hjn
      have hroot_ℓ := mem_lineVerts_of_mem_uniquePath hw_ℓ hyℓ (hR₀_props w hwR).2.2.2
      exact mem_lineVerts_of_mem_uniquePath hroot_ℓ hyℓ (hzk_between j hjn)
    rcases hw₁ with hw₁R | ⟨k₁, _, hk₁_eq⟩ <;>
      rcases hw₂ with hw₂R | ⟨k₂, _, hk₂_eq⟩
    · have hw₁_mem : w₁ ∈ R₀ := hw₁R
      simp only [R₀, Finset.mem_erase, isTree_tree3.mem_childrenFinset_iff] at hw₁R hw₂R
      have hroot_ℓ := hR₀_in_ℓ w₁ hw₁_mem hw₁_ℓ 0 (by omega)
      rw [p.getVert_zero] at hroot_ℓ
      have hz1_ℓ : z1 ∈ lineVerts ℓ := hR₀_in_ℓ w₁ hw₁_mem hw₁_ℓ 1 (by omega)
      exact not_mem_lineVerts_third_neighbor hroot_ℓ hw₁_ℓ hz1_ℓ
        (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₁R.2).1 hz1_adj
        (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hw₂R.2).1
        hw₁R.1 hne_w hw₂R.1.symm hw₂_ℓ
    · subst hk₂_eq
      obtain ⟨hk₂1, hk₂m⟩ := hkfin_bounds k₂
      have hzk₂_ℓ := hR₀_in_ℓ w₁ hw₁R hw₁_ℓ k₂.1 (by omega)
      have hzk₂_prev := hR₀_in_ℓ w₁ hw₁R hw₁_ℓ (k₂.1 - 1) (by omega)
      have hzk₂_next := hR₀_in_ℓ w₁ hw₁R hw₁_ℓ (k₂.1 + 1) (by omega)
      obtain ⟨hadj_off, hne_prev, hne_next⟩ := hoffVert_spec k₂.1 hk₂1 hk₂m
      have hadj_prev := hadj_prev_k k₂.1 hk₂1 hk₂m
      have hadj_next := hadj_next_k k₂.1 hk₂1 hk₂m
      have hprev_ne_next := hprev_ne_next_k k₂.1 hk₂1 hk₂m
      exact not_mem_lineVerts_third_neighbor hzk₂_ℓ hzk₂_prev hzk₂_next
        hadj_prev hadj_next hadj_off hprev_ne_next hne_prev.symm hne_next.symm hw₂_ℓ
    · subst hk₁_eq
      obtain ⟨hk₁1, hk₁m⟩ := hkfin_bounds k₁
      have hzk₁_ℓ := hR₀_in_ℓ w₂ hw₂R hw₂_ℓ k₁.1 (by omega)
      have hzk₁_prev := hR₀_in_ℓ w₂ hw₂R hw₂_ℓ (k₁.1 - 1) (by omega)
      have hzk₁_next := hR₀_in_ℓ w₂ hw₂R hw₂_ℓ (k₁.1 + 1) (by omega)
      obtain ⟨hadj_off, hne_prev, hne_next⟩ := hoffVert_spec k₁.1 hk₁1 hk₁m
      have hadj_prev := hadj_prev_k k₁.1 hk₁1 hk₁m
      have hadj_next := hadj_next_k k₁.1 hk₁1 hk₁m
      have hprev_ne_next := hprev_ne_next_k k₁.1 hk₁1 hk₁m
      exact not_mem_lineVerts_third_neighbor hzk₁_ℓ hzk₁_prev hzk₁_next
        hadj_prev hadj_next hadj_off hprev_ne_next hne_prev.symm hne_next.symm hw₁_ℓ
    · subst hk₁_eq
      subst hk₂_eq
      have h_off_lt : ∀ (a b : KFin), a.1 < b.1 →
          offVert a.1 (hkfin_bounds a).1 (hkfin_bounds a).2 ∈ lineVerts ℓ →
          offVert b.1 (hkfin_bounds b).1 (hkfin_bounds b).2 ∈ lineVerts ℓ → False := by
        intro a b hab ha_ℓ hb_ℓ
        obtain ⟨ha1, ham⟩ := hkfin_bounds a
        obtain ⟨hb1, hbm⟩ := hkfin_bounds b
        have hzkb_ℓ := hzk_in_ℓ a.1 ha1 ham ha_ℓ b.1 hab.le (by omega)
        have hzkb_prev := hzk_in_ℓ a.1 ha1 ham ha_ℓ (b.1 - 1) (by omega) (by omega)
        have hzkb_next := hzk_in_ℓ a.1 ha1 ham ha_ℓ (b.1 + 1) (by omega) (by omega)
        obtain ⟨hadj_off, hne_prev, hne_next⟩ := hoffVert_spec b.1 hb1 hbm
        have hadj_prev := hadj_prev_k b.1 hb1 hbm
        have hadj_next := hadj_next_k b.1 hb1 hbm
        have hprev_ne_next := hprev_ne_next_k b.1 hb1 hbm
        exact not_mem_lineVerts_third_neighbor hzkb_ℓ hzkb_prev hzkb_next
          hadj_prev hadj_next hadj_off hprev_ne_next hne_prev.symm hne_next.symm hb_ℓ
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
      · exact h_off_lt k₁ k₂ hlt hw₁_ℓ hw₂_ℓ
      · have : k₁ = k₂ := Subtype.ext heq
        subst this
        exact hne_w rfl
      · exact h_off_lt k₂ k₁ hgt hw₂_ℓ hw₁_ℓ
  have hmeas_S : ∀ w ∈ S_off, MeasurableSet (linePassesBoth w y) := by
    intro w hw
    have hw_ne_y : w ≠ y := fun h ↦ (hS_off_props w hw).1 (h ▸ isTree_tree3.isAncestor_refl root3 y)
    exact (isClopen_linePassesBoth hw_ne_y).isOpen.measurableSet
  rw [hpartition, measure_biUnion_finset hpairwise hmeas_S]
  have hoff_inj : Function.Injective
      (fun k : KFin ↦ offVert k.1 (hkfin_bounds k).1 (hkfin_bounds k).2) := by
    intro k₁ k₂ heq
    dsimp only at heq
    obtain ⟨hk₁1, hk₁m⟩ := hkfin_bounds k₁
    obtain ⟨hk₂1, hk₂m⟩ := hkfin_bounds k₂
    have hd1 : tree3.dist root3 (offVert k₁.1 hk₁1 hk₁m) = k₁.1 + 1 := by
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp (hoffVert_child k₁.1 hk₁1 hk₁m)).2
      rw [hz_dist k₁.1 (by omega)] at h1
      exact h1
    have hd2 : tree3.dist root3 (offVert k₂.1 hk₂1 hk₂m) = k₂.1 + 1 := by
      have h2 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp (hoffVert_child k₂.1 hk₂1 hk₂m)).2
      rw [hz_dist k₂.1 (by omega)] at h2
      exact h2
    rw [heq] at hd1
    ext
    omega
  have hdisj_R_off : Disjoint R₀
      (Finset.image (fun k : KFin ↦ offVert k.1 (hkfin_bounds k).1 (hkfin_bounds k).2)
        (Finset.Icc 1 m).attach) := by
    rw [Finset.disjoint_left]
    intro w hwR hwI
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hwI
    obtain ⟨hk1, hkm⟩ := hkfin_bounds k
    have hd1 : tree3.dist root3 w = 1 := by
      simp only [R₀, Finset.mem_erase, isTree_tree3.mem_childrenFinset_iff] at hwR
      have h1 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp hwR.2).2
      rw [SimpleGraph.dist_self] at h1
      exact h1
    have hd2 : tree3.dist root3 (offVert k.1 hk1 hkm) = k.1 + 1 := by
      have h2 := (isTree_tree3.isChild_iff_adj_and_dist_eq.mp (hoffVert_child k.1 hk1 hkm)).2
      rw [hz_dist k.1 (by omega)] at h2
      exact h2
    rw [← hk_eq] at hd1
    omega
  dsimp only [S_off]
  rw [Finset.sum_union hdisj_R_off, Finset.sum_image (fun a _ b _ h ↦ hoff_inj h)]
  have hsum_R₀ : ∑ w ∈ R₀, unnormLineMeasure (linePassesBoth w y) =
      ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) +
        ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) := by
    obtain ⟨w₁, w₂, hw12, hR_eq⟩ := Finset.card_eq_two.mp hR₀_card
    rw [hR_eq, Finset.sum_pair hw12]
    have hw₁_mem : w₁ ∈ R₀ := hR_eq ▸ Finset.mem_insert_self w₁ {w₂}
    have hw₂_mem : w₂ ∈ R₀ := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
    rw [unnormLineMeasure_linePassesBoth_nonDescendant
        (hR₀_props w₁ hw₁_mem).1 (hR₀_props w₁ hw₁_mem).2.1,
      unnormLineMeasure_linePassesBoth_nonDescendant
        (hR₀_props w₂ hw₂_mem).1 (hR₀_props w₂ hw₂_mem).2.1,
      (hR₀_props w₁ hw₁_mem).2.2.1, (hR₀_props w₂ hw₂_mem).2.2.1]
  have hsum_K :
      ∑ k ∈ (Finset.Icc 1 m).attach,
          unnormLineMeasure (linePassesBoth (offVert k.1 (hkfin_bounds k).1 (hkfin_bounds k).2) y) =
        ∑ k ∈ Finset.Icc 1 m,
          ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k _ ↦ k.2)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩)
      (fun k _ ↦ ?_)
    obtain ⟨hk1, hkm⟩ := hkfin_bounds k
    obtain ⟨hn1, hn2⟩ := hoffVert_nonDesc k.1 hk1 hkm
    rw [unnormLineMeasure_linePassesBoth_nonDescendant hn1 hn2, hoffVert_dist k.1 hk1 hkm]
  rw [hsum_R₀, hsum_K]
  have hdist_xy : tree3.dist x y = n - m := by
    have hsum := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hxy
    omega
  rw [hdist_xy]
  have hterm_nonneg :
      ∀ k : ℕ, 0 ≤ (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ)) :=
    fun k ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have h0_nonneg :
      0 ≤ (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have hsum_real :
      (∑ k ∈ Finset.Icc 1 m,
          ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ)))) =
        ENNReal.ofReal (∑ k ∈ Finset.Icc 1 m,
          (8 / 9 : ℝ) * (2 : ℝ) ^ (-((n - k + 1 : ℕ) : ℝ))) :=
    (ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hterm_nonneg k)).symm
  rw [hsum_real, ← ENNReal.ofReal_add h0_nonneg h0_nonneg,
    ← ENNReal.ofReal_add (add_nonneg h0_nonneg h0_nonneg)
      (Finset.sum_nonneg (fun k _ ↦ hterm_nonneg k))]
  congr 1
  exact geom_pow_two_sum n m hmn.le

private lemma unnormLineMeasure_linePassesBoth_of_isAncestor {x y : Tree3}
    (hxy : isTree_tree3.IsAncestor root3 x y) (hne : x ≠ y) :
    unnormLineMeasure (linePassesBoth x y) =
      ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) :=
  unnormLineMeasure_linePassesBoth_of_isAncestor_aux hxy hne _ _ rfl rfl

/-- Equation `\eqref{eq:constructmu}`: $\mu_0\langle x, y \rangle = \frac{8}{9} \cdot 2^{-d(x, y)}$
for all $x \neq y \in \mathbb{T}$. -/
theorem unnormLineMeasure_linePassesBoth {x y : Tree3} (hxy : x ≠ y) :
    unnormLineMeasure (linePassesBoth x y) =
      ENNReal.ofReal ((8 / 9 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  by_cases h1 : isTree_tree3.IsAncestor root3 x y
  · exact unnormLineMeasure_linePassesBoth_of_isAncestor h1 hxy
  · by_cases h2 : isTree_tree3.IsAncestor root3 y x
    · rw [linePassesBoth_comm, SimpleGraph.dist_comm (G := tree3) (u := x) (v := y)]
      exact unnormLineMeasure_linePassesBoth_of_isAncestor h2 hxy.symm
    · exact unnormLineMeasure_linePassesBoth_nonDescendant h1 h2

end ConstructMuFormula

/-! ### 3. Proposition 1 (`\label{prop:mu}`): Local Finiteness, Invariance & Uniqueness -/

section Proposition1

/-- Every locally finite Borel measure on `Line3` has countable finite spanning sets in
`lineCylinderSystem`. -/
noncomputable def finiteSpanningSetsIn_lineCylinderSystem {μ : Measure Line3}
    (hμ : IsLocallyFiniteLineMeasure μ) : μ.FiniteSpanningSetsIn lineCylinderSystem := by
  classical
  have hcount : Countable {p : Tree3 × Tree3 // p.1 ≠ p.2} := Subtype.countable
  let _ : Encodable {p : Tree3 × Tree3 // p.1 ≠ p.2} := Encodable.ofCountable _
  refine
    { set := fun n ↦
        match Encodable.decode₂ {p : Tree3 × Tree3 // p.1 ≠ p.2} n with
        | some p => linePassesBoth p.1.1 p.1.2
        | none => ∅
      set_mem := fun n ↦ ?_
      finite := fun n ↦ ?_
      spanning := ?_ }
  · cases h : Encodable.decode₂ {p : Tree3 × Tree3 // p.1 ≠ p.2} n with
    | some p => exact Or.inl ⟨p.1.1, p.1.2, p.2, rfl⟩
    | none => exact Or.inr rfl
  · cases h : Encodable.decode₂ {p : Tree3 × Tree3 // p.1 ≠ p.2} n with
    | some p => exact hμ p.1.1 p.1.2 p.2
    | none => simp
  · ext ℓ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
    have h01_ne : a 0 ≠ a 1 := by
      intro h
      have hd := ha_geo 0 1
      rw [h, SimpleGraph.dist_self] at hd
      omega
    let p : {p : Tree3 × Tree3 // p.1 ≠ p.2} := ⟨(a 0, a 1), h01_ne⟩
    refine ⟨Encodable.encode p, ?_⟩
    rw [Encodable.decode₂_encode]
    rw [mem_linePassesBoth_iff, ha_range]
    exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

theorem isLocallyFinite_unnormLineMeasure : IsLocallyFiniteLineMeasure unnormLineMeasure := by
  intro x y hxy
  rw [unnormLineMeasure_linePassesBoth hxy]
  exact ENNReal.ofReal_lt_top

instance instSigmaFiniteUnnormLineMeasure : SigmaFinite unnormLineMeasure :=
  (finiteSpanningSetsIn_lineCylinderSystem isLocallyFinite_unnormLineMeasure).sigmaFinite

theorem isInvariant_unnormLineMeasure : IsInvariantLineMeasure unnormLineMeasure := by
  intro φ
  have hmap_fin : IsLocallyFiniteLineMeasure (Measure.map (autLine φ) unnormLineMeasure) := by
    intro x y hxy
    have hmeas : MeasurableSet (linePassesBoth x y) :=
      (isClopen_linePassesBoth hxy).isOpen.measurableSet
    rw [Measure.map_apply (measurable_autLine φ) hmeas, autLine_preimage_linePassesBoth]
    exact isLocallyFinite_unnormLineMeasure (φ.symm x) (φ.symm y)
      (fun h ↦ hxy (φ.symm.injective h))
  refine (finiteSpanningSetsIn_lineCylinderSystem hmap_fin).ext
    borel_eq_generateFrom_lineCylinderSystem isPiSystem_lineCylinderSystem fun s hs ↦ ?_
  rcases hs with ⟨x, y, hxy, rfl⟩ | rfl
  · have hmeas : MeasurableSet (linePassesBoth x y) :=
      (isClopen_linePassesBoth hxy).isOpen.measurableSet
    rw [Measure.map_apply (measurable_autLine φ) hmeas, autLine_preimage_linePassesBoth]
    have hxy' : φ.symm x ≠ φ.symm y := fun h ↦ hxy (φ.symm.injective h)
    rw [unnormLineMeasure_linePassesBoth hxy, unnormLineMeasure_linePassesBoth hxy',
      φ.symm.dist_eq]
  · simp

private lemma linePassesBoth_eq_union_children {o z : Tree3} (hz : z ≠ o) :
    ∃ w₁ w₂ : Tree3, w₁ ≠ w₂ ∧
      isTree_tree3.IsChild o z w₁ ∧ isTree_tree3.IsChild o z w₂ ∧
      linePassesBoth o z = linePassesBoth o w₁ ∪ linePassesBoth o w₂ ∧
      Disjoint (linePassesBoth o w₁) (linePassesBoth o w₂) := by
  have hcard : (isTree_tree3.childrenFinset o z).card = 2 := by
    simpa using isTree_tree3.card_childrenFinset_ne_root
      isRegularOfDegree_tree3 (q := 2) (o := o) hz
  obtain ⟨w₁, w₂, hw12, hfin_eq⟩ := Finset.card_eq_two.mp hcard
  have hw₁_child : isTree_tree3.IsChild o z w₁ :=
    (isTree_tree3.mem_childrenFinset_iff).mp (hfin_eq ▸ Finset.mem_insert_self w₁ {w₂})
  have hw₂_child : isTree_tree3.IsChild o z w₂ :=
    (isTree_tree3.mem_childrenFinset_iff).mp
      (hfin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
  refine ⟨w₁, w₂, hw12, hw₁_child, hw₂_child, ?_, ?_⟩
  · ext ℓ
    simp only [Set.mem_union, mem_linePassesBoth_iff]
    constructor
    · rintro ⟨hoℓ, hzℓ⟩
      let par := isTree_tree3.treeParent o z
      have hpar_child : isTree_tree3.IsChild o par z := isTree_tree3.isChild_treeParent hz
      have hpar_ℓ : par ∈ lineVerts ℓ :=
        mem_lineVerts_of_mem_uniquePath hoℓ hzℓ hpar_child.isAncestor
      obtain ⟨w, hzw, hw_ne_par, hwℓ⟩ :=
        exists_other_neighbor_in_lineVerts hzℓ hpar_ℓ hpar_child.adj.symm
      have hw_child : isTree_tree3.IsChild o z w := by
        rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := o)).mp hzw with hc | hup
        · exact hc
        · exfalso
          exact hw_ne_par (hup.unique_parent hpar_child)
      have hw_mem : w ∈ isTree_tree3.childrenFinset o z :=
        (isTree_tree3.mem_childrenFinset_iff).mpr hw_child
      rw [hfin_eq, Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact Or.inl ⟨hoℓ, hwℓ⟩
      · exact Or.inr ⟨hoℓ, hwℓ⟩
    · rintro (⟨hoℓ, hw₁ℓ⟩ | ⟨hoℓ, hw₂ℓ⟩)
      · exact ⟨hoℓ, mem_lineVerts_of_mem_uniquePath hoℓ hw₁ℓ hw₁_child.isAncestor⟩
      · exact ⟨hoℓ, mem_lineVerts_of_mem_uniquePath hoℓ hw₂ℓ hw₂_child.isAncestor⟩
  · rw [Set.disjoint_left]
    rintro ℓ ⟨hoℓ, hw₁ℓ⟩ ⟨_, hw₂ℓ⟩
    have hzℓ : z ∈ lineVerts ℓ :=
      mem_lineVerts_of_mem_uniquePath hoℓ hw₁ℓ hw₁_child.isAncestor
    let par := isTree_tree3.treeParent o z
    have hpar_child : isTree_tree3.IsChild o par z := isTree_tree3.isChild_treeParent hz
    have hpar_ℓ : par ∈ lineVerts ℓ :=
      mem_lineVerts_of_mem_uniquePath hoℓ hzℓ hpar_child.isAncestor
    exact not_mem_lineVerts_third_neighbor hzℓ hpar_ℓ hw₁ℓ
      hpar_child.adj.symm hw₁_child.adj hw₂_child.adj
      (fun h ↦ by
        have h1 := hw₁_child.vertexLength_eq
        have h2 := hpar_child.vertexLength_eq
        rw [h] at h2
        omega)
      (fun h ↦ by
        have h1 := hw₂_child.vertexLength_eq
        have h2 := hpar_child.vertexLength_eq
        rw [h] at h2
        omega)
      hw12 hw₂ℓ

/-- Second assertion of Proposition 1 (`\label{prop:mu}`): for any locally finite invariant
Borel measure $\mu$ on $\mathbb{L}$, there exists a constant $c \ge 0$ (with $c > 0$ whenever
$\mu \neq 0$) such that $\mu\langle x, y \rangle = c \cdot 2^{-d(x, y)}$ for all $x \neq y$. -/
theorem exists_const_eq_of_isLocallyFinite_isInvariant {μ : Measure Line3}
    (hfin : IsLocallyFiniteLineMeasure μ) (hinv : IsInvariantLineMeasure μ) :
    ∃ c : ℝ, 0 ≤ c ∧ (μ ≠ 0 → 0 < c) ∧
      ∀ x y : Tree3, x ≠ y →
        μ (linePassesBoth x y) = ENNReal.ofReal (c * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  have hpair_eq : ∀ {x y x' y' : Tree3}, x ≠ y →
      tree3.dist x y = tree3.dist x' y' →
      μ (linePassesBoth x y) = μ (linePassesBoth x' y') := by
    intro x y x' y' hxy hd
    obtain ⟨φ, hφx, hφy⟩ := exists_aut_pair_of_dist_eq hd
    have hpre : autLine φ ⁻¹' linePassesBoth x' y' = linePassesBoth x y := by
      rw [autLine_preimage_linePassesBoth, ← hφx, ← hφy,
        φ.symm_apply_apply, φ.symm_apply_apply]
    have hx'y' : x' ≠ y' := fun h ↦ by
      rw [h, SimpleGraph.dist_self] at hd
      exact hxy (isTree_tree3.connected.dist_eq_zero_iff.mp hd)
    have hmeas : MeasurableSet (linePassesBoth x' y') :=
      (isClopen_linePassesBoth hx'y').isOpen.measurableSet
    have hmap_eq : Measure.map (autLine φ) μ (linePassesBoth x' y') = μ (linePassesBoth x' y') := by
      rw [hinv φ]
    rw [← hmap_eq, Measure.map_apply (measurable_autLine φ) hmeas, hpre]
  have : Nonempty Boundary3 := boundaryProb.nonempty_of_neZero
  let ξ : Boundary3 := Classical.arbitrary Boundary3
  have hξ_dist : ∀ n : ℕ, tree3.dist root3 (ξ n) = n := fun n ↦ by
    rw [← vertexLength_root3]
    exact ξ.vertexLength_apply n
  have hξ_ne : ∀ {n : ℕ}, 1 ≤ n → root3 ≠ ξ n := fun {n} hn h ↦ by
    have hd := hξ_dist n
    rw [← h, SimpleGraph.dist_self] at hd
    omega
  let c₁ : ℝ := (μ (linePassesBoth root3 (ξ 1))).toReal
  have hfin₁ : μ (linePassesBoth root3 (ξ 1)) ≠ ⊤ :=
    (hfin root3 (ξ 1) (hξ_ne le_rfl)).ne
  have hμ_step : ∀ n : ℕ, 1 ≤ n →
      μ (linePassesBoth root3 (ξ n)) =
        ENNReal.ofReal (c₁ * (2 : ℝ) ^ (-((n : ℝ) - 1))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, sub_self, neg_zero, Real.rpow_zero, mul_one, c₁]
      exact (ENNReal.ofReal_toReal hfin₁).symm
    | succ n hn ih =>
      obtain ⟨w₁, w₂, hw12, hw₁_child, hw₂_child, hunion, hdisj⟩ :=
        linePassesBoth_eq_union_children (hξ_ne hn).symm
      have hw₁_ne : root3 ≠ w₁ := hw₁_child.ne_root.symm
      have hw₂_ne : root3 ≠ w₂ := hw₂_child.ne_root.symm
      have hmeas₂ : MeasurableSet (linePassesBoth root3 w₂) :=
        (isClopen_linePassesBoth hw₂_ne).isOpen.measurableSet
      have hw₁_dist : tree3.dist root3 w₁ = n + 1 := by
        have hv := hw₁_child.vertexLength_eq
        simp only [SimpleGraph.vertexLength_def, hξ_dist] at hv
        exact hv
      have hw₂_dist : tree3.dist root3 w₂ = n + 1 := by
        have hv := hw₂_child.vertexLength_eq
        simp only [SimpleGraph.vertexLength_def, hξ_dist] at hv
        exact hv
      have heq1 : μ (linePassesBoth root3 w₁) = μ (linePassesBoth root3 (ξ (n + 1))) :=
        hpair_eq hw₁_ne (hw₁_dist.trans (hξ_dist (n + 1)).symm)
      have heq2 : μ (linePassesBoth root3 w₂) = μ (linePassesBoth root3 (ξ (n + 1))) :=
        hpair_eq hw₂_ne (hw₂_dist.trans (hξ_dist (n + 1)).symm)
      have hsplit : μ (linePassesBoth root3 (ξ n)) =
          μ (linePassesBoth root3 (ξ (n + 1))) + μ (linePassesBoth root3 (ξ (n + 1))) := by
        rw [hunion, measure_union hdisj hmeas₂, heq1, heq2]
      rw [ih] at hsplit
      have htwo_eq :
          ENNReal.ofReal (c₁ * (2 : ℝ) ^ (-((n : ℝ) - 1))) =
            ENNReal.ofReal (c₁ * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1))) +
              ENNReal.ofReal (c₁ * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have h1 : (2 : ℝ) ^ (-((n : ℝ) - 1)) =
            2 * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1)) := by
          conv_rhs =>
            enter [1]
            rw [← Real.rpow_one 2]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          push_cast
          ring
        rw [h1]
        ring
      rw [htwo_eq, ← two_mul, ← two_mul] at hsplit
      exact (ENNReal.mul_right_inj (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp hsplit.symm
  let c : ℝ := 2 * c₁
  have hc_nonneg : 0 ≤ c := by dsimp only [c, c₁]; positivity
  have hformula : ∀ x y : Tree3, x ≠ y →
      μ (linePassesBoth x y) = ENNReal.ofReal (c * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
    intro x y hxy
    let n := tree3.dist x y
    have hn : 1 ≤ n := isTree_tree3.connected.pos_dist_of_ne hxy
    have h1 : μ (linePassesBoth x y) = μ (linePassesBoth root3 (ξ n)) :=
      hpair_eq hxy (hξ_dist n).symm
    rw [h1, hμ_step n hn]
    congr 1
    dsimp only [c]
    have hpow : (2 : ℝ) ^ (-((n : ℝ) - 1)) = 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
      conv_rhs =>
        enter [1]
        rw [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hpow]
    ring
  refine ⟨c, hc_nonneg, ?_, hformula⟩
  intro hμ_ne
  by_contra hc_le
  have hc0 : c = 0 := le_antisymm (not_lt.mp hc_le) hc_nonneg
  have hμ0 : μ = 0 := by
    refine (finiteSpanningSetsIn_lineCylinderSystem hfin).ext
      borel_eq_generateFrom_lineCylinderSystem isPiSystem_lineCylinderSystem fun s hs ↦ ?_
    rcases hs with ⟨x, y, hxy, rfl⟩ | rfl
    · simp [hformula x y hxy, hc0]
    · simp
  exact hμ_ne hμ0

/-- Proposition 1 (`\label{prop:mu}`):
1. The Borel measure $\mu_0$ defined via $\mathbb{E}[\varphi(\Lambda(X, Y)) / d(X, Y)^2]$
   is locally finite and invariant under graph automorphisms of $\mathbb{T}$.
2. Every locally finite invariant Borel measure $\mu$ on $\mathbb{L}$ satisfies
   $\mu\langle x, y \rangle = c \cdot 2^{-d(x, y)}$ for all $x \neq y \in \mathbb{T}$ (with
   $c > 0$ whenever $\mu \neq 0$). -/
theorem proposition_1_invariant_line_measure :
    IsLocallyFiniteLineMeasure unnormLineMeasure ∧
    IsInvariantLineMeasure unnormLineMeasure ∧
    ∀ (μ : Measure Line3), IsLocallyFiniteLineMeasure μ → IsInvariantLineMeasure μ →
      ∃ c : ℝ, 0 ≤ c ∧ (μ ≠ 0 → 0 < c) ∧
        ∀ x y : Tree3, x ≠ y →
          μ (linePassesBoth x y) = ENNReal.ofReal (c * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) :=
  ⟨isLocallyFinite_unnormLineMeasure, isInvariant_unnormLineMeasure,
    fun _ hfin hinv ↦ exists_const_eq_of_isLocallyFinite_isInvariant hfin hinv⟩

end Proposition1

/-! ### 4. Normalized Invariant Measure `\eqref{eq:munorm}` and Uniqueness -/

section NormalizedMeasure

/-- The canonical normalized locally finite invariant Borel measure $\mu$ on $\mathbb{L}$,
specified by $\mu\langle x, y \rangle = 2^{-d(x, y)}$ for all $x \neq y \in \mathbb{T}$
(`\eqref{eq:munorm}`). -/
noncomputable def lineMeasure : Measure Line3 :=
  ENNReal.ofReal (9 / 8 : ℝ) • unnormLineMeasure

/-- Equation `\eqref{eq:munorm}`: $\mu\langle x, y \rangle = 2^{-d(x, y)}$ for all
$x \neq y \in \mathbb{T}$. -/
theorem lineMeasure_linePassesBoth {x y : Tree3} (hxy : x ≠ y) :
    lineMeasure (linePassesBoth x y) = ENNReal.ofReal ((2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  rw [lineMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    unnormLineMeasure_linePassesBoth hxy, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem isLocallyFinite_lineMeasure : IsLocallyFiniteLineMeasure lineMeasure := by
  intro x y hxy
  rw [lineMeasure_linePassesBoth hxy]
  exact ENNReal.ofReal_lt_top

instance instSigmaFiniteLineMeasure : SigmaFinite lineMeasure :=
  (finiteSpanningSetsIn_lineCylinderSystem isLocallyFinite_lineMeasure).sigmaFinite

theorem isInvariant_lineMeasure : IsInvariantLineMeasure lineMeasure := by
  intro φ
  rw [lineMeasure, Measure.map_smul _ (measurable_autLine φ).aemeasurable,
    isInvariant_unnormLineMeasure φ]

/-- For every vertex $x \in \mathbb{T}$, the measure of lines passing through $x$ is
$\mu\langle x \rangle = 3/4$. -/
theorem lineMeasure_linePasses (x : Tree3) :
    lineMeasure (linePasses x) = ENNReal.ofReal (3 / 4 : ℝ) := by
  have hcard : (tree3.neighborFinset x).card = 3 := by
    rw [tree3.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_tree3 x
  obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hfin_eq⟩ := Finset.card_eq_three.mp hcard
  have hadj₁ : tree3.Adj x w₁ :=
    (tree3.mem_neighborFinset x w₁).mp (hfin_eq ▸ Finset.mem_insert_self w₁ {w₂, w₃})
  have hadj₂ : tree3.Adj x w₂ :=
    (tree3.mem_neighborFinset x w₂).mp
      (hfin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ {w₃}))
  have hadj₃ : tree3.Adj x w₃ :=
    (tree3.mem_neighborFinset x w₃).mp
      (hfin_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₃)))
  have hdist_nbr : ∀ {u v : Tree3}, tree3.Adj x u → tree3.Adj x v → u ≠ v →
      tree3.dist u v = 2 := by
    intro u v hxu hxv huv
    have hpath : (Walk.cons hxu.symm (Walk.cons hxv Walk.nil)).IsPath := by
      simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨by rintro (rfl | rfl) <;> [exact hxu.ne rfl; exact huv rfl], hxv.ne⟩
    rw [← isTree_tree3.uniquePath_length_eq_dist u v, ← isTree_tree3.uniquePath_eq_of_isPath hpath]
    simp only [Walk.length_cons, Walk.length_nil]
  have hpart : linePasses x =
      linePassesBoth w₁ w₂ ∪ linePassesBoth w₂ w₃ ∪ linePassesBoth w₁ w₃ := by
    ext ℓ
    simp only [Set.mem_union, mem_linePasses_iff, mem_linePassesBoth_iff]
    constructor
    · intro hxℓ
      obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
      have hx_r := hxℓ
      rw [ha_range] at hx_r
      obtain ⟨m₀, rfl⟩ := hx_r
      have hadj_plus : tree3.Adj (a m₀) (a (m₀ + 1)) :=
        tree3.dist_eq_one_iff_adj.mp (by rw [ha_geo m₀ (m₀ + 1)]; omega)
      have hadj_minus : tree3.Adj (a m₀) (a (m₀ - 1)) :=
        tree3.dist_eq_one_iff_adj.mp (by rw [ha_geo m₀ (m₀ - 1)]; omega)
      have hne_pm : a (m₀ + 1) ≠ a (m₀ - 1) := fun h ↦ by
        have hd := ha_geo (m₀ + 1) (m₀ - 1)
        rw [h, SimpleGraph.dist_self] at hd
        omega
      have hp_mem : a (m₀ + 1) ∈ tree3.neighborFinset (a m₀) :=
        (tree3.mem_neighborFinset _ _).mpr hadj_plus
      have hm_mem : a (m₀ - 1) ∈ tree3.neighborFinset (a m₀) :=
        (tree3.mem_neighborFinset _ _).mpr hadj_minus
      rw [hfin_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp_mem hm_mem
      have hp_ℓ : a (m₀ + 1) ∈ lineVerts ℓ := ha_range ▸ ⟨m₀ + 1, rfl⟩
      have hm_ℓ : a (m₀ - 1) ∈ lineVerts ℓ := ha_range ▸ ⟨m₀ - 1, rfl⟩
      rcases hp_mem with hp1 | hp2 | hp3 <;> rcases hm_mem with hm1 | hm2 | hm3
      · exact False.elim (hne_pm (hp1.trans hm1.symm))
      · exact Or.inl (Or.inl ⟨hp1 ▸ hp_ℓ, hm2 ▸ hm_ℓ⟩)
      · exact Or.inr ⟨hp1 ▸ hp_ℓ, hm3 ▸ hm_ℓ⟩
      · exact Or.inl (Or.inl ⟨hm1 ▸ hm_ℓ, hp2 ▸ hp_ℓ⟩)
      · exact False.elim (hne_pm (hp2.trans hm2.symm))
      · exact Or.inl (Or.inr ⟨hp2 ▸ hp_ℓ, hm3 ▸ hm_ℓ⟩)
      · exact Or.inr ⟨hm1 ▸ hm_ℓ, hp3 ▸ hp_ℓ⟩
      · exact Or.inl (Or.inr ⟨hm2 ▸ hm_ℓ, hp3 ▸ hp_ℓ⟩)
      · exact False.elim (hne_pm (hp3.trans hm3.symm))
    · have hmid : ∀ {u v : Tree3}, tree3.Adj x u → tree3.Adj x v → u ≠ v →
          u ∈ lineVerts ℓ → v ∈ lineVerts ℓ → x ∈ lineVerts ℓ := by
        intro u v hxu hxv huv huℓ hvℓ
        have hpath : (Walk.cons hxu.symm (Walk.cons hxv Walk.nil)).IsPath := by
          simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨by rintro (rfl | rfl) <;> [exact hxu.ne rfl; exact huv rfl], hxv.ne⟩
        have hx_supp : x ∈ (isTree_tree3.uniquePath u v).support := by
          rw [← isTree_tree3.uniquePath_eq_of_isPath hpath]
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, true_or, or_true]
        exact mem_lineVerts_of_mem_uniquePath huℓ hvℓ hx_supp
      rintro ((⟨h1, h2⟩ | ⟨h2, h3⟩) | ⟨h1, h3⟩)
      · exact hmid hadj₁ hadj₂ hw12 h1 h2
      · exact hmid hadj₂ hadj₃ hw23 h2 h3
      · exact hmid hadj₁ hadj₃ hw13 h1 h3
  have hdisj12 : Disjoint (linePassesBoth w₁ w₂) (linePassesBoth w₂ w₃) := by
    rw [Set.disjoint_left]
    rintro ℓ ⟨hw₁ℓ, hw₂ℓ⟩ ⟨_, hw₃ℓ⟩
    have hxℓ : x ∈ lineVerts ℓ := by
      have hpath : (Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)).IsPath := by
        simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨by rintro (rfl | rfl) <;> [exact hadj₁.ne rfl; exact hw12 rfl], hadj₂.ne⟩
      exact mem_lineVerts_of_mem_uniquePath hw₁ℓ hw₂ℓ
        (by
          rw [← isTree_tree3.uniquePath_eq_of_isPath hpath]
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, true_or, or_true])
    exact not_mem_lineVerts_third_neighbor hxℓ hw₁ℓ hw₂ℓ hadj₁ hadj₂ hadj₃ hw12 hw13 hw23 hw₃ℓ
  have hdisj12_13 :
      Disjoint (linePassesBoth w₁ w₂ ∪ linePassesBoth w₂ w₃) (linePassesBoth w₁ w₃) := by
    rw [Set.disjoint_left]
    rintro ℓ (⟨hw₁ℓ, hw₂ℓ⟩ | ⟨hw₂ℓ, hw₃ℓ⟩) ⟨hw₁ℓ', hw₃ℓ'⟩
    · have hxℓ : x ∈ lineVerts ℓ := by
        have hpath : (Walk.cons hadj₁.symm (Walk.cons hadj₂ Walk.nil)).IsPath := by
          simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨by rintro (rfl | rfl) <;> [exact hadj₁.ne rfl; exact hw12 rfl], hadj₂.ne⟩
        exact mem_lineVerts_of_mem_uniquePath hw₁ℓ hw₂ℓ
          (by
            rw [← isTree_tree3.uniquePath_eq_of_isPath hpath]
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, true_or, or_true])
      exact not_mem_lineVerts_third_neighbor hxℓ hw₁ℓ hw₂ℓ hadj₁ hadj₂ hadj₃ hw12 hw13 hw23 hw₃ℓ'
    · have hxℓ : x ∈ lineVerts ℓ := by
        have hpath : (Walk.cons hadj₂.symm (Walk.cons hadj₃ Walk.nil)).IsPath := by
          simp only [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨by rintro (rfl | rfl) <;> [exact hadj₂.ne rfl; exact hw23 rfl], hadj₃.ne⟩
        exact mem_lineVerts_of_mem_uniquePath hw₂ℓ hw₃ℓ
          (by
            rw [← isTree_tree3.uniquePath_eq_of_isPath hpath]
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, true_or, or_true])
      exact not_mem_lineVerts_third_neighbor hxℓ hw₁ℓ' hw₂ℓ hadj₁ hadj₂ hadj₃ hw12 hw13 hw23 hw₃ℓ'
  have hmeas23 : MeasurableSet (linePassesBoth w₂ w₃) :=
    (isClopen_linePassesBoth hw23).isOpen.measurableSet
  have hmeas13 : MeasurableSet (linePassesBoth w₁ w₃) :=
    (isClopen_linePassesBoth hw13).isOpen.measurableSet
  rw [hpart, measure_union hdisj12_13 hmeas13, measure_union hdisj12 hmeas23,
    lineMeasure_linePassesBoth hw12, lineMeasure_linePassesBoth hw23,
    lineMeasure_linePassesBoth hw13, hdist_nbr hadj₁ hadj₂ hw12,
    hdist_nbr hadj₂ hadj₃ hw23, hdist_nbr hadj₁ hadj₃ hw13,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  norm_num

/-- Uniqueness of `lineMeasure`: any locally finite invariant Borel measure $\mu$ on $\mathbb{L}$
satisfying `\eqref{eq:munorm}` ($\mu\langle x, y \rangle = 2^{-d(x, y)}$ for $x \neq y$) coincides
with `lineMeasure`. -/
theorem lineMeasure_unique {μ : Measure Line3}
    (hfin : IsLocallyFiniteLineMeasure μ)
    (hnorm : ∀ x y : Tree3, x ≠ y →
      μ (linePassesBoth x y) = ENNReal.ofReal ((2 : ℝ) ^ (-(tree3.dist x y : ℝ)))) :
    μ = lineMeasure := by
  refine (finiteSpanningSetsIn_lineCylinderSystem hfin).ext
    borel_eq_generateFrom_lineCylinderSystem isPiSystem_lineCylinderSystem fun s hs ↦ ?_
  rcases hs with ⟨x, y, hxy, rfl⟩ | rfl
  · rw [hnorm x y hxy, lineMeasure_linePassesBoth hxy]
  · simp

end NormalizedMeasure

end Papers.arxiv_2310_09286
