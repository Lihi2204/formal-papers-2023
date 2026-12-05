module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.PullbackGenerators
public import Papers.arxiv_2304_03508.MidpointRefinement

/-!
# Admissible Chip-Firing Levels on Edge Interiors

This module formalizes Lemma 3.21 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function semifields of tropical curves* (`arXiv:2304.03508`):
given a cellular model realization of the induced tropical curve morphism $\varphi$ on loopless
subdivisions, for any interior point $x$ of an edge $e$ (bounded edge or infinite leaf edge) of
the codomain model, the minimum endpoint distance $l_x = \min(\mathrm{dist}(x, v),
\mathrm{dist}(x, w))$ (with $l_x = \mathrm{dist}(x, v)$ on an infinite leaf edge) is an
admissible chip-firing level for $\psi(\mathrm{CF}(\{x\}, l_x))$.

## Main declarations

- `edge_interior_min_endpoint_dist_eq`: For an interior point `x` at parameter `s` along a
  bounded edge `e` of a subdivision, `min (dist x v) (dist x w) = min s (edgeLen e - s)`.
- `edge_interior_min_endpoint_dist_pos`: Positivity of the minimum endpoint distance `l_x`.
- `ray_interior_endpoint_dist_eq`: For an interior point `x` at parameter `s > 0` along an
  infinite leaf edge `r` of a subdivision, `dist x v = s`.
- `isValidCfPointLevel_of_cellularModelMap`: Lemma 3.21 for bounded edges.
- `isValidCfPointLevel_ray_of_cellularModelMap`: Lemma 3.21 for infinite leaf
  edges (`Ray`).
- `exists_model_isValidCfPointLevel_edge_interior`: Combined statement of Lemma 3.21 for all
  bounded edges and infinite leaf edges of the codomain model.

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - Lemma 3.21: `edge_interior_min_endpoint_dist_eq`,
    `edge_interior_min_endpoint_dist_pos`, `ray_interior_endpoint_dist_eq`,
    `isValidCfPointLevel_of_cellularModelMap`, `isValidCfPointLevel_ray_of_cellularModelMap`,
    `exists_model_isValidCfPointLevel_edge_interior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### 1. Endpoint Distance Formula for Edge Interior Points -/

section EdgeInteriorLevels

/-- For an interior point `x = codSub.pointIso (codSub.model.graph.edgeMap e s)` of a bounded
edge `e` in a subdivision of `Γ₁`, the minimum distance from `x` to the two endpoints of `e`
equals `min s (edgeLen e - s)`. -/
lemma edge_interior_min_endpoint_dist_eq {Γ₁ : TropicalCurve.{u}}
    (codSub : Γ₁.Subdivision) (e : codSub.model.BEdge) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (codSub.model.graph.edgeLen e)) :
    let x := codSub.pointIso (codSub.model.graph.edgeMap e s)
    let v := codSub.pointIso (.vertex (codSub.model.graph.src e))
    let w := codSub.pointIso (.vertex (codSub.model.graph.tgt e))
    min (dist x v) (dist x w) = min s (codSub.model.graph.edgeLen e - s) := by
  intro x v w
  have hxv : dist x v =
      dist (codSub.model.graph.edgeMap e s) (.vertex (codSub.model.graph.src e)) :=
    codSub.pointIso.dist_eq _ _
  have hxw : dist x w =
      dist (codSub.model.graph.edgeMap e s) (.vertex (codSub.model.graph.tgt e)) :=
    codSub.pointIso.dist_eq _ _
  rw [hxv, hxw]
  refine le_antisymm ?_ ?_
  · refine min_le_min ?_ ?_
    · rw [← codSub.model.graph.edgeMap_zero e]
      exact (codSub.model.graph.dist_edgeMap_le e s 0).trans
        (by rw [zero_sub, abs_neg, abs_of_pos hs.1])
    · rw [← codSub.model.graph.edgeMap_edgeLen e]
      exact (codSub.model.graph.dist_edgeMap_le e s (codSub.model.graph.edgeLen e)).trans
        (by rw [abs_of_pos (sub_pos.mpr hs.2)])
  · refine le_min ?_ ?_
    · rw [dist_comm]
      exact min_le_dist_edgeMap_of_notMem_openEdgeSet codSub.model.graph e hs
        (fun ⟨u, hu⟩ ↦ by cases hu)
    · rw [dist_comm]
      exact min_le_dist_edgeMap_of_notMem_openEdgeSet codSub.model.graph e hs
        (fun ⟨u, hu⟩ ↦ by cases hu)

/-- The minimum distance from an interior point of a bounded edge of a subdivision to its
endpoints is strictly positive. -/
lemma edge_interior_min_endpoint_dist_pos {Γ₁ : TropicalCurve.{u}}
    (codSub : Γ₁.Subdivision) (e : codSub.model.BEdge) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (codSub.model.graph.edgeLen e)) :
    let x := codSub.pointIso (codSub.model.graph.edgeMap e s)
    let v := codSub.pointIso (.vertex (codSub.model.graph.src e))
    let w := codSub.pointIso (.vertex (codSub.model.graph.tgt e))
    0 < min (dist x v) (dist x w) := by
  dsimp only
  rw [edge_interior_min_endpoint_dist_eq codSub e hs]
  exact lt_min hs.1 (sub_pos.mpr hs.2)

/-- For an interior point `x = codSub.pointIso (codSub.model.graph.rayMap r s)` (`s > 0`) of an
infinite leaf edge `r` in a subdivision of `Γ₁`, the distance from `x` to its finite endpoint
`v = codSub.pointIso (.vertex (codSub.model.graph.rayOrigin r))` equals `s`. -/
lemma ray_interior_endpoint_dist_eq {Γ₁ : TropicalCurve.{u}}
    (codSub : Γ₁.Subdivision) (r : codSub.model.Ray) {s : ℝ} (hs : 0 < s) :
    let x := codSub.pointIso (codSub.model.graph.rayMap r s)
    let v := codSub.pointIso (.vertex (codSub.model.graph.rayOrigin r))
    dist x v = s := by
  intro x v
  rw [codSub.pointIso.dist_eq, ← codSub.model.graph.rayMap_zero r,
    codSub.model.graph.dist_rayMap_eq_abs_sub r hs.le le_rfl, zero_sub, abs_neg, abs_of_pos hs]

/-! ### 2. Local Unit-Speed Chart Recovery and Admissibility on Edge Interiors -/

/-- A local isometric curve `γ` on `[s₀ - ε, s₀ + ε]` passing through an interior point
`.edge e' t₀` of a bounded edge `e'` with `ε < min t₀ (L' - t₀) / 2` stays in `e'` and is
affine of slope `±1`. -/
private lemma local_isometry_to_edge {V BEdge Ray : Type u}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (e' : BEdge) (t₀ : Set.Ioo (0 : ℝ) (G.edgeLen e'))
    (γ : ℝ → G.Point) (s₀ ε : ℝ) (hε : 0 < ε)
    (hε' : ε < min t₀.1 (G.edgeLen e' - t₀.1) / 2)
    (hγ₀ : γ s₀ = .edge e' t₀)
    (hiso : ∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
      dist (γ t₁) (γ t₂) = |t₂ - t₁|) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
        t₀.1 + (σ : ℝ) * (t - s₀) ∈ Set.Icc 0 (G.edgeLen e') ∧
        γ t = G.edgeMap e' (t₀.1 + (σ : ℝ) * (t - s₀)) := by
  classical
  let L' := G.edgeLen e'
  have hs₀_mem : s₀ ∈ Set.Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hε_lt_min : ε < min t₀.1 (L' - t₀.1) := by
    have hmin_pos : 0 < min t₀.1 (L' - t₀.1) := lt_min t₀.2.1 (sub_pos.mpr t₀.2.2)
    linarith
  have hmin_le_half : min t₀.1 (L' - t₀.1) ≤ L' / 2 := by
    rcases le_total t₀.1 (L' - t₀.1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have h_in_open : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), γ t ∈ G.openEdgeSet e' := by
    intro t ht
    by_contra hout
    have hmin := min_le_dist_edgeMap_of_notMem_openEdgeSet G e' t₀.2 hout
    rw [G.edgeMap_coe_Ioo e' t₀, ← hγ₀, hiso t ht s₀ hs₀_mem] at hmin
    have habs : |s₀ - t| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    linarith
  let τ : ℝ → ℝ := fun t ↦ if h : γ t ∈ G.openEdgeSet e' then (Classical.choose h).1 else 0
  have hτ_mem : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), τ t ∈ Set.Ioo 0 L' := by
    intro t ht; have hm := h_in_open t ht; dsimp only [τ]; split_ifs
    exact (Classical.choose hm).2
  have hτ_eq : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), G.edgeMap e' (τ t) = γ t := by
    intro t ht; have hm := h_in_open t ht; dsimp only [τ]; split_ifs
    rw [G.edgeMap_coe_Ioo e' (Classical.choose hm)]
    exact Classical.choose_spec hm
  have hτ_dist0 : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), |τ t - t₀.1| = |t - s₀| := by
    intro t ht
    have hd : dist (G.edgeMap e' t₀.1) (G.edgeMap e' (τ t)) = |t - s₀| := by
      rw [G.edgeMap_coe_Ioo e' t₀, ← hγ₀, hτ_eq t ht, hiso s₀ hs₀_mem t ht]
    rw [G.dist_edgeMap_eq_min e' ⟨t₀.2.1.le, t₀.2.2.le⟩
      ⟨(hτ_mem t ht).1.le, (hτ_mem t ht).2.le⟩] at hd
    have hlt_other : |t - s₀| < L' - |τ t - t₀.1| +
        dist (.vertex (G.src e') : G.Point) (.vertex (G.tgt e')) := by
      have habs_t : |t - s₀| ≤ ε := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have habs_τ : |τ t - t₀.1| < L' - min t₀.1 (L' - t₀.1) := by
        rw [abs_lt]; constructor
        · linarith [(hτ_mem t ht).1, min_le_right t₀.1 (L' - t₀.1)]
        · linarith [(hτ_mem t ht).2, min_le_left t₀.1 (L' - t₀.1)]
      have hdn : 0 ≤ dist (.vertex (G.src e') : G.Point) (.vertex (G.tgt e')) := dist_nonneg
      linarith
    rcases min_cases |τ t - t₀.1|
        (L' - |τ t - t₀.1| + dist (.vertex (G.src e') : G.Point) (.vertex (G.tgt e'))) with
      ⟨hm, _⟩ | ⟨hm, _⟩
    · rwa [hm] at hd
    · exfalso; rw [hm] at hd; linarith
  have hτ_dist : ∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
      |τ t₂ - τ t₁| = |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have hd1 : |τ t₁ - t₀.1| ≤ ε := by
      rw [hτ_dist0 t₁ ht₁, abs_le]; constructor <;> linarith [ht₁.1, ht₁.2]
    have hd2 : |τ t₂ - t₀.1| ≤ ε := by
      rw [hτ_dist0 t₂ ht₂, abs_le]; constructor <;> linarith [ht₂.1, ht₂.2]
    have hle_half : |τ t₂ - τ t₁| ≤ L' / 2 := by
      have htri : |τ t₂ - τ t₁| ≤ |τ t₂ - t₀.1| + |τ t₁ - t₀.1| := by
        calc |τ t₂ - τ t₁| = |(τ t₂ - t₀.1) - (τ t₁ - t₀.1)| := by ring_nf
          _ ≤ |τ t₂ - t₀.1| + |τ t₁ - t₀.1| := abs_sub _ _
      linarith
    have hd := G.dist_edgeMap_eq_abs_sub_of_le_half e'
      ⟨(hτ_mem t₁ ht₁).1.le, (hτ_mem t₁ ht₁).2.le⟩
      ⟨(hτ_mem t₂ ht₂).1.le, (hτ_mem t₂ ht₂).2.le⟩ hle_half
    rw [hτ_eq t₁ ht₁, hτ_eq t₂ ht₂, hiso t₁ ht₁ t₂ ht₂] at hd
    exact hd.symm
  have hr_mem : s₀ + ε ∈ Set.Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith, le_rfl⟩
  have hr_eq : |τ (s₀ + ε) - t₀.1| = ε := by
    rw [hτ_dist0 (s₀ + ε) hr_mem, add_sub_cancel_left, abs_of_pos hε]
  rcases eq_or_eq_neg_of_abs_eq hr_eq with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
    have hτt_le : τ t ≤ t₀.1 + ε := by
      have := hτ_dist0 t ht
      have ht_le : |t - s₀| ≤ ε := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      linarith [(abs_le.mp (this.le.trans ht_le)).2]
    have hpair := hτ_dist t ht (s₀ + ε) hr_mem
    have hτr : τ (s₀ + ε) = t₀.1 + ε := by linarith
    rw [hτr, abs_of_nonneg (by linarith : 0 ≤ t₀.1 + ε - τ t),
      abs_of_nonneg (by linarith [ht.2] : 0 ≤ s₀ + ε - t)] at hpair
    have hlin : t₀.1 + ((1 : ℤ) : ℝ) * (t - s₀) = τ t := by push_cast; linarith
    rw [hlin]
    exact ⟨⟨(hτ_mem t ht).1.le, (hτ_mem t ht).2.le⟩, (hτ_eq t ht).symm⟩
  · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
    have hτt_ge : t₀.1 - ε ≤ τ t := by
      have := hτ_dist0 t ht
      have ht_le : |t - s₀| ≤ ε := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      linarith [(abs_le.mp (this.le.trans ht_le)).1]
    have hpair := hτ_dist t ht (s₀ + ε) hr_mem
    have hτr : τ (s₀ + ε) = t₀.1 - ε := by linarith
    rw [hτr, abs_of_nonpos (by linarith : t₀.1 - ε - τ t ≤ 0),
      abs_of_nonneg (by linarith [ht.2] : 0 ≤ s₀ + ε - t)] at hpair
    have hlin : t₀.1 + ((-1 : ℤ) : ℝ) * (t - s₀) = τ t := by push_cast; linarith
    rw [hlin]
    exact ⟨⟨(hτ_mem t ht).1.le, (hτ_mem t ht).2.le⟩, (hτ_eq t ht).symm⟩

/-- For an interior point `x` of a bounded edge `e` of `codSub` and a cellular model map
`domSub → codSub` for `constructedFun ψ hψ` (with `domSub` containing all vertices of `Γ₂`),
the chip-firing move `ψ (cfPoint Γ₁ x l_x hl_x)` at the minimum endpoint distance
`l_x = min (dist x v) (dist x w)` satisfies the admissibility condition `IsValidCfPointLevel`. -/
theorem isValidCfPointLevel_of_cellularModelMap
    {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (domSub : Γ₂.Subdivision) (codSub : Γ₁.Subdivision)
    (hcell : TropicalCurve.CellularModelMap domSub codSub (constructedFun ψ hψ))
    (hV₂ : ∀ v : Γ₂.V, ∃ w : domSub.model.V, domSub.pointIso (.vertex w) = .vertex v)
    (e : codSub.model.BEdge) {s : ℝ} (hs : s ∈ Set.Ioo 0 (codSub.model.graph.edgeLen e)) :
    let x := codSub.pointIso (codSub.model.graph.edgeMap e s)
    let v := codSub.pointIso (.vertex (codSub.model.graph.src e))
    let w := codSub.pointIso (.vertex (codSub.model.graph.tgt e))
    IsValidCfPointLevel ψ x (min (dist x v) (dist x w))
      (edge_interior_min_endpoint_dist_pos codSub e hs) := by
  intro x v w
  let L := codSub.model.graph.edgeLen e
  let l_x := min (dist x v) (dist x w)
  have hl_x : 0 < l_x := edge_interior_min_endpoint_dist_pos codSub e hs
  have hl_eq : l_x = min s (L - s) := edge_interior_min_endpoint_dist_eq codSub e hs
  have hpb : ∀ z' : Γ₂.ExtPoint,
      (ψ (cfPoint Γ₁ x l_x hl_x)).eval z' =
        (cfPoint Γ₁ x l_x hl_x).eval (constructedFun ψ hψ z') := by
    intro z'
    have h := congrArg (fun f : Rat Γ₂ ↦ f.eval z')
      (pullback_constructedMorphism_cfPoint ψ hψ x l_x hl_x)
    rw [TropicalCurve.Morphism.eval_pullback, constructedMorphism_apply] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · intro z'
    rw [hpb z']
    cases constructedFun ψ hψ z' with
    | finite q =>
      rw [eval_cfPoint_finite]
      refine ⟨?_, ?_⟩
      · rw [EReal.coe_le_coe_iff]; exact neg_le_neg (min_le_right _ _)
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact neg_nonpos.mpr (le_min dist_nonneg hl_x.le)
    | infty r =>
      rw [eval_cfPoint_infty]
      refine ⟨le_rfl, ?_⟩
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith
  · intro x' ⟨hgt, hlt⟩
    rw [hpb x'] at hgt hlt
    cases hφx' : constructedFun ψ hψ x' with
    | infty r =>
      rw [hφx', eval_cfPoint_infty] at hgt
      exact absurd hgt (lt_irrefl _)
    | finite q =>
      rw [hφx', eval_cfPoint_finite] at hgt hlt
      rw [EReal.coe_lt_coe_iff] at hgt
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
      have hdxq_pos : 0 < dist x q := by
        rcases le_total (dist x q) l_x with hle | hge
        · rw [min_eq_left hle] at hlt; linarith
        · rw [min_eq_right hge] at hgt; linarith
      have hdxq_lt : dist x q < l_x := by
        rcases lt_or_ge (dist x q) l_x with hlt' | hge
        · exact hlt'
        · rw [min_eq_right hge] at hgt; linarith
      let q' := codSub.pointIso.symm q
      have hq'_dist : dist q' (codSub.model.graph.edgeMap e s) = dist x q := by
        rw [dist_comm, ← codSub.pointIso.dist_eq, codSub.pointIso.apply_symm_apply]
      have hq'_in : q' ∈ codSub.model.graph.openEdgeSet e := by
        by_contra hout
        have hmin := min_le_dist_edgeMap_of_notMem_openEdgeSet codSub.model.graph e hs hout
        rw [hq'_dist, ← hl_eq] at hmin
        linarith
      rcases hq'_in with ⟨u₀, hu₀⟩
      have hu₀_dist : |u₀.1 - s| = dist x q := by
        have hd : dist (codSub.model.graph.edgeMap e s) (codSub.model.graph.edgeMap e u₀.1) =
            dist x q := by
          rw [codSub.model.graph.edgeMap_coe_Ioo e u₀, hu₀, dist_comm, hq'_dist]
        rw [codSub.model.graph.dist_edgeMap_eq_min e ⟨hs.1.le, hs.2.le⟩
          ⟨u₀.2.1.le, u₀.2.2.le⟩] at hd
        have hlt_other : dist x q < L - |u₀.1 - s| +
            dist (.vertex (codSub.model.graph.src e) : codSub.model.graph.Point)
              (.vertex (codSub.model.graph.tgt e)) := by
          have habs_u : |u₀.1 - s| < L - min s (L - s) := by
            rw [abs_lt]; constructor
            · linarith [u₀.2.1, min_le_right s (L - s)]
            · linarith [u₀.2.2, min_le_left s (L - s)]
          have hdn : 0 ≤ dist (.vertex (codSub.model.graph.src e) : codSub.model.graph.Point)
              (.vertex (codSub.model.graph.tgt e)) := dist_nonneg
          linarith
        rcases min_cases |u₀.1 - s|
            (L - |u₀.1 - s| +
              dist (.vertex (codSub.model.graph.src e) : codSub.model.graph.Point)
                (.vertex (codSub.model.graph.tgt e))) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rwa [hm] at hd
        · exfalso; rw [hm] at hd; linarith
      rcases hcell with ⟨hcellV, hcellE, hcellR⟩
      have hψ_eval :
          (codSub.extPointEquiv.symm ∘ constructedFun ψ hψ ∘ domSub.extPointEquiv)
            (domSub.extPointEquiv.symm x') = .finite (.edge e u₀) := by
        dsimp only [Function.comp_apply]
        rw [domSub.extPointEquiv.apply_symm_apply, hφx',
          TropicalCurve.Subdivision.extPointEquiv_symm_finite, hu₀]
      have hx'_edge : ∃ (e' : domSub.model.BEdge)
          (t₀ : Set.Ioo (0 : ℝ) (domSub.model.graph.edgeLen e')),
          domSub.extPointEquiv.symm x' = .finite (.edge e' t₀) := by
        cases hdom : domSub.extPointEquiv.symm x' with
        | infty r' =>
          rw [hdom] at hψ_eval
          rcases hcellR r' with ⟨v', hv', _⟩ | ⟨r'', _, _, hr'', _⟩
          · rw [hv'] at hψ_eval; cases hψ_eval
          · rw [hr''] at hψ_eval; cases hψ_eval
        | finite p' =>
          cases p' with
          | vertex w' =>
            rw [hdom] at hψ_eval
            obtain ⟨v', hv'⟩ := hcellV w'
            rw [hv'] at hψ_eval; cases hψ_eval
          | ray r' τ =>
            rw [hdom] at hψ_eval
            rcases hcellR r' with ⟨v', _, hv'⟩ | ⟨r'', d, hd, _, hr''⟩
            · have h1 := hv' τ.1 τ.2.le
              rw [domSub.model.graph.rayMap_coe_Ioi r' τ] at h1
              rw [h1] at hψ_eval; cases hψ_eval
            · have h1 := hr'' τ.1 τ.2.le
              rw [domSub.model.graph.rayMap_coe_Ioi r' τ,
                codSub.model.graph.rayMap_of_pos r''
                  (mul_pos (Nat.cast_pos.mpr hd) τ.2)] at h1
              rw [h1] at hψ_eval; cases hψ_eval
          | edge e' t₀ =>
            exact ⟨e', t₀, rfl⟩
      rcases hx'_edge with ⟨e', t₀, hdom_eq⟩
      have hx'_eq : x' = .finite (domSub.pointIso (.edge e' t₀)) := by
        have := congrArg domSub.extPointEquiv hdom_eq
        simpa [TropicalCurve.Subdivision.extPointEquiv_finite] using this
      let L' := domSub.model.graph.edgeLen e'
      have hcell_e' : ∃ (d : ℕ) (dir : ℤ), 0 < d ∧ (dir = 1 ∨ dir = -1) ∧
          ∀ t ∈ Set.Icc 0 L',
            u₀.1 + (dir : ℝ) * (d : ℝ) * (t - t₀.1) ∈ Set.Icc 0 L ∧
            constructedFun ψ hψ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t))) =
              .finite (codSub.pointIso
                (codSub.model.graph.edgeMap e (u₀.1 + (dir : ℝ) * (d : ℝ) * (t - t₀.1)))) := by
        rcases hcellE e' with ⟨v', hv'⟩ | ⟨e'', d, hd, hlen, hdir⟩
        · exfalso
          have h1 := hv' t₀.1 ⟨t₀.2.1.le, t₀.2.2.le⟩
          rw [domSub.model.graph.edgeMap_coe_Ioo e' t₀, ← hdom_eq] at h1
          rw [h1] at hψ_eval; cases hψ_eval
        · rcases hdir with hpos | hneg
          · have h1 := hpos t₀.1 ⟨t₀.2.1.le, t₀.2.2.le⟩
            rw [domSub.model.graph.edgeMap_coe_Ioo e' t₀, ← hdom_eq] at h1
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
            have hdt₀ : (d : ℝ) * t₀.1 ∈ Set.Ioo 0 (codSub.model.graph.edgeLen e'') :=
              ⟨mul_pos hd_pos t₀.2.1, by nlinarith [t₀.2.2, hlen]⟩
            rw [codSub.model.graph.edgeMap_of_mem_Ioo e'' hdt₀] at h1
            rw [h1] at hψ_eval
            injection hψ_eval with hpt
            injection hpt with he_eq hval
            subst he_eq
            have hdt₀_eq : (d : ℝ) * t₀.1 = u₀.1 := Subtype.mk.inj (eq_of_heq hval)
            refine ⟨d, 1, hd, Or.inl rfl, fun t ht ↦ ?_⟩
            have hlin : u₀.1 + ((1 : ℤ) : ℝ) * (d : ℝ) * (t - t₀.1) = (d : ℝ) * t := by
              push_cast; linarith
            rw [hlin]
            refine ⟨⟨mul_nonneg hd_pos.le ht.1, by nlinarith [ht.2, hlen]⟩, ?_⟩
            have h2 := congrArg codSub.extPointEquiv (hpos t ht)
            simpa [Function.comp_apply, TropicalCurve.Subdivision.extPointEquiv_finite] using h2
          · have h1 := hneg t₀.1 ⟨t₀.2.1.le, t₀.2.2.le⟩
            rw [domSub.model.graph.edgeMap_coe_Ioo e' t₀, ← hdom_eq] at h1
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
            have hdt₀ : codSub.model.graph.edgeLen e'' - (d : ℝ) * t₀.1 ∈
                Set.Ioo 0 (codSub.model.graph.edgeLen e'') :=
              ⟨by nlinarith [t₀.2.2, hlen], by nlinarith [t₀.2.1, hd_pos]⟩
            rw [codSub.model.graph.edgeMap_of_mem_Ioo e'' hdt₀] at h1
            rw [h1] at hψ_eval
            injection hψ_eval with hpt
            injection hpt with he_eq hval
            subst he_eq
            have hdt₀_eq : L - (d : ℝ) * t₀.1 = u₀.1 := Subtype.mk.inj (eq_of_heq hval)
            refine ⟨d, -1, hd, Or.inr rfl, fun t ht ↦ ?_⟩
            have hlin : u₀.1 + ((-1 : ℤ) : ℝ) * (d : ℝ) * (t - t₀.1) = L - (d : ℝ) * t := by
              push_cast; linarith
            rw [hlin]
            refine ⟨⟨by nlinarith [ht.2, hlen], by nlinarith [ht.1, hd_pos]⟩, ?_⟩
            have h2 := congrArg codSub.extPointEquiv (hneg t ht)
            simpa [Function.comp_apply, TropicalCurve.Subdivision.extPointEquiv_finite] using h2
      rcases hcell_e' with ⟨d, dir, hd, hdir_sign, hcell_lin⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have haff_of_iso : ∀ (γ : ℝ → Γ₂.graph.Point) (s₀ ε : ℝ),
          0 < ε →
          ε < min t₀.1 (L' - t₀.1) / 2 →
          (d : ℝ) * ε < min |u₀.1 - s| (l_x - |u₀.1 - s|) →
          γ s₀ = domSub.pointIso (.edge e' t₀) →
          (∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            dist (γ t₁) (γ t₂) = |t₂ - t₁|) →
          ∃ (m : ℤ) (c : ℝ), m ≠ 0 ∧
            ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
              (ψ (cfPoint Γ₁ x l_x hl_x)).eval (.finite (γ t)) =
                (((m : ℝ) * t + c : ℝ) : EReal) := by
        intro γ s₀ ε hε hε' hε_d hγ₀ hiso
        have hiso' : ∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            dist (domSub.pointIso.symm (γ t₁)) (domSub.pointIso.symm (γ t₂)) = |t₂ - t₁| := by
          intro t₁ ht₁ t₂ ht₂
          rw [domSub.pointIso.symm.dist_eq, hiso t₁ ht₁ t₂ ht₂]
        have hγ₀' : domSub.pointIso.symm (γ s₀) = .edge e' t₀ := by
          rw [hγ₀, domSub.pointIso.symm_apply_apply]
        obtain ⟨σ, hσ_sign, hσ⟩ := local_isometry_to_edge domSub.model.graph e' t₀
          (fun t ↦ domSub.pointIso.symm (γ t)) s₀ ε hε hε' hγ₀' hiso'
        have hσ_abs : |(σ : ℝ)| = 1 := by
          rcases hσ_sign with rfl | rfl <;> norm_num
        have hdir_abs : |(dir : ℝ)| = 1 := by
          rcases hdir_sign with rfl | rfl <;> norm_num
        have h_eval_abs : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            (ψ (cfPoint Γ₁ x l_x hl_x)).eval (.finite (γ t)) =
              (((-|(u₀.1 - s) + (dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀)| : ℝ)) : EReal) := by
          intro t ht
          obtain ⟨hτ_cc, hτ_eq⟩ := hσ t ht
          obtain ⟨hu_cc, hφ_eq⟩ := hcell_lin (t₀.1 + (σ : ℝ) * (t - s₀)) hτ_cc
          have hγ_eq : γ t = domSub.pointIso
              (domSub.model.graph.edgeMap e' (t₀.1 + (σ : ℝ) * (t - s₀))) := by
            have := congrArg domSub.pointIso hτ_eq
            simpa using this
          let ut := u₀.1 + (dir : ℝ) * (d : ℝ) * (t₀.1 + (σ : ℝ) * (t - s₀) - t₀.1)
          have hut_eq : ut - s = (u₀.1 - s) + (dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀) := by
            dsimp only [ut]; ring
          have hΔ_le : |(dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀)| ≤ (d : ℝ) * ε := by
            rw [abs_mul, abs_mul, abs_mul, hdir_abs, hσ_abs, abs_of_pos hd_pos, one_mul, mul_one]
            have ht_le : |t - s₀| ≤ ε := by
              rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
            exact mul_le_mul_of_nonneg_left ht_le hd_pos.le
          have hut_lt : |ut - s| < l_x := by
            rw [hut_eq]
            calc |(u₀.1 - s) + (dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀)|
                ≤ |u₀.1 - s| + |(dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀)| := abs_add_le _ _
              _ ≤ |u₀.1 - s| + (d : ℝ) * ε := add_le_add le_rfl hΔ_le
              _ < l_x := by linarith [min_le_right |u₀.1 - s| (l_x - |u₀.1 - s|)]
          rw [hpb, hγ_eq, hφ_eq, eval_cfPoint_finite]
          have hdist_eq : dist x (codSub.pointIso (codSub.model.graph.edgeMap e ut)) =
              |ut - s| := by
            dsimp only [x]
            rw [codSub.pointIso.dist_eq]
            exact dist_edgeMap_eq_abs_sub_of_le_min codSub.model.graph e hs hu_cc
              (hl_eq ▸ hut_lt.le)
          rw [hdist_eq, min_eq_left hut_lt.le, hut_eq]
        have hstep_lt : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            |(dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀)| < |u₀.1 - s| := by
          intro t ht
          have ht_le : |t - s₀| ≤ ε := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          have hle : |(dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀)| ≤ (d : ℝ) * ε := by
            rw [abs_mul, abs_mul, abs_mul, hdir_abs, hσ_abs, abs_of_pos hd_pos, one_mul, mul_one]
            exact mul_le_mul_of_nonneg_left ht_le hd_pos.le
          linarith [min_le_left |u₀.1 - s| (l_x - |u₀.1 - s|)]
        have hne_coeff : dir * (d : ℤ) * σ ≠ 0 := by
          have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
          rcases hdir_sign with rfl | rfl <;> rcases hσ_sign with rfl | rfl <;> omega
        rcases lt_or_gt_of_ne (show u₀.1 - s ≠ 0 by
            intro h0; rw [h0, abs_zero] at hu₀_dist; linarith) with hneg | hpos
        · refine ⟨dir * (d : ℤ) * σ,
            (u₀.1 - s) - (dir : ℝ) * (d : ℝ) * (σ : ℝ) * s₀, hne_coeff, fun t ht ↦ ?_⟩
          rw [h_eval_abs t ht]
          have hstep := hstep_lt t ht
          rw [abs_of_neg hneg] at hstep
          have hsum_neg : (u₀.1 - s) + (dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀) < 0 := by
            linarith [(abs_lt.mp hstep).2]
          rw [abs_of_neg hsum_neg, neg_neg]
          congr 1; push_cast; ring
        · refine ⟨-(dir * (d : ℤ) * σ),
            -(u₀.1 - s) + (dir : ℝ) * (d : ℝ) * (σ : ℝ) * s₀,
            neg_ne_zero.mpr hne_coeff, fun t ht ↦ ?_⟩
          rw [h_eval_abs t ht]
          have hstep := hstep_lt t ht
          rw [abs_of_pos hpos] at hstep
          have hsum_pos : 0 < (u₀.1 - s) + (dir : ℝ) * (d : ℝ) * (σ : ℝ) * (t - s₀) := by
            linarith [(abs_lt.mp hstep).1]
          rw [abs_of_pos hsum_pos]
          congr 1; push_cast; ring
      have hmin_gap_pos : 0 < min |u₀.1 - s| (l_x - |u₀.1 - s|) :=
        lt_min (by linarith) (by linarith)
      cases hp : domSub.pointIso (.edge e' t₀) with
      | vertex v₂ =>
        exfalso
        obtain ⟨w₂, hw₂⟩ := hV₂ v₂
        have hinj := domSub.pointIso.injective (hp.trans hw₂.symm)
        cases hinj
      | edge e₂ s₀ =>
        left
        refine ⟨e₂, s₀, by rw [hx'_eq, hp], ?_⟩
        let L₂ := Γ₂.graph.edgeLen e₂
        let ε := min (min (min t₀.1 (L' - t₀.1)) (min s₀.1 (L₂ - s₀.1)))
          (min |u₀.1 - s| (l_x - |u₀.1 - s|) / (d : ℝ)) / 4
        have hε_pos : 0 < ε := by
          dsimp only [ε]
          exact div_pos (lt_min (lt_min (lt_min t₀.2.1 (sub_pos.mpr t₀.2.2))
            (lt_min s₀.2.1 (sub_pos.mpr s₀.2.2))) (div_pos hmin_gap_pos hd_pos)) (by norm_num)
        have hε_t₀ : ε < min t₀.1 (L' - t₀.1) / 2 := by
          have h1 : ε ≤ min t₀.1 (L' - t₀.1) / 4 :=
            div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
          have h2 : 0 < min t₀.1 (L' - t₀.1) := lt_min t₀.2.1 (sub_pos.mpr t₀.2.2)
          linarith
        have hε_s₀ : ε ≤ min s₀.1 (L₂ - s₀.1) / 4 :=
          div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
        have hε_d : (d : ℝ) * ε < min |u₀.1 - s| (l_x - |u₀.1 - s|) := by
          have h1 : ε ≤ min |u₀.1 - s| (l_x - |u₀.1 - s|) / (d : ℝ) / 4 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have h2 : (d : ℝ) * ε ≤ min |u₀.1 - s| (l_x - |u₀.1 - s|) / 4 := by
            calc (d : ℝ) * ε ≤ (d : ℝ) * (min |u₀.1 - s| (l_x - |u₀.1 - s|) / (d : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left h1 hd_pos.le
              _ = min |u₀.1 - s| (l_x - |u₀.1 - s|) / 4 := by field_simp
          linarith
        have hu0 : 0 ≤ s₀.1 - ε := by
          linarith [min_le_left s₀.1 (L₂ - s₀.1), hε_s₀, s₀.2.1]
        have hvL : s₀.1 + ε ≤ L₂ := by
          linarith [min_le_right s₀.1 (L₂ - s₀.1), hε_s₀, s₀.2.2]
        have hiso₂ : ∀ t₁ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε), ∀ t₂ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε),
            dist (Γ₂.graph.edgeMap e₂ t₁) (Γ₂.graph.edgeMap e₂ t₂) = |t₂ - t₁| := by
          intro t₁ ht₁ t₂ ht₂
          refine Γ₂.graph.dist_edgeMap_eq_abs_sub_of_le_half e₂
            ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
            ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ ?_
          have hmin_half : min s₀.1 (L₂ - s₀.1) ≤ L₂ / 2 := by
            rcases le_total s₀.1 (L₂ - s₀.1) with h | h
            · rw [min_eq_left h]; linarith
            · rw [min_eq_right h]; linarith
          rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        obtain ⟨m, c, hmne, hmc⟩ := haff_of_iso (Γ₂.graph.edgeMap e₂) s₀.1 ε hε_pos hε_t₀ hε_d
          (by rw [Γ₂.graph.edgeMap_coe_Ioo e₂ s₀, ← hp]) hiso₂
        exact ⟨s₀.1 - ε, s₀.1 + ε, m, c, hu0, by linarith, by linarith, hvL, hmne, hmc⟩
      | ray r₂ s₀ =>
        right
        refine ⟨r₂, s₀, by rw [hx'_eq, hp], ?_⟩
        let ε := min (min (min t₀.1 (L' - t₀.1)) s₀.1)
          (min |u₀.1 - s| (l_x - |u₀.1 - s|) / (d : ℝ)) / 4
        have hε_pos : 0 < ε := by
          dsimp only [ε]
          exact div_pos (lt_min (lt_min (lt_min t₀.2.1 (sub_pos.mpr t₀.2.2)) s₀.2)
            (div_pos hmin_gap_pos hd_pos)) (by norm_num)
        have hε_t₀ : ε < min t₀.1 (L' - t₀.1) / 2 := by
          have h1 : ε ≤ min t₀.1 (L' - t₀.1) / 4 :=
            div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
          have h2 : 0 < min t₀.1 (L' - t₀.1) := lt_min t₀.2.1 (sub_pos.mpr t₀.2.2)
          linarith
        have hε_s₀ : ε ≤ s₀.1 / 4 :=
          div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
        have hε_d : (d : ℝ) * ε < min |u₀.1 - s| (l_x - |u₀.1 - s|) := by
          have h1 : ε ≤ min |u₀.1 - s| (l_x - |u₀.1 - s|) / (d : ℝ) / 4 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have h2 : (d : ℝ) * ε ≤ min |u₀.1 - s| (l_x - |u₀.1 - s|) / 4 := by
            calc (d : ℝ) * ε ≤ (d : ℝ) * (min |u₀.1 - s| (l_x - |u₀.1 - s|) / (d : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left h1 hd_pos.le
              _ = min |u₀.1 - s| (l_x - |u₀.1 - s|) / 4 := by field_simp
          linarith
        have hu0 : 0 ≤ s₀.1 - ε := by linarith [s₀.2]
        have hiso₂ : ∀ t₁ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε), ∀ t₂ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε),
            dist (Γ₂.graph.rayMap r₂ t₁) (Γ₂.graph.rayMap r₂ t₂) = |t₂ - t₁| := by
          intro t₁ ht₁ t₂ ht₂
          exact Γ₂.graph.dist_rayMap_eq_abs_sub r₂ (by linarith [ht₁.1]) (by linarith [ht₂.1])
        obtain ⟨m, c, hmne, hmc⟩ := haff_of_iso (Γ₂.graph.rayMap r₂) s₀.1 ε hε_pos hε_t₀ hε_d
          (by rw [Γ₂.graph.rayMap_coe_Ioi r₂ s₀, ← hp]) hiso₂
        exact ⟨s₀.1 - ε, s₀.1 + ε, m, c, hu0, by linarith, by linarith, hmne, hmc⟩

/-- A local isometric curve `γ` on `[s₀ - ε, s₀ + ε]` passing through an interior point
`.ray r' t₀` of an infinite leaf edge `r'` with `ε < t₀` stays in `r'` and is affine of slope
`±1`. -/
private lemma local_isometry_to_ray {V BEdge Ray : Type u}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    (r' : Ray) (t₀ : Set.Ioi (0 : ℝ))
    (γ : ℝ → G.Point) (s₀ ε : ℝ) (hε : 0 < ε)
    (hε' : ε < t₀.1)
    (hγ₀ : γ s₀ = .ray r' t₀)
    (hiso : ∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
      dist (γ t₁) (γ t₂) = |t₂ - t₁|) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
        0 ≤ t₀.1 + (σ : ℝ) * (t - s₀) ∧
        γ t = G.rayMap r' (t₀.1 + (σ : ℝ) * (t - s₀)) := by
  classical
  have hs₀_mem : s₀ ∈ Set.Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have h_in_open : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), γ t ∈ G.openRaySet r' := by
    intro t ht
    by_contra hout
    have hle := G.le_dist_ray_of_notMem_openRaySet r' t₀ hout
    rw [← hγ₀, hiso s₀ hs₀_mem t ht] at hle
    have habs : |t - s₀| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    linarith
  let τ : ℝ → ℝ := fun t ↦ if h : γ t ∈ G.openRaySet r' then (Classical.choose h).1 else 0
  have hτ_pos : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), 0 < τ t := by
    intro t ht; have hm := h_in_open t ht; dsimp only [τ]; split_ifs
    exact (Classical.choose hm).2
  have hτ_eq : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), G.rayMap r' (τ t) = γ t := by
    intro t ht; have hm := h_in_open t ht; dsimp only [τ]; split_ifs
    rw [G.rayMap_coe_Ioi r' (Classical.choose hm)]
    exact Classical.choose_spec hm
  have hτ_dist0 : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), |τ t - t₀.1| = |t - s₀| := by
    intro t ht
    have hd := G.dist_rayMap_eq_abs_sub r' t₀.2.le (hτ_pos t ht).le
    rw [G.rayMap_coe_Ioi r' t₀, ← hγ₀, hτ_eq t ht, hiso s₀ hs₀_mem t ht] at hd
    exact hd.symm
  have hτ_dist : ∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
      |τ t₂ - τ t₁| = |t₂ - t₁| := by
    intro t₁ ht₁ t₂ ht₂
    have hd := G.dist_rayMap_eq_abs_sub r' (hτ_pos t₁ ht₁).le (hτ_pos t₂ ht₂).le
    rw [hτ_eq t₁ ht₁, hτ_eq t₂ ht₂, hiso t₁ ht₁ t₂ ht₂] at hd
    exact hd.symm
  have hr_mem : s₀ + ε ∈ Set.Icc (s₀ - ε) (s₀ + ε) := ⟨by linarith, le_rfl⟩
  have hr_eq : |τ (s₀ + ε) - t₀.1| = ε := by
    rw [hτ_dist0 (s₀ + ε) hr_mem, add_sub_cancel_left, abs_of_pos hε]
  rcases eq_or_eq_neg_of_abs_eq hr_eq with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
    have hτt_le : τ t ≤ t₀.1 + ε := by
      have := hτ_dist0 t ht
      have ht_le : |t - s₀| ≤ ε := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      linarith [(abs_le.mp (this.le.trans ht_le)).2]
    have hpair := hτ_dist t ht (s₀ + ε) hr_mem
    have hτr : τ (s₀ + ε) = t₀.1 + ε := by linarith
    rw [hτr, abs_of_nonneg (by linarith : 0 ≤ t₀.1 + ε - τ t),
      abs_of_nonneg (by linarith [ht.2] : 0 ≤ s₀ + ε - t)] at hpair
    have hlin : t₀.1 + ((1 : ℤ) : ℝ) * (t - s₀) = τ t := by push_cast; linarith
    rw [hlin]
    exact ⟨(hτ_pos t ht).le, (hτ_eq t ht).symm⟩
  · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
    have hτt_ge : t₀.1 - ε ≤ τ t := by
      have := hτ_dist0 t ht
      have ht_le : |t - s₀| ≤ ε := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      linarith [(abs_le.mp (this.le.trans ht_le)).1]
    have hpair := hτ_dist t ht (s₀ + ε) hr_mem
    have hτr : τ (s₀ + ε) = t₀.1 - ε := by linarith
    rw [hτr, abs_of_nonpos (by linarith : t₀.1 - ε - τ t ≤ 0),
      abs_of_nonneg (by linarith [ht.2] : 0 ≤ s₀ + ε - t)] at hpair
    have hlin : t₀.1 + ((-1 : ℤ) : ℝ) * (t - s₀) = τ t := by push_cast; linarith
    rw [hlin]
    exact ⟨(hτ_pos t ht).le, (hτ_eq t ht).symm⟩

/-- For an interior point `x = codSub.pointIso (codSub.model.graph.rayMap r s)` (`s > 0`) of an
infinite leaf edge `r` of `codSub` and a cellular model map `domSub → codSub` for
`constructedFun ψ hψ` (with `domSub` containing all vertices of `Γ₂`), the chip-firing move
`ψ (cfPoint Γ₁ x s hs)` at the endpoint distance `l_x = dist x v = s` satisfies the admissibility
condition `IsValidCfPointLevel`. -/
theorem isValidCfPointLevel_ray_of_cellularModelMap
    {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (domSub : Γ₂.Subdivision) (codSub : Γ₁.Subdivision)
    (hcell : TropicalCurve.CellularModelMap domSub codSub (constructedFun ψ hψ))
    (hV₂ : ∀ v : Γ₂.V, ∃ w : domSub.model.V, domSub.pointIso (.vertex w) = .vertex v)
    (r : codSub.model.Ray) {s : ℝ} (hs : 0 < s) :
    IsValidCfPointLevel ψ (codSub.pointIso (codSub.model.graph.rayMap r s)) s hs := by
  let x := codSub.pointIso (codSub.model.graph.rayMap r s)
  have hpb : ∀ z' : Γ₂.ExtPoint,
      (ψ (cfPoint Γ₁ x s hs)).eval z' =
        (cfPoint Γ₁ x s hs).eval (constructedFun ψ hψ z') := by
    intro z'
    have h := congrArg (fun f : Rat Γ₂ ↦ f.eval z')
      (pullback_constructedMorphism_cfPoint ψ hψ x s hs)
    rw [TropicalCurve.Morphism.eval_pullback, constructedMorphism_apply] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · intro z'
    rw [hpb z']
    cases constructedFun ψ hψ z' with
    | finite q =>
      rw [eval_cfPoint_finite]
      refine ⟨?_, ?_⟩
      · rw [EReal.coe_le_coe_iff]; exact neg_le_neg (min_le_right _ _)
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact neg_nonpos.mpr (le_min dist_nonneg hs.le)
    | infty r_inf =>
      rw [eval_cfPoint_infty]
      refine ⟨le_rfl, ?_⟩
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith
  · intro x' ⟨hgt, hlt⟩
    rw [hpb x'] at hgt hlt
    cases hφx' : constructedFun ψ hψ x' with
    | infty r_inf =>
      rw [hφx', eval_cfPoint_infty] at hgt
      exact absurd hgt (lt_irrefl _)
    | finite q =>
      rw [hφx', eval_cfPoint_finite] at hgt hlt
      rw [EReal.coe_lt_coe_iff] at hgt
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
      have hdxq_lt : dist x q < s := by
        by_contra hge; rw [min_eq_right (not_lt.mp hge)] at hgt; linarith
      have hdxq_pos : 0 < dist x q := by
        rw [min_eq_left hdxq_lt.le] at hlt; linarith
      let q' := codSub.pointIso.symm q
      have hq'_dist : dist (codSub.model.graph.rayMap r s) q' = dist x q := by
        rw [← codSub.pointIso.dist_eq, codSub.pointIso.apply_symm_apply]
      have hq'_in : q' ∈ codSub.model.graph.openRaySet r := by
        by_contra hout
        have hle := codSub.model.graph.le_dist_ray_of_notMem_openRaySet r ⟨s, hs⟩ hout
        rw [← codSub.model.graph.rayMap_coe_Ioi r ⟨s, hs⟩, hq'_dist] at hle; linarith
      rcases hq'_in with ⟨u₀, hu₀⟩
      have hu₀_dist : |u₀.1 - s| = dist x q := by
        have hd := codSub.model.graph.dist_rayMap_eq_abs_sub r hs.le u₀.2.le
        rw [codSub.model.graph.rayMap_coe_Ioi r u₀, hu₀, hq'_dist] at hd; exact hd.symm
      rcases hcell with ⟨hcellV, hcellE, hcellR⟩
      have hψ_eval :
          (codSub.extPointEquiv.symm ∘ constructedFun ψ hψ ∘ domSub.extPointEquiv)
            (domSub.extPointEquiv.symm x') = .finite (.ray r u₀) := by
        dsimp only [Function.comp_apply]
        rw [domSub.extPointEquiv.apply_symm_apply, hφx',
          TropicalCurve.Subdivision.extPointEquiv_symm_finite, hu₀]
      have hx'_ray : ∃ (r' : domSub.model.Ray) (t₀ : Set.Ioi (0 : ℝ)),
          domSub.extPointEquiv.symm x' = .finite (.ray r' t₀) := by
        cases hdom : domSub.extPointEquiv.symm x' with
        | infty r' =>
          rw [hdom] at hψ_eval
          rcases hcellR r' with ⟨v', hv', _⟩ | ⟨r'', _, _, hr'', _⟩
          · rw [hv'] at hψ_eval; cases hψ_eval
          · rw [hr''] at hψ_eval; cases hψ_eval
        | finite p' =>
          cases p' with
          | vertex w' =>
            rw [hdom] at hψ_eval
            obtain ⟨v', hv'⟩ := hcellV w'; rw [hv'] at hψ_eval; cases hψ_eval
          | edge e' τ =>
            rw [hdom] at hψ_eval
            rcases hcellE e' with ⟨v', hv'⟩ | ⟨e'', d, hd, hlen, hdir⟩
            · have h1 := hv' τ.1 ⟨τ.2.1.le, τ.2.2.le⟩
              rw [domSub.model.graph.edgeMap_coe_Ioo e' τ] at h1
              rw [h1] at hψ_eval; cases hψ_eval
            · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
              rcases hdir with hpos | hneg
              · have h1 := hpos τ.1 ⟨τ.2.1.le, τ.2.2.le⟩
                have hdτ : (d : ℝ) * τ.1 ∈ Set.Ioo 0 (codSub.model.graph.edgeLen e'') :=
                  ⟨mul_pos hd_pos τ.2.1, by nlinarith [τ.2.2, hlen]⟩
                rw [domSub.model.graph.edgeMap_coe_Ioo e' τ,
                  codSub.model.graph.edgeMap_of_mem_Ioo e'' hdτ] at h1
                rw [h1] at hψ_eval; cases hψ_eval
              · have h1 := hneg τ.1 ⟨τ.2.1.le, τ.2.2.le⟩
                have hdτ : codSub.model.graph.edgeLen e'' - (d : ℝ) * τ.1 ∈
                    Set.Ioo 0 (codSub.model.graph.edgeLen e'') :=
                  ⟨by nlinarith [τ.2.2, hlen], by nlinarith [τ.2.1, hd_pos]⟩
                rw [domSub.model.graph.edgeMap_coe_Ioo e' τ,
                  codSub.model.graph.edgeMap_of_mem_Ioo e'' hdτ] at h1
                rw [h1] at hψ_eval; cases hψ_eval
          | ray r' t₀ => exact ⟨r', t₀, rfl⟩
      rcases hx'_ray with ⟨r', t₀, hdom_eq⟩
      have hx'_eq : x' = .finite (domSub.pointIso (.ray r' t₀)) := by
        simpa [TropicalCurve.Subdivision.extPointEquiv_finite] using
          congrArg domSub.extPointEquiv hdom_eq
      have hcell_r' : ∃ d : ℕ, 0 < d ∧
          ∀ t : ℝ, 0 ≤ t →
            0 ≤ u₀.1 + (d : ℝ) * (t - t₀.1) ∧
            constructedFun ψ hψ (.finite (domSub.pointIso (domSub.model.graph.rayMap r' t))) =
              .finite (codSub.pointIso
                (codSub.model.graph.rayMap r (u₀.1 + (d : ℝ) * (t - t₀.1)))) := by
        rcases hcellR r' with ⟨v', _, hv'⟩ | ⟨r'', d, hd, _, hr''⟩
        · exfalso
          have h1 := hv' t₀.1 t₀.2.le
          rw [domSub.model.graph.rayMap_coe_Ioi r' t₀, ← hdom_eq] at h1
          rw [h1] at hψ_eval; cases hψ_eval
        · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
          have h1 := hr'' t₀.1 t₀.2.le
          rw [domSub.model.graph.rayMap_coe_Ioi r' t₀, ← hdom_eq,
            codSub.model.graph.rayMap_of_pos r'' (mul_pos hd_pos t₀.2)] at h1
          rw [h1] at hψ_eval
          injection hψ_eval with hpt
          injection hpt with hr_eq hval
          subst hr_eq
          have hdt₀_eq : (d : ℝ) * t₀.1 = u₀.1 := Subtype.mk.inj hval
          refine ⟨d, hd, fun t ht ↦ ?_⟩
          have hlin : u₀.1 + (d : ℝ) * (t - t₀.1) = (d : ℝ) * t := by linarith
          rw [hlin]
          refine ⟨mul_nonneg hd_pos.le ht, ?_⟩
          simpa [Function.comp_apply, TropicalCurve.Subdivision.extPointEquiv_finite] using
            congrArg codSub.extPointEquiv (hr'' t ht)
      rcases hcell_r' with ⟨d, hd, hcell_lin⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have haff_of_iso : ∀ (γ : ℝ → Γ₂.graph.Point) (s₀ ε : ℝ),
          0 < ε → ε < t₀.1 → (d : ℝ) * ε < min |u₀.1 - s| (s - |u₀.1 - s|) →
          γ s₀ = domSub.pointIso (.ray r' t₀) →
          (∀ t₁ ∈ Set.Icc (s₀ - ε) (s₀ + ε), ∀ t₂ ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            dist (γ t₁) (γ t₂) = |t₂ - t₁|) →
          ∃ (m : ℤ) (c : ℝ), m ≠ 0 ∧
            ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
              (ψ (cfPoint Γ₁ x s hs)).eval (.finite (γ t)) =
                (((m : ℝ) * t + c : ℝ) : EReal) := by
        intro γ s₀ ε hε hε' hε_d hγ₀ hiso
        obtain ⟨σ, hσ_sign, hσ⟩ := local_isometry_to_ray domSub.model.graph r' t₀
          (fun t ↦ domSub.pointIso.symm (γ t)) s₀ ε hε hε'
          (by rw [hγ₀, domSub.pointIso.symm_apply_apply])
          (fun t₁ ht₁ t₂ ht₂ ↦ by rw [domSub.pointIso.symm.dist_eq, hiso t₁ ht₁ t₂ ht₂])
        have hσ_abs : |(σ : ℝ)| = 1 := by rcases hσ_sign with rfl | rfl <;> norm_num
        have hΔ_le : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            |(d : ℝ) * (σ : ℝ) * (t - s₀)| ≤ (d : ℝ) * ε := by
          intro t ht
          rw [abs_mul, abs_mul, hσ_abs, abs_of_pos hd_pos, mul_one]
          have ht_le : |t - s₀| ≤ ε := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          exact mul_le_mul_of_nonneg_left ht_le hd_pos.le
        have h_eval_abs : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            (ψ (cfPoint Γ₁ x s hs)).eval (.finite (γ t)) =
              (((-|(u₀.1 - s) + (d : ℝ) * (σ : ℝ) * (t - s₀)| : ℝ)) : EReal) := by
          intro t ht
          obtain ⟨hτ_nn, hτ_eq⟩ := hσ t ht
          obtain ⟨hu_nn, hφ_eq⟩ := hcell_lin (t₀.1 + (σ : ℝ) * (t - s₀)) hτ_nn
          have hγ_eq : γ t = domSub.pointIso
              (domSub.model.graph.rayMap r' (t₀.1 + (σ : ℝ) * (t - s₀))) := by
            simpa using congrArg domSub.pointIso hτ_eq
          let ut := u₀.1 + (d : ℝ) * (t₀.1 + (σ : ℝ) * (t - s₀) - t₀.1)
          have hut_eq : ut - s = (u₀.1 - s) + (d : ℝ) * (σ : ℝ) * (t - s₀) := by
            dsimp only [ut]; ring
          have hut_lt : |ut - s| < s := by
            rw [hut_eq]
            calc |(u₀.1 - s) + (d : ℝ) * (σ : ℝ) * (t - s₀)|
                ≤ |u₀.1 - s| + |(d : ℝ) * (σ : ℝ) * (t - s₀)| := abs_add_le _ _
              _ ≤ |u₀.1 - s| + (d : ℝ) * ε := add_le_add le_rfl (hΔ_le t ht)
              _ < s := by linarith [min_le_right |u₀.1 - s| (s - |u₀.1 - s|)]
          rw [hpb, hγ_eq, hφ_eq, eval_cfPoint_finite]
          have hdist_eq : dist x (codSub.pointIso (codSub.model.graph.rayMap r ut)) =
              |ut - s| := by
            dsimp only [x]
            rw [codSub.pointIso.dist_eq, codSub.model.graph.dist_rayMap_eq_abs_sub r hs.le hu_nn]
          rw [hdist_eq, min_eq_left hut_lt.le, hut_eq]
        have hstep_lt : ∀ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
            |(d : ℝ) * (σ : ℝ) * (t - s₀)| < |u₀.1 - s| := fun t ht ↦ by
          linarith [hΔ_le t ht, min_le_left |u₀.1 - s| (s - |u₀.1 - s|)]
        have hne_coeff : (d : ℤ) * σ ≠ 0 := by
          have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
          rcases hσ_sign with rfl | rfl <;> omega
        rcases lt_or_gt_of_ne (show u₀.1 - s ≠ 0 by
            intro h0; rw [h0, abs_zero] at hu₀_dist; linarith) with hneg | hpos
        · refine ⟨(d : ℤ) * σ, (u₀.1 - s) - (d : ℝ) * (σ : ℝ) * s₀, hne_coeff, fun t ht ↦ ?_⟩
          rw [h_eval_abs t ht]
          have hstep := hstep_lt t ht; rw [abs_of_neg hneg] at hstep
          have hsum_neg : (u₀.1 - s) + (d : ℝ) * (σ : ℝ) * (t - s₀) < 0 := by
            linarith [(abs_lt.mp hstep).2]
          rw [abs_of_neg hsum_neg, neg_neg]; congr 1; push_cast; ring
        · refine ⟨-((d : ℤ) * σ), -(u₀.1 - s) + (d : ℝ) * (σ : ℝ) * s₀,
            neg_ne_zero.mpr hne_coeff, fun t ht ↦ ?_⟩
          rw [h_eval_abs t ht]
          have hstep := hstep_lt t ht; rw [abs_of_pos hpos] at hstep
          have hsum_pos : 0 < (u₀.1 - s) + (d : ℝ) * (σ : ℝ) * (t - s₀) := by
            linarith [(abs_lt.mp hstep).1]
          rw [abs_of_pos hsum_pos]; congr 1; push_cast; ring
      have hmin_gap_pos : 0 < min |u₀.1 - s| (s - |u₀.1 - s|) :=
        lt_min (by linarith) (by linarith)
      cases hp : domSub.pointIso (.ray r' t₀) with
      | vertex v₂ =>
        exfalso
        obtain ⟨w₂, hw₂⟩ := hV₂ v₂
        cases domSub.pointIso.injective (hp.trans hw₂.symm)
      | edge e₂ s₀ =>
        left
        refine ⟨e₂, s₀, by rw [hx'_eq, hp], ?_⟩
        let L₂ := Γ₂.graph.edgeLen e₂
        let ε := min (min t₀.1 (min s₀.1 (L₂ - s₀.1)))
          (min |u₀.1 - s| (s - |u₀.1 - s|) / (d : ℝ)) / 4
        have hε_pos : 0 < ε := div_pos (lt_min (lt_min t₀.2
          (lt_min s₀.2.1 (sub_pos.mpr s₀.2.2))) (div_pos hmin_gap_pos hd_pos)) (by norm_num)
        have hε_t₀ : ε < t₀.1 := by
          have h1 : ε ≤ t₀.1 / 4 :=
            div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
          linarith [t₀.2]
        have hε_s₀ : ε ≤ min s₀.1 (L₂ - s₀.1) / 4 :=
          div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
        have hε_d : (d : ℝ) * ε < min |u₀.1 - s| (s - |u₀.1 - s|) := by
          have h1 : ε ≤ min |u₀.1 - s| (s - |u₀.1 - s|) / (d : ℝ) / 4 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have h2 : (d : ℝ) * ε ≤ min |u₀.1 - s| (s - |u₀.1 - s|) / 4 :=
            (mul_le_mul_of_nonneg_left h1 hd_pos.le).trans_eq (by field_simp)
          linarith
        have hu0 : 0 ≤ s₀.1 - ε := by linarith [min_le_left s₀.1 (L₂ - s₀.1), hε_s₀, s₀.2.1]
        have hvL : s₀.1 + ε ≤ L₂ := by linarith [min_le_right s₀.1 (L₂ - s₀.1), hε_s₀, s₀.2.2]
        have hiso₂ : ∀ t₁ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε), ∀ t₂ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε),
            dist (Γ₂.graph.edgeMap e₂ t₁) (Γ₂.graph.edgeMap e₂ t₂) = |t₂ - t₁| := by
          intro t₁ ht₁ t₂ ht₂
          refine Γ₂.graph.dist_edgeMap_eq_abs_sub_of_le_half e₂
            ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
            ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ ?_
          have hmin_half : min s₀.1 (L₂ - s₀.1) ≤ L₂ / 2 := by
            rcases le_total s₀.1 (L₂ - s₀.1) with h | h
            · rw [min_eq_left h]; linarith
            · rw [min_eq_right h]; linarith
          rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        obtain ⟨m, c, hmne, hmc⟩ := haff_of_iso (Γ₂.graph.edgeMap e₂) s₀.1 ε hε_pos hε_t₀ hε_d
          (by rw [Γ₂.graph.edgeMap_coe_Ioo e₂ s₀, ← hp]) hiso₂
        exact ⟨s₀.1 - ε, s₀.1 + ε, m, c, hu0, by linarith, by linarith, hvL, hmne, hmc⟩
      | ray r₂ s₀ =>
        right
        refine ⟨r₂, s₀, by rw [hx'_eq, hp], ?_⟩
        let ε := min (min t₀.1 s₀.1) (min |u₀.1 - s| (s - |u₀.1 - s|) / (d : ℝ)) / 4
        have hε_pos : 0 < ε :=
          div_pos (lt_min (lt_min t₀.2 s₀.2) (div_pos hmin_gap_pos hd_pos)) (by norm_num)
        have hε_t₀ : ε < t₀.1 := by
          have h1 : ε ≤ t₀.1 / 4 :=
            div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
          linarith [t₀.2]
        have hε_s₀ : ε ≤ s₀.1 / 4 :=
          div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
        have hε_d : (d : ℝ) * ε < min |u₀.1 - s| (s - |u₀.1 - s|) := by
          have h1 : ε ≤ min |u₀.1 - s| (s - |u₀.1 - s|) / (d : ℝ) / 4 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have h2 : (d : ℝ) * ε ≤ min |u₀.1 - s| (s - |u₀.1 - s|) / 4 :=
            (mul_le_mul_of_nonneg_left h1 hd_pos.le).trans_eq (by field_simp)
          linarith
        have hu0 : 0 ≤ s₀.1 - ε := by linarith [s₀.2]
        have hiso₂ : ∀ t₁ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε), ∀ t₂ ∈ Set.Icc (s₀.1 - ε) (s₀.1 + ε),
            dist (Γ₂.graph.rayMap r₂ t₁) (Γ₂.graph.rayMap r₂ t₂) = |t₂ - t₁| := fun t₁ ht₁ t₂ ht₂ ↦
          Γ₂.graph.dist_rayMap_eq_abs_sub r₂ (by linarith [ht₁.1]) (by linarith [ht₂.1])
        obtain ⟨m, c, hmne, hmc⟩ := haff_of_iso (Γ₂.graph.rayMap r₂) s₀.1 ε hε_pos hε_t₀ hε_d
          (by rw [Γ₂.graph.rayMap_coe_Ioi r₂ s₀, ← hp]) hiso₂
        exact ⟨s₀.1 - ε, s₀.1 + ε, m, c, hu0, by linarith, by linarith, hmne, hmc⟩

/-- Lemma 3.21: There exist loopless models `domSub` of $\Gamma_2$ and
`codSub` of $\Gamma_1$ realizing $\varphi : \Gamma_2 \to \Gamma_1$ as a cellular model map
(as in Claim 3.19) such that for every edge of `codSub`—both bounded edges $e$
with endpoints $v, w$ and $l_x = \min(\mathrm{dist}(x, v), \mathrm{dist}(x, w))$ and infinite
leaf edges $r$ with $l_x = \mathrm{dist}(x, v) = s > 0$—and every interior point $x$, the
function $\psi(\mathrm{CF}(\{x\}, l_x))$ satisfies Claim 3.7. -/
theorem exists_model_isValidCfPointLevel_edge_interior
    {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    ∃ (domSub : Γ₂.Subdivision) (codSub : Γ₁.Subdivision),
      TropicalCurve.CellularModelMap domSub codSub (constructedFun ψ hψ) ∧
      (∀ (e : codSub.model.BEdge) {s : ℝ}
        (hs : s ∈ Set.Ioo 0 (codSub.model.graph.edgeLen e)),
        let x := codSub.pointIso (codSub.model.graph.edgeMap e s)
        let v := codSub.pointIso (.vertex (codSub.model.graph.src e))
        let w := codSub.pointIso (.vertex (codSub.model.graph.tgt e))
        IsValidCfPointLevel ψ x (min (dist x v) (dist x w))
          (edge_interior_min_endpoint_dist_pos codSub e hs)) ∧
      (∀ (r : codSub.model.Ray) {s : ℝ} (hs : 0 < s),
        IsValidCfPointLevel ψ (codSub.pointIso (codSub.model.graph.rayMap r s)) s hs) := by
  obtain ⟨domSub, codSub, hcell, hV₂⟩ :=
    exists_cellularModelMap_constructedFun_refining_vertices ψ hψ
  exact ⟨domSub, codSub, hcell,
    fun e _ hs ↦ isValidCfPointLevel_of_cellularModelMap ψ hψ domSub codSub hcell hV₂ e hs,
    fun r _ hs ↦ isValidCfPointLevel_ray_of_cellularModelMap ψ hψ domSub codSub hcell hV₂ r hs⟩

end EdgeInteriorLevels

end Papers.arxiv_2304_03508
