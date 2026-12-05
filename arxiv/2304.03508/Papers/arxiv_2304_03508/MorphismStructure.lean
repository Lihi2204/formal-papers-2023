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

public import Papers.arxiv_2304_03508.SubdivisionRefinement

/-!
# Morphism Structure and Theorem 1.1

This module proves that the induced map $\varphi : \Gamma_2 \to \Gamma_1$ constructed from an
injective $\boldsymbol{T}$-algebra homomorphism $\psi : \mathrm{Rat}(\Gamma_1) \hookrightarrow
\mathrm{Rat}(\Gamma_2)$ is a morphism of tropical curves and establishes
the main theorem.

## Main declarations

- `isMorphism_constructedFun`: Claim 3.19, showing
  `TropicalCurve.IsMorphism (constructedFun ψ hψ)`.
- `constructedMorphism`: The bundled `TropicalCurve.Morphism Γ₂ Γ₁` induced by `ψ`.
- `existsUnique_surjective_morphism_of_injective`: Theorem 1.1, proving existence
  and uniqueness of the surjective tropical curve morphism
  $\varphi : \Gamma_2 \twoheadrightarrow \Gamma_1$.

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl15}` (Claim 3.19: $\varphi$ is a morphism of tropical curves).
  - `\label{thm1}` (Theorem 1.1: existence and uniqueness of the surjective morphism $\varphi$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

section MorphismStructure

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Claim 3.19: There exist loopless subdivisions `domSub` of $\Gamma_2$
(refining all vertices of $\Gamma_2$) and `codSub` of $\Gamma_1$ realizing
$\varphi : \Gamma_2 \to \Gamma_1$ as a cellular model map (`TropicalCurve.CellularModelMap`). -/
theorem exists_cellularModelMap_constructedFun_refining_vertices
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    ∃ (domSub : Γ₂.Subdivision) (codSub : Γ₁.Subdivision),
      TropicalCurve.CellularModelMap domSub codSub (constructedFun ψ hψ) ∧
      ∀ v : Γ₂.V, ∃ w : domSub.model.V, domSub.pointIso (.vertex w) = .vertex v := by
  classical
  let φ := constructedFun ψ hψ
  let φ_fin := constructedFiniteFun ψ hψ
  obtain ⟨sub₂₁, h_edge_speed, h_ray_tail, hV_sub₂₁⟩ := exists_constant_speed_subdivision ψ hψ
  choose d_edge hd_edge using h_edge_speed
  -- Step 1: Codomain vertex refinement `codSub` on `Γ₁`
  let rayTargetPt : sub₂₁.model.Ray → Γ₁.graph.Point := fun r ↦
    if h : ∃ p₀ : Γ₁.graph.Point,
      φ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
      ∀ t ≥ 0, φ (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) = .finite p₀
    then h.choose
    else
      let h2 := (h_ray_tail r).resolve_left h
      Γ₁.graph.rayMap h2.choose h2.choose_spec.choose_spec.choose
  let P₁ : Finset Γ₁.graph.Point :=
    (Finset.univ.image fun v : Γ₁.V ↦ (.vertex v : Γ₁.graph.Point)) ∪
    (Finset.univ.image fun v : sub₂₁.model.V ↦ φ_fin (sub₂₁.pointIso (.vertex v))) ∪
    (Finset.univ.image rayTargetPt)
  obtain ⟨codSub, hP₁_sub₀⟩ := TropicalCurve.exists_loopless_subdivision_containing Γ₁ P₁
  let P₁_aug : Finset Γ₁.graph.Point :=
    Finset.univ.image fun w : codSub.model.V ↦ codSub.pointIso (.vertex w)
  have hP₁_to_aug : ∀ x ∈ P₁, x ∈ P₁_aug := by
    intro x hx
    obtain ⟨w, hw⟩ := hP₁_sub₀ x hx
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩
  have hP₁_sub : ∀ x ∈ P₁_aug, ∃ v : codSub.model.V, codSub.pointIso (.vertex v) = x := by
    intro x hx
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx
    exact ⟨w, hw⟩
  have hP₁_inv : ∀ w : codSub.model.V, codSub.pointIso (.vertex w) ∈ P₁_aug := fun w ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ w)
  have hcod_ray_zero : ∀ r₀' : codSub.model.Ray, ∃ A₁ : ℝ, 0 ≤ A₁ ∧
      ∀ t : ℝ, 0 ≤ t →
        codSub.pointIso (codSub.model.graph.rayMap r₀' t) =
          Γ₁.graph.rayMap (codSub.rayEquiv r₀') (A₁ + t) :=
    refinement_rayMap_zero_start codSub fun v ↦
      hP₁_sub₀ (.vertex v) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  choose A₁_cod hA₁_cod_nn hA₁_cod using hcod_ray_zero
  -- Step 2: Domain vertex refinement `domSub` on `Γ₂`
  let hasEdgeHit (e : sub₂₁.model.BEdge) (w : codSub.model.V) : Prop :=
    ∃ t ∈ Set.Ioo 0 (sub₂₁.model.graph.edgeLen e),
      φ_fin (sub₂₁.pointIso (sub₂₁.model.graph.edgeMap e t)) = codSub.pointIso (.vertex w)
  let edgeHits (e : sub₂₁.model.BEdge) : Finset sub₂₁.model.graph.Point :=
    if hd : 0 < d_edge e then
      (Finset.univ.filter (fun w : codSub.model.V ↦ hasEdgeHit e w)).image
        (fun w ↦ if h : hasEdgeHit e w then sub₂₁.model.graph.edgeMap e h.choose else
          .vertex (sub₂₁.model.graph.src e))
    else ∅
  let rayCut (r : sub₂₁.model.Ray) : ℝ :=
    if h : ∃ p₀ : Γ₁.graph.Point,
      φ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
      ∀ t ≥ 0, φ (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) = .finite p₀
    then 0
    else
      let h2 := (h_ray_tail r).resolve_left h
      let r₀ := h2.choose
      let d_r := h2.choose_spec.choose
      let S_r := h2.choose_spec.choose_spec.choose
      let r₀' := codSub.rayEquiv.symm r₀
      max 0 ((A₁_cod r₀' - S_r) / (d_r : ℝ))
  let hasRayHit (r : sub₂₁.model.Ray) (w : codSub.model.V) : Prop :=
    ∃ t ∈ Set.Ioo 0 (rayCut r),
      φ_fin (sub₂₁.pointIso (sub₂₁.model.graph.rayMap r t)) = codSub.pointIso (.vertex w)
  let rayHits (r : sub₂₁.model.Ray) : Finset sub₂₁.model.graph.Point :=
    if hcut : 0 < rayCut r then
      insert (sub₂₁.model.graph.rayMap r (rayCut r))
        ((Finset.univ.filter (fun w : codSub.model.V ↦ hasRayHit r w)).image
          (fun w ↦ if h : hasRayHit r w then sub₂₁.model.graph.rayMap r h.choose else
            .vertex (sub₂₁.model.graph.rayOrigin r)))
    else ∅
  let P₂₁ : Finset sub₂₁.model.graph.Point :=
    (Finset.univ.image fun v : sub₂₁.model.V ↦ (.vertex v : sub₂₁.model.graph.Point)) ∪
    (Finset.univ.biUnion edgeHits) ∪
    (Finset.univ.biUnion rayHits)
  obtain ⟨ref₃, hP₂₁_sub, hP₂₁_inv, _⟩ :=
    exists_refinement_of_loopless sub₂₁.model sub₂₁.loopless P₂₁
    (fun v ↦ Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  have href₃_ray_zero : ∀ r' : ref₃.model.Ray, ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ t : ℝ, 0 ≤ t →
        ref₃.pointIso (ref₃.model.graph.rayMap r' t) =
          sub₂₁.model.graph.rayMap (ref₃.rayEquiv r') (B₁ + t) :=
    refinement_rayMap_zero_start ref₃ fun v ↦
      hP₂₁_sub (.vertex v) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
  choose B₁_ref₃ hB₁_ref₃_nn hB₁_ref₃ using href₃_ray_zero
  let domSub := composeSubdivisions sub₂₁ ref₃
  -- Every point of `P₂₁` maps into `P₁_aug` under `φ_fin ∘ sub₂₁.pointIso`
  have hP₂₁_maps_to_P₁ : ∀ x ∈ P₂₁, φ_fin (sub₂₁.pointIso x) ∈ P₁_aug := by
    intro x hx
    simp only [P₂₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hx
    rcases hx with (⟨v, rfl⟩ | ⟨e, he⟩) | ⟨r, hr⟩
    · exact hP₁_to_aug _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
    · dsimp only [edgeHits] at he
      split_ifs at he with hd
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨w, hw, rfl⟩
        rw [dite_eq_left hw, hw.choose_spec.2]
        exact hP₁_inv w
      · simp at he
    · dsimp only [rayHits] at hr
      split_ifs at hr with hcut
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hr
        rcases hr with rfl | ⟨w, hw, rfl⟩
        · by_cases hleft : ∃ p₀ : Γ₁.graph.Point,
              φ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
              ∀ t ≥ 0, φ (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) = .finite p₀
          · exfalso
            have hrc0 : rayCut r = 0 := by
              dsimp only [rayCut]; exact dite_eq_left hleft
            linarith
          · have h2 := (h_ray_tail r).resolve_left hleft
            let r₀ := h2.choose
            let d_r := h2.choose_spec.choose
            let S_r := h2.choose_spec.choose_spec.choose
            let r₀' := codSub.rayEquiv.symm r₀
            have hrc_eq : rayCut r = max 0 ((A₁_cod r₀' - S_r) / (d_r : ℝ)) := by
              dsimp only [rayCut]; exact dite_eq_right hleft
            have hfin_r := h2.choose_spec.choose_spec.choose_spec.2.2.2 (rayCut r) hcut.le
            change constructedFun ψ hψ
              (.finite (sub₂₁.pointIso (sub₂₁.model.graph.rayMap r (rayCut r)))) = _ at hfin_r
            rw [constructedFun_finite] at hfin_r
            dsimp only [φ_fin]
            rw [TropicalCurve.ExtPoint.finite.inj hfin_r]
            have hd_pos : (0 : ℝ) < (d_r : ℝ) :=
              Nat.cast_pos.mpr h2.choose_spec.choose_spec.choose_spec.1
            have hrc_val : rayCut r = (A₁_cod r₀' - S_r) / (d_r : ℝ) := by
              rw [hrc_eq] at hcut ⊢
              exact max_eq_right (le_of_lt ((lt_max_iff.mp hcut).resolve_left (lt_irrefl 0)))
            have harg : S_r + (d_r : ℝ) * rayCut r = A₁_cod r₀' := by
              rw [hrc_val, mul_div_cancel₀ _ hd_pos.ne']; ring
            have horig := hA₁_cod r₀' 0 le_rfl
            rw [codSub.model.graph.rayMap_zero, add_zero, codSub.rayEquiv.apply_symm_apply] at horig
            rw [harg, ← horig]
            exact hP₁_inv (codSub.model.graph.rayOrigin r₀')
        · rw [dite_eq_left hw, hw.choose_spec.2]
          exact hP₁_inv w
      · simp at hr
  -- Verify `CellularModelMap domSub codSub φ` and vertex refinement of `Γ₂.V`
  refine ⟨domSub, codSub, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := hP₁_sub _ (hP₂₁_maps_to_P₁ _ (hP₂₁_inv v))
    refine ⟨w, ?_⟩
    change codSub.extPointEquiv.symm
      (constructedFun ψ hψ (.finite (domSub.pointIso (.vertex v)))) = .finite (.vertex w)
    rw [constructedFun_finite]
    change TropicalCurve.ExtPoint.finite
      (codSub.pointIso.symm (φ_fin (domSub.pointIso (.vertex v)))) = .finite (.vertex w)
    congr 1
    exact codSub.pointIso.symm_apply_eq.mpr hw.symm
  · intro e'
    let L' := domSub.model.graph.edgeLen e'
    have hL' : 0 < L' := domSub.model.graph.edgeLen_pos e'
    let β : ℝ → sub₂₁.model.graph.Point := fun t ↦ ref₃.pointIso (domSub.model.graph.edgeMap e' t)
    have hβ_cont : ContinuousOn β (Set.Icc 0 L') :=
      ref₃.pointIso.continuous.continuousOn.comp
        (domSub.model.graph.continuous_edgeMap e').continuousOn (fun _ _ ↦ Set.mem_univ _)
    have hβ_no_vert : ∀ t ∈ Set.Ioo 0 L', ∀ v : sub₂₁.model.V, β t ≠ .vertex v := by
      intro t ht v hβv
      obtain ⟨w, hw⟩ := hP₂₁_sub (.vertex v)
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
      have hinj := ref₃.pointIso.injective (hβv.trans hw.symm)
      rw [domSub.model.graph.edgeMap_of_mem_Ioo e' ht] at hinj
      cases hinj
    -- Endpoints of `e'` map to vertices of `codSub.model`
    have hend_vert : ∀ x ∈ Set.Icc 0 L', β x ∈ P₂₁ →
        ∃ w : codSub.model.V,
          codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' x))) =
            .vertex w := by
      intro x _ hxP
      obtain ⟨w, hw⟩ := hP₁_sub _ (hP₂₁_maps_to_P₁ _ hxP)
      exact ⟨w, codSub.pointIso.symm_apply_eq.mpr hw.symm⟩
    have hu_vert := hend_vert 0 ⟨le_rfl, hL'.le⟩ (by
      have h0 : β 0 = ref₃.pointIso (.vertex (ref₃.model.graph.src e')) := by
        dsimp only [β]
        rw [domSub.model.graph.edgeMap_zero e']
        rfl
      rw [h0]; exact hP₂₁_inv (ref₃.model.graph.src e'))
    have hv_vert := hend_vert L' ⟨hL'.le, le_rfl⟩ (by
      have hL_pt : β L' = ref₃.pointIso (.vertex (ref₃.model.graph.tgt e')) := by
        dsimp only [β, L']
        rw [domSub.model.graph.edgeMap_edgeLen e']
        rfl
      rw [hL_pt]; exact hP₂₁_inv (ref₃.model.graph.tgt e'))
    have hα_cont : ContinuousOn
        (fun t ↦ codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t))))
        (Set.Icc 0 L') :=
      (codSub.pointIso.symm.continuous.comp ((continuous_constructedFiniteFun ψ hψ).comp
        (domSub.pointIso.continuous.comp (domSub.model.graph.continuous_edgeMap e')))).continuousOn
    rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hL'
        (hβ_cont.mono Set.Ioo_subset_Icc_self) hβ_no_vert with ⟨e, h_all_e⟩ | ⟨r, h_all_r⟩
    · let L := sub₂₁.model.graph.edgeLen e
      have hL : 0 < L := sub₂₁.model.graph.edgeLen_pos e
      let c : ℝ → ℝ := fun t ↦
        if h : β t ∈ sub₂₁.model.graph.openEdgeSet e then (Classical.choose h).1 else 0
      have hc_mem : ∀ t ∈ Set.Ioo 0 L', c t ∈ Set.Ioo 0 L := fun t ht ↦ by
        have hm := h_all_e t ht; simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
      have hc_eq : ∀ t ∈ Set.Ioo 0 L', sub₂₁.model.graph.edgeMap e (c t) = β t := fun t ht ↦ by
        have hm := h_all_e t ht; simp only [c, hm, ↓reduceDIte]
        rw [sub₂₁.model.graph.edgeMap_coe_Ioo e (Classical.choose hm)]
        exact Classical.choose_spec hm
      have h_iso_small : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
          |q - p| ≤ min (L' / 2) (L / 4) → |c q - c p| = |q - p| := by
        intro p hp q hq hpq
        have hle_q4 : |q - p| ≤ L / 4 := hpq.trans (min_le_right _ _)
        have hgap : ∀ t' ∈ Set.Ioo 0 L', |t' - p| ≤ min (L' / 2) (L / 4) →
            |c t' - c p| ≤ L / 4 ∨ 3 * L / 4 ≤ |c t' - c p| := by
          intro t' ht' htp'
          have hd' : dist (β p) (β t') = |t' - p| :=
            (ref₃.pointIso.dist_eq _ _).trans <|
              ref₃.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
                ⟨hp.1.le, hp.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (htp'.trans (min_le_left _ _))
          rw [← hc_eq p hp, ← hc_eq t' ht'] at hd'
          have hmin' := sub₂₁.model.graph.min_abs_sub_le_dist_edgeMap e
            ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
          rw [hd'] at hmin'
          have hle_t4 : |t' - p| ≤ L / 4 := htp'.trans (min_le_right _ _)
          rcases min_le_iff.mp hmin' with h1 | h2
          · exact Or.inl (h1.trans hle_t4)
          · right; linarith
        have hc_cont_oo : ContinuousOn c (Set.Ioo 0 L') := by
          rw [Metric.continuousOn_iff]
          intro x hx ε' hε'
          let mₓ := min (c x) (L - c x)
          have hmₓ : 0 < mₓ := lt_min (hc_mem x hx).1 (sub_pos.mpr (hc_mem x hx).2)
          let δ := min (min (x / 2) ((L' - x) / 2)) (min (min (L' / 2) (L / 4)) (min ε' (mₓ / 2)))
          have hδ : 0 < δ := lt_min (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2)))
            (lt_min (lt_min (half_pos hL') (by linarith)) (lt_min hε' (half_pos hmₓ)))
          refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
          rw [Real.dist_eq] at hxy ⊢
          have hy_oo : y ∈ Set.Ioo 0 L' := by
            have h1 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).1
            have h2 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).2
            exact ⟨by linarith [min_le_left (x / 2) ((L' - x) / 2)],
              by linarith [min_le_right (x / 2) ((L' - x) / 2)]⟩
          have hdy : dist (β x) (β y) < min ε' (mₓ / 2) := by
            have hdist_xy : dist (β x) (β y) = |y - x| :=
              (ref₃.pointIso.dist_eq _ _).trans <|
                ref₃.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
                  ⟨hx.1.le, hx.2.le⟩ ⟨hy_oo.1.le, hy_oo.2.le⟩
                  (hxy.le.trans
                    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
            rw [hdist_xy]
            exact hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          rw [← hc_eq x hx, ← hc_eq y hy_oo,
            sub₂₁.model.graph.dist_edgeMap_eq_min e
              ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
              ⟨(hc_mem y hy_oo).1.le, (hc_mem y hy_oo).2.le⟩] at hdy
          have hother : mₓ / 2 ≤ L - |c y - c x| +
              dist (.vertex (sub₂₁.model.graph.src e) : sub₂₁.model.graph.Point)
                (.vertex (sub₂₁.model.graph.tgt e)) := by
            rcases le_total (c x) (c y) with hle | hge
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [(hc_mem y hy_oo).2, min_le_left (c x) (L - c x),
                dist_nonneg (x := (.vertex (sub₂₁.model.graph.src e) : sub₂₁.model.graph.Point))
                  (y := .vertex (sub₂₁.model.graph.tgt e))]
            · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
              linarith [(hc_mem y hy_oo).1, min_le_right (c x) (L - c x),
                dist_nonneg (x := (.vertex (sub₂₁.model.graph.src e) : sub₂₁.model.graph.Point))
                  (y := .vertex (sub₂₁.model.graph.tgt e))]
          have hlt_A : |c y - c x| < min ε' (mₓ / 2) :=
            (min_lt_iff.mp hdy).resolve_right (fun h ↦ by linarith [min_le_right ε' (mₓ / 2)])
          exact hlt_A.trans_le (min_le_left _ _)
        have hle_quarter_c : |c q - c p| ≤ L / 4 := by
          let f_d : ℝ → ℝ := fun t' ↦ |c t' - c p|
          have hf_c : ContinuousOn f_d (Set.Ioo 0 L') := (hc_cont_oo.sub continuousOn_const).abs
          let lo := min p q; let hi := max p q
          have hsub_oo : Set.Icc lo hi ⊆ Set.Ioo 0 L' := fun t' ht' ↦
            ⟨(lt_min hp.1 hq.1).trans_le ht'.1, ht'.2.trans_lt (max_lt hp.2 hq.2)⟩
          let U := Set.Ioo 0 L' ∩ f_d ⁻¹' Set.Iio (L / 2)
          let V := Set.Ioo 0 L' ∩ f_d ⁻¹' Set.Ioi (L / 2)
          have hsub_union : Set.Icc lo hi ⊆ U ∪ V := by
            intro t' ht'
            have ht'_pq : |t' - p| ≤ min (L' / 2) (L / 4) := by
              rcases le_total p q with hle | hge
              · have hlo : lo = p := min_eq_left hle; have hhi : hi = q := max_eq_right hle
                rw [hlo] at ht'; rw [hhi] at ht'
                rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
                rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hpq
                linarith [ht'.2]
              · have hlo : lo = q := min_eq_right hge; have hhi : hi = p := max_eq_left hge
                rw [hlo] at ht'; rw [hhi] at ht'
                rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)]
                rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hpq
                linarith [ht'.1]
            rcases hgap t' (hsub_oo ht') ht'_pq with h1 | h2
            · exact Or.inl ⟨hsub_oo ht', show |c t' - c p| < L / 2 by linarith⟩
            · exact Or.inr ⟨hsub_oo ht', show |c t' - c p| > L / 2 by linarith⟩
          have hp_cc : p ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
          have hq_cc : q ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
          have hsub_left :=
            (isConnected_Icc (min_le_max : lo ≤ hi)).isPreconnected.subset_left_of_subset_union
              (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
              (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
              (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2
                linarith [h1.2, h2.2])
              hsub_union ⟨p, hp_cc, ⟨hp, by dsimp [f_d]; simp [half_pos hL]⟩⟩
          rcases hgap q hq hpq with h1 | h2
          · exact h1
          · exfalso
            have hlt2 : |c q - c p| < L / 2 := (hsub_left hq_cc).2
            linarith
        have hd : dist (β p) (β q) = |q - p| :=
          (ref₃.pointIso.dist_eq _ _).trans <|
            ref₃.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
              ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ (hpq.trans (min_le_left _ _))
        rw [← hc_eq p hp, ← hc_eq q hq,
          sub₂₁.model.graph.dist_edgeMap_eq_min e
            ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩] at hd
        rcases min_eq_iff.mp hd with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exfalso
          have hnn :=
            dist_nonneg (x := (.vertex (sub₂₁.model.graph.src e) : sub₂₁.model.graph.Point))
              (y := .vertex (sub₂₁.model.graph.tgt e))
          linarith
      have h_lin_e : ∃ (c₀ : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
          (∀ t ∈ Set.Icc 0 L', c₀ + sgn * t ∈ Set.Icc 0 L) ∧
          (∀ t ∈ Set.Icc 0 L', sub₂₁.model.graph.edgeMap e (c₀ + sgn * t) = β t) := by
        rcases linear_of_local_abs_sub_eq hL' (lt_min (half_pos hL') (by linarith)) h_iso_small with
          hplus | hminus
        · refine ⟨c (L' / 2) - L' / 2, 1, Or.inl rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) - L' / 2) + 1 * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            exact isClosed_Icc.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) - L' / 2) + 1 * t = c t := by rw [hplus t ht]; ring
              rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) - L' / 2) + 1 * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            have ha := (sub₂₁.model.graph.continuous_edgeMap e).continuousAt.tendsto.comp htend
            have hb : Tendsto β (𝓝[Set.Ioo 0 L'] x) (𝓝 (β x)) :=
              (hβ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev :
                (fun t ↦ sub₂₁.model.graph.edgeMap e ((c (L' / 2) - L' / 2) + 1 * t)) =ᶠ[
                  𝓝[Set.Ioo 0 L'] x] β := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) - L' / 2) + 1 * t = c t := by rw [hplus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
        · refine ⟨c (L' / 2) + L' / 2, -1, Or.inr rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) + L' / 2) + (-1) * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            exact isClosed_Icc.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) + L' / 2) + (-1) * t = c t := by rw [hminus t ht]; ring
              rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) + L' / 2) + (-1) * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            have ha := (sub₂₁.model.graph.continuous_edgeMap e).continuousAt.tendsto.comp htend
            have hb : Tendsto β (𝓝[Set.Ioo 0 L'] x) (𝓝 (β x)) :=
              (hβ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev :
                (fun t ↦ sub₂₁.model.graph.edgeMap e ((c (L' / 2) + L' / 2) + (-1) * t)) =ᶠ[
                  𝓝[Set.Ioo 0 L'] x] β := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) + L' / 2) + (-1) * t = c t := by rw [hminus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
      obtain ⟨c₀, sgn, hsgn, hmap_e, hβ_eq_e⟩ := h_lin_e
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hdist_e : ∀ s ∈ Set.Icc 0 L', ∀ t ∈ Set.Icc 0 L',
          dist (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' s))))
               (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) =
            (d_edge e : ℝ) * |t - s| := by
        intro s hs t ht
        rw [codSub.pointIso.symm.dist_eq]
        change dist (φ_fin (sub₂₁.pointIso (β s))) (φ_fin (sub₂₁.pointIso (β t))) = _
        rw [← hβ_eq_e s hs, ← hβ_eq_e t ht, hd_edge e (c₀ + sgn * s) (hmap_e s hs)
          (c₀ + sgn * t) (hmap_e t ht),
          show (c₀ + sgn * t) - (c₀ + sgn * s) = sgn * (t - s) by ring, abs_mul, hsgn_abs, one_mul]
      by_cases hd0 : d_edge e = 0
      · left
        obtain ⟨w₀, hw₀⟩ := hu_vert
        refine ⟨w₀, fun t ht ↦ ?_⟩
        change codSub.extPointEquiv.symm
          (constructedFun ψ hψ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) =
          .finite (.vertex w₀)
        rw [constructedFun_finite]
        change TropicalCurve.ExtPoint.finite
          (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) =
          .finite (.vertex w₀)
        congr 1
        have hd_t := hdist_e 0 ⟨le_rfl, hL'.le⟩ t ht
        rw [hw₀, hd0, Nat.cast_zero, zero_mul, dist_eq_zero] at hd_t
        exact hd_t.symm
      · right
        have hd_pos : 0 < d_edge e := Nat.pos_of_ne_zero hd0
        have hintV : ∀ t ∈ Set.Ioo 0 L', ∀ w : codSub.model.V,
            codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t))) ≠
              .vertex w := by
          intro t ht w hw_eq
          have hw_eq' : φ_fin (sub₂₁.pointIso (β t)) = codSub.pointIso (.vertex w) :=
            codSub.pointIso.symm.injective (hw_eq.trans (codSub.pointIso.symm_apply_apply _).symm)
          rw [← hβ_eq_e t ⟨ht.1.le, ht.2.le⟩] at hw_eq'
          have hmem_oo : c₀ + sgn * t ∈ Set.Ioo 0 L := by
            have h1 := hmap_e t ⟨ht.1.le, ht.2.le⟩
            refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
            · intro h0
              have hb0 : β t = .vertex (sub₂₁.model.graph.src e) := by
                rw [← hβ_eq_e t ⟨ht.1.le, ht.2.le⟩, ← h0, sub₂₁.model.graph.edgeMap_zero]
              exact hβ_no_vert t ht _ hb0
            · intro hL_eq
              have hbL : β t = .vertex (sub₂₁.model.graph.tgt e) := by
                rw [← hβ_eq_e t ⟨ht.1.le, ht.2.le⟩, hL_eq, sub₂₁.model.graph.edgeMap_edgeLen]
              exact hβ_no_vert t ht _ hbL
          have hhit : hasEdgeHit e w := ⟨c₀ + sgn * t, hmem_oo, hw_eq'⟩
          have h_inj_e : Set.InjOn (fun s ↦ φ_fin (sub₂₁.pointIso (sub₂₁.model.graph.edgeMap e s)))
              (Set.Icc 0 L) := by
            intro s₁ hs₁ s₂ hs₂ hs12
            have hd12 := hd_edge e s₁ hs₁ s₂ hs₂
            dsimp only [φ_fin] at hs12
            rw [hs12, dist_self] at hd12
            have hsub0 : |s₂ - s₁| = 0 :=
              (mul_eq_zero.mp hd12.symm).resolve_left (Nat.cast_pos.mpr hd_pos).ne'
            exact (sub_eq_zero.mp (abs_eq_zero.mp hsub0)).symm
          have hch_eq : hhit.choose = c₀ + sgn * t :=
            h_inj_e ⟨hhit.choose_spec.1.1.le, hhit.choose_spec.1.2.le⟩
              ⟨hmem_oo.1.le, hmem_oo.2.le⟩ (hhit.choose_spec.2.trans hw_eq'.symm)
          have hmemP : sub₂₁.model.graph.edgeMap e (c₀ + sgn * t) ∈ P₂₁ := by
            refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, ?_⟩))
            simp only [edgeHits, dite_eq_left hd_pos, Finset.mem_image]
            refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hhit⟩, ?_⟩
            rw [dite_eq_left hhit, hch_eq]
          obtain ⟨v', hv'⟩ := hP₂₁_sub _ hmemP
          have hinj := ref₃.pointIso.injective ((hβ_eq_e t ⟨ht.1.le, ht.2.le⟩).symm.trans hv'.symm)
          rw [domSub.model.graph.edgeMap_of_mem_Ioo e' ht] at hinj
          cases hinj
        obtain ⟨e'', hlen_eq, hdir⟩ := loopless_linear_edge_of_no_interior_vertices
          codSub.model hL' hd_pos hα_cont hdist_e hu_vert hv_vert hintV
        refine ⟨e'', d_edge e, hd_pos, by simpa [L'] using hlen_eq.symm, ?_⟩
        rcases hdir with hdirL | hdirR
        · left; intro t ht
          change codSub.extPointEquiv.symm
            (constructedFun ψ hψ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) = _
          rw [constructedFun_finite]
          change TropicalCurve.ExtPoint.finite
            (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) = _
          congr 1; simpa using hdirL t ht
        · right; intro t ht
          change codSub.extPointEquiv.symm
            (constructedFun ψ hψ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) = _
          rw [constructedFun_finite]
          change TropicalCurve.ExtPoint.finite
            (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) = _
          congr 1; simpa using hdirR t ht
    · -- `β (0, L')` lies inside open ray `r` of `sub₂₁.model`
      let c : ℝ → ℝ := fun t ↦
        if h : β t ∈ sub₂₁.model.graph.openRaySet r then (Classical.choose h).1 else 0
      have hc_mem : ∀ t ∈ Set.Ioo 0 L', 0 < c t := fun t ht ↦ by
        have hm := h_all_r t ht; simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
      have hc_eq : ∀ t ∈ Set.Ioo 0 L', sub₂₁.model.graph.rayMap r (c t) = β t := fun t ht ↦ by
        have hm := h_all_r t ht; simp only [c, hm, ↓reduceDIte]
        rw [sub₂₁.model.graph.rayMap_coe_Ioi r (Classical.choose hm)]
        exact Classical.choose_spec hm
      have h_iso_r : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
          |q - p| ≤ L' / 2 → |c q - c p| = |q - p| := by
        intro p hp q hq hpq
        have hd : dist (β p) (β q) = |q - p| :=
          (ref₃.pointIso.dist_eq _ _).trans <|
            ref₃.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
              ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ hpq
        rwa [← hc_eq p hp, ← hc_eq q hq,
          sub₂₁.model.graph.dist_rayMap_eq_abs_sub r (hc_mem p hp).le (hc_mem q hq).le] at hd
      have h_lin_r : ∃ (c₀ : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
          (∀ t ∈ Set.Icc 0 L', 0 ≤ c₀ + sgn * t) ∧
          (∀ t ∈ Set.Icc 0 L', sub₂₁.model.graph.rayMap r (c₀ + sgn * t) = β t) := by
        rcases linear_of_local_abs_sub_eq hL' (half_pos hL') h_iso_r with hplus | hminus
        · refine ⟨c (L' / 2) - L' / 2, 1, Or.inl rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) - L' / 2) + 1 * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            exact isClosed_Ici.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) - L' / 2) + 1 * t = c t := by rw [hplus t ht]; ring
              exact hlin ▸ (hc_mem t ht).le)
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) - L' / 2) + 1 * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) - L' / 2) + 1 * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            have ha := (sub₂₁.model.graph.continuous_rayMap r).continuousAt.tendsto.comp htend
            have hb : Tendsto β (𝓝[Set.Ioo 0 L'] x) (𝓝 (β x)) :=
              (hβ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev :
                (fun t ↦ sub₂₁.model.graph.rayMap r ((c (L' / 2) - L' / 2) + 1 * t)) =ᶠ[
                  𝓝[Set.Ioo 0 L'] x] β := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) - L' / 2) + 1 * t = c t := by rw [hplus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
        · refine ⟨c (L' / 2) + L' / 2, -1, Or.inr rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) + L' / 2) + (-1) * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            exact isClosed_Ici.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) + L' / 2) + (-1) * t = c t := by rw [hminus t ht]; ring
              exact hlin ▸ (hc_mem t ht).le)
          · have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
            have htend : Tendsto (fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (𝓝[Set.Ioo 0 L'] x)
                (𝓝 ((c (L' / 2) + L' / 2) + (-1) * x)) :=
              (ContinuousAt.tendsto (f := fun t ↦ (c (L' / 2) + L' / 2) + (-1) * t) (x := x)
                (by fun_prop)).mono_left nhdsWithin_le_nhds
            have ha := (sub₂₁.model.graph.continuous_rayMap r).continuousAt.tendsto.comp htend
            have hb : Tendsto β (𝓝[Set.Ioo 0 L'] x) (𝓝 (β x)) :=
              (hβ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev :
                (fun t ↦ sub₂₁.model.graph.rayMap r ((c (L' / 2) + L' / 2) + (-1) * t)) =ᶠ[
                  𝓝[Set.Ioo 0 L'] x] β := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : (c (L' / 2) + L' / 2) + (-1) * t = c t := by rw [hminus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
      obtain ⟨c₀, sgn, hsgn, hmap_r, hβ_eq_r⟩ := h_lin_r
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rcases h_ray_tail r with ⟨p₀, _, hfin⟩ | ⟨r₀, d_r, S_r, hd_r, hS_r, hinf_r, hfin⟩
      · left
        obtain ⟨w₀, hw₀⟩ := hu_vert
        refine ⟨w₀, fun t ht ↦ ?_⟩
        change codSub.extPointEquiv.symm
          (constructedFun ψ hψ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) =
          .finite (.vertex w₀)
        rw [constructedFun_finite]
        change TropicalCurve.ExtPoint.finite
          (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) =
          .finite (.vertex w₀)
        congr 1
        have hconst : ∀ s ∈ Set.Icc 0 L', φ_fin (sub₂₁.pointIso (β s)) = p₀ := by
          intro s hs
          rw [← hβ_eq_r s hs]
          have h1 := hfin (c₀ + sgn * s) (hmap_r s hs)
          rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1
          rw [constructedFun_finite] at h1
          exact TropicalCurve.ExtPoint.finite.inj h1
        have hd_t :
            codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t))) =
            codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' 0))) := by
          change codSub.pointIso.symm (φ_fin (sub₂₁.pointIso (β t))) =
            codSub.pointIso.symm (φ_fin (sub₂₁.pointIso (β 0)))
          rw [hconst t ht, hconst 0 ⟨le_rfl, hL'.le⟩]
        exact hd_t.trans hw₀
      · right
        have hd_pos : (0 : ℝ) < (d_r : ℝ) := Nat.cast_pos.mpr hd_r
        have hdist_r : ∀ s ∈ Set.Icc 0 L', ∀ t ∈ Set.Icc 0 L',
            dist (codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' s))))
              (codSub.pointIso.symm
                (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) =
              (d_r : ℝ) * |t - s| := by
          intro s hs t ht
          rw [codSub.pointIso.symm.dist_eq]
          change dist (φ_fin (sub₂₁.pointIso (β s))) (φ_fin (sub₂₁.pointIso (β t))) = _
          rw [← hβ_eq_r s hs, ← hβ_eq_r t ht]
          have hps : φ_fin (sub₂₁.pointIso (sub₂₁.model.graph.rayMap r (c₀ + sgn * s))) =
              Γ₁.graph.rayMap r₀ (S_r + (d_r : ℝ) * (c₀ + sgn * s)) := by
            have h1 := hfin (c₀ + sgn * s) (hmap_r s hs)
            rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1
            rw [constructedFun_finite] at h1
            exact TropicalCurve.ExtPoint.finite.inj h1
          have hpt : φ_fin (sub₂₁.pointIso (sub₂₁.model.graph.rayMap r (c₀ + sgn * t))) =
              Γ₁.graph.rayMap r₀ (S_r + (d_r : ℝ) * (c₀ + sgn * t)) := by
            have h1 := hfin (c₀ + sgn * t) (hmap_r t ht)
            rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1
            rw [constructedFun_finite] at h1
            exact TropicalCurve.ExtPoint.finite.inj h1
          have hnn_s : 0 ≤ S_r + (d_r : ℝ) * (c₀ + sgn * s) :=
            add_nonneg hS_r.le (mul_nonneg hd_pos.le (hmap_r s hs))
          have hnn_t : 0 ≤ S_r + (d_r : ℝ) * (c₀ + sgn * t) :=
            add_nonneg hS_r.le (mul_nonneg hd_pos.le (hmap_r t ht))
          rw [hps, hpt, Γ₁.graph.dist_rayMap_eq_abs_sub r₀ hnn_s hnn_t,
            show S_r + (d_r : ℝ) * (c₀ + sgn * t) - (S_r + (d_r : ℝ) * (c₀ + sgn * s)) =
              (d_r : ℝ) * (sgn * (t - s)) by ring,
            abs_mul, abs_mul, abs_of_pos hd_pos, hsgn_abs, one_mul]
        have hintV : ∀ t ∈ Set.Ioo 0 L', ∀ w : codSub.model.V,
            codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.edgeMap e' t))) ≠
              .vertex w := by
          intro t ht w hw_eq
          have hw_eq' : φ_fin (sub₂₁.pointIso (β t)) = codSub.pointIso (.vertex w) :=
            codSub.pointIso.symm.injective (hw_eq.trans (codSub.pointIso.symm_apply_apply _).symm)
          rw [← hβ_eq_r t ⟨ht.1.le, ht.2.le⟩] at hw_eq'
          have hpos_r : 0 < c₀ + sgn * t := by
            refine lt_of_le_of_ne (hmap_r t ⟨ht.1.le, ht.2.le⟩) ?_
            intro h0
            have hb0 : β t = .vertex (sub₂₁.model.graph.rayOrigin r) := by
              rw [← hβ_eq_r t ⟨ht.1.le, ht.2.le⟩, ← h0, sub₂₁.model.graph.rayMap_zero]
            exact hβ_no_vert t ht _ hb0
          have hrc_eq :
              rayCut r = max 0 ((A₁_cod (codSub.rayEquiv.symm r₀) - S_r) / (d_r : ℝ)) := by
                have hno : ¬ ∃ p₀ : Γ₁.graph.Point,
                    φ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
                    ∀ t ≥ 0, φ (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) =
                      .finite p₀ := by
                  rintro ⟨p₀, hinf', _⟩
                  dsimp only [φ] at hinf'
                  rw [hinf_r] at hinf'; cases hinf'
                dsimp only [rayCut]
                rw [dite_eq_right hno]
                let h2 := (h_ray_tail r).resolve_left hno
                have hr0_eq : h2.choose = r₀ :=
                  TropicalCurve.ExtPoint.infty.inj
                    (h2.choose_spec.choose_spec.choose_spec.2.2.1.symm.trans hinf_r)
                have h0 := TropicalCurve.ExtPoint.finite.inj
                  ((h2.choose_spec.choose_spec.choose_spec.2.2.2 0 le_rfl).symm.trans
                    (hfin 0 le_rfl))
                have h0' : Γ₁.graph.rayMap r₀
                    (h2.choose_spec.choose_spec.choose + (h2.choose_spec.choose : ℝ) * 0) =
                    Γ₁.graph.rayMap r₀ (S_r + (d_r : ℝ) * 0) :=
                  (congrArg (fun r' ↦ Γ₁.graph.rayMap r' _) hr0_eq).symm.trans h0
                have hS_eq : h2.choose_spec.choose_spec.choose = S_r := by
                  have hdist0 := Γ₁.graph.dist_rayMap_eq_abs_sub r₀
                    (add_nonneg h2.choose_spec.choose_spec.choose_spec.2.1.le
                      (mul_nonneg (Nat.cast_nonneg h2.choose_spec.choose) le_rfl))
                    (add_nonneg hS_r.le (mul_nonneg hd_pos.le le_rfl))
                  rw [h0', dist_self] at hdist0
                  have harg := (sub_eq_zero.mp (abs_eq_zero.mp hdist0.symm)).symm
                  linarith
                have h1 := TropicalCurve.ExtPoint.finite.inj
                  ((h2.choose_spec.choose_spec.choose_spec.2.2.2 1 zero_le_one).symm.trans
                    (hfin 1 zero_le_one))
                have h1' : Γ₁.graph.rayMap r₀
                    (h2.choose_spec.choose_spec.choose + (h2.choose_spec.choose : ℝ) * 1) =
                    Γ₁.graph.rayMap r₀ (S_r + (d_r : ℝ) * 1) :=
                  (congrArg (fun r' ↦ Γ₁.graph.rayMap r' _) hr0_eq).symm.trans h1
                have hd_eq : h2.choose_spec.choose = d_r := by
                  have hdist1 := Γ₁.graph.dist_rayMap_eq_abs_sub r₀
                    (add_nonneg h2.choose_spec.choose_spec.choose_spec.2.1.le
                      (mul_nonneg (Nat.cast_nonneg h2.choose_spec.choose) zero_le_one))
                    (add_nonneg hS_r.le (mul_nonneg hd_pos.le zero_le_one))
                  rw [h1', dist_self] at hdist1
                  have harg := (sub_eq_zero.mp (abs_eq_zero.mp hdist1.symm)).symm
                  exact Nat.cast_injective (by linarith : (h2.choose_spec.choose : ℝ) = (d_r : ℝ))
                congr 1
                exact congrArg₂ (· / ·)
                  (congrArg₂ (· - ·) (congrArg A₁_cod (congrArg codSub.rayEquiv.symm hr0_eq)) hS_eq)
                  (congrArg Nat.cast hd_eq)
          have hle_cut : c₀ + sgn * t ≤ rayCut r := by
            by_contra hgt_cut; push Not at hgt_cut
            have hdiv_lt : (A₁_cod (codSub.rayEquiv.symm r₀) - S_r) / (d_r : ℝ) < c₀ + sgn * t :=
              (le_max_right 0 _).trans_lt (hrc_eq ▸ hgt_cut)
            have h1 := hfin (c₀ + sgn * t) hpos_r.le
            rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1
            rw [constructedFun_finite] at h1
            dsimp only [φ_fin] at hw_eq'
            rw [TropicalCurve.ExtPoint.finite.inj h1] at hw_eq'
            let s_pos := (S_r + (d_r : ℝ) * (c₀ + sgn * t)) - A₁_cod (codSub.rayEquiv.symm r₀)
            have hs_pos : 0 < s_pos := by
              have hmul := (div_lt_iff₀ hd_pos).mp hdiv_lt
              dsimp [s_pos]; linarith
            have hray_eq := hA₁_cod (codSub.rayEquiv.symm r₀) s_pos hs_pos.le
            rw [codSub.rayEquiv.apply_symm_apply,
              show A₁_cod (codSub.rayEquiv.symm r₀) + s_pos = S_r + (d_r : ℝ) * (c₀ + sgn * t) by
                dsimp [s_pos]; ring] at hray_eq
            have hinj := codSub.pointIso.injective (hray_eq.trans hw_eq')
            rw [codSub.model.graph.rayMap_of_pos _ hs_pos] at hinj
            cases hinj
          have hlt_cut : c₀ + sgn * t < rayCut r := by
            refine lt_of_le_of_ne hle_cut ?_
            intro heq_cut
            have hcut_pos : 0 < rayCut r := heq_cut ▸ hpos_r
            have hmem_cut : sub₂₁.model.graph.rayMap r (rayCut r) ∈ P₂₁ := by
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
              simp only [rayHits, dite_eq_left hcut_pos]; exact Finset.mem_insert_self _ _
            obtain ⟨v', hv'⟩ := hP₂₁_sub _ hmem_cut
            have hinj := ref₃.pointIso.injective
              (((hβ_eq_r t ⟨ht.1.le, ht.2.le⟩).symm.trans (congrArg _ heq_cut)).trans hv'.symm)
            rw [domSub.model.graph.edgeMap_of_mem_Ioo e' ht] at hinj
            cases hinj
          have hhit : hasRayHit r w := ⟨c₀ + sgn * t, ⟨hpos_r, hlt_cut⟩, hw_eq'⟩
          have h_inj_r : Set.InjOn (fun s ↦ φ_fin (sub₂₁.pointIso (sub₂₁.model.graph.rayMap r s)))
              (Set.Ici 0) := by
            intro s₁ hs₁ s₂ hs₂ hs12
            have h1 := hfin s₁ hs₁
            have h2 := hfin s₂ hs₂
            rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1 h2
            rw [constructedFun_finite] at h1 h2
            dsimp only [φ_fin] at hs12
            rw [TropicalCurve.ExtPoint.finite.inj h1, TropicalCurve.ExtPoint.finite.inj h2] at hs12
            have hdist_r0 := Γ₁.graph.dist_rayMap_eq_abs_sub r₀
              (add_nonneg hS_r.le (mul_nonneg hd_pos.le hs₁))
              (add_nonneg hS_r.le (mul_nonneg hd_pos.le hs₂))
            rw [hs12, dist_self] at hdist_r0
            have harg := (sub_eq_zero.mp (abs_eq_zero.mp hdist_r0.symm)).symm
            exact mul_left_cancel₀ hd_pos.ne' (add_left_cancel harg)
          have hch_eq : hhit.choose = c₀ + sgn * t :=
            h_inj_r hhit.choose_spec.1.1.le hpos_r.le (hhit.choose_spec.2.trans hw_eq'.symm)
          have hmemP : sub₂₁.model.graph.rayMap r (c₀ + sgn * t) ∈ P₂₁ := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
            simp only [rayHits, dite_eq_left (hpos_r.trans hlt_cut), Finset.mem_insert,
              Finset.mem_image]
            refine Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hhit⟩, ?_⟩
            rw [dite_eq_left hhit, hch_eq]
          obtain ⟨v', hv'⟩ := hP₂₁_sub _ hmemP
          have hinj := ref₃.pointIso.injective ((hβ_eq_r t ⟨ht.1.le, ht.2.le⟩).symm.trans hv'.symm)
          rw [domSub.model.graph.edgeMap_of_mem_Ioo e' ht] at hinj
          cases hinj
        obtain ⟨e'', hlen_eq, hdir⟩ := loopless_linear_edge_of_no_interior_vertices
          codSub.model hL' hd_r hα_cont hdist_r hu_vert hv_vert hintV
        refine ⟨e'', d_r, hd_r, by simpa [L'] using hlen_eq.symm, ?_⟩
        rcases hdir with hdirL | hdirR
        · left; intro t ht
          change codSub.extPointEquiv.symm
            (φ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) = _
          dsimp only [φ]
          rw [constructedFun_finite, TropicalCurve.Subdivision.extPointEquiv_symm_finite]
          congr 1; simpa using hdirL t ht
        · right; intro t ht
          change codSub.extPointEquiv.symm
            (φ (.finite (domSub.pointIso (domSub.model.graph.edgeMap e' t)))) = _
          dsimp only [φ]
          rw [constructedFun_finite, TropicalCurve.Subdivision.extPointEquiv_symm_finite]
          congr 1; simpa using hdirR t ht
  · intro r'
    let r'_ref : ref₃.model.Ray := r'
    let r := ref₃.rayEquiv r'_ref
    have hray_r' : ∀ t : ℝ, 0 ≤ t →
        ref₃.pointIso (domSub.model.graph.rayMap r' t) =
          sub₂₁.model.graph.rayMap r (B₁_ref₃ r'_ref + t) := by
      exact hB₁_ref₃ r'_ref
    rcases h_ray_tail r with ⟨p₀, hinf, hfin⟩ | ⟨r₀, d_r, S_r, hd_r, hS_r, hinf, hfin⟩
    · left
      have hex : ∃ p₀ : Γ₁.graph.Point,
          φ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
          ∀ t ≥ 0, φ (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) = .finite p₀ :=
        ⟨p₀, hinf, hfin⟩
      have hch_eq : hex.choose = p₀ := by
        have hch := hex.choose_spec.1
        dsimp only [φ] at hch
        exact TropicalCurve.ExtPoint.finite.inj (hch.symm.trans hinf)
      have hp₀_P₁ : p₀ ∈ P₁_aug := by
        refine hP₁_to_aug _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩))
        dsimp only [rayTargetPt]
        rw [dite_eq_left hex, hch_eq]
      obtain ⟨w₀, hw₀⟩ := hP₁_sub p₀ hp₀_P₁
      refine ⟨w₀, ?_, fun t ht ↦ ?_⟩
      · change codSub.extPointEquiv.symm (φ (sub₂₁.extPointEquiv (.infty r))) = .finite (.vertex w₀)
        dsimp only [φ]
        rw [hinf, TropicalCurve.Subdivision.extPointEquiv_symm_finite]
        congr 1; exact codSub.pointIso.symm_apply_eq.mpr hw₀.symm
      · change codSub.extPointEquiv.symm
          (φ (.finite (sub₂₁.pointIso (ref₃.pointIso (domSub.model.graph.rayMap r' t))))) =
          .finite (.vertex w₀)
        rw [hray_r' t ht]
        have h1 := hfin (B₁_ref₃ r'_ref + t) (add_nonneg (hB₁_ref₃_nn r'_ref) ht)
        rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1
        dsimp only [φ]
        rw [h1, TropicalCurve.Subdivision.extPointEquiv_symm_finite]
        congr 1; exact codSub.pointIso.symm_apply_eq.mpr hw₀.symm
    · right
      let r₀' := codSub.rayEquiv.symm r₀
      refine ⟨r₀', d_r, hd_r, ?_, fun t ht ↦ ?_⟩
      · change codSub.extPointEquiv.symm (φ (sub₂₁.extPointEquiv (.infty r))) = .infty r₀'
        dsimp only [φ]
        rw [hinf, TropicalCurve.Subdivision.extPointEquiv_symm_infty]
      · have hcut_le : rayCut r ≤ B₁_ref₃ r'_ref := by
          by_contra hlt; push Not at hlt
          have hcut_pos : 0 < rayCut r := (hB₁_ref₃_nn r'_ref).trans_lt hlt
          have hmem_cut : sub₂₁.model.graph.rayMap r (rayCut r) ∈ P₂₁ := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
            simp only [rayHits, dite_eq_left hcut_pos]; exact Finset.mem_insert_self _ _
          obtain ⟨v', hv'⟩ := hP₂₁_sub _ hmem_cut
          have h1 := hray_r' (rayCut r - B₁_ref₃ r'_ref) (sub_nonneg.mpr hlt.le)
          rw [add_sub_cancel] at h1
          have hinj := ref₃.pointIso.injective (h1.trans hv'.symm)
          rw [domSub.model.graph.rayMap_of_pos r' (sub_pos.mpr hlt)] at hinj
          cases hinj
        have hd_pos : (0 : ℝ) < (d_r : ℝ) := Nat.cast_pos.mpr hd_r
        have hrc_eq : rayCut r = max 0 ((A₁_cod r₀' - S_r) / (d_r : ℝ)) := by
          have hno : ¬ ∃ p₀ : Γ₁.graph.Point,
              φ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
              ∀ t ≥ 0,
                φ (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) = .finite p₀ := by
            rintro ⟨p₀, hinf', _⟩
            dsimp only [φ] at hinf'
            rw [hinf] at hinf'; cases hinf'
          dsimp only [rayCut]
          rw [dite_eq_right hno]
          let h2 := (h_ray_tail r).resolve_left hno
          have hr0_eq : h2.choose = r₀ :=
            TropicalCurve.ExtPoint.infty.inj
              (h2.choose_spec.choose_spec.choose_spec.2.2.1.symm.trans hinf)
          have h0 := TropicalCurve.ExtPoint.finite.inj
            ((h2.choose_spec.choose_spec.choose_spec.2.2.2 0 le_rfl).symm.trans (hfin 0 le_rfl))
          have h0' : Γ₁.graph.rayMap r₀
              (h2.choose_spec.choose_spec.choose + (h2.choose_spec.choose : ℝ) * 0) =
              Γ₁.graph.rayMap r₀ (S_r + (d_r : ℝ) * 0) :=
            (congrArg (fun r' ↦ Γ₁.graph.rayMap r' _) hr0_eq).symm.trans h0
          have hS_eq : h2.choose_spec.choose_spec.choose = S_r := by
            have hdist0 := Γ₁.graph.dist_rayMap_eq_abs_sub r₀
              (add_nonneg h2.choose_spec.choose_spec.choose_spec.2.1.le
                (mul_nonneg (Nat.cast_nonneg h2.choose_spec.choose) le_rfl))
              (add_nonneg hS_r.le (mul_nonneg hd_pos.le le_rfl))
            rw [h0', dist_self] at hdist0
            have harg := (sub_eq_zero.mp (abs_eq_zero.mp hdist0.symm)).symm
            linarith
          have h1 := TropicalCurve.ExtPoint.finite.inj
            ((h2.choose_spec.choose_spec.choose_spec.2.2.2 1 zero_le_one).symm.trans
              (hfin 1 zero_le_one))
          have h1' : Γ₁.graph.rayMap r₀
              (h2.choose_spec.choose_spec.choose + (h2.choose_spec.choose : ℝ) * 1) =
              Γ₁.graph.rayMap r₀ (S_r + (d_r : ℝ) * 1) :=
            (congrArg (fun r' ↦ Γ₁.graph.rayMap r' _) hr0_eq).symm.trans h1
          have hd_eq : h2.choose_spec.choose = d_r := by
            have hdist1 := Γ₁.graph.dist_rayMap_eq_abs_sub r₀
              (add_nonneg h2.choose_spec.choose_spec.choose_spec.2.1.le
                (mul_nonneg (Nat.cast_nonneg h2.choose_spec.choose) zero_le_one))
              (add_nonneg hS_r.le (mul_nonneg hd_pos.le zero_le_one))
            rw [h1', dist_self] at hdist1
            have harg := (sub_eq_zero.mp (abs_eq_zero.mp hdist1.symm)).symm
            exact Nat.cast_injective (by linarith : (h2.choose_spec.choose : ℝ) = (d_r : ℝ))
          congr 1
          exact congrArg₂ (· / ·)
            (congrArg₂ (· - ·) (congrArg A₁_cod (congrArg codSub.rayEquiv.symm hr0_eq)) hS_eq)
            (congrArg Nat.cast hd_eq)
        have hge_A₁ : A₁_cod r₀' ≤ S_r + (d_r : ℝ) * B₁_ref₃ r'_ref := by
          have h1 : (A₁_cod r₀' - S_r) / (d_r : ℝ) ≤ B₁_ref₃ r'_ref :=
            (le_max_right 0 _).trans (hrc_eq ▸ hcut_le)
          have h2 := (div_le_iff₀ hd_pos).mp h1
          linarith
        let s₀ := S_r + (d_r : ℝ) * B₁_ref₃ r'_ref - A₁_cod r₀'
        have hs₀_nn : 0 ≤ s₀ := sub_nonneg.mpr hge_A₁
        have heval_s : ∀ s : ℝ, 0 ≤ s →
            codSub.pointIso.symm (φ_fin (domSub.pointIso (domSub.model.graph.rayMap r' s))) =
              codSub.model.graph.rayMap r₀' (s₀ + (d_r : ℝ) * s) := by
          intro s hs
          apply codSub.pointIso.injective
          rw [codSub.pointIso.apply_symm_apply, hA₁_cod r₀' (s₀ + (d_r : ℝ) * s)
            (add_nonneg hs₀_nn (mul_nonneg hd_pos.le hs)), codSub.rayEquiv.apply_symm_apply]
          change φ_fin (sub₂₁.pointIso (ref₃.pointIso (domSub.model.graph.rayMap r' s))) = _
          rw [hray_r' s hs]
          have h1 := hfin (B₁_ref₃ r'_ref + s) (add_nonneg (hB₁_ref₃_nn r'_ref) hs)
          rw [TropicalCurve.Subdivision.extPointEquiv_finite] at h1
          rw [constructedFun_finite] at h1
          dsimp only [φ_fin]
          rw [TropicalCurve.ExtPoint.finite.inj h1]
          congr 1; dsimp [s₀]; ring
        have hs₀_zero : s₀ = 0 := by
          by_contra hne
          have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_nn (Ne.symm hne)
          have h0 := heval_s 0 le_rfl
          rw [domSub.model.graph.rayMap_zero, mul_zero, add_zero,
            codSub.model.graph.rayMap_of_pos r₀' hs₀_pos] at h0
          obtain ⟨w, hw⟩ :=
            hP₁_sub _ (hP₂₁_maps_to_P₁ _ (hP₂₁_inv (domSub.model.graph.rayOrigin r')))
          have hw' : codSub.pointIso.symm
              (φ_fin (domSub.pointIso (.vertex (domSub.model.graph.rayOrigin r')))) = .vertex w :=
            codSub.pointIso.symm_apply_eq.mpr hw.symm
          rw [h0] at hw'; cases hw'
        have ht_eq := heval_s t ht
        rw [hs₀_zero, zero_add] at ht_eq
        change codSub.extPointEquiv.symm
          (φ (.finite (domSub.pointIso (domSub.model.graph.rayMap r' t)))) = _
        dsimp only [φ]
        rw [constructedFun_finite, TropicalCurve.Subdivision.extPointEquiv_symm_finite]
        exact congrArg TropicalCurve.ExtPoint.finite ht_eq
  · intro v
    obtain ⟨w₀, hw₀⟩ := hV_sub₂₁ v
    obtain ⟨w, hw⟩ := hP₂₁_sub (.vertex w₀)
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ w₀))))
    refine ⟨w, ?_⟩
    change sub₂₁.pointIso (ref₃.pointIso (.vertex w)) = .vertex v
    rw [hw, hw₀]

/-- Claim 3.19: The induced map $\varphi : \Gamma_2 \to \Gamma_1$ is a
morphism of tropical curves (`TropicalCurve.IsMorphism`). -/
theorem isMorphism_constructedFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    TropicalCurve.IsMorphism (constructedFun ψ hψ) := by
  obtain ⟨domSub, codSub, hcell, _⟩ :=
    exists_cellularModelMap_constructedFun_refining_vertices ψ hψ
  exact ⟨continuous_constructedFun ψ hψ, domSub, codSub, hcell⟩

/-- The bundled tropical curve morphism $\varphi : \Gamma_2 \to \Gamma_1$ induced by an injective
$\boldsymbol{T}$-algebra homomorphism $\psi : \mathrm{Rat}(\Gamma_1) \hookrightarrow
\mathrm{Rat}(\Gamma_2)$. -/
noncomputable def constructedMorphism
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    TropicalCurve.Morphism Γ₂ Γ₁ where
  toFun := constructedFun ψ hψ
  continuous_toFun := continuous_constructedFun ψ hψ
  isMorphism_toFun := isMorphism_constructedFun ψ hψ

@[simp] lemma constructedMorphism_apply
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x' : Γ₂.ExtPoint) :
    constructedMorphism ψ hψ x' = constructedFun ψ hψ x' := rfl

/-- Theorem 1.1: Let $\Gamma_1, \Gamma_2$ be tropical curves and let
$\psi : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$ be an injective
$\boldsymbol{T}$-algebra homomorphism. Then there exists a unique surjective morphism
$\varphi : \Gamma_2 \twoheadrightarrow \Gamma_1$ such that $\varphi(x') = x$ for any
$x' \in \mathrm{Max}'_x$. -/
theorem existsUnique_surjective_morphism_of_injective
    (Γ₁ : TropicalCurve.{u}) (Γ₂ : TropicalCurve.{v})
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    ∃! φ : TropicalCurve.Morphism Γ₂ Γ₁,
      Function.Surjective φ ∧ ∀ (x : Γ₁.ExtPoint) (x' : Γ₂.ExtPoint),
        x' ∈ maxPrime ψ x → φ x' = x := by
  refine ⟨constructedMorphism ψ hψ,
    ⟨surjective_constructedFun ψ hψ, fun x x' hx' ↦
      constructedFun_eq_of_mem_maxPrime ψ hψ hx'⟩,
    fun φ ⟨_, hφ⟩ ↦ ?_⟩
  ext x'
  exact hφ (constructedFun ψ hψ x') x' (mem_maxPrime_constructedFun ψ hψ x')

end MorphismStructure

end Papers.arxiv_2304_03508
