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
# Pullback Equality

This module completes the formalization of Corollary 3.22 of JuAe Song,
*$\boldsymbol{T}$-algebra homomorphisms between rational function semifields of tropical curves*
(`arXiv:2304.03508`): for every injective $\boldsymbol{T}$-algebra homomorphism
$\psi : \mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$ and the induced
surjective tropical curve morphism $\varphi : \Gamma_2 \twoheadrightarrow \Gamma_1$, the pullback
$\varphi^*$ agrees with $\psi$ on all of $\mathrm{Rat}(\Gamma_1)$.

The proof clears terminal slopes along every ray using ray-complement chip-firing powers, builds
a loopless subdivision capturing all breakpoints and ray cutoffs, bisects edges via
`midpoint_edge_refinement_properties`, and decomposes the resulting ray-constant function into a
finite tropical sum of vertex, edge, and ray chip-firing terms.

## Main declarations

- `pullback_constructedMorphism`: Equality `(constructedMorphism ψ hψ).pullback = ψ`.
- `pullback_constructedMorphism_apply`: Pointwise equality
  `(constructedMorphism ψ hψ).pullback f = ψ f`.

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cor5}` (Corollary 3.22): `pullback_constructedMorphism`,
    `pullback_constructedMorphism_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

section PullbackEquality

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Corollary 3.22: For any injective $\boldsymbol{T}$-algebra homomorphism
$\psi : \mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$ and the induced
surjective morphism $\varphi = \mathrm{constructedMorphism}(\psi, h\psi) : \Gamma_2 \to \Gamma_1$,
we have $\psi(f) = \varphi^*(f) = f \circ \varphi$ for every $f \in \mathrm{Rat}(\Gamma_1)$. -/
theorem pullback_constructedMorphism
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    (constructedMorphism ψ hψ).pullback = ψ := by
  classical
  let E : Set (Rat Γ₁) := {h | (constructedMorphism ψ hψ).pullback h = ψ h}
  have hE0 : (0 : Rat Γ₁) ∈ E := by simp [E]
  have hE1 : (1 : Rat Γ₁) ∈ E := by simp [E]
  have hEalg : ∀ c : TropicalSemifield, algebraMap TropicalSemifield (Rat Γ₁) c ∈ E := fun c ↦ by
    simp [E, AlgHom.commutes]
  have hEsmul : ∀ (c : TropicalSemifield) {a : Rat Γ₁}, a ∈ E → c • a ∈ E := fun c {a} ha ↦ by
    change (constructedMorphism ψ hψ).pullback (c • a) = ψ (c • a)
    rw [map_smul (constructedMorphism ψ hψ).pullback, map_smul ψ, ha]
  have hEadd : ∀ {a b : Rat Γ₁}, a ∈ E → b ∈ E → a + b ∈ E := fun {a b} ha hb ↦ by
    change (constructedMorphism ψ hψ).pullback (a + b) = ψ (a + b)
    rw [map_add (constructedMorphism ψ hψ).pullback, map_add ψ, ha, hb]
  have hEmul : ∀ {a b : Rat Γ₁}, a ∈ E → b ∈ E → a * b ∈ E := fun {a b} ha hb ↦ by
    change (constructedMorphism ψ hψ).pullback (a * b) = ψ (a * b)
    rw [map_mul (constructedMorphism ψ hψ).pullback, map_mul ψ, ha, hb]
  have hEinv : ∀ {a : Rat Γ₁}, a ∈ E → a⁻¹ ∈ E := fun {a} ha ↦ by
    change (constructedMorphism ψ hψ).pullback a⁻¹ = ψ a⁻¹
    rw [map_inv₀ (constructedMorphism ψ hψ).pullback, map_inv₀ ψ, ha]
  have hEzpow : ∀ {a : Rat Γ₁} (n : ℤ), a ∈ E → a ^ n ∈ E := fun {a} n ha ↦ by
    change (constructedMorphism ψ hψ).pullback (a ^ n) = ψ (a ^ n)
    rw [map_zpow₀ (constructedMorphism ψ hψ).pullback, map_zpow₀ ψ, ha]
  have hEprod : ∀ {ι : Type u} (s : Finset ι) (F : ι → Rat Γ₁),
      (∀ i ∈ s, F i ∈ E) → (∏ i ∈ s, F i) ∈ E := by
    intro ι s F hF
    induction s using Finset.induction_on with
    | empty => simpa using hE1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact hEmul (hF a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hEsum : ∀ {ι : Type u} (s : Finset ι) (F : ι → Rat Γ₁),
      (∀ i ∈ s, F i ∈ E) → (∑ i ∈ s, F i) ∈ E := by
    intro ι s F hF
    induction s using Finset.induction_on with
    | empty => simpa using hE0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hEadd (hF a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  apply AlgHom.ext; intro f
  change f ∈ E
  rcases f with ⟨_ | g⟩
  · exact hE0
  · -- Step 1: Clear terminal slopes on every ray using `cfRayComplement`
    have hex_rc : ∀ r : Γ₁.Ray, ∃ (t_r : ℝ), 0 < t_r ∧
        ∀ (t₁ : ℝ) (ht₁ : 0 < t₁), t_r ≤ t₁ →
          IsValidCfRayComplementLevel ψ r t₁ ht₁ := fun r ↦ by
      obtain ⟨t₀, ht₀, hvalid⟩ := exists_cfRayComplement_affine_level ψ hψ r
      exact ⟨t₀, ht₀, fun t₁ ht₁ hle ↦
        ⟨fun x' ↦ (hvalid t₁ ht₁ hle).1 x', fun x' h ↦ (hvalid t₁ ht₁ hle).2 x' h⟩⟩
    let t_r : Γ₁.Ray → ℝ := fun r ↦ (hex_rc r).choose
    have ht_r : ∀ r : Γ₁.Ray, 0 < t_r r := fun r ↦ (hex_rc r).choose_spec.1
    have hvalid_ge : ∀ (r : Γ₁.Ray) (t₁ : ℝ) (ht₁ : 0 < t₁), t_r r ≤ t₁ →
        IsValidCfRayComplementLevel ψ r t₁ ht₁ := fun r ↦ (hex_rc r).choose_spec.2
    let rcProd : Rat Γ₁ :=
      ∏ r : Γ₁.Ray, (cfRayComplement Γ₁ r (t_r r) (ht_r r)) ^ (g.rayTerminalSlope r)
    have hrc_mem : ∀ r : Γ₁.Ray,
        (cfRayComplement Γ₁ r (t_r r) (ht_r r)) ^ (g.rayTerminalSlope r) ∈ E := fun r ↦
      hEzpow (g.rayTerminalSlope r)
        (pullback_constructedMorphism_cfRayComplement ψ hψ r (t_r r) (ht_r r)
          (hvalid_ge r (t_r r) (ht_r r) le_rfl))
    have hrcProd_mem : rcProd ∈ E :=
      hEprod Finset.univ
        (fun r : Γ₁.Ray ↦ (cfRayComplement Γ₁ r (t_r r) (ht_r r)) ^ (g.rayTerminalSlope r))
        (fun r _ ↦ hrc_mem r)
    have hrcProd_ne : rcProd ≠ 0 := by
      dsimp only [rcProd]; rw [Finset.prod_ne_zero_iff]
      intro r _; exact zpow_ne_zero _ (cfRayComplement_ne_zero Γ₁ r (t_r r) (ht_r r))
    let f₀ : Rat Γ₁ := ⟨some g⟩ * rcProd
    have hf₀_ne : f₀ ≠ 0 := mul_ne_zero (by intro h; cases h) hrcProd_ne
    suffices hf₀_mem : f₀ ∈ E by
      have hback : ⟨some g⟩ = f₀ * rcProd⁻¹ := by
        dsimp only [f₀]; rw [mul_inv_cancel_right₀ hrcProd_ne]
      rw [hback]; exact hEmul hf₀_mem (hEinv hrcProd_mem)
    rcases hf₀_opt : f₀ with ⟨_ | g₀⟩
    · exact absurd hf₀_opt hf₀_ne
    · -- Step 2: `g₀` is eventually constant on every ray
      have hR_tail : ∀ r : Γ₁.Ray, ∃ R : ℝ, 0 ≤ R ∧
          ∀ t ≥ R, g₀.toFun (Γ₁.graph.rayMap r t) =
            g.rayTerminalIntercept r + (g.rayTerminalSlope r : ℝ) * t_r r := by
        intro r
        obtain ⟨Rg, hRg, hgt⟩ := g.eventually_eq_rayTerminal r
        refine ⟨max Rg (t_r r + 1), le_max_of_le_left hRg, fun t ht ↦ ?_⟩
        have ht_nn : 0 ≤ t := (le_max_of_le_left hRg).trans ht
        have hev : (⟨some g₀⟩ : Rat Γ₁).eval (.finite (Γ₁.graph.rayMap r t)) =
            ((⟨some g⟩ * rcProd : Rat Γ₁)).eval (.finite (Γ₁.graph.rayMap r t)) := by
          rw [← hf₀_opt]
        rw [Rat.eval_some, NonzeroRat.eval_finite, Rat.eval_mul_finite, Rat.eval_some,
          NonzeroRat.eval_finite, hgt t ((le_max_left Rg _).trans ht)] at hev
        dsimp only [rcProd] at hev
        rw [rat_eval_prod_finite] at hev
        have hsum_rc : ∑ r' ∈ Finset.univ,
            ((cfRayComplement Γ₁ r' (t_r r') (ht_r r')) ^ (g.rayTerminalSlope r')).eval
              (.finite (Γ₁.graph.rayMap r t)) =
            (((g.rayTerminalSlope r : ℝ) * -(t - t_r r) : ℝ) : EReal) := by
          rw [Finset.sum_eq_single r]
          · rw [rat_eval_zpow_finite _ (cfRayComplement_ne_zero _ _ _ _),
              eval_cfRayComplement_rayMap_self Γ₁ r (t_r r) (ht_r r) ht_nn,
              max_eq_right (by linarith [le_max_right Rg (t_r r + 1)]), ← EReal.coe_mul]
          · intro r' _ hr'
            rw [rat_eval_zpow_finite _ (cfRayComplement_ne_zero _ _ _ _)]
            have h0 : (cfRayComplement Γ₁ r' (t_r r') (ht_r r')).eval
                (.finite (Γ₁.graph.rayMap r t)) = 0 := by
              rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
              · rw [Γ₁.graph.rayMap_zero, eval_cfRayComplement_vertex]
              · rw [Γ₁.graph.rayMap_of_pos r ht_pos,
                  eval_cfRayComplement_ray_of_ne Γ₁ (Ne.symm hr')]
            rw [h0, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        rw [hsum_rc, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hev
        linarith [show (g.rayTerminalSlope r : ℝ) * t + g.rayTerminalIntercept r +
            (g.rayTerminalSlope r : ℝ) * -(t - t_r r) =
          g.rayTerminalIntercept r + (g.rayTerminalSlope r : ℝ) * t_r r by ring]
      let R_cut : Γ₁.Ray → ℝ := fun r ↦ max (hR_tail r).choose (t_r r)
      have hR_cut_eq : ∀ r : Γ₁.Ray, ∀ t ≥ R_cut r,
          g₀.toFun (Γ₁.graph.rayMap r t) =
            g.rayTerminalIntercept r + (g.rayTerminalSlope r : ℝ) * t_r r :=
        fun r t ht ↦ (hR_tail r).choose_spec.2 t ((le_max_left _ _).trans ht)
      -- Step 3: Build loopless subdivision `sub₁` containing all breakpoints and ray cutoffs
      let S_E : Γ₁.BEdge → Finset ℝ :=
        fun e ↦ (g₀.piecewiseIntegralAffine.1.1 e).2.choose
      have hS_R_ex : ∀ r : Γ₁.Ray, ∃ S : Finset ℝ,
          ∀ u v, 0 ≤ u → u < v → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
            ∃ m c, ∀ t ∈ Set.Icc u v, g₀.toFun (Γ₁.graph.rayMap r t) = m * t + c := by
        intro r
        obtain ⟨B, _, hIcc, m₀, c₀, htail⟩ := g₀.piecewiseIntegralAffine.1.2 r
        obtain ⟨_, S₀, _, hS₀⟩ := hIcc
        refine ⟨insert B S₀, fun u v hu huv hdisj ↦ ?_⟩
        have hB_not : B ∉ Set.Ioo u v :=
          Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self B S₀))
        rcases le_or_gt v B with hvB | hBv
        · refine hS₀ u v hu huv hvB (Set.disjoint_left.mpr fun x hxS₀ hxoo ↦ ?_)
          exact Set.disjoint_left.mp hdisj
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxS₀)) hxoo
        · have hBu : B ≤ u := by
            by_contra huB; push Not at huB
            exact hB_not ⟨huB, hBv⟩
          exact ⟨m₀, c₀, fun t ht ↦ htail t (hBu.trans ht.1)⟩
      let S_R : Γ₁.Ray → Finset ℝ := fun r ↦ (hS_R_ex r).choose
      let BP : Finset Γ₁.graph.Point :=
        (Finset.univ.image fun v : Γ₁.V ↦ (.vertex v : Γ₁.graph.Point)) ∪
        ((Finset.univ.biUnion fun e : Γ₁.BEdge ↦ (S_E e).image fun u ↦ Γ₁.graph.edgeMap e u) ∪
         (Finset.univ.biUnion fun r : Γ₁.Ray ↦ (S_R r).image fun u ↦ Γ₁.graph.rayMap r u))
      obtain ⟨sub₁, hBP_sub, hray₁⟩ := exists_loopless_subdivision_with_ray_cut Γ₁ BP R_cut
      have hBP_V : ∀ v : Γ₁.V, (.vertex v : Γ₁.graph.Point) ∈ BP := fun v ↦
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      have hS_E : ∀ e : Γ₁.BEdge,
          (∀ u ∈ S_E e, Γ₁.graph.edgeMap e u ∈ BP) ∧
          ∀ u v, 0 ≤ u → u < v → v ≤ Γ₁.graph.edgeLen e →
            Disjoint (↑(S_E e) : Set ℝ) (Set.Ioo u v) →
            ∃ m c, ∀ t ∈ Set.Icc u v, g₀.toFun (Γ₁.graph.edgeMap e t) = m * t + c := fun e ↦
        ⟨fun u hu ↦ Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ hu⟩)),
         (g₀.piecewiseIntegralAffine.1.1 e).2.choose_spec.2⟩
      have hS_R : ∀ r : Γ₁.Ray,
          (∀ u ∈ S_R r, Γ₁.graph.rayMap r u ∈ BP) ∧
          ∀ u v, 0 ≤ u → u < v →
            Disjoint (↑(S_R r) : Set ℝ) (Set.Ioo u v) →
            ∃ m c, ∀ t ∈ Set.Icc u v, g₀.toFun (Γ₁.graph.rayMap r t) = m * t + c := fun r ↦
        ⟨fun u hu ↦ Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem _ hu⟩)),
         (hS_R_ex r).choose_spec⟩
      have hsub₁_E := fun e' : sub₁.model.BEdge ↦
        affine_on_subdivision_edge g₀ sub₁ BP hBP_sub hBP_V S_E hS_E S_R hS_R e'
      have hsub₁_R : ∀ (r' : sub₁.model.Ray) (t : ℝ), 0 ≤ t →
          g₀.toFun (sub₁.pointIso (sub₁.model.graph.rayMap r' t)) =
            g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.rayOrigin r'))) := by
        intro r' t ht
        obtain ⟨R₁, _, hR₁_cut, hr⟩ := hray₁ r'
        have h0 := hr 0 le_rfl
        rw [sub₁.model.graph.rayMap_zero, add_zero] at h0
        rw [hr t ht, h0, hR_cut_eq _ (R₁ + t) (by linarith), hR_cut_eq _ R₁ hR₁_cut]
      -- Step 4: Bisect every edge of `sub₁.model` once so `dist (src e) (tgt e) = edgeLen e`
      let k₁_max : ℕ := ∑ e' : sub₁.model.BEdge, (hsub₁_E e').choose.natAbs
      obtain ⟨ref, M, hdist_ends, hclamp, hray_ref, href_V⟩ :=
        midpoint_edge_refinement_properties sub₁.loopless k₁_max
      let G := ref.model
      let ι : G.graph.Point ≃ᵢ Γ₁.graph.Point := ref.pointIso.trans sub₁.pointIso
      let fG : G.graph.Point → ℝ := fun q ↦ g₀.toFun (ι q)
      have hfG_R : ∀ (r : G.Ray) (t : ℝ), 0 ≤ t →
          fG (G.graph.rayMap r t) = fG (.vertex (G.graph.rayOrigin r)) := by
        intro r t ht
        dsimp only [fG, ι]
        simp only [IsometryEquiv.trans_apply]
        have h0 := hray_ref r 0 le_rfl
        rw [G.graph.rayMap_zero] at h0
        rw [hray_ref r t ht, h0, hsub₁_R (ref.rayEquiv r) t ht,
          hsub₁_R (ref.rayEquiv r) 0 le_rfl]
      have hfG_E : ∀ e : G.BEdge, ∃ k : ℤ, k.natAbs ≤ k₁_max ∧
          ∀ s ∈ Set.Icc 0 (G.graph.edgeLen e),
            fG (G.graph.edgeMap e s) = fG (.vertex (G.graph.src e)) + (k : ℝ) * s := by
        intro e
        let L_e := G.graph.edgeLen e
        have hL_e : 0 < L_e := G.graph.edgeLen_pos e
        let γ : ℝ → sub₁.model.graph.Point := fun s ↦ ref.pointIso (G.graph.edgeMap e s)
        have hγ_cont : ContinuousOn γ (Set.Icc 0 L_e) :=
          ref.pointIso.continuous.continuousOn.comp
            (G.graph.continuous_edgeMap e).continuousOn (fun _ _ ↦ Set.mem_univ _)
        have hγ_no_vert : ∀ s ∈ Set.Ioo 0 L_e, ∀ v : sub₁.model.V, γ s ≠ .vertex v := by
          intro s hs v hv
          obtain ⟨w, hw⟩ := href_V v
          have hinj := ref.pointIso.injective (hv.trans hw.symm)
          rw [G.graph.edgeMap_of_mem_Ioo e hs] at hinj
          cases hinj
        rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hL_e
            (hγ_cont.mono Set.Ioo_subset_Icc_self) hγ_no_vert with ⟨e', h_all_e'⟩ | ⟨r', h_all_r'⟩
        · let k' : ℤ := (hsub₁_E e').choose
          have hk'_eq := (hsub₁_E e').choose_spec
          have hk'_le : k'.natAbs ≤ k₁_max :=
            Finset.single_le_sum
              (f := fun e₀ : sub₁.model.BEdge ↦ (hsub₁_E e₀).choose.natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e')
          let L' := sub₁.model.graph.edgeLen e'
          have hL' : 0 < L' := sub₁.model.graph.edgeLen_pos e'
          let c : ℝ → ℝ := fun s ↦
            if h : γ s ∈ sub₁.model.graph.openEdgeSet e' then (Classical.choose h).1 else 0
          have hc_mem : ∀ s ∈ Set.Ioo 0 L_e, c s ∈ Set.Ioo 0 L' := fun s hs ↦ by
            have hm := h_all_e' s hs
            dsimp only [c]
            rw [dite_eq_left_of_eq_true (eq_true hm)]
            exact (Classical.choose hm).2
          have hc_eq : ∀ s ∈ Set.Ioo 0 L_e, sub₁.model.graph.edgeMap e' (c s) = γ s :=
            fun s hs ↦ by
              have hm := h_all_e' s hs
              dsimp only [c]
              rw [dite_eq_left_of_eq_true (eq_true hm),
                sub₁.model.graph.edgeMap_coe_Ioo e' (Classical.choose hm)]
              exact Classical.choose_spec hm
          have hc_cont_oo : ContinuousOn c (Set.Ioo 0 L_e) := by
            rw [Metric.continuousOn_iff]; intro x hx ε' hε'
            let mx := min (c x) (L' - c x)
            have hmx : 0 < mx := lt_min (hc_mem x hx).1 (sub_pos.mpr (hc_mem x hx).2)
            let δc := min (min (x / 2) ((L_e - x) / 2)) (min ε' (mx / 2))
            have hδc : 0 < δc := lt_min (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2)))
              (lt_min hε' (half_pos hmx))
            refine ⟨δc, hδc, fun y hy hxy ↦ ?_⟩
            rw [Real.dist_eq] at hxy ⊢
            have hy_oo : y ∈ Set.Ioo 0 L_e := hy
            have hle_half : |y - x| ≤ G.graph.edgeLen e / 2 :=
              hxy.le.trans ((min_le_left _ _).trans (by
                change min (x / 2) ((L_e - x) / 2) ≤ L_e / 2
                linarith [min_le_left (x / 2) ((L_e - x) / 2),
                  min_le_right (x / 2) ((L_e - x) / 2)]))
            have hdy : dist (γ x) (γ y) < min ε' (mx / 2) := by
              dsimp only [γ]; rw [ref.pointIso.dist_eq,
                G.graph.dist_edgeMap_eq_abs_sub_of_le_half e
                  ⟨hx.1.le, hx.2.le⟩ ⟨hy_oo.1.le, hy_oo.2.le⟩ hle_half]
              exact hxy.trans_le (min_le_right _ _)
            rw [← hc_eq x hx, ← hc_eq y hy_oo,
              sub₁.model.graph.dist_edgeMap_eq_min e'
                ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
                ⟨(hc_mem y hy_oo).1.le, (hc_mem y hy_oo).2.le⟩] at hdy
            have hother : mx / 2 ≤ L' - |c y - c x| +
                dist (.vertex (sub₁.model.graph.src e') : sub₁.model.graph.Point)
                  (.vertex (sub₁.model.graph.tgt e')) := by
              rcases le_total (c x) (c y) with hle | hge
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                linarith [(hc_mem y hy_oo).2, min_le_left (c x) (L' - c x),
                  dist_nonneg
                    (x := (.vertex (sub₁.model.graph.src e') : sub₁.model.graph.Point))
                    (y := .vertex (sub₁.model.graph.tgt e'))]
              · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
                linarith [(hc_mem y hy_oo).1, min_le_right (c x) (L' - c x),
                  dist_nonneg
                    (x := (.vertex (sub₁.model.graph.src e') : sub₁.model.graph.Point))
                    (y := .vertex (sub₁.model.graph.tgt e'))]
            exact ((min_lt_iff.mp hdy).resolve_right (fun h ↦ by
              linarith [min_le_right ε' (mx / 2)])).trans_le (min_le_left _ _)
          have h_iso_small : ∀ p ∈ Set.Ioo 0 L_e, ∀ q ∈ Set.Ioo 0 L_e,
              |q - p| ≤ min (L_e / 2) (L' / 4) → |c q - c p| = |q - p| := by
            intro p hp q hq hpq
            have hd : dist (γ p) (γ q) = |q - p| := by
              dsimp only [γ]; rw [ref.pointIso.dist_eq]
              exact G.graph.dist_edgeMap_eq_abs_sub_of_le_half e
                ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ (hpq.trans (min_le_left _ _))
            rw [← hc_eq p hp, ← hc_eq q hq] at hd
            have hmin := sub₁.model.graph.min_abs_sub_le_dist_edgeMap e'
              ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
              ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩
            rw [hd] at hmin
            have hgap : ∀ t' ∈ Set.Ioo 0 L_e, |t' - p| ≤ min (L_e / 2) (L' / 4) →
                |c t' - c p| ≤ L' / 4 ∨ 3 * L' / 4 ≤ |c t' - c p| := by
              intro t' ht' htp
              have hdt' : dist (γ p) (γ t') = |t' - p| := by
                dsimp only [γ]; rw [ref.pointIso.dist_eq]
                exact G.graph.dist_edgeMap_eq_abs_sub_of_le_half e
                  ⟨hp.1.le, hp.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (htp.trans (min_le_left _ _))
              rw [← hc_eq p hp, ← hc_eq t' ht'] at hdt'
              have hmint' := sub₁.model.graph.min_abs_sub_le_dist_edgeMap e'
                ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
                ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
              rw [hdt'] at hmint'
              have hle4 : |t' - p| ≤ L' / 4 := htp.trans (min_le_right _ _)
              rcases min_le_iff.mp hmint' with h1 | h2
              · exact Or.inl (h1.trans hle4)
              · right; linarith
            have hle_quarter : |c q - c p| ≤ L' / 4 := by
              let f_d : ℝ → ℝ := fun t' ↦ |c t' - c p|
              have hf_c : ContinuousOn f_d (Set.Ioo 0 L_e) :=
                (hc_cont_oo.sub continuousOn_const).abs
              let lo := min p q; let hi := max p q
              have hsub_oo : Set.Icc lo hi ⊆ Set.Ioo 0 L_e := fun t' ht' ↦
                ⟨(lt_min hp.1 hq.1).trans_le ht'.1, ht'.2.trans_lt (max_lt hp.2 hq.2)⟩
              have hsub_union : Set.Icc lo hi ⊆
                  (Set.Ioo 0 L_e ∩ f_d ⁻¹' Set.Iio (L' / 2)) ∪
                    (Set.Ioo 0 L_e ∩ f_d ⁻¹' Set.Ioi (L' / 2)) := by
                intro t' ht'
                have ht'_pq : |t' - p| ≤ min (L_e / 2) (L' / 4) := by
                  rcases le_total p q with hle | hge
                  · have hlo : lo = p := min_eq_left hle
                    have hhi : hi = q := max_eq_right hle
                    rw [hlo] at ht'; rw [hhi] at ht'
                    rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
                    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hpq; linarith [ht'.2]
                  · have hlo : lo = q := min_eq_right hge
                    have hhi : hi = p := max_eq_left hge
                    rw [hlo] at ht'; rw [hhi] at ht'
                    rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)]
                    rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hpq; linarith [ht'.1]
                rcases hgap t' (hsub_oo ht') ht'_pq with h1 | h2
                · exact Or.inl ⟨hsub_oo ht',
                    by simp only [Set.mem_preimage, Set.mem_Iio, f_d]; linarith⟩
                · exact Or.inr ⟨hsub_oo ht',
                    by simp only [Set.mem_preimage, Set.mem_Ioi, f_d]; linarith⟩
              have hp_cc : p ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
              have hq_cc : q ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
              have hsub_left :=
                (isConnected_Icc (min_le_max : lo ≤ hi)).isPreconnected.subset_left_of_subset_union
                  (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
                  (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
                  (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
                    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
                      Set.mem_Ioi] at h1 h2
                    linarith [h1.2, h2.2])
                  hsub_union ⟨p, hp_cc, ⟨hp, by dsimp [f_d]; simp [half_pos hL']⟩⟩
              rcases hgap q hq hpq with h1 | h2
              · exact h1
              · exfalso
                have hlt2 := (hsub_left hq_cc).2
                simp only [Set.mem_preimage, Set.mem_Iio, f_d] at hlt2; linarith
            rcases min_le_iff.mp hmin with h1 | h2
            · rw [sub₁.model.graph.dist_edgeMap_eq_min e'
                ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
                ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩] at hd
              exact le_antisymm h1 (hd ▸ min_le_left _ _)
            · exfalso; linarith [hpq.trans (min_le_right (L_e / 2) (L' / 4))]
          rcases linear_of_local_abs_sub_eq hL_e (lt_min (half_pos hL_e) (by linarith))
              h_iso_small with hplus | hminus
          · let c₀ := c (L_e / 2) - L_e / 2
            have h_ext : ∀ x ∈ Set.Icc 0 L_e,
                c₀ + x ∈ Set.Icc 0 L' ∧ sub₁.model.graph.edgeMap e' (c₀ + x) = γ x := by
              intro x hx
              have hnhds : (𝓝[Set.Ioo 0 L_e] x).NeBot :=
                mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL_e.ne]; exact hx)
              have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L_e] x) (𝓝 (c₀ + x)) :=
                (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := x) (by fun_prop)).mono_left
                  nhdsWithin_le_nhds
              have h1 : c₀ + x ∈ Set.Icc 0 L' :=
                isClosed_Icc.mem_of_tendsto htend (by
                  filter_upwards [self_mem_nhdsWithin] with t ht
                  have hlin : c₀ + t = c t := by
                    rw [hplus t ht]; dsimp only [c₀]; ring
                  rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
              have h2 : sub₁.model.graph.edgeMap e' (c₀ + x) = γ x := by
                have ha :=
                  (sub₁.model.graph.continuous_edgeMap e').continuousAt.tendsto.comp htend
                have hb : Tendsto γ (𝓝[Set.Ioo 0 L_e] x) (𝓝 (γ x)) :=
                  (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
                have hev :
                    (fun t ↦ sub₁.model.graph.edgeMap e' (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L_e] x] γ := by
                  filter_upwards [self_mem_nhdsWithin] with t ht
                  have hlin : c₀ + t = c t := by
                    rw [hplus t ht]; dsimp only [c₀]; ring
                  rw [hlin, hc_eq t ht]
                exact tendsto_nhds_unique (ha.congr' hev) hb
              exact ⟨h1, h2⟩
            refine ⟨k', hk'_le, fun s hs ↦ ?_⟩
            dsimp only [fG, ι]
            simp only [IsometryEquiv.trans_apply]
            change g₀.toFun (sub₁.pointIso (γ s)) = _
            rw [← (h_ext s hs).2, hk'_eq (c₀ + s) (h_ext s hs).1]
            have h0 := (h_ext 0 ⟨le_rfl, hL_e.le⟩).2; rw [add_zero] at h0
            have h0v := congrArg (fun q ↦ g₀.toFun (sub₁.pointIso q)) h0
            have hγ0 : γ 0 = ref.pointIso (.vertex (G.graph.src e)) := by simp [γ]
            rw [hk'_eq c₀ (by simpa using (h_ext 0 ⟨le_rfl, hL_e.le⟩).1), hγ0] at h0v
            linarith [show g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.src e'))) +
                (k' : ℝ) * (c₀ + s) =
              (g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.src e'))) + (k' : ℝ) * c₀) +
                (k' : ℝ) * s by ring]
          · let c₀ := c (L_e / 2) + L_e / 2
            have h_ext : ∀ x ∈ Set.Icc 0 L_e,
                c₀ - x ∈ Set.Icc 0 L' ∧ sub₁.model.graph.edgeMap e' (c₀ - x) = γ x := by
              intro x hx
              have hnhds : (𝓝[Set.Ioo 0 L_e] x).NeBot :=
                mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL_e.ne]; exact hx)
              have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L_e] x) (𝓝 (c₀ - x)) :=
                (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := x) (by fun_prop)).mono_left
                  nhdsWithin_le_nhds
              have h1 : c₀ - x ∈ Set.Icc 0 L' :=
                isClosed_Icc.mem_of_tendsto htend (by
                  filter_upwards [self_mem_nhdsWithin] with t ht
                  have hlin : c₀ - t = c t := by
                    rw [hminus t ht]; dsimp only [c₀]; ring
                  rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
              have h2 : sub₁.model.graph.edgeMap e' (c₀ - x) = γ x := by
                have ha :=
                  (sub₁.model.graph.continuous_edgeMap e').continuousAt.tendsto.comp htend
                have hb : Tendsto γ (𝓝[Set.Ioo 0 L_e] x) (𝓝 (γ x)) :=
                  (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
                have hev :
                    (fun t ↦ sub₁.model.graph.edgeMap e' (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L_e] x] γ := by
                  filter_upwards [self_mem_nhdsWithin] with t ht
                  have hlin : c₀ - t = c t := by
                    rw [hminus t ht]; dsimp only [c₀]; ring
                  rw [hlin, hc_eq t ht]
                exact tendsto_nhds_unique (ha.congr' hev) hb
              exact ⟨h1, h2⟩
            refine ⟨-k', by simpa using hk'_le, fun s hs ↦ ?_⟩
            dsimp only [fG, ι]
            simp only [IsometryEquiv.trans_apply]
            change g₀.toFun (sub₁.pointIso (γ s)) = _
            rw [← (h_ext s hs).2, hk'_eq (c₀ - s) (h_ext s hs).1]
            have h0 := (h_ext 0 ⟨le_rfl, hL_e.le⟩).2; rw [sub_zero] at h0
            have h0v := congrArg (fun q ↦ g₀.toFun (sub₁.pointIso q)) h0
            have hγ0 : γ 0 = ref.pointIso (.vertex (G.graph.src e)) := by simp [γ]
            rw [hk'_eq c₀ (by simpa using (h_ext 0 ⟨le_rfl, hL_e.le⟩).1), hγ0] at h0v
            push_cast
            linarith [show g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.src e'))) +
                (k' : ℝ) * (c₀ - s) =
              (g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.src e'))) + (k' : ℝ) * c₀) +
                -(k' : ℝ) * s by ring]
        · refine ⟨0, Nat.zero_le _, fun s hs ↦ ?_⟩
          rw [Int.cast_zero, zero_mul, add_zero]
          have hconst_oo : ∀ t ∈ Set.Ioo 0 L_e, fG (G.graph.edgeMap e t) =
              g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.rayOrigin r'))) := by
            intro t ht
            rcases h_all_r' t ht with ⟨t', ht'⟩
            dsimp only [fG, ι]
            simp only [IsometryEquiv.trans_apply]
            change g₀.toFun (sub₁.pointIso (γ t)) = _
            rw [← ht', ← sub₁.model.graph.rayMap_coe_Ioi r' t', hsub₁_R r' t'.1 t'.2.le]
          have hcont_fg : ContinuousOn (fun t ↦ fG (G.graph.edgeMap e t)) (Set.Icc 0 L_e) :=
            (g₀.continuous.comp ι.continuous).continuousOn.comp
              (G.graph.continuous_edgeMap e).continuousOn (fun _ _ ↦ Set.mem_univ _)
          have hval_all : ∀ t ∈ Set.Icc 0 L_e, fG (G.graph.edgeMap e t) =
              g₀.toFun (sub₁.pointIso (.vertex (sub₁.model.graph.rayOrigin r'))) := by
            intro t ht
            have hnhds : (𝓝[Set.Ioo 0 L_e] t).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL_e.ne]; exact ht)
            have htend : Tendsto (fun x ↦ fG (G.graph.edgeMap e x)) (𝓝[Set.Ioo 0 L_e] t)
                (𝓝 (fG (G.graph.edgeMap e t))) :=
              (hcont_fg.continuousWithinAt ht).mono Set.Ioo_subset_Icc_self
            exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with x hx; exact (hconst_oo x hx).symm))
          rw [hval_all s hs, ← G.graph.edgeMap_zero e, hval_all 0 ⟨le_rfl, hL_e.le⟩]
      -- Step 5: Express `f₀` as a finite tropical sum of vertex, edge, and ray chip-firing terms
      let a : G.V → ℝ := fun w ↦ fG (.vertex w)
      let p_v : G.V → Γ₁.graph.Point := fun w ↦ ι (.vertex w)
      let k_e : G.BEdge → ℤ := fun e ↦ (hfG_E e).choose
      have hk_e_le : ∀ e : G.BEdge, (k_e e).natAbs ≤ k₁_max := fun e ↦ (hfG_E e).choose_spec.1
      have hk_e_abs : ∀ e : G.BEdge, |(k_e e : ℝ)| ≤ (k₁_max : ℝ) := fun e ↦ by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact Nat.cast_le.mpr (hk_e_le e)
      have hk_e_eq : ∀ (e : G.BEdge) (s : ℝ), s ∈ Set.Icc 0 (G.graph.edgeLen e) →
          fG (G.graph.edgeMap e s) = a (G.graph.src e) + (k_e e : ℝ) * s :=
        fun e ↦ (hfG_E e).choose_spec.2
      have hk_e_end : ∀ e : G.BEdge,
          a (G.graph.tgt e) = a (G.graph.src e) + (k_e e : ℝ) * G.graph.edgeLen e := by
        intro e
        have h := hk_e_eq e (G.graph.edgeLen e) ⟨(G.graph.edgeLen_pos e).le, le_rfl⟩
        rwa [G.graph.edgeMap_edgeLen] at h
      have hv_lip : ∀ u v : G.V,
          |a v - a u| ≤ (k₁_max : ℝ) * dist (.vertex u : G.graph.Point) (.vertex v) :=
        vertex_lip_bound_of_edge_affine fG k₁_max hfG_E hfG_R
      have hv_le_all : ∀ (w : G.V) (q : G.graph.Point),
          a w - (k₁_max : ℝ) * dist (.vertex w : G.graph.Point) q ≤ fG q := by
        intro w q
        rcases q with u | ⟨e, s⟩ | ⟨r, t⟩
        · have h := (abs_sub_le_iff.mp (hv_lip w u)).2
          change a w - (k₁_max : ℝ) * dist (.vertex w : G.graph.Point) (.vertex u) ≤ a u
          linarith
        · rw [← G.graph.edgeMap_coe_Ioo e s, hk_e_eq e s.1 ⟨s.2.1.le, s.2.2.le⟩]
          have hd := dist_edgeMap_eq_min_of_notMem_openEdgeSet G.graph e s.2
            (x := .vertex w) (by rintro ⟨_, h'⟩; cases h')
          rcases min_cases
              (dist (.vertex w : G.graph.Point) (.vertex (G.graph.src e)) + s.1)
              (dist (.vertex w : G.graph.Point) (.vertex (G.graph.tgt e)) +
                (G.graph.edgeLen e - s.1)) with
            ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hd, hm]
          · have h1 := (abs_sub_le_iff.mp (hv_lip w (G.graph.src e))).2
            have hk_ge : -(k₁_max : ℝ) ≤ (k_e e : ℝ) := (abs_le.mp (hk_e_abs e)).1
            nlinarith [s.2.1]
          · have h1 := (abs_sub_le_iff.mp (hv_lip w (G.graph.tgt e))).2
            have hk_le : (k_e e : ℝ) ≤ (k₁_max : ℝ) := (abs_le.mp (hk_e_abs e)).2
            rw [hk_e_end e] at h1
            nlinarith [s.2.2]
        · rw [← G.graph.rayMap_coe_Ioi r t, hfG_R r t.1 t.2.le]
          have h1 := (abs_sub_le_iff.mp (hv_lip w (G.graph.rayOrigin r))).2
          have htri : dist (.vertex w : G.graph.Point) (.vertex (G.graph.rayOrigin r)) ≤
              dist (.vertex w : G.graph.Point) (G.graph.rayMap r t.1) := by
            have hray_d := dist_rayMap_of_notMem_openRaySet G (.vertex w) r
              (by rintro ⟨_, h⟩; cases h) t.2.le
            linarith [show (0 : ℝ) < t.1 from t.2]
          change a w - (k₁_max : ℝ) * dist (.vertex w : G.graph.Point) (G.graph.rayMap r t.1) ≤
            a (G.graph.rayOrigin r)
          nlinarith [show (0 : ℝ) ≤ (k₁_max : ℝ) from Nat.cast_nonneg k₁_max]
      let r₁ : G.Ray → Γ₁.Ray := fun r ↦ sub₁.rayEquiv (ref.rayEquiv r)
      let R_r : G.Ray → ℝ := fun r ↦ (hray₁ (ref.rayEquiv r)).choose
      have hR_r_ge_t : ∀ r : G.Ray, t_r (r₁ r) ≤ R_r r := fun r ↦
        (le_max_right _ _).trans (hray₁ (ref.rayEquiv r)).choose_spec.2.1
      have hR_r_pos : ∀ r : G.Ray, 0 < R_r r := fun r ↦ (ht_r (r₁ r)).trans_le (hR_r_ge_t r)
      have hι_ray : ∀ (r : G.Ray) (t : ℝ), 0 ≤ t →
          ι (G.graph.rayMap r t) = Γ₁.graph.rayMap (r₁ r) (R_r r + t) := fun r t ht ↦ by
        dsimp only [ι]
        rw [IsometryEquiv.trans_apply, hray_ref r t ht]
        exact (hray₁ (ref.rayEquiv r)).choose_spec.2.2 t ht
      let VTerm : G.V → Rat Γ₁ := fun w ↦
        (ofReal (a w) : TropicalSemifield) • (cfPointInf Γ₁ (p_v w)) ^ (k₁_max : ℤ)
      let ETerm : G.BEdge → Rat Γ₁ := fun e ↦
        (ofReal (a (G.graph.src e)) : TropicalSemifield) •
          ((cfPointInf Γ₁ (p_v (G.graph.src e))) ^ (-k_e e) *
            (cfPointInf Γ₁ (p_v (G.graph.src e)) * cfPointInf Γ₁ (p_v (G.graph.tgt e)) *
              algebraMap TropicalSemifield (Rat Γ₁) (ofReal (G.graph.edgeLen e))) ^ (M : ℤ))
      let RTerm : G.Ray → Rat Γ₁ := fun r ↦
        (ofReal (a (G.graph.rayOrigin r)) : TropicalSemifield) •
          ((cfPointInf Γ₁ (p_v (G.graph.rayOrigin r)) *
            (cfRayComplement Γ₁ (r₁ r) (R_r r) (hR_r_pos r))⁻¹) ^ (k₁_max : ℤ))
      have hV_mem : ∀ w : G.V, VTerm w ∈ E := fun w ↦
        hEsmul _ (hEzpow _ (pullback_constructedMorphism_cfPointInf ψ hψ (p_v w)))
      have hE_mem : ∀ e : G.BEdge, ETerm e ∈ E := fun e ↦
        hEsmul _ (hEmul (hEzpow _ (pullback_constructedMorphism_cfPointInf ψ hψ _))
          (hEzpow _ (hEmul (hEmul (pullback_constructedMorphism_cfPointInf ψ hψ _)
            (pullback_constructedMorphism_cfPointInf ψ hψ _)) (hEalg _))))
      have hR_mem : ∀ r : G.Ray, RTerm r ∈ E := fun r ↦
        hEsmul _ (hEzpow _ (hEmul (pullback_constructedMorphism_cfPointInf ψ hψ _)
          (hEinv (pullback_constructedMorphism_cfRayComplement ψ hψ (r₁ r) (R_r r) (hR_r_pos r)
            (hvalid_ge (r₁ r) (R_r r) (hR_r_pos r) (hR_r_ge_t r))))))
      have hf₀_decomp :
          f₀ = ((∑ w : G.V, VTerm w) + (∑ e : G.BEdge, ETerm e)) + (∑ r : G.Ray, RTerm r) := by
        apply Rat.ext_of_finite_eval; intro z
        let q : G.graph.Point := ι.symm z
        have hzq : ι q = z := ι.apply_symm_apply z
        have hV_eval : ∀ w : G.V, (VTerm w).eval (.finite z) =
            ((a w - (k₁_max : ℝ) * dist (.vertex w : G.graph.Point) q : ℝ) : EReal) := by
          intro w
          rw [Rat.eval_smul_ofReal, rat_eval_zpow_finite _ (cfPointInf_ne_zero Γ₁ _),
            eval_cfPointInf_finite, ← hzq, show p_v w = ι (.vertex w) from rfl, ι.dist_eq,
            Int.cast_natCast, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          ring
        have hE_eval : ∀ e : G.BEdge, (ETerm e).eval (.finite z) =
            ((a (G.graph.src e) +
                (k_e e : ℝ) * dist (.vertex (G.graph.src e) : G.graph.Point) q -
              (M : ℝ) * (dist (.vertex (G.graph.src e) : G.graph.Point) q +
                dist (.vertex (G.graph.tgt e) : G.graph.Point) q - G.graph.edgeLen e) : ℝ) :
              EReal) := by
          intro e
          dsimp only [ETerm]
          rw [Rat.eval_smul_ofReal, Rat.eval_mul_finite,
            rat_eval_zpow_finite _ (cfPointInf_ne_zero Γ₁ _),
            rat_eval_zpow_finite _ (by
              intro h0
              have he := congrArg (fun h : Rat Γ₁ ↦ h.eval (.finite z)) h0
              rw [Rat.eval_mul_finite, Rat.eval_mul_finite, Rat.eval_algebraMap_ofReal,
                eval_cfPointInf_finite, eval_cfPointInf_finite, ← EReal.coe_add,
                ← EReal.coe_add, Rat.eval_zero] at he
              cases he),
            Rat.eval_mul_finite, Rat.eval_mul_finite, Rat.eval_algebraMap_ofReal,
            eval_cfPointInf_finite, eval_cfPointInf_finite, ← hzq,
            show p_v (G.graph.src e) = ι (.vertex (G.graph.src e)) from rfl,
            show p_v (G.graph.tgt e) = ι (.vertex (G.graph.tgt e)) from rfl,
            ι.dist_eq, ι.dist_eq]
          simp only [Int.cast_neg, Int.cast_natCast, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.coe_eq_coe_iff]
          ring
        have hE_eq_edge : ∀ (e : G.BEdge) (s : Set.Ioo 0 (G.graph.edgeLen e)),
            q = .edge e s → (ETerm e).eval (.finite z) = (fG q : EReal) := by
          intro e s hq_eq
          rw [hE_eval e, hq_eq, ← G.graph.edgeMap_coe_Ioo e s,
            hk_e_eq e s.1 ⟨s.2.1.le, s.2.2.le⟩, EReal.coe_eq_coe_iff]
          have hle_s : dist (.vertex (G.graph.src e) : G.graph.Point) (G.graph.edgeMap e s.1) ≤
              s.1 := by
            rw [← G.graph.edgeMap_zero e]
            exact (G.graph.dist_edgeMap_le e 0 s.1).trans (by rw [sub_zero, abs_of_pos s.2.1])
          have hle_t : dist (.vertex (G.graph.tgt e) : G.graph.Point) (G.graph.edgeMap e s.1) ≤
              G.graph.edgeLen e - s.1 := by
            rw [← G.graph.edgeMap_edgeLen e]
            exact (G.graph.dist_edgeMap_le e (G.graph.edgeLen e) s.1).trans
              (by rw [abs_of_nonpos (sub_nonpos.mpr s.2.2.le), neg_sub])
          have htri_e := dist_triangle (.vertex (G.graph.src e) : G.graph.Point)
            (G.graph.edgeMap e s.1) (.vertex (G.graph.tgt e))
          rw [hdist_ends e, dist_comm (G.graph.edgeMap e s.1)] at htri_e
          have hd_src : dist (.vertex (G.graph.src e) : G.graph.Point) (G.graph.edgeMap e s.1) =
              s.1 := by linarith
          have hd_tgt : dist (.vertex (G.graph.tgt e) : G.graph.Point) (G.graph.edgeMap e s.1) =
              G.graph.edgeLen e - s.1 := by linarith
          rw [hd_src, hd_tgt]
          ring
        have hR_eq_ray : ∀ (r : G.Ray) (t : Set.Ioi (0 : ℝ)),
            q = .ray r t → (RTerm r).eval (.finite z) = (fG q : EReal) := by
          intro r t hq_eq
          dsimp only [RTerm]
          rw [Rat.eval_smul_ofReal,
            rat_eval_zpow_finite _ (mul_ne_zero (cfPointInf_ne_zero Γ₁ _)
              (inv_ne_zero (cfRayComplement_ne_zero Γ₁ _ _ _))),
            Rat.eval_mul_finite, eval_cfPointInf_finite,
            Rat.eval_inv_finite _ _ (cfRayComplement_ne_zero Γ₁ _ _ _),
            ← hzq, show p_v (G.graph.rayOrigin r) = ι (.vertex (G.graph.rayOrigin r)) from rfl,
            ι.dist_eq, hq_eq, ← G.graph.rayMap_coe_Ioi r t,
            hι_ray r t.1 t.2.le,
            eval_cfRayComplement_rayMap_self Γ₁ (r₁ r) (R_r r) (hR_r_pos r)
              (add_nonneg (hR_r_pos r).le t.2.le),
            hfG_R r t.1 t.2.le]
          have hd_ray : dist (.vertex (G.graph.rayOrigin r) : G.graph.Point)
              (G.graph.rayMap r t.1) = t.1 := by
            rw [← G.graph.rayMap_zero r, G.graph.dist_rayMap_eq_abs_sub r le_rfl t.2.le,
              sub_zero, abs_of_pos t.2]
          rw [hd_ray, max_eq_right (by linarith [show (0 : ℝ) < t.1 from t.2]), ← EReal.coe_neg,
            neg_neg, ← EReal.coe_add, Int.cast_natCast, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.coe_eq_coe_iff]
          dsimp only [a]; ring
        have hV_le : ∀ w : G.V, (VTerm w).eval (.finite z) ≤ (fG q : EReal) := fun w ↦ by
          rw [hV_eval w, EReal.coe_le_coe_iff]; exact hv_le_all w q
        have hE_le : ∀ e : G.BEdge, (ETerm e).eval (.finite z) ≤ (fG q : EReal) := by
          intro e
          by_cases hq_in : q ∈ G.graph.openEdgeSet e
          · rcases hq_in with ⟨s, hs⟩
            exact (hE_eq_edge e s hs.symm).le
          · rw [hE_eval e, EReal.coe_le_coe_iff]
            have hcl := hclamp e q hq_in
            rcases le_total (dist (.vertex (G.graph.src e) : G.graph.Point) q)
              (dist (.vertex (G.graph.tgt e) : G.graph.Point) q) with hle | hge
            · rw [min_eq_left hle] at hcl
              have hk_le : (k_e e : ℝ) ≤ (k₁_max : ℝ) := (abs_le.mp (hk_e_abs e)).2
              have h1 := hv_le_all (G.graph.src e) q
              nlinarith [dist_nonneg (x := (.vertex (G.graph.src e) : G.graph.Point)) (y := q)]
            · rw [min_eq_right hge] at hcl
              have htri : |dist (.vertex (G.graph.src e) : G.graph.Point) q - G.graph.edgeLen e| ≤
                  dist (.vertex (G.graph.tgt e) : G.graph.Point) q := by
                rw [← hdist_ends e, abs_le]; constructor
                · linarith [dist_triangle (.vertex (G.graph.src e) : G.graph.Point) q
                    (.vertex (G.graph.tgt e)),
                    dist_comm q (.vertex (G.graph.tgt e) : G.graph.Point)]
                · linarith [dist_triangle (.vertex (G.graph.src e) : G.graph.Point)
                    (.vertex (G.graph.tgt e)) q]
              have hk_prod :
                  (k_e e : ℝ) *
                      (dist (.vertex (G.graph.src e) : G.graph.Point) q - G.graph.edgeLen e) ≤
                    (k₁_max : ℝ) * dist (.vertex (G.graph.tgt e) : G.graph.Point) q := by
                calc (k_e e : ℝ) *
                        (dist (.vertex (G.graph.src e) : G.graph.Point) q - G.graph.edgeLen e)
                    ≤ |(k_e e : ℝ) *
                        (dist (.vertex (G.graph.src e) : G.graph.Point) q - G.graph.edgeLen e)| :=
                      le_abs_self _
                  _ = |(k_e e : ℝ)| *
                        |dist (.vertex (G.graph.src e) : G.graph.Point) q - G.graph.edgeLen e| :=
                      abs_mul _ _
                  _ ≤ (k₁_max : ℝ) * dist (.vertex (G.graph.tgt e) : G.graph.Point) q :=
                      mul_le_mul (hk_e_abs e) htri (abs_nonneg _) (Nat.cast_nonneg k₁_max)
              have h1 := hv_le_all (G.graph.tgt e) q
              rw [hk_e_end e] at h1
              linarith
        have hR_le : ∀ r : G.Ray, (RTerm r).eval (.finite z) ≤ (fG q : EReal) := by
          intro r
          by_cases hq_in : q ∈ G.graph.openRaySet r
          · rcases hq_in with ⟨t, ht⟩
            exact (hR_eq_ray r t ht.symm).le
          · have hrc_zero :
                (cfRayComplement Γ₁ (r₁ r) (R_r r) (hR_r_pos r)).eval (.finite z) = 0 := by
              cases hz_eq : z with
              | vertex _ =>
                rw [eval_cfRayComplement_vertex]
              | edge _ _ =>
                rw [eval_cfRayComplement_edge]
              | ray r₂ s =>
                by_cases hr₂ : r₂ = r₁ r
                · subst r₂
                  rw [← Γ₁.graph.rayMap_coe_Ioi (r₁ r) s,
                    eval_cfRayComplement_rayMap_self Γ₁ (r₁ r) (R_r r) (hR_r_pos r) s.2.le]
                  have hs_le : s.1 ≤ R_r r := by
                    by_contra hgt; push Not at hgt
                    have hpos : 0 < s.1 - R_r r := sub_pos.mpr hgt
                    have himg : ι (G.graph.rayMap r (s.1 - R_r r)) = ι q := by
                      rw [hι_ray r (s.1 - R_r r) hpos.le, add_sub_cancel,
                        Γ₁.graph.rayMap_coe_Ioi (r₁ r) s, ← hz_eq, hzq]
                    have hq_ray : q = G.graph.rayMap r (s.1 - R_r r) := (ι.injective himg).symm
                    exact hq_in ⟨⟨s.1 - R_r r, hpos⟩,
                      (G.graph.rayMap_of_pos r hpos).symm.trans hq_ray.symm⟩
                  rw [max_eq_left (sub_nonpos.mpr hs_le), neg_zero, EReal.coe_zero]
                · rw [eval_cfRayComplement_ray_of_ne Γ₁ hr₂]
            dsimp only [RTerm]
            rw [Rat.eval_smul_ofReal,
              rat_eval_zpow_finite _ (mul_ne_zero (cfPointInf_ne_zero Γ₁ _)
                (inv_ne_zero (cfRayComplement_ne_zero Γ₁ _ _ _))),
              Rat.eval_mul_finite, eval_cfPointInf_finite,
              Rat.eval_inv_finite _ _ (cfRayComplement_ne_zero Γ₁ _ _ _),
              hrc_zero, neg_zero, add_zero, ← hzq,
              show p_v (G.graph.rayOrigin r) = ι (.vertex (G.graph.rayOrigin r)) from rfl,
              ι.dist_eq, Int.cast_natCast, ← EReal.coe_mul, ← EReal.coe_add,
              EReal.coe_le_coe_iff]
            have h1 := hv_le_all (G.graph.rayOrigin r) q
            linarith
        have hf₀_eval : f₀.eval (.finite z) = (fG q : EReal) := by
          rw [hf₀_opt, Rat.eval_some, NonzeroRat.eval_finite, ← hzq]
        rw [hf₀_eval, Rat.eval_add_finite, Rat.eval_add_finite,
          rat_eval_sum_finite, rat_eval_sum_finite, rat_eval_sum_finite]
        refine le_antisymm ?_ (max_le (max_le (Finset.sup_le fun w _ ↦ hV_le w)
          (Finset.sup_le fun e _ ↦ hE_le e)) (Finset.sup_le fun r _ ↦ hR_le r))
        cases hq_eq : q with
        | vertex w =>
          refine le_max_of_le_left (le_max_of_le_left (le_trans ?_
            (Finset.le_sup (Finset.mem_univ w))))
          rw [hV_eval w, hq_eq, dist_self, mul_zero, sub_zero]
        | edge e s =>
          refine le_max_of_le_left (le_max_of_le_right (le_trans ?_
            (Finset.le_sup (Finset.mem_univ e))))
          rw [← hq_eq]
          exact (hE_eq_edge e s hq_eq).symm.le
        | ray r t =>
          refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (Finset.mem_univ r)))
          rw [← hq_eq]
          exact (hR_eq_ray r t hq_eq).symm.le
      rw [← hf₀_opt, hf₀_decomp]
      exact hEadd (hEadd (hEsum Finset.univ VTerm fun w _ ↦ hV_mem w)
        (hEsum Finset.univ ETerm fun e _ ↦ hE_mem e))
        (hEsum Finset.univ RTerm fun r _ ↦ hR_mem r)

/-- Pointwise form of Corollary 3.22: `(constructedMorphism ψ hψ).pullback f = ψ f`
for every $f \in \mathrm{Rat}(\Gamma_1)$. -/
theorem pullback_constructedMorphism_apply
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) (f : Rat Γ₁) :
    (constructedMorphism ψ hψ).pullback f = ψ f :=
  congrArg (fun h ↦ h f) (pullback_constructedMorphism ψ hψ)

end PullbackEquality

end Papers.arxiv_2304_03508
