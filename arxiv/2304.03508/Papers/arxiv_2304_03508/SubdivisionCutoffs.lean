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

public import Papers.arxiv_2304_03508.ContinuityAndSurjectivity

/-!
# Loopless Subdivisions with Ray Cutoffs and Ray-Tail Dichotomy

Auxiliary subdivision and asymptotic ray-tail rigidity lemmas used in the proof of Claim 3.19
and Theorem 1.1 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function semifields of tropical curves* (`arXiv:2304.03508`):

1. **Loopless subdivisions with ray cutoffs**:
   - `exists_loopless_subdivision_with_ray_cut`: Any tropical curve admits a loopless subdivision
     model containing any prescribed finite set of finite points and cutting every ray past a
     prescribed parameter $R_{\mathrm{cut}}(r)$ with $R_0 = 0$.
   - `exists_refinement_of_loopless`: Any loopless tropical curve and finite superset $P$ of its
     vertices admit a loopless subdivision whose vertex set equals $P$.
2. **Ray-tail dichotomy for $\varphi$**:
   - `constructedFun_ray_dichotomy`: On a tail $[R', \infty)$ of each ray $r' \in \Gamma_{2\infty}$,
     $\varphi$ either contracts $[R', \infty]$ to a single finite point $p_0 \in \Gamma_1$ or maps
     $\mathrm{rayMap}(r', R' + t) \mapsto \mathrm{rayMap}(r_0, S_0 + d \cdot t)$ for
     some $r_0 \in \Gamma_{1\infty}$, $S_0 > 0$, and $d \in \mathbb{N}_{>0}$.

## Main declarations

- `exists_loopless_subdivision_with_ray_cut`
- `exists_refinement_of_loopless`
- `constructedFun_ray_dichotomy`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl15}` (ray-tail and subdivision preparation).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter TropicalCurve

universe u v

/-! ### 1. Loopless Subdivisions with Ray Cutoffs and Exact Vertex Refinements -/

section SubdivisionCutoffs

private lemma exists_loopless_subdivision_zero_start (Γ : TropicalCurve.{u})
    (S : Finset Γ.graph.Point) :
    ∃ sub : Γ.Subdivision,
      (∀ x ∈ S, ∃ v : sub.model.V, sub.pointIso (.vertex v) = x) ∧
      (∀ r : sub.model.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧
        ∀ t : ℝ, 0 ≤ t →
          sub.pointIso (sub.model.graph.rayMap r t) =
            Γ.graph.rayMap (sub.rayEquiv r) (R₁ + t)) := by
  classical
  let loopCount (H : TropicalCurve.{u}) : ℕ :=
    Nat.card {e : H.BEdge // H.graph.src e = H.graph.tgt e}
  let nonVertCount (H : TropicalCurve.{u}) (ι : H.graph.Point ≃ᵢ Γ.graph.Point) : ℕ :=
    Nat.card {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1}
  have hind : ∀ (n : ℕ) (H : TropicalCurve.{u}) (ι : H.graph.Point ≃ᵢ Γ.graph.Point)
      (ρ : H.Ray ≃ Γ.Ray)
      (hray : ∀ r : H.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧
        ∀ t : ℝ, 0 ≤ t → ι (H.graph.rayMap r t) = Γ.graph.rayMap (ρ r) (R₁ + t)),
      loopCount H + nonVertCount H ι ≤ n →
      ∃ sub : Γ.Subdivision,
        (∀ x ∈ S, ∃ v : sub.model.V, sub.pointIso (.vertex v) = x) ∧
        (∀ r : sub.model.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧
          ∀ t : ℝ, 0 ≤ t →
            sub.pointIso (sub.model.graph.rayMap r t) =
              Γ.graph.rayMap (sub.rayEquiv r) (R₁ + t)) := by
    intro n
    induction n with
    | zero =>
      intro H ι ρ hray h0
      have hb0 : loopCount H = 0 := by omega
      have hnv0 : nonVertCount H ι = 0 := by omega
      have hloopless : H.IsLoopless := by
        intro e he
        have : IsEmpty {e : H.BEdge // H.graph.src e = H.graph.tgt e} :=
          Finite.card_eq_zero_iff.mp hb0
        exact this.false ⟨e, he⟩
      refine ⟨⟨H, hloopless, ι, ρ, fun r ↦ let ⟨R₁, hR₁, hr⟩ := hray r
        ⟨0, R₁, le_rfl, hR₁, fun t ht ↦ by simpa using hr t ht⟩⟩, fun x hxS ↦ ?_, hray⟩
      by_contra hnot
      have : IsEmpty {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1} :=
        Finite.card_eq_zero_iff.mp hnv0
      exact this.false ⟨⟨x, hxS⟩, hnot⟩
    | succ n ih =>
      intro H ι ρ hray hn
      by_cases hloop : ∃ e₀ : H.BEdge, H.graph.src e₀ = H.graph.tgt e₀
      · obtain ⟨e₀, he₀⟩ := hloop
        let t₀ := H.graph.edgeLen e₀ / 2
        have hlen_pos := H.graph.edgeLen_pos e₀
        have ht₀ : t₀ ∈ Set.Ioo 0 (H.graph.edgeLen e₀) :=
          ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
        let iso' := subdivideEdgeCurveIsometryEquiv H e₀ t₀ ht₀
        have hbad : loopCount (subdivideEdgeCurve H e₀ t₀ ht₀) < loopCount H := by
          dsimp only [loopCount, subdivideEdgeCurve]
          let f : Option {e : SubdivideEdgeIdx e₀ //
              (H.graph.subdivideEdge e₀ t₀ ht₀).src e =
                (H.graph.subdivideEdge e₀ t₀ ht₀).tgt e} →
              {e : H.BEdge // H.graph.src e = H.graph.tgt e} := fun x ↦
            match x with
            | none => ⟨e₀, he₀⟩
            | some ⟨Sum.inl e₁, hb⟩ => ⟨e₁.1, Option.some.inj hb⟩
            | some ⟨Sum.inr false, hb⟩ => by cases hb
            | some ⟨Sum.inr true, hb⟩ => by cases hb
          have hinj : Function.Injective f := by
            intro a b h
            rcases a with _ | ⟨e₁ | b₁, hb₁⟩ <;> rcases b with _ | ⟨e₂ | b₂, hb₂⟩
            · rfl
            · dsimp only [f] at h; exact absurd (congrArg Subtype.val h).symm e₂.2
            · cases b₂ <;> cases hb₂
            · dsimp only [f] at h; exact absurd (congrArg Subtype.val h) e₁.2
            · dsimp only [f] at h
              congr 1; exact Subtype.ext (congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h)))
            · cases b₂ <;> cases hb₂
            · cases b₁ <;> cases hb₁
            · cases b₁ <;> cases hb₁
            · cases b₁ <;> cases hb₁
          have hc := Nat.card_le_card_of_injective f hinj
          simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
          exact hc
        have hnv_le : nonVertCount (subdivideEdgeCurve H e₀ t₀ ht₀) (iso'.trans ι) ≤
            nonVertCount H ι := by
          dsimp only [nonVertCount, subdivideEdgeCurve]
          let g : {x : S // ¬ ∃ v : Option H.V, (iso'.trans ι) (.vertex v) = x.1} →
              {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1} := fun x ↦
            ⟨x.1, fun ⟨v, hv⟩ ↦ x.2 ⟨some v, by
              change ι (iso' (.vertex (some v))) = x.1.1
              rw [subdivideEdgeCurveIsometryEquiv_apply]; exact hv⟩⟩
          refine Nat.card_le_card_of_injective g fun a b h ↦ ?_
          dsimp only [g] at h; exact Subtype.ext (Subtype.mk.inj h)
        refine ih (subdivideEdgeCurve H e₀ t₀ ht₀) (iso'.trans ι) ρ (fun r ↦ ?_) (by omega)
        obtain ⟨R₁, hR₁, hr⟩ := hray r
        let r' : H.Ray := r
        refine ⟨R₁, hR₁, fun t ht ↦ ?_⟩
        change ι (iso' ((subdivideEdgeCurve H e₀ t₀ ht₀).graph.rayMap r' t)) = _
        rw [subdivideEdgeCurveIsometryEquiv_apply]
        dsimp only [subdivideEdgeCurve]
        rw [H.graph.subdivideEdgeFun_rayMap]
        exact hr t ht
      · push Not at hloop
        by_cases hnv : 0 < nonVertCount H ι
        · obtain ⟨x⟩ := Finite.card_pos_iff.mp hnv
          cases hp : ι.symm x.1.1 with
          | vertex v =>
            exact absurd ⟨v, by rw [← hp, IsometryEquiv.apply_symm_apply]⟩ x.2
          | edge e₀ t₀ =>
            let iso' := subdivideEdgeCurveIsometryEquiv H e₀ t₀.1 t₀.2
            have hb0 : loopCount (subdivideEdgeCurve H e₀ t₀.1 t₀.2) = 0 := by
              dsimp only [loopCount, subdivideEdgeCurve]
              rw [Finite.card_eq_zero_iff]
              refine ⟨fun ⟨e, hb⟩ ↦ ?_⟩
              rcases e with e₁ | (false | true)
              · exact hloop e₁.1 (Option.some.inj hb)
              · cases hb
              · cases hb
            have hnv_lt : nonVertCount (subdivideEdgeCurve H e₀ t₀.1 t₀.2) (iso'.trans ι) <
                nonVertCount H ι := by
              dsimp only [nonVertCount, subdivideEdgeCurve]
              let g : Option {y : S // ¬ ∃ v : Option H.V,
                  (iso'.trans ι) (.vertex v) = y.1} →
                  {y : S // ¬ ∃ v : H.V, ι (.vertex v) = y.1} := fun z ↦
                match z with
                | none => ⟨x.1, x.2⟩
                | some y => ⟨y.1, fun ⟨v, hv⟩ ↦ y.2 ⟨some v, by
                    change ι (iso' (.vertex (some v))) = y.1.1
                    rw [subdivideEdgeCurveIsometryEquiv_apply]; exact hv⟩⟩
              have hinj : Function.Injective g := by
                intro a b h
                rcases a with _ | y₁ <;> rcases b with _ | y₂
                · rfl
                · have heq : x.1 = y₂.1 := congrArg Subtype.val h
                  exfalso; apply y₂.2; refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₂.1.1
                  rw [← heq, subdivideEdgeCurveIsometryEquiv_apply]
                  dsimp only [subdivideEdgeCurve]
                  rw [H.graph.subdivideEdgeFun_vertex_none]
                  exact (congrArg ι hp.symm).trans (IsometryEquiv.apply_symm_apply ι x.1.1)
                · have heq : y₁.1 = x.1 := congrArg Subtype.val h
                  exfalso; apply y₁.2; refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₁.1.1
                  rw [heq, subdivideEdgeCurveIsometryEquiv_apply]
                  dsimp only [subdivideEdgeCurve]
                  rw [H.graph.subdivideEdgeFun_vertex_none]
                  exact (congrArg ι hp.symm).trans (IsometryEquiv.apply_symm_apply ι x.1.1)
                · dsimp only [g] at h; congr 1; exact Subtype.ext (Subtype.mk.inj h)
              have hc := Nat.card_le_card_of_injective g hinj
              simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
              exact hc
            refine ih (subdivideEdgeCurve H e₀ t₀.1 t₀.2) (iso'.trans ι) ρ (fun r ↦ ?_) (by omega)
            obtain ⟨R₁, hR₁, hr⟩ := hray r
            let r' : H.Ray := r
            refine ⟨R₁, hR₁, fun t ht ↦ ?_⟩
            change ι (iso' ((subdivideEdgeCurve H e₀ t₀.1 t₀.2).graph.rayMap r' t)) = _
            rw [subdivideEdgeCurveIsometryEquiv_apply]
            dsimp only [subdivideEdgeCurve]
            rw [H.graph.subdivideEdgeFun_rayMap]
            exact hr t ht
          | ray r₀ t₀ =>
            have ht₀ : 0 < t₀.1 := t₀.2
            let iso' := subdivideRayIsometryEquiv H r₀ t₀.1 ht₀
            have hb0 : loopCount (subdivideRayCurve H r₀ t₀.1 ht₀) = 0 := by
              dsimp only [loopCount, subdivideRayCurve]
              rw [Finite.card_eq_zero_iff]
              refine ⟨fun ⟨e, hb⟩ ↦ ?_⟩
              cases e with
              | some e₁ => exact hloop e₁ (Option.some.inj hb)
              | none => cases hb
            have hnv_lt : nonVertCount (subdivideRayCurve H r₀ t₀.1 ht₀) (iso'.trans ι) <
                nonVertCount H ι := by
              dsimp only [nonVertCount, subdivideRayCurve]
              let g : Option {y : S // ¬ ∃ v : Option H.V,
                  (iso'.trans ι) (.vertex v) = y.1} →
                  {y : S // ¬ ∃ v : H.V, ι (.vertex v) = y.1} := fun z ↦
                match z with
                | none => ⟨x.1, x.2⟩
                | some y => ⟨y.1, fun ⟨v, hv⟩ ↦ y.2 ⟨some v, by
                    change ι (iso' (.vertex (some v))) = y.1.1
                    rw [subdivideRayIsometryEquiv_apply]; exact hv⟩⟩
              have hinj : Function.Injective g := by
                intro a b h
                rcases a with _ | y₁ <;> rcases b with _ | y₂
                · rfl
                · have heq : x.1 = y₂.1 := congrArg Subtype.val h
                  exfalso; apply y₂.2; refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₂.1.1
                  have hray_eq : H.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                    H.graph.rayMap_coe_Ioi r₀ t₀
                  rw [← heq, subdivideRayIsometryEquiv_apply]
                  change ι (H.graph.rayMap r₀ t₀.1) = x.1.1
                  rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
                · have heq : y₁.1 = x.1 := congrArg Subtype.val h
                  exfalso; apply y₁.2; refine ⟨none, ?_⟩
                  change ι (iso' (.vertex (none : Option H.V))) = y₁.1.1
                  have hray_eq : H.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                    H.graph.rayMap_coe_Ioi r₀ t₀
                  rw [heq, subdivideRayIsometryEquiv_apply]
                  change ι (H.graph.rayMap r₀ t₀.1) = x.1.1
                  rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
                · dsimp only [g] at h; congr 1; exact Subtype.ext (Subtype.mk.inj h)
              have hc := Nat.card_le_card_of_injective g hinj
              simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
              exact hc
            refine ih (subdivideRayCurve H r₀ t₀.1 ht₀) (iso'.trans ι) ρ (fun r ↦ ?_) (by omega)
            let r' : H.Ray := r
            obtain ⟨R₁, hR₁, hr⟩ := hray r'
            by_cases hrr₀ : r' = r₀
            · refine ⟨R₁ + t₀.1, by linarith, fun t ht ↦ ?_⟩
              change ι (iso' ((subdivideRayCurve H r₀ t₀.1 ht₀).graph.rayMap r' t)) =
                Γ.graph.rayMap (ρ r') (R₁ + t₀.1 + t)
              rw [subdivideRayIsometryEquiv_apply]
              dsimp only [subdivideRayCurve]
              rw [subdivideRayFun_rayMap, ite_eq_left_iff.mpr fun h ↦ absurd hrr₀ h,
                max_eq_right ht, hrr₀]
              rw [← hrr₀, hr (t₀.1 + t) (add_nonneg ht₀.le ht), add_assoc]
            · refine ⟨R₁, hR₁, fun t ht ↦ ?_⟩
              change ι (iso' ((subdivideRayCurve H r₀ t₀.1 ht₀).graph.rayMap r' t)) =
                Γ.graph.rayMap (ρ r') (R₁ + t)
              rw [subdivideRayIsometryEquiv_apply]
              dsimp only [subdivideRayCurve]
              rw [subdivideRayFun_rayMap, ite_eq_right_iff.mpr fun h ↦ absurd h hrr₀]
              exact hr t ht
        · have hnv0 : nonVertCount H ι = 0 := by omega
          refine ⟨⟨H, hloop, ι, ρ, fun r ↦ let ⟨R₁, hR₁, hr⟩ := hray r
            ⟨0, R₁, le_rfl, hR₁, fun t ht ↦ by simpa using hr t ht⟩⟩, fun x hxS ↦ ?_, hray⟩
          by_contra hnot
          have : IsEmpty {x : S // ¬ ∃ v : H.V, ι (.vertex v) = x.1} :=
            Finite.card_eq_zero_iff.mp hnv0
          exact this.false ⟨⟨x, hxS⟩, hnot⟩
  exact hind (loopCount Γ + nonVertCount Γ (IsometryEquiv.refl _))
    Γ (IsometryEquiv.refl _) (Equiv.refl _)
    (fun r ↦ ⟨0, le_rfl, fun _ _ ↦ by
      dsimp [IsometryEquiv.refl, Equiv.refl]; simp⟩) le_rfl

/-- Any tropical curve `Γ` admits a loopless subdivision model containing any prescribed finite
set `S` of finite points and cutting every ray at or past a prescribed `R_cut r > 0`. -/
lemma exists_loopless_subdivision_with_ray_cut (Γ : TropicalCurve.{u})
    (S : Finset Γ.graph.Point) (R_cut : Γ.Ray → ℝ) :
    ∃ sub : Γ.Subdivision,
      (∀ x ∈ S, ∃ v : sub.model.V, sub.pointIso (.vertex v) = x) ∧
      (∀ r : sub.model.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧ R_cut (sub.rayEquiv r) ≤ R₁ ∧
        ∀ t : ℝ, 0 ≤ t →
          sub.pointIso (sub.model.graph.rayMap r t) =
            Γ.graph.rayMap (sub.rayEquiv r) (R₁ + t)) := by
  classical
  let S_cut : Finset Γ.graph.Point :=
    S ∪ Finset.univ.image (fun r : Γ.Ray ↦ Γ.graph.rayMap r (max 1 (R_cut r)))
  obtain ⟨sub, hS, hray⟩ := exists_loopless_subdivision_zero_start Γ S_cut
  refine ⟨sub, fun x hx ↦ hS x (Finset.mem_union_left _ hx), fun r ↦ ?_⟩
  obtain ⟨R₁, hR₁, hr⟩ := hray r
  refine ⟨R₁, hR₁, (le_max_right 1 _).trans ?_, hr⟩
  by_contra hlt
  push Not at hlt
  let r₀ := sub.rayEquiv r
  obtain ⟨v, hv⟩ := hS (Γ.graph.rayMap r₀ (max 1 (R_cut r₀)))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r₀)))
  have hd_pos : 0 < max 1 (R_cut r₀) - R₁ := sub_pos.mpr hlt
  have h1 : sub.pointIso (sub.model.graph.rayMap r (max 1 (R_cut r₀) - R₁)) =
      Γ.graph.rayMap r₀ (max 1 (R_cut r₀)) := by
    have := hr (max 1 (R_cut r₀) - R₁) hd_pos.le
    rw [add_sub_cancel] at this
    exact this
  have hinj := sub.pointIso.injective (h1.trans hv.symm)
  rw [sub.model.graph.rayMap_of_pos r hd_pos] at hinj
  cases hinj

/-- Given a loopless tropical curve `H` and a finite superset `P` of its vertices, there exists a
loopless subdivision `ref : H.Subdivision` whose vertex set equals `P` (via `ref.pointIso`). -/
lemma exists_refinement_of_loopless (H : TropicalCurve.{u}) (hloopless : H.IsLoopless)
    (P : Finset H.graph.Point) (hV : ∀ v : H.V, (.vertex v : H.graph.Point) ∈ P) :
    ∃ ref : H.Subdivision,
      (∀ x ∈ P, ∃ v : ref.model.V, ref.pointIso (.vertex v) = x) ∧
      (∀ v : ref.model.V, ref.pointIso (.vertex v) ∈ P) ∧
      (∀ r : ref.model.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧
        ∀ t : ℝ, 0 ≤ t →
          ref.pointIso (ref.model.graph.rayMap r t) =
            H.graph.rayMap (ref.rayEquiv r) (R₁ + t)) := by
  classical
  let nonVertCount (K : TropicalCurve.{u}) (ι : K.graph.Point ≃ᵢ H.graph.Point) : ℕ :=
    Nat.card {x : P // ¬ ∃ v : K.V, ι (.vertex v) = x.1}
  have hind : ∀ (n : ℕ) (K : TropicalCurve.{u}) (hK : K.IsLoopless)
      (ι : K.graph.Point ≃ᵢ H.graph.Point) (ρ : K.Ray ≃ H.Ray)
      (hinv : ∀ v : K.V, ι (.vertex v) ∈ P)
      (hray : ∀ r : K.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧
        ∀ t : ℝ, 0 ≤ t → ι (K.graph.rayMap r t) = H.graph.rayMap (ρ r) (R₁ + t)),
      nonVertCount K ι ≤ n →
      ∃ ref : H.Subdivision,
        (∀ x ∈ P, ∃ v : ref.model.V, ref.pointIso (.vertex v) = x) ∧
        (∀ v : ref.model.V, ref.pointIso (.vertex v) ∈ P) ∧
        (∀ r : ref.model.Ray, ∃ R₁ : ℝ, 0 ≤ R₁ ∧
          ∀ t : ℝ, 0 ≤ t →
            ref.pointIso (ref.model.graph.rayMap r t) =
              H.graph.rayMap (ref.rayEquiv r) (R₁ + t)) := by
    intro n
    induction n with
    | zero =>
      intro K hK ι ρ hinv hray h0
      refine ⟨⟨K, hK, ι, ρ, fun r ↦ let ⟨R₁, hR₁, hr⟩ := hray r
        ⟨0, R₁, le_rfl, hR₁, fun t ht ↦ by simpa using hr t ht⟩⟩, fun x hxP ↦ ?_, hinv, hray⟩
      by_contra hnot
      have : IsEmpty {x : P // ¬ ∃ v : K.V, ι (.vertex v) = x.1} :=
        Finite.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
      exact this.false ⟨⟨x, hxP⟩, hnot⟩
    | succ n ih =>
      intro K hK ι ρ hinv hray hn
      by_cases hnv : 0 < nonVertCount K ι
      · obtain ⟨x⟩ := Finite.card_pos_iff.mp hnv
        cases hp : ι.symm x.1.1 with
        | vertex v =>
          exact absurd ⟨v, by rw [← hp, IsometryEquiv.apply_symm_apply]⟩ x.2
        | edge e₀ t₀ =>
          let iso' := subdivideEdgeCurveIsometryEquiv K e₀ t₀.1 t₀.2
          have hK' : (subdivideEdgeCurve K e₀ t₀.1 t₀.2).IsLoopless := by
            intro e hb
            dsimp only [subdivideEdgeCurve] at hb
            rcases e with e₁ | (false | true)
            · exact hK e₁.1 (Option.some.inj hb)
            · cases hb
            · cases hb
          have hinv' : ∀ v : (subdivideEdgeCurve K e₀ t₀.1 t₀.2).V,
              (iso'.trans ι) (.vertex v) ∈ P := by
            rintro (_ | v)
            · change ι (iso' (.vertex (none : Option K.V))) ∈ P
              rw [subdivideEdgeCurveIsometryEquiv_apply]
              dsimp only [subdivideEdgeCurve]
              rw [K.graph.subdivideEdgeFun_vertex_none]
              rw [← hp, IsometryEquiv.apply_symm_apply]
              exact x.1.2
            · change ι (iso' (.vertex (some v))) ∈ P
              rw [subdivideEdgeCurveIsometryEquiv_apply]
              exact hinv v
          have hnv_lt : nonVertCount (subdivideEdgeCurve K e₀ t₀.1 t₀.2) (iso'.trans ι) <
              nonVertCount K ι := by
            dsimp only [nonVertCount, subdivideEdgeCurve]
            let g : Option {y : P // ¬ ∃ v : Option K.V,
                (iso'.trans ι) (.vertex v) = y.1} →
                {y : P // ¬ ∃ v : K.V, ι (.vertex v) = y.1} := fun z ↦
              match z with
              | none => ⟨x.1, x.2⟩
              | some y => ⟨y.1, fun ⟨v, hv⟩ ↦ y.2 ⟨some v, by
                  change ι (iso' (.vertex (some v))) = y.1.1
                  rw [subdivideEdgeCurveIsometryEquiv_apply]; exact hv⟩⟩
            have hinj : Function.Injective g := by
              intro a b h
              rcases a with _ | y₁ <;> rcases b with _ | y₂
              · rfl
              · have heq : x.1 = y₂.1 := congrArg Subtype.val h
                exfalso; apply y₂.2; refine ⟨none, ?_⟩
                change ι (iso' (.vertex (none : Option K.V))) = y₂.1.1
                rw [← heq, subdivideEdgeCurveIsometryEquiv_apply]
                dsimp only [subdivideEdgeCurve]
                rw [K.graph.subdivideEdgeFun_vertex_none]
                exact (congrArg ι hp.symm).trans (IsometryEquiv.apply_symm_apply ι x.1.1)
              · have heq : y₁.1 = x.1 := congrArg Subtype.val h
                exfalso; apply y₁.2; refine ⟨none, ?_⟩
                change ι (iso' (.vertex (none : Option K.V))) = y₁.1.1
                rw [heq, subdivideEdgeCurveIsometryEquiv_apply]
                dsimp only [subdivideEdgeCurve]
                rw [K.graph.subdivideEdgeFun_vertex_none]
                exact (congrArg ι hp.symm).trans (IsometryEquiv.apply_symm_apply ι x.1.1)
              · dsimp only [g] at h; congr 1; exact Subtype.ext (Subtype.mk.inj h)
            have hc := Nat.card_le_card_of_injective g hinj
            simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
            exact hc
          refine ih (subdivideEdgeCurve K e₀ t₀.1 t₀.2) hK' (iso'.trans ι) ρ hinv'
            (fun r ↦ ?_) (by omega)
          let r' : K.Ray := r
          obtain ⟨R₁, hR₁, hr⟩ := hray r'
          refine ⟨R₁, hR₁, fun t ht ↦ ?_⟩
          change ι (iso' ((subdivideEdgeCurve K e₀ t₀.1 t₀.2).graph.rayMap r' t)) =
            H.graph.rayMap (ρ r') (R₁ + t)
          rw [subdivideEdgeCurveIsometryEquiv_apply]
          dsimp only [subdivideEdgeCurve]
          rw [K.graph.subdivideEdgeFun_rayMap]
          exact hr t ht
        | ray r₀ t₀ =>
          have ht₀ : 0 < t₀.1 := t₀.2
          let iso' := subdivideRayIsometryEquiv K r₀ t₀.1 ht₀
          have hK' : (subdivideRayCurve K r₀ t₀.1 ht₀).IsLoopless := by
            intro e hb
            dsimp only [subdivideRayCurve] at hb
            cases e with
            | some e₁ => exact hK e₁ (Option.some.inj hb)
            | none => cases hb
          have hinv' : ∀ v : (subdivideRayCurve K r₀ t₀.1 ht₀).V,
              (iso'.trans ι) (.vertex v) ∈ P := by
            rintro (_ | v)
            · change ι (iso' (.vertex (none : Option K.V))) ∈ P
              have hray_eq : K.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                K.graph.rayMap_coe_Ioi r₀ t₀
              rw [subdivideRayIsometryEquiv_apply]
              change ι (K.graph.rayMap r₀ t₀.1) ∈ P
              rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
              exact x.1.2
            · change ι (iso' (.vertex (some v))) ∈ P
              rw [subdivideRayIsometryEquiv_apply]
              exact hinv v
          have hnv_lt : nonVertCount (subdivideRayCurve K r₀ t₀.1 ht₀) (iso'.trans ι) <
              nonVertCount K ι := by
            dsimp only [nonVertCount, subdivideRayCurve]
            let g : Option {y : P // ¬ ∃ v : Option K.V,
                (iso'.trans ι) (.vertex v) = y.1} →
                {y : P // ¬ ∃ v : K.V, ι (.vertex v) = y.1} := fun z ↦
              match z with
              | none => ⟨x.1, x.2⟩
              | some y => ⟨y.1, fun ⟨v, hv⟩ ↦ y.2 ⟨some v, by
                  change ι (iso' (.vertex (some v))) = y.1.1
                  rw [subdivideRayIsometryEquiv_apply]; exact hv⟩⟩
            have hinj : Function.Injective g := by
              intro a b h
              rcases a with _ | y₁ <;> rcases b with _ | y₂
              · rfl
              · have heq : x.1 = y₂.1 := congrArg Subtype.val h
                exfalso; apply y₂.2; refine ⟨none, ?_⟩
                change ι (iso' (.vertex (none : Option K.V))) = y₂.1.1
                have hray_eq : K.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                  K.graph.rayMap_coe_Ioi r₀ t₀
                rw [← heq, subdivideRayIsometryEquiv_apply]
                change ι (K.graph.rayMap r₀ t₀.1) = x.1.1
                rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
              · have heq : y₁.1 = x.1 := congrArg Subtype.val h
                exfalso; apply y₁.2; refine ⟨none, ?_⟩
                change ι (iso' (.vertex (none : Option K.V))) = y₁.1.1
                have hray_eq : K.graph.rayMap r₀ t₀.1 = .ray r₀ t₀ :=
                  K.graph.rayMap_coe_Ioi r₀ t₀
                rw [heq, subdivideRayIsometryEquiv_apply]
                change ι (K.graph.rayMap r₀ t₀.1) = x.1.1
                rw [hray_eq, ← hp, IsometryEquiv.apply_symm_apply]
              · dsimp only [g] at h; congr 1; exact Subtype.ext (Subtype.mk.inj h)
            have hc := Nat.card_le_card_of_injective g hinj
            simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hc ⊢
            exact hc
          refine ih (subdivideRayCurve K r₀ t₀.1 ht₀) hK' (iso'.trans ι) ρ hinv'
            (fun r ↦ ?_) (by omega)
          let r' : K.Ray := r
          obtain ⟨R₁, hR₁, hr⟩ := hray r'
          by_cases hrr₀ : r' = r₀
          · refine ⟨R₁ + t₀.1, by linarith, fun t ht ↦ ?_⟩
            change ι (iso' ((subdivideRayCurve K r₀ t₀.1 ht₀).graph.rayMap r' t)) =
              H.graph.rayMap (ρ r') (R₁ + t₀.1 + t)
            rw [subdivideRayIsometryEquiv_apply]
            dsimp only [subdivideRayCurve]
            rw [subdivideRayFun_rayMap, ite_eq_left_iff.mpr fun h ↦ absurd hrr₀ h,
              max_eq_right ht, hrr₀]
            rw [← hrr₀, hr (t₀.1 + t) (add_nonneg ht₀.le ht), add_assoc]
          · refine ⟨R₁, hR₁, fun t ht ↦ ?_⟩
            change ι (iso' ((subdivideRayCurve K r₀ t₀.1 ht₀).graph.rayMap r' t)) =
              H.graph.rayMap (ρ r') (R₁ + t)
            rw [subdivideRayIsometryEquiv_apply]
            dsimp only [subdivideRayCurve]
            rw [subdivideRayFun_rayMap, ite_eq_right_iff.mpr fun h ↦ absurd h hrr₀]
            exact hr t ht
      · have hnv0 : nonVertCount K ι = 0 := by omega
        refine ⟨⟨K, hK, ι, ρ, fun r ↦ let ⟨R₁, hR₁, hr⟩ := hray r
          ⟨0, R₁, le_rfl, hR₁, fun t ht ↦ by simpa using hr t ht⟩⟩, fun x hxP ↦ ?_, hinv, hray⟩
        by_contra hnot
        have : IsEmpty {x : P // ¬ ∃ v : K.V, ι (.vertex v) = x.1} :=
          Finite.card_eq_zero_iff.mp hnv0
        exact this.false ⟨⟨x, hxP⟩, hnot⟩
  exact hind (nonVertCount H (IsometryEquiv.refl _))
    H hloopless (IsometryEquiv.refl _) (Equiv.refl _) hV
    (fun r ↦ ⟨0, le_rfl, fun _ _ ↦ by
      dsimp [IsometryEquiv.refl, Equiv.refl]; simp⟩) le_rfl

end SubdivisionCutoffs

/-! ### 2. Ray-Tail Dichotomy for the Induced Map $\varphi$ -/

section RayTailBehavior

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- On a tail $[R', \infty)$ of each ray $r' \in \Gamma_{2\infty}$, $\varphi$ either contracts
$[R', \infty]$ to a single finite point $p_0 \in \Gamma_1$ or maps
$\mathrm{rayMap}(r', R' + t) \mapsto \mathrm{rayMap}(r_0, S_0 + d \cdot t)$ for some
$r_0 \in \Gamma_{1\infty}$, $S_0 > 0$, and $d \in \mathbb{N}_{>0}$. -/
lemma constructedFun_ray_dichotomy
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (r' : Γ₂.Ray) :
    (∃ (p₀ : Γ₁.graph.Point) (R' : ℝ), 0 < R' ∧
      constructedFun ψ hψ (.infty r') = .finite p₀ ∧
      ∀ t ≥ R', constructedFun ψ hψ (.finite (Γ₂.graph.rayMap r' t)) = .finite p₀) ∨
    (∃ (r₀ : Γ₁.Ray) (d : ℕ) (R' S₀ : ℝ), 0 < d ∧ 0 < R' ∧ 0 < S₀ ∧
      constructedFun ψ hψ (.infty r') = .infty r₀ ∧
      ∀ t ≥ 0, constructedFun ψ hψ (.finite (Γ₂.graph.rayMap r' (R' + t))) =
        .finite (Γ₁.graph.rayMap r₀ (S₀ + (d : ℝ) * t))) := by
  let φ := constructedFun ψ hψ
  cases hx : φ (.infty r') with
  | finite p₀ =>
    left
    have hx'_mem : (.infty r' : Γ₂.ExtPoint) ∈ maxPrimeFinite ψ p₀ := by
      have hm : (.infty r' : Γ₂.ExtPoint) ∈ maxPrime ψ (φ (.infty r')) :=
        mem_maxPrime_constructedFun ψ hψ (.infty r')
      rwa [hx, maxPrime_finite] at hm
    obtain ⟨ε, hε, _⟩ := exists_cfPoint_affine_level ψ hψ p₀
    let f := ψ (cfPoint Γ₁ p₀ ε hε)
    have hf0 : f.eval (.infty r') = 0 :=
      (mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε (.infty r')).mpr hx'_mem
    have hne0 : f ≠ 0 := fun h0 ↦
      cfPoint_ne_zero Γ₁ p₀ ε hε (hψ (h0.trans (map_zero ψ).symm))
    rcases hg : f with ⟨_ | g'⟩
    · exact absurd hg hne0
    · obtain ⟨R₀, _, htail⟩ := g'.eventually_eq_rayTerminal r'
      have hinf_eq : (⟨some g'⟩ : Rat Γ₂).eval (.infty r') = 0 := hg ▸ hf0
      rw [Rat.eval_some, NonzeroRat.eval_infty] at hinf_eq
      split_ifs at hinf_eq with hpos hneg
      · cases hinf_eq
      · cases hinf_eq
      · rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hinf_eq
        have hm0 : g'.rayTerminalSlope r' = 0 := by omega
        let R' := max 1 R₀
        refine ⟨p₀, R', by linarith [le_max_left 1 R₀], hx, fun t ht ↦ ?_⟩
        have htR₀ : R₀ ≤ t := (le_max_right 1 R₀).trans ht
        have hev : f.eval (.finite (Γ₂.graph.rayMap r' t)) = 0 := by
          rw [hg, Rat.eval_some, NonzeroRat.eval_finite]
          rw [htail t htR₀, hm0, Int.cast_zero, zero_mul, zero_add, hinf_eq, EReal.coe_zero]
        exact constructedFun_eq_of_mem_maxPrime ψ hψ
          ((mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε _).mp hev)
  | infty r₀ =>
    right
    have hx'_mem : (.infty r' : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r₀ := by
      have hm : (.infty r' : Γ₂.ExtPoint) ∈ maxPrime ψ (φ (.infty r')) :=
        mem_maxPrime_constructedFun ψ hψ (.infty r')
      rwa [hx, maxPrime_infty] at hm
    obtain ⟨t₀, ht₀, hvalid⟩ := exists_cfRayComplement_affine_level ψ hψ r₀
    have hvalid₀ : IsValidCfRayComplementLevel ψ r₀ t₀ ht₀ :=
      ⟨fun z' ↦ (hvalid t₀ ht₀ le_rfl).1 z', fun z' h ↦ (hvalid t₀ ht₀ le_rfl).2 z' h⟩
    let H := ψ (cfRayComplement Γ₁ r₀ t₀ ht₀)⁻¹
    have hHtop : H.eval (.infty r') = ⊤ :=
      (mem_maxPrimeInfty_iff ψ r₀ t₀ ht₀ (.infty r')).mpr hx'_mem
    have hne0 : H ≠ 0 := by
      intro h0
      dsimp [H] at h0
      rw [map_inv₀] at h0
      exact inv_ne_zero (fun h1 ↦
        cfRayComplement_ne_zero Γ₁ r₀ t₀ ht₀ (hψ (h1.trans (map_zero ψ).symm))) h0
    rcases hg : H with ⟨_ | g'⟩
    · exact absurd hg hne0
    · obtain ⟨R₀, _, htail⟩ := g'.eventually_eq_rayTerminal r'
      have hinf_eq : (⟨some g'⟩ : Rat Γ₂).eval (.infty r') = ⊤ := hg ▸ hHtop
      rw [Rat.eval_some, NonzeroRat.eval_infty] at hinf_eq
      split_ifs at hinf_eq with hpos hneg
      · let c := g'.rayTerminalIntercept r'
        let d : ℕ := (g'.rayTerminalSlope r').toNat
        have hd_pos : 0 < d := by dsimp [d]; omega
        have hd_cast : (d : ℝ) = (g'.rayTerminalSlope r' : ℝ) := by
          dsimp [d]
          exact_mod_cast Int.toNat_of_nonneg hpos.le
        let R' := max 1 (max R₀ ((1 - c) / (d : ℝ) + 1))
        have hR'_pos : 0 < R' := by linarith [le_max_left 1 (max R₀ ((1 - c) / (d : ℝ) + 1))]
        have hR₀_le : R₀ ≤ R' := (le_max_left R₀ _).trans (le_max_right 1 _)
        have hR'_bound : (1 - c) / (d : ℝ) + 1 ≤ R' :=
          (le_max_right R₀ _).trans (le_max_right 1 _)
        let S₀ := t₀ + ((d : ℝ) * R' + c)
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hval_pos : 1 ≤ (d : ℝ) * R' + c := by
          have h1 : 1 - c ≤ (d : ℝ) * R' := (div_le_iff₀' hdR).mp (by linarith)
          linarith
        have hS₀_gt : t₀ < S₀ := by dsimp [S₀]; linarith
        have hS₀_pos : 0 < S₀ := ht₀.trans hS₀_gt
        refine ⟨r₀, d, R', S₀, hd_pos, hR'_pos, hS₀_pos, hx, fun t ht ↦ ?_⟩
        let s := S₀ + (d : ℝ) * t
        have hts : t₀ < s := by
          have : 0 ≤ (d : ℝ) * t := mul_nonneg hdR.le ht
          dsimp [s]; linarith
        have hev : H.eval (.finite (Γ₂.graph.rayMap r' (R' + t))) =
            ((s - t₀ : ℝ) : EReal) := by
          rw [hg, Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_eq_coe_iff]
          rw [htail (R' + t) (by linarith), ← hd_cast]
          dsimp [s, S₀, c]; ring
        exact constructedFun_eq_of_mem_maxPrime ψ hψ
          (ray_subset_maxPrimeFinite ψ hψ r₀ t₀ ht₀ hvalid₀ hts hev)
      · cases hinf_eq
      · cases hinf_eq

end RayTailBehavior

end Papers.arxiv_2304_03508
