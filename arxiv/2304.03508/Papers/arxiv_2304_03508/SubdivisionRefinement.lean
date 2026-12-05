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

public import Papers.arxiv_2304_03508.SubdivisionCutoffs
public import Papers.arxiv_2304_03508.EdgeSpeed

/-!
# Subdivision Refinements and Constant-Speed Edge Models

Auxiliary subdivision refinement and local-to-global linearity lemmas used in the proof of
Claim 3.19 and Theorem 1.1 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function semifields of tropical curves* (`arXiv:2304.03508`):

- `linear_of_local_abs_sub_eq`: Local unit-speed behavior on `(0, L)` propagates to global
  unit-slope affine linearity on `(0, L)`.
- `loopless_linear_edge_of_no_interior_vertices`: A constant-speed curve on `[u, v]` in a loopless
  metric graph whose endpoints are vertices and whose interior avoids vertices maps linearly onto
  a single bounded edge.
- `composeSubdivisions`, `refinement_rayMap_zero_start`, `exists_edge_only_refinement`:
  Composition of subdivisions and zero-offset ray alignment on vertex refinements.
- `exists_constant_speed_subdivision`: Existence of a loopless subdivision `sub₂₁` of `Γ₂` on
  which every bounded edge has constant integer speed and every ray is in its tail regime.

## Main declarations

- `linear_of_local_abs_sub_eq`
- `loopless_linear_edge_of_no_interior_vertices`
- `composeSubdivisions`
- `refinement_rayMap_zero_start`
- `exists_constant_speed_subdivision`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl15}` (finite subdivision of $\Gamma_2$ into constant-speed edges and rays).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter TropicalCurve

universe u v

/-! ### 1. Local-to-Global Unit-Slope Linearity and Loopless Edge Rigidity -/

section SubdivisionRefinement

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

private lemma linear_on_Icc_of_abs_sub_eq {c : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn c (Set.Icc a b))
    (hiso : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |c t - c s| = |t - s|) :
    (∀ t ∈ Set.Icc a b, c t = c a + (t - a)) ∨
      (∀ t ∈ Set.Icc a b, c t = c a - (t - a)) := by
  have h0 : ContinuousOn (fun w ↦ c (a + w)) (Set.Icc 0 (b - a)) :=
    hcont.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have habs : ∀ w ∈ Set.Icc 0 (b - a),
      |(fun u ↦ c (a + u)) w - (fun u ↦ c (a + u)) 0| = 1 * w := by
    intro w hw
    dsimp only
    rw [add_zero, one_mul,
      hiso a ⟨le_rfl, hab.le⟩ (a + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩,
      add_sub_cancel_left, abs_of_nonneg hw.1]
  rcases linear_of_continuousOn_abs_sub_eq (sub_pos.mpr hab) zero_lt_one h0 habs with hp | hm
  · left; intro t ht
    have h1 := hp (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    rw [add_sub_cancel, add_zero, one_mul] at h1; exact h1
  · right; intro t ht
    have h1 := hm (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    rw [add_sub_cancel, add_zero, one_mul] at h1; exact h1

/-- If `c : (0, L) → ℝ` satisfies `|c q - c p| = |q - p|` whenever `|q - p| ≤ δ` (with `δ > 0`),
then `c t = c (L / 2) + (t - L / 2)` for all `t ∈ (0, L)` or `c t = c (L / 2) - (t - L / 2)` for
all `t ∈ (0, L)`. -/
lemma linear_of_local_abs_sub_eq {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {c : ℝ → ℝ}
    (h_loc : ∀ p ∈ Set.Ioo 0 L, ∀ q ∈ Set.Ioo 0 L, |q - p| ≤ δ → |c q - c p| = |q - p|) :
    (∀ t ∈ Set.Ioo 0 L, c t = c (L / 2) + (t - L / 2)) ∨
      (∀ t ∈ Set.Ioo 0 L, c t = c (L / 2) - (t - L / 2)) := by
  have hcont_oo : ContinuousOn c (Set.Ioo 0 L) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨min ε δ, lt_min hε hδ, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rw [h_loc x hx y hy (hxy.le.trans (min_le_right _ _))]
    exact hxy.trans_le (min_le_left _ _)
  let η := min (L / 4) (δ / 2)
  have hη : 0 < η := lt_min (by linarith) (half_pos hδ)
  have hsub_mid : Set.Icc (L / 2 - η) (L / 2 + η) ⊆ Set.Ioo 0 L := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (L / 4) (δ / 2)],
     by linarith [ht.2, min_le_left (L / 4) (δ / 2)]⟩
  have h_iso_mid : ∀ s ∈ Set.Icc (L / 2 - η) (L / 2 + η),
      ∀ t ∈ Set.Icc (L / 2 - η) (L / 2 + η), |c t - c s| = |t - s| := by
    intro s hs t ht
    refine h_loc s (hsub_mid hs) t (hsub_mid ht) ?_
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, min_le_right (L / 4) (δ / 2)]
  have h_init : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ t ∈ Set.Icc (L / 2 - η) (L / 2 + η), c t = c (L / 2) + sgn * (t - L / 2) := by
    rcases linear_on_Icc_of_abs_sub_eq (by linarith : L / 2 - η < L / 2 + η)
        (hcont_oo.mono hsub_mid) h_iso_mid with hp | hm
    · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
      have h1 := hp t ht
      have h2 := hp (L / 2) ⟨by linarith, by linarith⟩
      linarith
    · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
      have h1 := hm t ht
      have h2 := hm (L / 2) ⟨by linarith, by linarith⟩
      linarith
  obtain ⟨sgn, hsgn, hmid⟩ := h_init
  have h_quad : ∀ (s r : ℝ), s ∈ Set.Ioo 0 L → r ∈ Set.Ioo 0 L → |s - r| ≤ δ →
      c r = c (L / 2) + sgn * (r - L / 2) →
      (c s - (c (L / 2) + sgn * (s - L / 2))) *
        (c s - (c (L / 2) + sgn * (s - L / 2)) + 2 * sgn * (s - r)) = 0 := by
    intro s r hs hr hsr hcr
    have h_iso_sr : |c s - c r| = |s - r| := h_loc r hr s hs hsr
    have hsq : (c s - (c (L / 2) + sgn * (r - L / 2))) ^ 2 = (s - r) ^ 2 := by
      calc (c s - (c (L / 2) + sgn * (r - L / 2))) ^ 2 = (c s - c r) ^ 2 := by rw [hcr]
        _ = |c s - c r| ^ 2 := (sq_abs _).symm
        _ = |s - r| ^ 2 := by rw [h_iso_sr]
        _ = (s - r) ^ 2 := sq_abs _
    have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    linear_combination hsq - (s - r) ^ 2 * hsgn_sq
  have h_step : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo 0 L →
      |s - L / 2| ≤ η + (n : ℝ) * (η / 2) →
      c s = c (L / 2) + sgn * (s - L / 2) := by
    intro n
    induction n with
    | zero =>
      intro s _ hs_le
      rw [Nat.cast_zero, zero_mul, add_zero, abs_le] at hs_le
      exact hmid s ⟨by linarith [hs_le.1], by linarith [hs_le.2]⟩
    | succ n ih =>
      intro s hs hs_le
      by_cases hbase : |s - L / 2| ≤ η
      · rw [abs_le] at hbase
        exact hmid s ⟨by linarith [hbase.1], by linarith [hbase.2]⟩
      · push Not at hbase
        have hη_le_δ : η ≤ δ := (min_le_right (L / 4) (δ / 2)).trans (by linarith)
        have hsgn_ne : 2 * sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        rcases lt_or_gt_of_ne (fun h0 : s - L / 2 = 0 ↦ by
          rw [h0, abs_zero] at hbase; linarith) with hlt | hgt
        · rw [abs_of_neg hlt] at hbase hs_le
          let r := s + η / 2
          let r₂ := s + η
          have hr_oo : r ∈ Set.Ioo 0 L :=
            ⟨by dsimp [r]; linarith [hs.1], by dsimp [r]; linarith [hs.2]⟩
          have hr₂_oo : r₂ ∈ Set.Ioo 0 L :=
            ⟨by dsimp [r₂]; linarith [hs.1], by dsimp [r₂]; linarith [hs.2]⟩
          have hcr : c r = c (L / 2) + sgn * (r - L / 2) := by
            refine ih r hr_oo ?_
            rw [abs_of_nonpos (by dsimp [r]; linarith)]
            push_cast at hs_le; dsimp [r]; linarith
          have hcr₂ : c r₂ = c (L / 2) + sgn * (r₂ - L / 2) := by
            refine ih r₂ hr₂_oo ?_
            rw [abs_of_nonpos (by dsimp [r₂]; linarith)]
            push_cast at hs_le; dsimp [r₂]; linarith
          have hf1 := h_quad s r hs hr_oo
            (by rw [show s - r = -(η / 2) by dsimp [r]; ring, abs_neg, abs_of_pos (half_pos hη)]
                linarith) hcr
          have hf2 := h_quad s r₂ hs hr₂_oo
            (by rw [show s - r₂ = -η by dsimp [r₂]; ring, abs_neg, abs_of_pos hη]; exact hη_le_δ)
            hcr₂
          rcases mul_eq_zero.mp hf1 with h0 | h1
          · linarith
          · rcases mul_eq_zero.mp hf2 with h0 | h2
            · linarith
            · exfalso
              have hrr₂ : 2 * sgn * (r₂ - r) = 0 := by linarith
              have hdiff : r₂ - r ≠ 0 := by dsimp [r, r₂]; linarith
              exact mul_ne_zero hsgn_ne hdiff hrr₂
        · rw [abs_of_pos hgt] at hbase hs_le
          let r := s - η / 2
          let r₂ := s - η
          have hr_oo : r ∈ Set.Ioo 0 L :=
            ⟨by dsimp [r]; linarith [hs.1], by dsimp [r]; linarith [hs.2]⟩
          have hr₂_oo : r₂ ∈ Set.Ioo 0 L :=
            ⟨by dsimp [r₂]; linarith [hs.1], by dsimp [r₂]; linarith [hs.2]⟩
          have hcr : c r = c (L / 2) + sgn * (r - L / 2) := by
            refine ih r hr_oo ?_
            rw [abs_of_nonneg (by dsimp [r]; linarith)]
            push_cast at hs_le; dsimp [r]; linarith
          have hcr₂ : c r₂ = c (L / 2) + sgn * (r₂ - L / 2) := by
            refine ih r₂ hr₂_oo ?_
            rw [abs_of_nonneg (by dsimp [r₂]; linarith)]
            push_cast at hs_le; dsimp [r₂]; linarith
          have hf1 := h_quad s r hs hr_oo
            (by rw [show s - r = η / 2 by dsimp [r]; ring, abs_of_pos (half_pos hη)]; linarith) hcr
          have hf2 := h_quad s r₂ hs hr₂_oo
            (by rw [show s - r₂ = η by dsimp [r₂]; ring, abs_of_pos hη]; exact hη_le_δ) hcr₂
          rcases mul_eq_zero.mp hf1 with h0 | h1
          · linarith
          · rcases mul_eq_zero.mp hf2 with h0 | h2
            · linarith
            · exfalso
              have hrr₂ : 2 * sgn * (r - r₂) = 0 := by linarith
              have hdiff : r - r₂ ≠ 0 := by dsimp [r, r₂]; linarith
              exact mul_ne_zero hsgn_ne hdiff hrr₂
  have h_all : ∀ t ∈ Set.Ioo 0 L, c t = c (L / 2) + sgn * (t - L / 2) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge (|t - L / 2| / (η / 2))
    refine h_step n t ht ?_
    have hmul := (div_le_iff₀ (half_pos hη)).mp hn
    linarith
  rcases hsgn with rfl | rfl
  · exact Or.inl fun t ht ↦ by have h := h_all t ht; linarith
  · exact Or.inr fun t ht ↦ by have h := h_all t ht; linarith

/-- In a tropical curve `H`, if a continuous curve `α : [u, v] → H.graph.Point` (`u < v`)
has constant speed `d > 0` (`dist (α s) (α t) = d * |t - s|`), maps `u` and `v` to vertices, and
avoids vertices on `(u, v)`, then `α` maps `[u, v]` linearly onto a single bounded edge `e` of
length `d * (v - u)`. -/
lemma loopless_linear_edge_of_no_interior_vertices
    (H : TropicalCurve.{u})
    {u v : ℝ} (huv : u < v) {d : ℕ} (hd : 0 < d) {α : ℝ → H.graph.Point}
    (hcont : ContinuousOn α (Set.Icc u v))
    (hdist : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (α s) (α t) = (d : ℝ) * |t - s|)
    (huV : ∃ v₀ : H.V, α u = .vertex v₀) (hvV : ∃ v₁ : H.V, α v = .vertex v₁)
    (hintV : ∀ t ∈ Set.Ioo u v, ∀ w : H.V, α t ≠ .vertex w) :
    ∃ e : H.BEdge, H.graph.edgeLen e = (d : ℝ) * (v - u) ∧
      ((∀ t ∈ Set.Icc u v, α t = H.graph.edgeMap e ((d : ℝ) * (t - u))) ∨
       (∀ t ∈ Set.Icc u v, α t = H.graph.edgeMap e (H.graph.edgeLen e - (d : ℝ) * (t - u)))) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcl_oo : closure (Set.Ioo u v) = Set.Icc u v := closure_Ioo huv.ne
  have h01 : (∃ e : H.BEdge, ∀ t ∈ Set.Ioo u v, α t ∈ H.graph.openEdgeSet e) ∨
      (∃ r : H.Ray, ∀ t ∈ Set.Ioo u v, α t ∈ H.graph.openRaySet r) := by
    have hcont_shift : ContinuousOn (fun w ↦ α (u + w)) (Set.Ioo 0 (v - u)) :=
      (hcont.mono Set.Ioo_subset_Icc_self).comp (continuous_const.add continuous_id).continuousOn
        fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex (H := H) (sub_pos.mpr huv) hcont_shift
        (fun w hw v' ↦ hintV (u + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩ v') with
      ⟨e, he⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨e, fun t ht ↦ by
        simpa [add_sub_cancel] using he (t - u) ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 u⟩⟩
    · exact Or.inr ⟨r, fun t ht ↦ by
        simpa [add_sub_cancel] using hr (t - u) ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 u⟩⟩
  rcases h01 with ⟨e, h_all_edge⟩ | ⟨r, h_all_ray⟩
  · have hcl_edge : ∀ t ∈ Set.Icc u v, α t ∈ H.graph.closedEdgeSet e := by
      have h_cl_sub : closure (α '' Set.Ioo u v) ⊆ H.graph.closedEdgeSet e :=
        (H.graph.isClosed_closedEdgeSet e).closure_subset_iff.mpr
          (Set.image_subset_iff.mpr fun z hz ↦
            H.graph.openEdgeSet_subset_closedEdgeSet e (h_all_edge z hz))
      intro t ht
      have ht_cl : t ∈ closure (Set.Ioo u v) := hcl_oo.symm ▸ ht
      exact h_cl_sub ((hcl_oo ▸ hcont).image_closure ⟨t, ht_cl, rfl⟩)
    let L := H.graph.edgeLen e
    have hL : 0 < L := H.graph.edgeLen_pos e
    let c : ℝ → ℝ := fun t ↦ if h : α t ∈ H.graph.openEdgeSet e then (Classical.choose h).1 else 0
    have hc_mem : ∀ t ∈ Set.Ioo u v, c t ∈ Set.Ioo 0 L := fun t ht ↦ by
      have hm := h_all_edge t ht; simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
    have hc_eq : ∀ t ∈ Set.Ioo u v, H.graph.edgeMap e (c t) = α t := fun t ht ↦ by
      have hm := h_all_edge t ht; simp only [c, hm, ↓reduceDIte]
      rw [H.graph.edgeMap_coe_Ioo e (Classical.choose hm)]
      exact Classical.choose_spec hm
    let δ := min ((v - u) / 2) (L / (4 * (d : ℝ)))
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr huv)) (div_pos hL (by positivity))
    have hc_iso_loc : ∀ p ∈ Set.Ioo u v, ∀ q ∈ Set.Ioo u v,
        |q - p| ≤ δ → |c q - c p| = (d : ℝ) * |q - p| := by
      intro p hp q hq hpq
      have hd_pq :
          dist (H.graph.edgeMap e (c p)) (H.graph.edgeMap e (c q)) = (d : ℝ) * |q - p| := by
        rw [hc_eq p hp, hc_eq q hq]
        exact hdist p ⟨hp.1.le, hp.2.le⟩ q ⟨hq.1.le, hq.2.le⟩
      have hmin := H.graph.min_abs_sub_le_dist_edgeMap e
        ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩
      rw [hd_pq] at hmin
      have hle_L4 : (d : ℝ) * |q - p| ≤ L / 4 := by
        have h1 : |q - p| ≤ L / (4 * (d : ℝ)) := hpq.trans (min_le_right _ _)
        calc (d : ℝ) * |q - p| ≤ (d : ℝ) * (L / (4 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hd_pos.le
          _ = L / 4 := by field_simp [hd_pos.ne']
      have hgap : ∀ t' ∈ Set.Ioo u v, |t' - p| ≤ δ →
          |c t' - c p| ≤ L / 4 ∨ 3 * L / 4 ≤ |c t' - c p| := by
        intro t' ht' htp
        have hdt' :
            dist (H.graph.edgeMap e (c p)) (H.graph.edgeMap e (c t')) = (d : ℝ) * |t' - p| := by
          rw [hc_eq p hp, hc_eq t' ht']
          exact hdist p ⟨hp.1.le, hp.2.le⟩ t' ⟨ht'.1.le, ht'.2.le⟩
        have hmint' := H.graph.min_abs_sub_le_dist_edgeMap e
          ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
        rw [hdt'] at hmint'
        have hle_t4 : (d : ℝ) * |t' - p| ≤ L / 4 := by
          have h1 : |t' - p| ≤ L / (4 * (d : ℝ)) := htp.trans (min_le_right _ _)
          calc (d : ℝ) * |t' - p| ≤ (d : ℝ) * (L / (4 * (d : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 hd_pos.le
            _ = L / 4 := by field_simp [hd_pos.ne']
        rcases min_le_iff.mp hmint' with h1 | h2
        · exact Or.inl (h1.trans hle_t4)
        · right; linarith
      have hc_cont_oo : ContinuousOn c (Set.Ioo u v) := by
        rw [Metric.continuousOn_iff]
        intro x hx ε' hε'
        let mₓ := min (c x) (L - c x)
        have hmₓ : 0 < mₓ := lt_min (hc_mem x hx).1 (sub_pos.mpr (hc_mem x hx).2)
        let η := min (min ((x - u) / 2) ((v - x) / 2))
          (min δ (min (ε' / (d : ℝ)) (mₓ / (2 * (d : ℝ)))))
        have hη : 0 < η :=
          lt_min (lt_min (half_pos (sub_pos.mpr hx.1)) (half_pos (sub_pos.mpr hx.2)))
            (lt_min hδ (lt_min (div_pos hε' hd_pos) (div_pos hmₓ (by positivity))))
        refine ⟨η, hη, fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        have hy_oo : y ∈ Set.Ioo u v := by
          have h1 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).1
          have h2 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).2
          exact ⟨by linarith [min_le_left ((x - u) / 2) ((v - x) / 2)],
            by linarith [min_le_right ((x - u) / 2) ((v - x) / 2)]⟩
        have hdy : dist (H.graph.edgeMap e (c x)) (H.graph.edgeMap e (c y)) < min ε' (mₓ / 2) := by
          rw [hc_eq x hx, hc_eq y hy_oo, hdist x ⟨hx.1.le, hx.2.le⟩ y ⟨hy_oo.1.le, hy_oo.2.le⟩]
          refine lt_min ?_ ?_
          · have h1 : |y - x| < ε' / (d : ℝ) :=
              hxy.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            calc (d : ℝ) * |y - x| < (d : ℝ) * (ε' / (d : ℝ)) :=
                  mul_lt_mul_of_pos_left h1 hd_pos
              _ = ε' := by field_simp [hd_pos.ne']
          · have h1 : |y - x| < mₓ / (2 * (d : ℝ)) :=
              hxy.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            calc (d : ℝ) * |y - x| < (d : ℝ) * (mₓ / (2 * (d : ℝ))) :=
                  mul_lt_mul_of_pos_left h1 hd_pos
              _ = mₓ / 2 := by field_simp [hd_pos.ne']
        rw [H.graph.dist_edgeMap_eq_min e ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
          ⟨(hc_mem y hy_oo).1.le, (hc_mem y hy_oo).2.le⟩] at hdy
        have hother : mₓ / 2 ≤ L - |c y - c x| +
            dist (.vertex (H.graph.src e) : H.graph.Point) (.vertex (H.graph.tgt e)) := by
          rcases le_total (c x) (c y) with hle | hge
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [(hc_mem y hy_oo).2, min_le_left (c x) (L - c x),
              dist_nonneg (x := (.vertex (H.graph.src e) : H.graph.Point))
                (y := .vertex (H.graph.tgt e))]
          · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
            linarith [(hc_mem y hy_oo).1, min_le_right (c x) (L - c x),
              dist_nonneg (x := (.vertex (H.graph.src e) : H.graph.Point))
                (y := .vertex (H.graph.tgt e))]
        have hlt_A : |c y - c x| < min ε' (mₓ / 2) :=
          (min_lt_iff.mp hdy).resolve_right (fun h ↦ by linarith [min_le_right ε' (mₓ / 2)])
        exact hlt_A.trans_le (min_le_left _ _)
      have hle_quarter : |c q - c p| ≤ L / 4 := by
        let f_d : ℝ → ℝ := fun t' ↦ |c t' - c p|
        have hf_c : ContinuousOn f_d (Set.Ioo u v) := (hc_cont_oo.sub continuousOn_const).abs
        let lo := min p q; let hi := max p q
        have hsub_oo : Set.Icc lo hi ⊆ Set.Ioo u v := fun t' ht' ↦
          ⟨(lt_min hp.1 hq.1).trans_le ht'.1, ht'.2.trans_lt (max_lt hp.2 hq.2)⟩
        have hsub_union : Set.Icc lo hi ⊆
            (Set.Ioo u v ∩ f_d ⁻¹' Set.Iio (L / 2)) ∪
              (Set.Ioo u v ∩ f_d ⁻¹' Set.Ioi (L / 2)) := by
          intro t' ht'
          have ht'_pq : |t' - p| ≤ δ := by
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
          · exact Or.inl ⟨hsub_oo ht', by simp only [Set.mem_preimage, Set.mem_Iio, f_d]; linarith⟩
          · exact Or.inr ⟨hsub_oo ht', by simp only [Set.mem_preimage, Set.mem_Ioi, f_d]; linarith⟩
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
          have hlt2 := (hsub_left hq_cc).2
          simp only [Set.mem_preimage, Set.mem_Iio, f_d] at hlt2; linarith
      rcases min_le_iff.mp hmin with h1 | h2
      · rw [H.graph.dist_edgeMap_eq_min e ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
          ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩] at hd_pq
        exact le_antisymm h1 (hd_pq ▸ min_le_left _ _)
      · exfalso; linarith
    let cScaled : ℝ → ℝ := fun t ↦ c (u + t / (d : ℝ))
    have hcScaled_iso : ∀ p' ∈ Set.Ioo 0 ((d : ℝ) * (v - u)), ∀ q' ∈ Set.Ioo 0 ((d : ℝ) * (v - u)),
        |q' - p'| ≤ (d : ℝ) * δ → |cScaled q' - cScaled p'| = |q' - p'| := by
      intro p' hp' q' hq' hpq'
      have hp_oo : u + p' / (d : ℝ) ∈ Set.Ioo u v :=
        ⟨by linarith [div_pos hp'.1 hd_pos],
         by have := (div_lt_iff₀' hd_pos).mpr hp'.2; linarith⟩
      have hq_oo : u + q' / (d : ℝ) ∈ Set.Ioo u v :=
        ⟨by linarith [div_pos hq'.1 hd_pos],
         by have := (div_lt_iff₀' hd_pos).mpr hq'.2; linarith⟩
      have hdiff_le : |(u + q' / (d : ℝ)) - (u + p' / (d : ℝ))| ≤ δ := by
        rw [show (u + q' / (d : ℝ)) - (u + p' / (d : ℝ)) = (q' - p') / (d : ℝ) by ring,
          abs_div, abs_of_pos hd_pos]
        exact (div_le_iff₀' hd_pos).mpr hpq'
      rw [hc_iso_loc _ hp_oo _ hq_oo hdiff_le,
        show (u + q' / (d : ℝ)) - (u + p' / (d : ℝ)) = (q' - p') / (d : ℝ) by ring,
        abs_div, abs_of_pos hd_pos, mul_div_cancel₀ _ hd_pos.ne']
    rcases linear_of_local_abs_sub_eq (mul_pos hd_pos (sub_pos.mpr huv)) (mul_pos hd_pos hδ)
        hcScaled_iso with hplus | hminus
    · let c₀ := cScaled ((d : ℝ) * (v - u) / 2) - (d : ℝ) * (v - u) / 2
      have h_lin : ∀ t ∈ Set.Ioo u v, c t = c₀ + (d : ℝ) * (t - u) := by
        intro t ht
        have ht' : (d : ℝ) * (t - u) ∈ Set.Ioo 0 ((d : ℝ) * (v - u)) :=
          ⟨mul_pos hd_pos (sub_pos.mpr ht.1),
           mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 u) hd_pos⟩
        have h1 := hplus ((d : ℝ) * (t - u)) ht'
        have hct : cScaled ((d : ℝ) * (t - u)) = c t := by
          dsimp [cScaled]; congr 1; field_simp [hd_pos.ne']; ring
        dsimp [c₀]; linarith
      have h_ext : ∀ t ∈ Set.Icc u v,
          c₀ + (d : ℝ) * (t - u) ∈ Set.Icc 0 L ∧
            H.graph.edgeMap e (c₀ + (d : ℝ) * (t - u)) = α t := by
        intro t ht
        have hnhds : (𝓝[Set.Ioo u v] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [hcl_oo]; exact ht)
        have htend : Tendsto (fun s ↦ c₀ + (d : ℝ) * (s - u)) (𝓝[Set.Ioo u v] t)
            (𝓝 (c₀ + (d : ℝ) * (t - u))) :=
          (ContinuousAt.tendsto (f := fun s ↦ c₀ + (d : ℝ) * (s - u)) (x := t)
            (by fun_prop)).mono_left nhdsWithin_le_nhds
        have h1 : c₀ + (d : ℝ) * (t - u) ∈ Set.Icc 0 L :=
          isClosed_Icc.mem_of_tendsto htend (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [← h_lin s hs]; exact ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩)
        have h2 : H.graph.edgeMap e (c₀ + (d : ℝ) * (t - u)) = α t := by
          have ha := (H.graph.continuous_edgeMap e).continuousAt.tendsto.comp htend
          have hb : Tendsto α (𝓝[Set.Ioo u v] t) (𝓝 (α t)) :=
            (hcont.continuousWithinAt ht).mono Set.Ioo_subset_Icc_self
          have hev :
              (fun s ↦ H.graph.edgeMap e (c₀ + (d : ℝ) * (s - u))) =ᶠ[𝓝[Set.Ioo u v] t] α := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [← h_lin s hs, hc_eq s hs]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        exact ⟨h1, h2⟩
      obtain ⟨v₀, hv₀⟩ := huV
      obtain ⟨v₁, hv₁⟩ := hvV
      have hu_end := (h_ext u ⟨le_rfl, huv.le⟩).2.trans hv₀
      have hv_end := (h_ext v ⟨huv.le, le_rfl⟩).2.trans hv₁
      simp only [sub_self, mul_zero, add_zero] at hu_end
      have hc₀_zero : c₀ = 0 := by
        have hmem := (h_ext u ⟨le_rfl, huv.le⟩).1
        simp only [sub_self, mul_zero, add_zero] at hmem
        rcases eq_or_lt_of_le hmem.1 with h0 | hpos
        · exact h0.symm
        · rcases eq_or_lt_of_le hmem.2 with hL_eq | hlt
          · exfalso
            rw [hL_eq, H.graph.edgeMap_edgeLen] at hu_end
            have hvt : H.graph.tgt e = v₀ := Point.vertex.inj hu_end
            have hv1_end : c₀ + (d : ℝ) * (v - u) = L := by
              have hmemv := (h_ext v ⟨huv.le, le_rfl⟩).1
              have hposv : 0 < c₀ + (d : ℝ) * (v - u) := by nlinarith [sub_pos.mpr huv]
              rcases eq_or_lt_of_le hmemv.2 with hLv | hltv
              · exact hLv
              · exfalso; rw [H.graph.edgeMap_of_mem_Ioo e ⟨hposv, hltv⟩] at hv_end; cases hv_end
            rw [hv1_end, H.graph.edgeMap_edgeLen] at hv_end
            have hvt1 : H.graph.tgt e = v₁ := Point.vertex.inj hv_end
            have huv_eq : α u = α v :=
              hv₀.trans ((congrArg Point.vertex (hvt.symm.trans hvt1)).trans hv₁.symm)
            have hd_uv := hdist u ⟨le_rfl, huv.le⟩ v ⟨huv.le, le_rfl⟩
            rw [huv_eq, dist_self, abs_of_pos (sub_pos.mpr huv)] at hd_uv
            nlinarith [sub_pos.mpr huv]
          · exfalso; rw [H.graph.edgeMap_of_mem_Ioo e ⟨hpos, hlt⟩] at hu_end; cases hu_end
      have hlen_eq : c₀ + (d : ℝ) * (v - u) = L := by
        have hmemv := (h_ext v ⟨huv.le, le_rfl⟩).1
        have hposv : 0 < c₀ + (d : ℝ) * (v - u) := by
          rw [hc₀_zero, zero_add]; exact mul_pos hd_pos (sub_pos.mpr huv)
        rcases eq_or_lt_of_le hmemv.2 with hLv | hltv
        · exact hLv
        · exfalso; rw [H.graph.edgeMap_of_mem_Ioo e ⟨hposv, hltv⟩] at hv_end; cases hv_end
      rw [hc₀_zero, zero_add] at hlen_eq
      refine ⟨e, hlen_eq.symm, Or.inl fun t ht ↦ ?_⟩
      have h1 := (h_ext t ht).2
      rw [hc₀_zero, zero_add] at h1
      exact h1.symm
    · let c₀ := cScaled ((d : ℝ) * (v - u) / 2) + (d : ℝ) * (v - u) / 2
      have h_lin : ∀ t ∈ Set.Ioo u v, c t = c₀ - (d : ℝ) * (t - u) := by
        intro t ht
        have ht' : (d : ℝ) * (t - u) ∈ Set.Ioo 0 ((d : ℝ) * (v - u)) :=
          ⟨mul_pos hd_pos (sub_pos.mpr ht.1),
           mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 u) hd_pos⟩
        have h1 := hminus ((d : ℝ) * (t - u)) ht'
        have hct : cScaled ((d : ℝ) * (t - u)) = c t := by
          dsimp [cScaled]; congr 1; field_simp [hd_pos.ne']; ring
        dsimp [c₀]; linarith
      have h_ext : ∀ t ∈ Set.Icc u v,
          c₀ - (d : ℝ) * (t - u) ∈ Set.Icc 0 L ∧
            H.graph.edgeMap e (c₀ - (d : ℝ) * (t - u)) = α t := by
        intro t ht
        have hnhds : (𝓝[Set.Ioo u v] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [hcl_oo]; exact ht)
        have htend : Tendsto (fun s ↦ c₀ - (d : ℝ) * (s - u)) (𝓝[Set.Ioo u v] t)
            (𝓝 (c₀ - (d : ℝ) * (t - u))) :=
          (ContinuousAt.tendsto (f := fun s ↦ c₀ - (d : ℝ) * (s - u)) (x := t)
            (by fun_prop)).mono_left nhdsWithin_le_nhds
        have h1 : c₀ - (d : ℝ) * (t - u) ∈ Set.Icc 0 L :=
          isClosed_Icc.mem_of_tendsto htend (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [← h_lin s hs]; exact ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩)
        have h2 : H.graph.edgeMap e (c₀ - (d : ℝ) * (t - u)) = α t := by
          have ha := (H.graph.continuous_edgeMap e).continuousAt.tendsto.comp htend
          have hb : Tendsto α (𝓝[Set.Ioo u v] t) (𝓝 (α t)) :=
            (hcont.continuousWithinAt ht).mono Set.Ioo_subset_Icc_self
          have hev :
              (fun s ↦ H.graph.edgeMap e (c₀ - (d : ℝ) * (s - u))) =ᶠ[𝓝[Set.Ioo u v] t] α := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            rw [← h_lin s hs, hc_eq s hs]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        exact ⟨h1, h2⟩
      obtain ⟨v₀, hv₀⟩ := huV
      obtain ⟨v₁, hv₁⟩ := hvV
      have hu_end := (h_ext u ⟨le_rfl, huv.le⟩).2.trans hv₀
      have hv_end := (h_ext v ⟨huv.le, le_rfl⟩).2.trans hv₁
      simp only [sub_self, mul_zero, sub_zero] at hu_end
      have hc₀_L : c₀ = L := by
        have hmem := (h_ext u ⟨le_rfl, huv.le⟩).1
        simp only [sub_self, mul_zero, sub_zero] at hmem
        rcases eq_or_lt_of_le hmem.2 with hL_eq | hlt
        · exact hL_eq
        · rcases eq_or_lt_of_le hmem.1 with h0 | hpos
          · exfalso
            rw [← h0, H.graph.edgeMap_zero] at hu_end
            have hvs : H.graph.src e = v₀ := Point.vertex.inj hu_end
            have hv1_end : c₀ - (d : ℝ) * (v - u) = 0 := by
              have hmemv := (h_ext v ⟨huv.le, le_rfl⟩).1
              have hltv : c₀ - (d : ℝ) * (v - u) < L := by nlinarith [sub_pos.mpr huv]
              rcases eq_or_lt_of_le hmemv.1 with h0v | hposv
              · exact h0v.symm
              · exfalso; rw [H.graph.edgeMap_of_mem_Ioo e ⟨hposv, hltv⟩] at hv_end; cases hv_end
            rw [hv1_end, H.graph.edgeMap_zero] at hv_end
            have hvs1 : H.graph.src e = v₁ := Point.vertex.inj hv_end
            have huv_eq : α u = α v :=
              hv₀.trans ((congrArg Point.vertex (hvs.symm.trans hvs1)).trans hv₁.symm)
            have hd_uv := hdist u ⟨le_rfl, huv.le⟩ v ⟨huv.le, le_rfl⟩
            rw [huv_eq, dist_self, abs_of_pos (sub_pos.mpr huv)] at hd_uv
            nlinarith [sub_pos.mpr huv]
          · exfalso; rw [H.graph.edgeMap_of_mem_Ioo e ⟨hpos, hlt⟩] at hu_end; cases hu_end
      have hlen_eq : c₀ - (d : ℝ) * (v - u) = 0 := by
        have hmemv := (h_ext v ⟨huv.le, le_rfl⟩).1
        have hltv : c₀ - (d : ℝ) * (v - u) < L := by
          rw [hc₀_L]; linarith [mul_pos hd_pos (sub_pos.mpr huv)]
        rcases eq_or_lt_of_le hmemv.1 with h0v | hposv
        · exact h0v.symm
        · exfalso; rw [H.graph.edgeMap_of_mem_Ioo e ⟨hposv, hltv⟩] at hv_end; cases hv_end
      rw [hc₀_L] at hlen_eq
      refine ⟨e, by linarith, Or.inr fun t ht ↦ ?_⟩
      have h1 := (h_ext t ht).2
      rw [hc₀_L] at h1
      exact h1.symm
  · exfalso
    have hcl_ray : ∀ t ∈ Set.Icc u v, α t ∈ H.graph.closedRaySet r := by
      have h_cl_sub : closure (α '' Set.Ioo u v) ⊆ H.graph.closedRaySet r :=
        (H.graph.isClosed_closedRaySet r).closure_subset_iff.mpr
          (Set.image_subset_iff.mpr fun z hz ↦
            H.graph.openRaySet_subset_closedRaySet r (h_all_ray z hz))
      intro t ht
      have ht_cl : t ∈ closure (Set.Ioo u v) := hcl_oo.symm ▸ ht
      exact h_cl_sub ((hcl_oo ▸ hcont).image_closure ⟨t, ht_cl, rfl⟩)
    obtain ⟨v₀, hv₀⟩ := huV
    obtain ⟨v₁, hv₁⟩ := hvV
    have hu_ray := hcl_ray u ⟨le_rfl, huv.le⟩
    have hv_ray := hcl_ray v ⟨huv.le, le_rfl⟩
    rw [hv₀] at hu_ray
    rw [hv₁] at hv_ray
    rcases hu_ray with ⟨su, hsu_nn, hsu⟩
    rcases hv_ray with ⟨sv, hsv_nn, hsv⟩
    have hv₀_eq : (.vertex v₀ : H.graph.Point) = .vertex (H.graph.rayOrigin r) := by
      rcases eq_or_lt_of_le hsu_nn with rfl | hpos
      · rw [← hsu, H.graph.rayMap_zero]
      · rw [H.graph.rayMap_of_pos r hpos] at hsu
        cases hsu
    have hv₁_eq : (.vertex v₁ : H.graph.Point) = .vertex (H.graph.rayOrigin r) := by
      rcases eq_or_lt_of_le hsv_nn with rfl | hpos
      · rw [← hsv, H.graph.rayMap_zero]
      · rw [H.graph.rayMap_of_pos r hpos] at hsv
        cases hsv
    have huv_eq : α u = α v := hv₀.trans (hv₀_eq.trans (hv₁_eq.symm.trans hv₁.symm))
    have hd_uv := hdist u ⟨le_rfl, huv.le⟩ v ⟨huv.le, le_rfl⟩
    rw [huv_eq, dist_self, abs_of_pos (sub_pos.mpr huv)] at hd_uv
    nlinarith [sub_pos.mpr huv]

/-! ### 2. Subdivision Composition, Zero-Start Rays, and Constant-Speed Model -/

/-- Composes a subdivision `sub : Γ.Subdivision` with a refinement `ref : sub.model.Subdivision`. -/
noncomputable def composeSubdivisions {Γ : TropicalCurve.{v}}
    (sub : Γ.Subdivision) (ref : sub.model.Subdivision) : Γ.Subdivision where
  model := ref.model
  loopless := ref.loopless
  pointIso := ref.pointIso.trans sub.pointIso
  rayEquiv := ref.rayEquiv.trans sub.rayEquiv
  rayTail_compat r := by
    obtain ⟨B₀, B₁, hB₀, hB₁, hr₃⟩ := ref.rayTail_compat r
    obtain ⟨C₀, C₁, hC₀, hC₁, hr₂₁⟩ := sub.rayTail_compat (ref.rayEquiv r)
    refine ⟨B₀ + max 0 (C₀ - B₁), C₁ + max 0 (B₁ - C₀), by linarith [le_max_left 0 (C₀ - B₁)],
      by linarith [le_max_left 0 (B₁ - C₀)], fun t ht ↦ ?_⟩
    change sub.pointIso (ref.pointIso (ref.model.graph.rayMap r (B₀ + max 0 (C₀ - B₁) + t))) = _
    have h1 : B₀ + max 0 (C₀ - B₁) + t = B₀ + (max 0 (C₀ - B₁) + t) := by ring
    rw [h1, hr₃ (max 0 (C₀ - B₁) + t) (by linarith [le_max_left 0 (C₀ - B₁)])]
    have h2 : B₁ + (max 0 (C₀ - B₁) + t) = C₀ + (max 0 (B₁ - C₀) + t) := by
      rcases le_total C₀ B₁ with hle | hge
      · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_right (sub_nonneg.mpr hge), max_eq_left (sub_nonpos.mpr hge)]; ring
    rw [h2, hr₂₁ (max 0 (B₁ - C₀) + t) (by linarith [le_max_left 0 (B₁ - C₀)])]
    congr 1; ring

lemma composeSubdivisions_model {Γ : TropicalCurve.{v}}
    (sub : Γ.Subdivision) (ref : sub.model.Subdivision) :
    (composeSubdivisions sub ref).model = ref.model := rfl

lemma composeSubdivisions_pointIso {Γ : TropicalCurve.{v}}
    (sub : Γ.Subdivision) (ref : sub.model.Subdivision) (p : ref.model.graph.Point) :
    (composeSubdivisions sub ref).pointIso p = sub.pointIso (ref.pointIso p) := rfl

lemma composeSubdivisions_rayEquiv {Γ : TropicalCurve.{v}}
    (sub : Γ.Subdivision) (ref : sub.model.Subdivision) (r : ref.model.Ray) :
    (composeSubdivisions sub ref).rayEquiv r = sub.rayEquiv (ref.rayEquiv r) := rfl

/-- In any refinement `ref : H.Subdivision` whose vertex set contains all vertices of `H`, every
ray `r : ref.model.Ray` satisfies
`ref.pointIso (rayMap r t) = H.graph.rayMap (ref.rayEquiv r) (A₁ + t)` for all `t ≥ 0`. -/
lemma refinement_rayMap_zero_start {H : TropicalCurve.{u}}
    (ref : H.Subdivision)
    (hV_ref : ∀ v : H.V, ∃ w : ref.model.V, ref.pointIso (.vertex w) = .vertex v)
    (r : ref.model.Ray) :
    ∃ A₁ : ℝ, 0 ≤ A₁ ∧
      ∀ t : ℝ, 0 ≤ t →
        ref.pointIso (ref.model.graph.rayMap r t) = H.graph.rayMap (ref.rayEquiv r) (A₁ + t) := by
  classical
  obtain ⟨B₀, B₁, hB₀, hB₁, htail⟩ := ref.rayTail_compat r
  let r₀ := ref.rayEquiv r
  let γ : ℝ → H.graph.Point := fun t ↦ ref.pointIso (ref.model.graph.rayMap r t)
  have hL : 0 < B₀ + 1 := by linarith
  have hcont_γ : ContinuousOn γ (Set.Icc 0 (B₀ + 1)) :=
    ref.pointIso.continuous.continuousOn.comp (ref.model.graph.continuous_rayMap r).continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hno_vert : ∀ t ∈ Set.Ioo 0 (B₀ + 1), ∀ v : H.V, γ t ≠ .vertex v := by
    intro t ht v hγv
    obtain ⟨w, hw⟩ := hV_ref v
    have hinj := ref.pointIso.injective (hγv.trans hw.symm)
    rw [ref.model.graph.rayMap_of_pos r ht.1] at hinj
    cases hinj
  rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hL
      (hcont_γ.mono Set.Ioo_subset_Icc_self) hno_vert with ⟨e, h_all_e⟩ | ⟨r₁, h_all_r⟩
  · exfalso
    have hmid : B₀ + 1 / 2 ∈ Set.Ioo 0 (B₀ + 1) := ⟨by linarith, by linarith⟩
    have hm1 := h_all_e (B₀ + 1 / 2) hmid
    have hm2 : γ (B₀ + 1 / 2) = H.graph.rayMap r₀ (B₁ + 1 / 2) := htail (1 / 2) (by linarith)
    rw [hm2, H.graph.rayMap_of_pos r₀ (by linarith)] at hm1
    rcases hm1 with ⟨s, hs⟩
    cases hs
  · have hr₁_eq : r₁ = r₀ := by
      have hmid : B₀ + 1 / 2 ∈ Set.Ioo 0 (B₀ + 1) := ⟨by linarith, by linarith⟩
      have hm1 := h_all_r (B₀ + 1 / 2) hmid
      have hm2 : γ (B₀ + 1 / 2) = H.graph.rayMap r₀ (B₁ + 1 / 2) := htail (1 / 2) (by linarith)
      rw [hm2, H.graph.rayMap_of_pos r₀ (by linarith)] at hm1
      rcases hm1 with ⟨s, hs⟩
      exact (Point.ray.inj hs).1
    subst hr₁_eq
    let c : ℝ → ℝ := fun t ↦
      if h : γ t ∈ H.graph.openRaySet r₀ then (Classical.choose h).1 else 0
    have hc_mem : ∀ t ∈ Set.Ioo 0 (B₀ + 1), 0 < c t := fun t ht ↦ by
      have hm := h_all_r t ht; simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
    have hc_eq : ∀ t ∈ Set.Ioo 0 (B₀ + 1), H.graph.rayMap r₀ (c t) = γ t := fun t ht ↦ by
      have hm := h_all_r t ht; simp only [c, hm, ↓reduceDIte]
      rw [H.graph.rayMap_coe_Ioi r₀ (Classical.choose hm)]
      exact Classical.choose_spec hm
    have hc_iso : ∀ p ∈ Set.Ioo 0 (B₀ + 1), ∀ q ∈ Set.Ioo 0 (B₀ + 1),
        |q - p| ≤ B₀ + 1 → |c q - c p| = |q - p| := by
      intro p hp q hq _
      have hd : dist (γ p) (γ q) = |q - p| := by
        dsimp [γ]
        rw [ref.pointIso.dist_eq, ref.model.graph.dist_rayMap_eq_abs_sub r hp.1.le hq.1.le]
      rwa [← hc_eq p hp, ← hc_eq q hq,
        H.graph.dist_rayMap_eq_abs_sub r₀ (hc_mem p hp).le (hc_mem q hq).le] at hd
    have hq1 : B₀ + 1 / 4 ∈ Set.Ioo 0 (B₀ + 1) := ⟨by linarith, by linarith⟩
    have hq2 : B₀ + 3 / 4 ∈ Set.Ioo 0 (B₀ + 1) := ⟨by linarith, by linarith⟩
    have hcq1 : c (B₀ + 1 / 4) = B₁ + 1 / 4 := by
      have h1 : H.graph.rayMap r₀ (c (B₀ + 1 / 4)) = H.graph.rayMap r₀ (B₁ + 1 / 4) :=
        (hc_eq _ hq1).trans (htail (1 / 4) (by linarith))
      have hd := congrArg (dist (H.graph.rayMap r₀ (c (B₀ + 1 / 4)))) h1
      rw [dist_self, H.graph.dist_rayMap_eq_abs_sub r₀ (hc_mem _ hq1).le (by linarith)] at hd
      linarith [abs_eq_zero.mp hd.symm]
    have hcq2 : c (B₀ + 3 / 4) = B₁ + 3 / 4 := by
      have h1 : H.graph.rayMap r₀ (c (B₀ + 3 / 4)) = H.graph.rayMap r₀ (B₁ + 3 / 4) :=
        (hc_eq _ hq2).trans (htail (3 / 4) (by linarith))
      have hd := congrArg (dist (H.graph.rayMap r₀ (c (B₀ + 3 / 4)))) h1
      rw [dist_self, H.graph.dist_rayMap_eq_abs_sub r₀ (hc_mem _ hq2).le (by linarith)] at hd
      linarith [abs_eq_zero.mp hd.symm]
    have hc_lin : ∀ t ∈ Set.Ioo 0 (B₀ + 1), c t = (B₁ - B₀) + t := by
      rcases linear_of_local_abs_sub_eq hL hL hc_iso with hp | hm
      · intro t ht
        have h1 := hp t ht
        have h2 := hp (B₀ + 1 / 4) hq1
        linarith
      · exfalso
        have h1 := hm (B₀ + 1 / 4) hq1
        have h2 := hm (B₀ + 3 / 4) hq2
        linarith
    have hA₁_nn : 0 ≤ B₁ - B₀ := by
      have hnhds : (𝓝[Set.Ioo 0 (B₀ + 1)] 0).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩)
      have htend : Tendsto (fun t ↦ (B₁ - B₀) + t) (𝓝[Set.Ioo 0 (B₀ + 1)] 0)
          (𝓝 ((B₁ - B₀) + 0)) :=
        (ContinuousAt.tendsto (f := fun t ↦ (B₁ - B₀) + t) (x := 0) (by fun_prop)).mono_left
          nhdsWithin_le_nhds
      have hmem := isClosed_Ici.mem_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [← hc_lin t ht]; exact (hc_mem t ht).le)
      simpa using hmem
    refine ⟨B₁ - B₀, hA₁_nn, fun t ht ↦ ?_⟩
    rcases lt_or_ge t (B₀ + 1) with hlt | hge
    · rcases eq_or_lt_of_le ht with rfl | hpos
      · have hnhds : (𝓝[Set.Ioo 0 (B₀ + 1)] 0).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩)
        have htend : Tendsto (fun s ↦ (B₁ - B₀) + s) (𝓝[Set.Ioo 0 (B₀ + 1)] 0)
            (𝓝 ((B₁ - B₀) + 0)) :=
          (ContinuousAt.tendsto (f := fun s ↦ (B₁ - B₀) + s) (x := 0) (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have ha := (H.graph.continuous_rayMap r₀).continuousAt.tendsto.comp htend
        have hb : Tendsto γ (𝓝[Set.Ioo 0 (B₀ + 1)] 0) (𝓝 (γ 0)) :=
          (hcont_γ.continuousWithinAt ⟨le_rfl, hL.le⟩).mono Set.Ioo_subset_Icc_self
        have hev : (fun s ↦ H.graph.rayMap r₀ ((B₁ - B₀) + s)) =ᶠ[𝓝[Set.Ioo 0 (B₀ + 1)] 0] γ := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [← hc_lin s hs, hc_eq s hs]
        exact tendsto_nhds_unique (hb.congr' hev.symm) ha
      · rw [← hc_lin t ⟨hpos, hlt⟩, hc_eq t ⟨hpos, hlt⟩]
    · have h1 := htail (t - B₀) (by linarith)
      rw [show B₀ + (t - B₀) = t by ring, show B₁ + (t - B₀) = (B₁ - B₀) + t by ring] at h1
      exact h1

/-- Refines a loopless subdivision `H` on a finite superset `P` of its vertices whose new points
all lie on bounded edges (none on open rays), preserving `R₀ = 0` and `R₁ = 0` on every ray. -/
private lemma exists_edge_only_refinement (H : TropicalCurve.{v}) (hloopless : H.IsLoopless)
    (P : Finset H.graph.Point) (hV : ∀ v : H.V, (.vertex v : H.graph.Point) ∈ P)
    (h_no_ray : ∀ x ∈ P, ∀ (r : H.Ray) (s : ℝ), 0 < s → x ≠ H.graph.rayMap r s) :
    ∃ ref : H.Subdivision,
      (∀ x ∈ P, ∃ v : ref.model.V, ref.pointIso (.vertex v) = x) ∧
      (∀ v : ref.model.V, ref.pointIso (.vertex v) ∈ P) ∧
      (∀ r : ref.model.Ray, ∀ t : ℝ, 0 ≤ t →
        ref.pointIso (ref.model.graph.rayMap r t) = H.graph.rayMap (ref.rayEquiv r) t) := by
  obtain ⟨ref, hP_sub, hP_inv, _⟩ := exists_refinement_of_loopless H hloopless P hV
  refine ⟨ref, hP_sub, hP_inv, fun r t ht ↦ ?_⟩
  obtain ⟨A₁, hA₁, hr⟩ := refinement_rayMap_zero_start ref
    (fun v ↦ hP_sub (.vertex v) (hV v)) r
  have hA₁_zero : A₁ = 0 := by
    by_contra hne
    have hA₁_pos : 0 < A₁ := lt_of_le_of_ne hA₁ (Ne.symm hne)
    have h0 := hr 0 le_rfl
    rw [ref.model.graph.rayMap_zero, add_zero] at h0
    exact h_no_ray _ (hP_inv (ref.model.graph.rayOrigin r)) (ref.rayEquiv r) A₁ hA₁_pos h0
  simp only [hA₁_zero, zero_add] at hr
  exact hr t ht

/-- Initial loopless subdivision `sub₂₀` of `Γ₂` containing all vertices of `Γ₂` and cutting
every ray so that `φ` is already in its tail regime on `[0, ∞)` of every ray of `sub₂₀`. -/
private lemma ray_tail_dichotomy_subdivision
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    ∃ sub₂₀ : Γ₂.Subdivision,
      (∀ v : Γ₂.V, ∃ v' : sub₂₀.model.V, sub₂₀.pointIso (.vertex v') = .vertex v) ∧
      (∀ r : sub₂₀.model.Ray,
        (∃ p₀ : Γ₁.graph.Point,
          constructedFun ψ hψ (sub₂₀.extPointEquiv (.infty r)) = .finite p₀ ∧
          ∀ t ≥ 0, constructedFun ψ hψ
            (sub₂₀.extPointEquiv (.finite (sub₂₀.model.graph.rayMap r t))) = .finite p₀) ∨
        (∃ (r₀ : Γ₁.Ray) (d : ℕ) (S_start : ℝ), 0 < d ∧ 0 < S_start ∧
          constructedFun ψ hψ (sub₂₀.extPointEquiv (.infty r)) = .infty r₀ ∧
          ∀ t ≥ 0, constructedFun ψ hψ
            (sub₂₀.extPointEquiv (.finite (sub₂₀.model.graph.rayMap r t))) =
              .finite (Γ₁.graph.rayMap r₀ (S_start + (d : ℝ) * t)))) := by
  classical
  have hray2 := fun r' : Γ₂.Ray ↦ constructedFun_ray_dichotomy ψ hψ r'
  let R_cut₂ : Γ₂.Ray → ℝ := fun r' ↦
    if h : ∃ (p₀ : Γ₁.graph.Point) (R' : ℝ), 0 < R' ∧
      constructedFun ψ hψ (.infty r') = .finite p₀ ∧
      ∀ t ≥ R', constructedFun ψ hψ (.finite (Γ₂.graph.rayMap r' t)) = .finite p₀
    then h.choose_spec.choose
    else ((hray2 r').resolve_left h).choose_spec.choose_spec.choose
  obtain ⟨sub₂₀, hV₂₀, hray_sub₂₀⟩ := exists_loopless_subdivision_with_ray_cut Γ₂
    (Finset.univ.image fun v : Γ₂.V ↦ (.vertex v : Γ₂.graph.Point)) R_cut₂
  refine ⟨sub₂₀, fun v ↦ hV₂₀ (.vertex v) (Finset.mem_image_of_mem _ (Finset.mem_univ v)), ?_⟩
  intro r
  obtain ⟨R₁, hR₁, hR₁_cut, hr⟩ := hray_sub₂₀ r
  let r' := sub₂₀.rayEquiv r
  by_cases hleft : ∃ (p₀ : Γ₁.graph.Point) (R' : ℝ), 0 < R' ∧
      constructedFun ψ hψ (.infty r') = .finite p₀ ∧
      ∀ t ≥ R', constructedFun ψ hψ (.finite (Γ₂.graph.rayMap r' t)) = .finite p₀
  · left
    let p₀ := hleft.choose
    let R' := hleft.choose_spec.choose
    obtain ⟨hR', hinf, hfin⟩ := hleft.choose_spec.choose_spec
    have hR_eq : R_cut₂ r' = R' := by
      dsimp [R_cut₂]; exact dite_eq_left hleft
    have hR'_le : R' ≤ R₁ := hR_eq ▸ hR₁_cut
    refine ⟨p₀, ?_, fun t ht ↦ ?_⟩
    · rw [Subdivision.extPointEquiv_infty]; exact hinf
    · rw [Subdivision.extPointEquiv_finite, hr t ht]
      exact hfin (R₁ + t) (by linarith)
  · right
    let hright := (hray2 r').resolve_left hleft
    let r₀ := hright.choose
    let d := hright.choose_spec.choose
    let R' := hright.choose_spec.choose_spec.choose
    let S₀ := hright.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hd, hR', hS₀, hinf, hfin⟩ := hright.choose_spec.choose_spec.choose_spec.choose_spec
    have hR_eq : R_cut₂ r' = R' := by
      dsimp [R_cut₂]; exact dite_eq_right hleft
    have hR'_le : R' ≤ R₁ := hR_eq ▸ hR₁_cut
    let S_start := S₀ + (d : ℝ) * (R₁ - R')
    have hS_pos : 0 < S_start := by
      have : 0 ≤ (d : ℝ) * (R₁ - R') := mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hR'_le)
      dsimp [S_start]; linarith
    refine ⟨r₀, d, S_start, hd, hS_pos, ?_, fun t ht ↦ ?_⟩
    · rw [Subdivision.extPointEquiv_infty]; exact hinf
    · rw [Subdivision.extPointEquiv_finite, hr t ht]
      have harg : R₁ + t = R' + ((R₁ - R') + t) := by ring
      rw [harg, hfin ((R₁ - R') + t) (by linarith)]
      congr 2; dsimp [S_start]; ring

/-- Constant-speed subdivision `sub₂₁` of `Γ₂`: every bounded edge has constant nonnegative integer
speed `d ∈ ℕ`, and every ray is already in its tail regime on `[0, ∞)`. -/
lemma exists_constant_speed_subdivision
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    ∃ sub₂₁ : Γ₂.Subdivision,
      (∀ e : sub₂₁.model.BEdge, ∃ d : ℕ,
        ∀ s ∈ Set.Icc 0 (sub₂₁.model.graph.edgeLen e),
        ∀ t ∈ Set.Icc 0 (sub₂₁.model.graph.edgeLen e),
          dist (constructedFiniteFun ψ hψ (sub₂₁.pointIso (sub₂₁.model.graph.edgeMap e s)))
               (constructedFiniteFun ψ hψ (sub₂₁.pointIso (sub₂₁.model.graph.edgeMap e t))) =
            (d : ℝ) * |t - s|) ∧
      (∀ r : sub₂₁.model.Ray,
        (∃ p₀ : Γ₁.graph.Point,
          constructedFun ψ hψ (sub₂₁.extPointEquiv (.infty r)) = .finite p₀ ∧
          ∀ t ≥ 0, constructedFun ψ hψ
            (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) = .finite p₀) ∨
        (∃ (r₀ : Γ₁.Ray) (d : ℕ) (S_start : ℝ), 0 < d ∧ 0 < S_start ∧
          constructedFun ψ hψ (sub₂₁.extPointEquiv (.infty r)) = .infty r₀ ∧
          ∀ t ≥ 0, constructedFun ψ hψ
            (sub₂₁.extPointEquiv (.finite (sub₂₁.model.graph.rayMap r t))) =
              .finite (Γ₁.graph.rayMap r₀ (S_start + (d : ℝ) * t)))) ∧
      (∀ v : Γ₂.V, ∃ w : sub₂₁.model.V, sub₂₁.pointIso (.vertex w) = .vertex v) := by
  classical
  let φ_fin := constructedFiniteFun ψ hψ
  obtain ⟨sub₂₀, hV_Γ₂, hray_sub₂₀⟩ := ray_tail_dichotomy_subdivision ψ hψ
  have hB_edge : ∀ e : sub₂₀.model.BEdge,
      ∃ B : Finset ℝ, (∀ x ∈ B, x ∈ Set.Ioo 0 (sub₂₀.model.graph.edgeLen e)) ∧
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ sub₂₀.model.graph.edgeLen e →
          Disjoint (↑B : Set ℝ) (Set.Ioo u v) →
          ∃ d : ℕ, ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
            dist (φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.edgeMap e s)))
                 (φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.edgeMap e t))) =
              (d : ℝ) * |t - s| := by
    intro e
    let L := sub₂₀.model.graph.edgeLen e
    have hL : 0 < L := sub₂₀.model.graph.edgeLen_pos e
    let γ : ℝ → Γ₂.graph.Point := fun t ↦ sub₂₀.pointIso (sub₂₀.model.graph.edgeMap e t)
    have hno_vert : ∀ t ∈ Set.Ioo 0 L, ∀ v : Γ₂.V, γ t ≠ .vertex v := by
      intro t ht v hγv
      obtain ⟨v', hv'⟩ := hV_Γ₂ v
      have hinj := sub₂₀.pointIso.injective (hγv.trans hv'.symm)
      rw [sub₂₀.model.graph.edgeMap_of_mem_Ioo e ht] at hinj
      cases hinj
    have hiso1 : ∀ s ∈ Set.Icc 0 (L / 2), ∀ t ∈ Set.Icc 0 (L / 2), dist (γ s) (γ t) = |t - s| := by
      intro s hs t ht
      dsimp [γ]; rw [sub₂₀.pointIso.dist_eq]
      refine sub₂₀.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e
        ⟨hs.1, hs.2.trans (by linarith)⟩ ⟨ht.1, ht.2.trans (by linarith)⟩ ?_
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hiso2 : ∀ s ∈ Set.Icc (L / 2) L, ∀ t ∈ Set.Icc (L / 2) L, dist (γ s) (γ t) = |t - s| := by
      intro s hs t ht
      dsimp [γ]; rw [sub₂₀.pointIso.dist_eq]
      refine sub₂₀.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e
        ⟨(by linarith : (0 : ℝ) ≤ L / 2).trans hs.1, hs.2⟩
        ⟨(by linarith : (0 : ℝ) ≤ L / 2).trans ht.1, ht.2⟩ ?_
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    obtain ⟨B₁, hB₁_sub, hB₁⟩ :=
      exists_finset_constant_speed_Icc ψ hψ (by linarith : (0 : ℝ) < L / 2)
        hiso1 (fun t ht v ↦ hno_vert t ⟨ht.1, ht.2.trans (by linarith)⟩ v)
    obtain ⟨B₂, hB₂_sub, hB₂⟩ := exists_finset_constant_speed_Icc ψ hψ (by linarith : L / 2 < L)
      hiso2 (fun t ht v ↦ hno_vert t ⟨(by linarith : (0 : ℝ) < L / 2).trans ht.1, ht.2⟩ v)
    refine ⟨insert (L / 2) (B₁ ∪ B₂), fun x hx ↦ ?_, fun u v hu huv hv hdisj ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx1 | hx2
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨(hB₁_sub x hx1).1, (hB₁_sub x hx1).2.trans (by linarith)⟩
      · exact ⟨(by linarith : (0 : ℝ) < L / 2).trans (hB₂_sub x hx2).1, (hB₂_sub x hx2).2⟩
    · have hhalf_not : L / 2 ∉ Set.Ioo u v := fun hmem ↦
        Set.disjoint_left.mp hdisj (by simp) hmem
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hhalf_not
      rcases hhalf_not with hu_ge | hv_le
      · refine hB₂ u v hu_ge huv hv (hdisj.mono_left fun x hx ↦ ?_)
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hx ⊢
        exact Or.inr (Or.inr hx)
      · refine hB₁ u v hu huv hv_le (hdisj.mono_left fun x hx ↦ ?_)
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hx ⊢
        exact Or.inr (Or.inl hx)
  choose B_edge hB_sub hB_speed using hB_edge
  let P₂₀ : Finset sub₂₀.model.graph.Point :=
    (Finset.univ.image fun v : sub₂₀.model.V ↦ (.vertex v : sub₂₀.model.graph.Point)) ∪
    (Finset.univ.biUnion fun e : sub₂₀.model.BEdge ↦
      (B_edge e).image fun x ↦ sub₂₀.model.graph.edgeMap e x)
  obtain ⟨ref₂, hP_sub, hP_inv, hray_ref₂⟩ := exists_edge_only_refinement sub₂₀.model sub₂₀.loopless
    P₂₀ (fun v ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    (by
      intro x hx r s hs hxr
      simp only [P₂₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at hx
      rcases hx with ⟨v, hv⟩ | ⟨e, y, hy, hye⟩
      · rw [← hv, sub₂₀.model.graph.rayMap_of_pos r hs] at hxr; cases hxr
      · have hyL := hB_sub e y hy
        rw [← hye, sub₂₀.model.graph.edgeMap_of_mem_Ioo e hyL,
          sub₂₀.model.graph.rayMap_of_pos r hs] at hxr
        cases hxr)
  let sub₂₁ := composeSubdivisions sub₂₀ ref₂
  refine ⟨sub₂₁, fun e' ↦ ?_, fun r' ↦ ?_, fun v ↦ ?_⟩
  · let L' := sub₂₁.model.graph.edgeLen e'
    have hL' : 0 < L' := sub₂₁.model.graph.edgeLen_pos e'
    let α : ℝ → sub₂₀.model.graph.Point := fun t ↦ ref₂.pointIso (sub₂₁.model.graph.edgeMap e' t)
    have hα_cont : ContinuousOn α (Set.Icc 0 L') :=
      ref₂.pointIso.continuous.continuousOn.comp
        (sub₂₁.model.graph.continuous_edgeMap e').continuousOn (fun _ _ ↦ Set.mem_univ _)
    have hα_no_vert : ∀ t ∈ Set.Ioo 0 L', ∀ v : sub₂₀.model.V, α t ≠ .vertex v := by
      intro t ht v hαv
      obtain ⟨w, hw⟩ := hP_sub (.vertex v)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
      have hinj := ref₂.pointIso.injective (hαv.trans hw.symm)
      rw [sub₂₁.model.graph.edgeMap_of_mem_Ioo e' ht] at hinj
      cases hinj
    rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hL'
        (hα_cont.mono Set.Ioo_subset_Icc_self) hα_no_vert with ⟨e₀, h_all_e⟩ | ⟨r₀, h_all_r⟩
    · let L₀ := sub₂₀.model.graph.edgeLen e₀
      have hL₀ : 0 < L₀ := sub₂₀.model.graph.edgeLen_pos e₀
      let c : ℝ → ℝ := fun t ↦
        if h : α t ∈ sub₂₀.model.graph.openEdgeSet e₀ then (Classical.choose h).1 else 0
      have hc_mem : ∀ t ∈ Set.Ioo 0 L', c t ∈ Set.Ioo 0 L₀ := fun t ht ↦ by
        have hm := h_all_e t ht; simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
      have hc_eq : ∀ t ∈ Set.Ioo 0 L', sub₂₀.model.graph.edgeMap e₀ (c t) = α t := fun t ht ↦ by
        have hm := h_all_e t ht; simp only [c, hm, ↓reduceDIte]
        rw [sub₂₀.model.graph.edgeMap_coe_Ioo e₀ (Classical.choose hm)]
        exact Classical.choose_spec hm
      have hno_Be : ∀ t ∈ Set.Ioo 0 L', c t ∉ B_edge e₀ := by
        intro t ht hct
        have hmemP : sub₂₀.model.graph.edgeMap e₀ (c t) ∈ P₂₀ :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_univ e₀,
            Finset.mem_image_of_mem _ hct⟩)
        obtain ⟨w, hw⟩ := hP_sub _ hmemP
        have hinj := ref₂.pointIso.injective ((hc_eq t ht).symm.trans hw.symm)
        rw [sub₂₁.model.graph.edgeMap_of_mem_Ioo e' ht] at hinj
        cases hinj
      have h_iso_small : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
          |q - p| ≤ min (L' / 2) (L₀ / 4) → |c q - c p| = |q - p| := by
        intro p hp q hq hpq
        have hd : dist (α p) (α q) = |q - p| := by
          dsimp [α, sub₂₁, composeSubdivisions]; rw [ref₂.pointIso.dist_eq]
          exact ref₂.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
            ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ (hpq.trans (min_le_left _ _))
        rw [← hc_eq p hp, ← hc_eq q hq] at hd
        have hmin := sub₂₀.model.graph.min_abs_sub_le_dist_edgeMap e₀
          ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩
        rw [hd] at hmin
        have hgap : ∀ t' ∈ Set.Ioo 0 L', |t' - p| ≤ min (L' / 2) (L₀ / 4) →
            |c t' - c p| ≤ L₀ / 4 ∨ 3 * L₀ / 4 ≤ |c t' - c p| := by
          intro t' ht' htp
          have hdt' : dist (α p) (α t') = |t' - p| := by
            dsimp [α, sub₂₁, composeSubdivisions]; rw [ref₂.pointIso.dist_eq]
            exact ref₂.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
              ⟨hp.1.le, hp.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (htp.trans (min_le_left _ _))
          rw [← hc_eq p hp, ← hc_eq t' ht'] at hdt'
          have hmint' := sub₂₀.model.graph.min_abs_sub_le_dist_edgeMap e₀
            ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
          rw [hdt'] at hmint'
          have hle_t'4 : |t' - p| ≤ L₀ / 4 := htp.trans (min_le_right _ _)
          rcases min_le_iff.mp hmint' with h1 | h2
          · exact Or.inl (h1.trans hle_t'4)
          · right; linarith
        have hc_cont_oo : ContinuousOn c (Set.Ioo 0 L') := by
          rw [Metric.continuousOn_iff]
          intro x hx ε' hε'
          let mₓ := min (c x) (L₀ - c x)
          have hmₓ : 0 < mₓ := lt_min (hc_mem x hx).1 (sub_pos.mpr (hc_mem x hx).2)
          let δ := min (min (x / 2) ((L' - x) / 2))
            (min (min (L' / 2) (L₀ / 4)) (min ε' (mₓ / 2)))
          have hδ : 0 < δ := lt_min (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2)))
            (lt_min (lt_min (half_pos hL') (by linarith)) (lt_min hε' (half_pos hmₓ)))
          refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
          rw [Real.dist_eq] at hxy ⊢
          have hy_oo : y ∈ Set.Ioo 0 L' := by
            have h1 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).1
            have h2 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).2
            exact ⟨by linarith [min_le_left (x / 2) ((L' - x) / 2)],
              by linarith [min_le_right (x / 2) ((L' - x) / 2)]⟩
          have hdy : dist (α x) (α y) < min ε' (mₓ / 2) := by
            dsimp [α, sub₂₁, composeSubdivisions]; rw [ref₂.pointIso.dist_eq,
              ref₂.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
                ⟨hx.1.le, hx.2.le⟩ ⟨hy_oo.1.le, hy_oo.2.le⟩
                (hxy.le.trans ((min_le_right _ _).trans
                  ((min_le_left _ _).trans (min_le_left _ _))))]
            exact hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          rw [← hc_eq x hx, ← hc_eq y hy_oo,
            sub₂₀.model.graph.dist_edgeMap_eq_min e₀
              ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
              ⟨(hc_mem y hy_oo).1.le, (hc_mem y hy_oo).2.le⟩] at hdy
          have hother : mₓ / 2 ≤ L₀ - |c y - c x| +
              dist (.vertex (sub₂₀.model.graph.src e₀) : sub₂₀.model.graph.Point)
                (.vertex (sub₂₀.model.graph.tgt e₀)) := by
            rcases le_total (c x) (c y) with hle | hge
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [(hc_mem y hy_oo).2, min_le_left (c x) (L₀ - c x),
                dist_nonneg (x := (.vertex (sub₂₀.model.graph.src e₀) : sub₂₀.model.graph.Point))
                  (y := .vertex (sub₂₀.model.graph.tgt e₀))]
            · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
              linarith [(hc_mem y hy_oo).1, min_le_right (c x) (L₀ - c x),
                dist_nonneg (x := (.vertex (sub₂₀.model.graph.src e₀) : sub₂₀.model.graph.Point))
                  (y := .vertex (sub₂₀.model.graph.tgt e₀))]
          have hlt_A : |c y - c x| < min ε' (mₓ / 2) :=
            (min_lt_iff.mp hdy).resolve_right (fun h ↦ by linarith [min_le_right ε' (mₓ / 2)])
          exact hlt_A.trans_le (min_le_left _ _)
        have hle_quarter_c : |c q - c p| ≤ L₀ / 4 := by
          let f_d : ℝ → ℝ := fun t' ↦ |c t' - c p|
          have hf_c : ContinuousOn f_d (Set.Ioo 0 L') := (hc_cont_oo.sub continuousOn_const).abs
          let lo := min p q; let hi := max p q
          have hsub_oo : Set.Icc lo hi ⊆ Set.Ioo 0 L' := fun t' ht' ↦
            ⟨(lt_min hp.1 hq.1).trans_le ht'.1, ht'.2.trans_lt (max_lt hp.2 hq.2)⟩
          have hsub_union : Set.Icc lo hi ⊆
              (Set.Ioo 0 L' ∩ f_d ⁻¹' Set.Iio (L₀ / 2)) ∪
                (Set.Ioo 0 L' ∩ f_d ⁻¹' Set.Ioi (L₀ / 2)) := by
            intro t' ht'
            have ht'_pq : |t' - p| ≤ min (L' / 2) (L₀ / 4) := by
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
            · exact Or.inl
                ⟨hsub_oo ht', by simp only [Set.mem_preimage, Set.mem_Iio, f_d]; linarith⟩
            · exact Or.inr
                ⟨hsub_oo ht', by simp only [Set.mem_preimage, Set.mem_Ioi, f_d]; linarith⟩
          have hp_cc : p ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
          have hq_cc : q ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
          have hsub_left :=
            (isConnected_Icc (min_le_max : lo ≤ hi)).isPreconnected.subset_left_of_subset_union
              (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
              (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
              (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2
                linarith [h1.2, h2.2])
              hsub_union ⟨p, hp_cc, ⟨hp, by dsimp [f_d]; simp [half_pos hL₀]⟩⟩
          rcases hgap q hq hpq with h1 | h2
          · exact h1
          · exfalso
            have hlt2 := (hsub_left hq_cc).2
            simp only [Set.mem_preimage, Set.mem_Iio, f_d] at hlt2; linarith
        rcases min_le_iff.mp hmin with h1 | h2
        · rw [sub₂₀.model.graph.dist_edgeMap_eq_min e₀
            ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩] at hd
          exact le_antisymm h1 (hd ▸ min_le_left _ _)
        · exfalso; linarith [hpq.trans (min_le_right (L' / 2) (L₀ / 4))]
      rcases linear_of_local_abs_sub_eq hL' (lt_min (half_pos hL') (by linarith)) h_iso_small with
        hplus | hminus
      · let c₀ := c (L' / 2) - L' / 2
        have h_ext : ∀ x ∈ Set.Icc 0 L', c₀ + x ∈ Set.Icc 0 L₀ ∧
            sub₂₀.model.graph.edgeMap e₀ (c₀ + x) = α x := by
          intro x hx
          have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
          have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ + x)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := x) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have h1 : c₀ + x ∈ Set.Icc 0 L₀ :=
            isClosed_Icc.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ + t = c t := by dsimp [c₀]; rw [hplus t ht]; ring
              rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
          have h2 : sub₂₀.model.graph.edgeMap e₀ (c₀ + x) = α x := by
            have ha := (sub₂₀.model.graph.continuous_edgeMap e₀).continuousAt.tendsto.comp htend
            have hb : Tendsto α (𝓝[Set.Ioo 0 L'] x) (𝓝 (α x)) :=
              (hα_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev : (fun t ↦ sub₂₀.model.graph.edgeMap e₀ (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] α := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ + t = c t := by dsimp [c₀]; rw [hplus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
          exact ⟨h1, h2⟩
        obtain ⟨d, hd⟩ := hB_speed e₀ c₀ (c₀ + L')
          (by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.1)
          (by linarith) (h_ext L' ⟨hL'.le, le_rfl⟩).1.2 (by
            rw [Set.disjoint_left]; intro y hyB hyoo
            have ht_oo : y - c₀ ∈ Set.Ioo 0 L' := ⟨by linarith [hyoo.1], by linarith [hyoo.2]⟩
            have hy_eq : c (y - c₀) = y := by rw [hplus (y - c₀) ht_oo]; dsimp [c₀]; ring
            exact hno_Be (y - c₀) ht_oo (by rw [hy_eq]; exact Finset.mem_coe.mp hyB))
        refine ⟨d, fun s hs t ht ↦ ?_⟩
        change dist (φ_fin (sub₂₀.pointIso (α s))) (φ_fin (sub₂₀.pointIso (α t))) = _
        rw [← (h_ext s hs).2, ← (h_ext t ht).2,
          hd (c₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
            (c₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        congr 2; ring
      · let c₀ := c (L' / 2) + L' / 2
        have h_ext : ∀ x ∈ Set.Icc 0 L', c₀ - x ∈ Set.Icc 0 L₀ ∧
            sub₂₀.model.graph.edgeMap e₀ (c₀ - x) = α x := by
          intro x hx
          have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
          have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ - x)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := x) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have h1 : c₀ - x ∈ Set.Icc 0 L₀ :=
            isClosed_Icc.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ - t = c t := by dsimp [c₀]; rw [hminus t ht]; ring
              rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
          have h2 : sub₂₀.model.graph.edgeMap e₀ (c₀ - x) = α x := by
            have ha := (sub₂₀.model.graph.continuous_edgeMap e₀).continuousAt.tendsto.comp htend
            have hb : Tendsto α (𝓝[Set.Ioo 0 L'] x) (𝓝 (α x)) :=
              (hα_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev : (fun t ↦ sub₂₀.model.graph.edgeMap e₀ (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] α := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ - t = c t := by dsimp [c₀]; rw [hminus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
          exact ⟨h1, h2⟩
        obtain ⟨d, hd⟩ := hB_speed e₀ (c₀ - L') c₀ (h_ext L' ⟨hL'.le, le_rfl⟩).1.1
          (by linarith) (by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.2) (by
            rw [Set.disjoint_left]; intro y hyB hyoo
            have ht_oo : c₀ - y ∈ Set.Ioo 0 L' := ⟨by linarith [hyoo.2], by linarith [hyoo.1]⟩
            have hy_eq : c (c₀ - y) = y := by rw [hminus (c₀ - y) ht_oo]; dsimp [c₀]; ring
            exact hno_Be (c₀ - y) ht_oo (by rw [hy_eq]; exact Finset.mem_coe.mp hyB))
        refine ⟨d, fun s hs t ht ↦ ?_⟩
        change dist (φ_fin (sub₂₀.pointIso (α s))) (φ_fin (sub₂₀.pointIso (α t))) = _
        rw [← (h_ext s hs).2, ← (h_ext t ht).2,
          hd (c₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
            (c₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          show (c₀ - t) - (c₀ - s) = -(t - s) by ring, abs_neg]
    · let c : ℝ → ℝ := fun t ↦
        if h : α t ∈ sub₂₀.model.graph.openRaySet r₀ then (Classical.choose h).1 else 0
      have hc_mem : ∀ t ∈ Set.Ioo 0 L', 0 < c t := fun t ht ↦ by
        have hm := h_all_r t ht; simp only [c, hm, ↓reduceDIte]; exact (Classical.choose hm).2
      have hc_eq : ∀ t ∈ Set.Ioo 0 L', sub₂₀.model.graph.rayMap r₀ (c t) = α t := fun t ht ↦ by
        have hm := h_all_r t ht; simp only [c, hm, ↓reduceDIte]
        rw [sub₂₀.model.graph.rayMap_coe_Ioi r₀ (Classical.choose hm)]
        exact Classical.choose_spec hm
      have h_iso_r : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
          |q - p| ≤ L' / 2 → |c q - c p| = |q - p| := by
        intro p hp q hq hpq
        have hd : dist (α p) (α q) = |q - p| := by
          dsimp [α, sub₂₁, composeSubdivisions]; rw [ref₂.pointIso.dist_eq]
          exact ref₂.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
            ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ hpq
        rwa [← hc_eq p hp, ← hc_eq q hq,
          sub₂₀.model.graph.dist_rayMap_eq_abs_sub r₀ (hc_mem p hp).le (hc_mem q hq).le] at hd
      rcases linear_of_local_abs_sub_eq hL' (half_pos hL') h_iso_r with hplus | hminus
      · let c₀ := c (L' / 2) - L' / 2
        have h_ext : ∀ x ∈ Set.Icc 0 L', 0 ≤ c₀ + x ∧
            sub₂₀.model.graph.rayMap r₀ (c₀ + x) = α x := by
          intro x hx
          have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
          have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ + x)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := x) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have h1 : 0 ≤ c₀ + x :=
            isClosed_Ici.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ + t = c t := by dsimp [c₀]; rw [hplus t ht]; ring
              exact hlin ▸ (hc_mem t ht).le)
          have h2 : sub₂₀.model.graph.rayMap r₀ (c₀ + x) = α x := by
            have ha := (sub₂₀.model.graph.continuous_rayMap r₀).continuousAt.tendsto.comp htend
            have hb : Tendsto α (𝓝[Set.Ioo 0 L'] x) (𝓝 (α x)) :=
              (hα_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev : (fun t ↦ sub₂₀.model.graph.rayMap r₀ (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] α := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ + t = c t := by dsimp [c₀]; rw [hplus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
          exact ⟨h1, h2⟩
        rcases hray_sub₂₀ r₀ with ⟨p₀, _, hfin⟩ | ⟨r₁, d, S_start, _, _, _, hfin⟩
        · refine ⟨0, fun s hs t ht ↦ ?_⟩
          change dist (φ_fin (sub₂₀.pointIso (α s))) (φ_fin (sub₂₀.pointIso (α t))) = _
          rw [← (h_ext s hs).2, ← (h_ext t ht).2]
          have hps : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ + s))) = p₀ := by
            have h1 := hfin (c₀ + s) (h_ext s hs).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          have hpt : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ + t))) = p₀ := by
            have h1 := hfin (c₀ + t) (h_ext t ht).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          rw [hps, hpt, dist_self, Nat.cast_zero, zero_mul]
        · refine ⟨d, fun s hs t ht ↦ ?_⟩
          change dist (φ_fin (sub₂₀.pointIso (α s))) (φ_fin (sub₂₀.pointIso (α t))) = _
          rw [← (h_ext s hs).2, ← (h_ext t ht).2]
          have hps : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ + s))) =
              Γ₁.graph.rayMap r₁ (S_start + (d : ℝ) * (c₀ + s)) := by
            have h1 := hfin (c₀ + s) (h_ext s hs).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          have hpt : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ + t))) =
              Γ₁.graph.rayMap r₁ (S_start + (d : ℝ) * (c₀ + t)) := by
            have h1 := hfin (c₀ + t) (h_ext t ht).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          have hnn_s : 0 ≤ S_start + (d : ℝ) * (c₀ + s) :=
            add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg d) (h_ext s hs).1)
          have hnn_t : 0 ≤ S_start + (d : ℝ) * (c₀ + t) :=
            add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg d) (h_ext t ht).1)
          rw [hps, hpt, Γ₁.graph.dist_rayMap_eq_abs_sub r₁ hnn_s hnn_t,
            show S_start + (d : ℝ) * (c₀ + t) - (S_start + (d : ℝ) * (c₀ + s)) =
              (d : ℝ) * (t - s) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      · let c₀ := c (L' / 2) + L' / 2
        have h_ext : ∀ x ∈ Set.Icc 0 L', 0 ≤ c₀ - x ∧
            sub₂₀.model.graph.rayMap r₀ (c₀ - x) = α x := by
          intro x hx
          have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
          have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ - x)) :=
            (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := x) (by fun_prop)).mono_left
              nhdsWithin_le_nhds
          have h1 : 0 ≤ c₀ - x :=
            isClosed_Ici.mem_of_tendsto htend (by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ - t = c t := by dsimp [c₀]; rw [hminus t ht]; ring
              exact hlin ▸ (hc_mem t ht).le)
          have h2 : sub₂₀.model.graph.rayMap r₀ (c₀ - x) = α x := by
            have ha := (sub₂₀.model.graph.continuous_rayMap r₀).continuousAt.tendsto.comp htend
            have hb : Tendsto α (𝓝[Set.Ioo 0 L'] x) (𝓝 (α x)) :=
              (hα_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
            have hev : (fun t ↦ sub₂₀.model.graph.rayMap r₀ (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] α := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              have hlin : c₀ - t = c t := by dsimp [c₀]; rw [hminus t ht]; ring
              rw [hlin, hc_eq t ht]
            exact tendsto_nhds_unique (ha.congr' hev) hb
          exact ⟨h1, h2⟩
        rcases hray_sub₂₀ r₀ with ⟨p₀, _, hfin⟩ | ⟨r₁, d, S_start, _, _, _, hfin⟩
        · refine ⟨0, fun s hs t ht ↦ ?_⟩
          change dist (φ_fin (sub₂₀.pointIso (α s))) (φ_fin (sub₂₀.pointIso (α t))) = _
          rw [← (h_ext s hs).2, ← (h_ext t ht).2]
          have hps : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ - s))) = p₀ := by
            have h1 := hfin (c₀ - s) (h_ext s hs).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          have hpt : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ - t))) = p₀ := by
            have h1 := hfin (c₀ - t) (h_ext t ht).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          rw [hps, hpt, dist_self, Nat.cast_zero, zero_mul]
        · refine ⟨d, fun s hs t ht ↦ ?_⟩
          change dist (φ_fin (sub₂₀.pointIso (α s))) (φ_fin (sub₂₀.pointIso (α t))) = _
          rw [← (h_ext s hs).2, ← (h_ext t ht).2]
          have hps : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ - s))) =
              Γ₁.graph.rayMap r₁ (S_start + (d : ℝ) * (c₀ - s)) := by
            have h1 := hfin (c₀ - s) (h_ext s hs).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          have hpt : φ_fin (sub₂₀.pointIso (sub₂₀.model.graph.rayMap r₀ (c₀ - t))) =
              Γ₁.graph.rayMap r₁ (S_start + (d : ℝ) * (c₀ - t)) := by
            have h1 := hfin (c₀ - t) (h_ext t ht).1
            rw [Subdivision.extPointEquiv_finite, constructedFun_finite] at h1
            exact ExtPoint.finite.inj h1
          have hnn_s : 0 ≤ S_start + (d : ℝ) * (c₀ - s) :=
            add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg d) (h_ext s hs).1)
          have hnn_t : 0 ≤ S_start + (d : ℝ) * (c₀ - t) :=
            add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg d) (h_ext t ht).1)
          rw [hps, hpt, Γ₁.graph.dist_rayMap_eq_abs_sub r₁ hnn_s hnn_t,
            show S_start + (d : ℝ) * (c₀ - t) - (S_start + (d : ℝ) * (c₀ - s)) =
              -((d : ℝ) * (t - s)) by ring, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  · rcases hray_sub₂₀ (ref₂.rayEquiv r') with
      ⟨p₀, hinf, hfin⟩ | ⟨r₁, d, S_start, hd, hS, hinf, hfin⟩
    · left; refine ⟨p₀, ?_, fun t ht ↦ ?_⟩
      · rw [Subdivision.extPointEquiv_infty]; exact hinf
      · rw [Subdivision.extPointEquiv_finite]
        change constructedFun ψ hψ (.finite (sub₂₀.pointIso
          (ref₂.pointIso (ref₂.model.graph.rayMap r' t)))) = .finite p₀
        rw [hray_ref₂ r' t ht]
        simpa using hfin t ht
    · right; refine ⟨r₁, d, S_start, hd, hS, ?_, fun t ht ↦ ?_⟩
      · rw [Subdivision.extPointEquiv_infty]; exact hinf
      · rw [Subdivision.extPointEquiv_finite]
        change constructedFun ψ hψ (.finite (sub₂₀.pointIso
          (ref₂.pointIso (ref₂.model.graph.rayMap r' t)))) = _
        rw [hray_ref₂ r' t ht]
        simpa using hfin t ht
  · obtain ⟨w₀, hw₀⟩ := hV_Γ₂ v
    obtain ⟨w, hw⟩ := hP_sub (.vertex w₀)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w₀)))
    refine ⟨w, ?_⟩
    change sub₂₀.pointIso (ref₂.pointIso (.vertex w)) = .vertex v
    rw [hw, hw₀]

end SubdivisionRefinement

end Papers.arxiv_2304_03508
