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

public import Papers.arxiv_2304_03508.RationalFunctions

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Morphisms Between Tropical Curves and Pullbacks

Formalization of Section 2.4 and Proposition 3.1
of JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms between rational function semifields
of tropical curves* (`arXiv:2304.03508`):

1. **Invariance of piecewise integral-affine functions under curve isometries**
   (`isPiecewiseIntegralAffine_comp_isometryEquiv`): Pulling back a piecewise integral-affine
   function along a metric-graph isometry with compatible ray tails preserves
   `IsPiecewiseIntegralAffine`.
2. **Morphisms between tropical curves** (`TropicalCurve.CellularModelMap`,
   `TropicalCurve.IsMorphism`, `TropicalCurve.Morphism`, `TropicalCurve.Morphism.id`):
   Chan's definition of a morphism $\varphi : \Gamma \to \Gamma'$ via loopless subdivision models
   $(G, l)$ and $(G', l')$ on which $\varphi$ sends vertices to vertices and maps each edge/ray
   onto an edge/ray (or contracts it to a vertex) with nonnegative integer degree
   $\mathrm{deg}_e(\varphi) \in \mathbb{N}$.
3. **Pullback $\boldsymbol{T}$-algebra homomorphism (`prop`)** (`TropicalCurve.Morphism.pullback`,
   `TropicalCurve.pullback_injective_of_surjective`): Every morphism
   $\varphi : \Gamma_2 \to \Gamma_1$ induces
   $\varphi^* : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$ over
   $\boldsymbol{T}$ given by $f \mapsto f \circ \varphi$, and $\varphi^*$ is injective whenever
   $\varphi$ is surjective.

## Main declarations

- `TropicalCurve.Subdivision.extPointEquiv`
- `TropicalCurve.CellularModelMap`, `TropicalCurve.IsMorphism`, `TropicalCurve.Morphism`,
  `TropicalCurve.Morphism.id`
- `TropicalCurve.Morphism.pullback`, `TropicalCurve.pullback_injective_of_surjective`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{subsection2.4}`: `TropicalCurve.CellularModelMap`, `TropicalCurve.IsMorphism`,
    `TropicalCurve.Morphism`, `TropicalCurve.Morphism.id`.
  - `\label{prop}`: `TropicalCurve.Morphism.pullback`,
    `TropicalCurve.pullback_injective_of_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v w

/-! ### 1. Subdivision Homeomorphism & Isometric Path Calculus -/

namespace TropicalCurve

/-- Homeomorphism `sub.model.ExtPoint ≃ₜ Γ.ExtPoint` induced by a subdivision `sub` of `Γ`. -/
noncomputable def Subdivision.extPointEquiv {Γ : TropicalCurve.{u}} (sub : Γ.Subdivision) :
    sub.model.ExtPoint ≃ₜ Γ.ExtPoint where
  toFun x := ExtPoint.casesOn x (fun p ↦ .finite (sub.pointIso p)) (fun r ↦ .infty (sub.rayEquiv r))
  invFun x := ExtPoint.casesOn x
    (fun p ↦ .finite (sub.pointIso.symm p)) (fun r ↦ .infty (sub.rayEquiv.symm r))
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  continuous_toFun := by
    rw [sub.model.continuous_extPoint_iff_finite_and_ray]
    refine ⟨Γ.continuous_finitePoint.comp sub.pointIso.continuous, fun r ↦ ?_⟩
    obtain ⟨R₀, R₁, hR₀, hR₁, htail⟩ := sub.rayTail_compat r
    have hshift : Tendsto
        (fun t : ℝ ↦ (ExtPoint.finite (Γ.graph.rayMap (sub.rayEquiv r) (R₁ + (t - R₀))) :
          Γ.ExtPoint))
        atTop (𝓝 (.infty (sub.rayEquiv r) : Γ.ExtPoint)) :=
      (Γ.tendsto_rayMap_inftyPoint (sub.rayEquiv r)).comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - R₁ + R₀, fun t ht ↦ by linarith⟩)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with t ht
    have h := htail (t - R₀) (sub_nonneg.mpr ht)
    rw [add_sub_cancel] at h
    rw [h]
  continuous_invFun := by
    rw [Γ.continuous_extPoint_iff_finite_and_ray]
    refine ⟨sub.model.continuous_finitePoint.comp sub.pointIso.symm.continuous, fun r ↦ ?_⟩
    obtain ⟨R₀, R₁, hR₀, hR₁, htail⟩ := sub.rayTail_compat (sub.rayEquiv.symm r)
    rw [Equiv.apply_symm_apply] at htail
    have hshift : Tendsto (fun t : ℝ ↦
        (ExtPoint.finite (sub.model.graph.rayMap (sub.rayEquiv.symm r) (R₀ + (t - R₁))) :
          sub.model.ExtPoint))
        atTop (𝓝 (.infty (sub.rayEquiv.symm r) : sub.model.ExtPoint)) :=
      (sub.model.tendsto_rayMap_inftyPoint (sub.rayEquiv.symm r)).comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - R₀ + R₁, fun t ht ↦ by linarith⟩)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop R₁] with t ht
    have h := htail (t - R₁) (sub_nonneg.mpr ht)
    rw [add_sub_cancel] at h
    rw [← h, IsometryEquiv.symm_apply_apply]

@[simp] lemma Subdivision.extPointEquiv_finite {Γ : TropicalCurve.{u}} (sub : Γ.Subdivision)
    (p : sub.model.graph.Point) :
    sub.extPointEquiv (.finite p) = .finite (sub.pointIso p) := by
  dsimp only [Subdivision.extPointEquiv]; rfl

@[simp] lemma Subdivision.extPointEquiv_infty {Γ : TropicalCurve.{u}} (sub : Γ.Subdivision)
    (r : sub.model.Ray) :
    sub.extPointEquiv (.infty r) = .infty (sub.rayEquiv r) := by
  dsimp only [Subdivision.extPointEquiv]; rfl

@[simp] lemma Subdivision.extPointEquiv_symm_finite {Γ : TropicalCurve.{u}} (sub : Γ.Subdivision)
    (p : Γ.graph.Point) :
    sub.extPointEquiv.symm (.finite p) = .finite (sub.pointIso.symm p) := by
  dsimp only [Subdivision.extPointEquiv]; rfl

@[simp] lemma Subdivision.extPointEquiv_symm_infty {Γ : TropicalCurve.{u}} (sub : Γ.Subdivision)
    (r : Γ.Ray) :
    sub.extPointEquiv.symm (.infty r) = .infty (sub.rayEquiv.symm r) := by
  dsimp only [Subdivision.extPointEquiv]; rfl

end TropicalCurve

section IsometricPiecewiseAffine

private lemma isometric_Icc_eq_add_or_sub {u v : ℝ} (huv : u < v) {c : ℝ → ℝ}
    (hc : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, |c t - c s| = |t - s|) :
    (∀ t ∈ Set.Icc u v, c t = c u + (t - u)) ∨ (∀ t ∈ Set.Icc u v, c t = c u - (t - u)) := by
  have hu : u ∈ Set.Icc u v := Set.left_mem_Icc.mpr huv.le
  have hv : v ∈ Set.Icc u v := Set.right_mem_Icc.mpr huv.le
  have hsq : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, (c y - c x) ^ 2 = (y - x) ^ 2 := by
    intro x hx y hy
    calc (c y - c x) ^ 2 = |c y - c x| ^ 2 := (sq_abs _).symm
      _ = |y - x| ^ 2 := by rw [hc x hx y hy]
      _ = (y - x) ^ 2 := sq_abs _
  have huv_sq := hsq u hu v hv
  have hcases : c v - c u = v - u ∨ c v - c u = -(v - u) := by
    have hfac : ((c v - c u) - (v - u)) * ((c v - c u) + (v - u)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hprod : ∀ t ∈ Set.Icc u v, (c t - c u) * (c v - c u) = (t - u) * (v - u) := by
    intro t ht
    have h1 := hsq u hu t ht
    have h2 := hsq t ht v hv
    have hid1 : (c v - c u) ^ 2 + (c t - c u) ^ 2 - (c v - c t) ^ 2 =
        2 * ((c t - c u) * (c v - c u)) := by ring
    have hid2 : (v - u) ^ 2 + (t - u) ^ 2 - (v - t) ^ 2 = 2 * ((t - u) * (v - u)) := by ring
    linarith
  rcases hcases with hpos | hneg
  · left
    intro t ht
    have h := hprod t ht
    rw [hpos] at h
    have hlin : (c t - (c u + (t - u))) * (v - u) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr huv.ne'))
  · right
    intro t ht
    have h := hprod t ht
    rw [hneg] at h
    have hlin : (c t - (c u - (t - u))) * (v - u) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr huv.ne'))

private lemma leftSlopeOnIcc_mem_int_of_rightSlope {A B : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc A B f)
    (hint : ∀ t ∈ Set.Ico A B, rightSlopeOnIcc A B f t ∈ Set.range ((↑) : ℤ → ℝ))
    {s : ℝ} (hs : s ∈ Set.Ioc A B) :
    leftSlopeOnIcc A B f s ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨ε, hε, hspec⟩ := hf.exists_left_affine hs.1 hs.2
  let δ := min ((s - A) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith [hs.1]) (by linarith)
  have hA : A ≤ s - δ := by linarith [min_le_left ((s - A) / 2) (ε / 2), hs.1]
  have hB : s - δ < B := by linarith [hs.2]
  have hR : rightSlopeOnIcc A B f (s - δ) = leftSlopeOnIcc A B f s := by
    refine rightSlopeOnIcc_eq_of_affine hA hB hδ fun t ht ↦ ?_
    have hmax : max A (s - ε) ≤ s - δ := max_le (by linarith [hs.1])
      (by linarith [min_le_right ((s - A) / 2) (ε / 2)])
    have hts : t ≤ s := ht.2.trans ((min_le_right B (s - δ + δ)).trans_eq (by ring))
    have ht0 := hspec t ⟨hmax.trans ht.1, hts⟩
    have hsd := hspec (s - δ) ⟨hmax, by linarith⟩
    linarith
  rw [← hR]
  exact hint (s - δ) ⟨hA, hB⟩

private lemma isPiecewiseIntegralAffineOnIcc_comp_add {A B u v c₀ : ℝ} (huv : u < v)
    {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc A B f)
    (hint : ∀ t ∈ Set.Ico A B, rightSlopeOnIcc A B f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hmap : ∀ t ∈ Set.Icc u v, c₀ + (t - u) ∈ Set.Icc A B) :
    IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ + (t - u))) ∧
      ∀ t ∈ Set.Ico u v,
        rightSlopeOnIcc u v (fun s ↦ f (c₀ + (s - u))) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hshift :=
    (isPiecewiseAffineOnIcc_comp_add_right (a := A) (b := B) (d := c₀ - u) (f := f)).mpr hf
  have hsub : Set.Icc u v ⊆ Set.Icc (A - (c₀ - u)) (B - (c₀ - u)) := fun t ht ↦
    ⟨by linarith [(hmap t ht).1], by linarith [(hmap t ht).2]⟩
  have hPA : IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ + (t - u))) :=
    (hshift.mono (hsub (Set.left_mem_Icc.mpr huv.le)).1
      (hsub (Set.right_mem_Icc.mpr huv.le)).2).congr fun t _ ↦ by congr 1; ring
  refine ⟨hPA, fun t ht ↦ ?_⟩
  have htAB : c₀ + (t - u) ∈ Set.Ico A B :=
    ⟨(hmap t ⟨ht.1, ht.2.le⟩).1, by linarith [(hmap v (Set.right_mem_Icc.mpr huv.le)).2, ht.2]⟩
  obtain ⟨k, hk⟩ := hint (c₀ + (t - u)) htAB
  refine ⟨k, ?_⟩
  obtain ⟨ε, hε, hspec⟩ := hf.exists_right_affine htAB.1 htAB.2
  let δ := min (v - t) ε
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) hε
  have hslope : rightSlopeOnIcc u v (fun s ↦ f (c₀ + (s - u))) t =
      rightSlopeOnIcc A B f (c₀ + (t - u)) := by
    refine rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ fun s hs ↦ ?_
    have hsv : s ≤ v := hs.2.trans (min_le_left v (t + δ))
    have hs1 : c₀ + (s - u) ∈ Set.Icc (c₀ + (t - u)) (min B (c₀ + (t - u) + ε)) :=
      ⟨by linarith [hs.1], le_min (hmap s ⟨ht.1.trans hs.1, hsv⟩).2
        (by linarith [hs.2.trans (min_le_right v (t + δ)), min_le_right (v - t) ε])⟩
    rw [hspec (c₀ + (s - u)) hs1]
    ring
  rw [hslope, hk]

private lemma isPiecewiseIntegralAffineOnIcc_comp_sub {A B u v c₀ : ℝ} (huv : u < v)
    {f : ℝ → ℝ} (hf : IsPiecewiseAffineOnIcc A B f)
    (hint : ∀ t ∈ Set.Ico A B, rightSlopeOnIcc A B f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hmap : ∀ t ∈ Set.Icc u v, c₀ - (t - u) ∈ Set.Icc A B) :
    IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ - (t - u))) ∧
      ∀ t ∈ Set.Ico u v,
        rightSlopeOnIcc u v (fun s ↦ f (c₀ - (s - u))) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  obtain ⟨hcont, S, hSsub, hS⟩ := hf
  have hcont' : ContinuousOn (fun t ↦ f (c₀ - (t - u))) (Set.Icc u v) :=
    hcont.comp ((continuous_const (y := c₀)).sub
      (continuous_id.sub (continuous_const (y := u)))).continuousOn hmap
  let S' : Finset ℝ :=
    (S.image (fun y ↦ u + c₀ - y)).filter (fun t ↦ u < t ∧ t < v)
  have hPA : IsPiecewiseAffineOnIcc u v (fun t ↦ f (c₀ - (t - u))) := by
    refine ⟨hcont', S', fun t ht ↦ ?_, fun p q hup hpq hqv hdisj ↦ ?_⟩
    · simp only [Finset.coe_filter, S'] at ht
      exact ht.2
    · obtain ⟨m, c, hmc⟩ := hS (c₀ - (q - u)) (c₀ - (p - u))
        (hmap q ⟨hup.trans hpq.le, hqv⟩).1 (by linarith) (hmap p ⟨hup, hpq.le.trans hqv⟩).2
        (by
          rw [Set.disjoint_left]
          intro y hyS hyoo
          have hyS' : u + c₀ - y ∈ (S' : Set ℝ) := by
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_image_of_mem (fun z ↦ u + c₀ - z) (Finset.mem_coe.mp hyS),
              by linarith [hyoo.2, hup], by linarith [hyoo.1, hqv]⟩
          exact Set.disjoint_left.mp hdisj hyS' ⟨by linarith [hyoo.2], by linarith [hyoo.1]⟩)
      refine ⟨-m, m * (c₀ + u) + c, fun t ht ↦ ?_⟩
      dsimp only
      rw [hmc (c₀ - (t - u)) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      ring
  refine ⟨hPA, fun t ht ↦ ?_⟩
  have htAB : c₀ - (t - u) ∈ Set.Ioc A B :=
    ⟨by linarith [(hmap v (Set.right_mem_Icc.mpr huv.le)).1, ht.2],
      (hmap t ⟨ht.1, ht.2.le⟩).2⟩
  obtain ⟨k, hk⟩ := leftSlopeOnIcc_mem_int_of_rightSlope ⟨hcont, S, hSsub, hS⟩ hint htAB
  refine ⟨-k, ?_⟩
  have hf_copy : IsPiecewiseAffineOnIcc A B f := ⟨hcont, S, hSsub, hS⟩
  obtain ⟨ε, hε, hspec⟩ := hf_copy.exists_left_affine htAB.1 htAB.2
  let δ := min (v - t) ε
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) hε
  have hslope : rightSlopeOnIcc u v (fun s ↦ f (c₀ - (s - u))) t =
      -leftSlopeOnIcc A B f (c₀ - (t - u)) := by
    refine rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ fun s hs ↦ ?_
    have hsv : s ≤ v := hs.2.trans (min_le_left v (t + δ))
    have hs1 : c₀ - (s - u) ∈ Set.Icc (max A (c₀ - (t - u) - ε)) (c₀ - (t - u)) :=
      ⟨max_le (hmap s ⟨ht.1.trans hs.1, hsv⟩).1
        (by linarith [hs.2.trans (min_le_right v (t + δ)), min_le_right (v - t) ε]),
       by linarith [hs.1]⟩
    rw [hspec (c₀ - (s - u)) hs1]
    ring
  rw [hslope, ← hk, Int.cast_neg]

private lemma isPiecewiseIntegralAffineOnIcc_of_split {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    {f : ℝ → ℝ}
    (hL : IsPiecewiseAffineOnIcc a c f ∧
      ∀ t ∈ Set.Ico a c, rightSlopeOnIcc a c f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hR : IsPiecewiseAffineOnIcc c b f ∧
      ∀ t ∈ Set.Ico c b, rightSlopeOnIcc c b f t ∈ Set.range ((↑) : ℤ → ℝ)) :
    IsPiecewiseAffineOnIcc a b f ∧
      ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b f t ∈ Set.range ((↑) : ℤ → ℝ) := by
  refine ⟨MetricGraph.isPiecewiseAffineOnIcc_of_split hc hL.1 hR.1, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t c with htc | rfl | hct
  · obtain ⟨k, hk⟩ := hL.2 t ⟨ht.1, htc⟩
    refine ⟨k, ?_⟩
    obtain ⟨ε, hε, hspec⟩ := hL.1.exists_right_affine ht.1 htc
    let δ := min (c - t) ε
    have hδ : 0 < δ := lt_min (sub_pos.mpr htc) hε
    have h1 : rightSlopeOnIcc a c f t = rightSlopeOnIcc a b f t := by
      rw [rightSlopeOnIcc_eq_of_affine ht.1 htc hδ (fun s hs ↦ hspec s ⟨hs.1,
            hs.2.trans (min_le_min le_rfl (by linarith [min_le_right (c - t) ε]))⟩),
          rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ (fun s hs ↦ hspec s ⟨hs.1,
            le_min (by linarith [hs.2.trans (min_le_right b (t + δ)), min_le_left (c - t) ε])
              (by linarith [hs.2.trans (min_le_right b (t + δ)), min_le_right (c - t) ε])⟩)]
    rw [← h1, hk]
  · obtain ⟨k, hk⟩ := hR.2 t ⟨le_rfl, hc.2⟩
    refine ⟨k, ?_⟩
    obtain ⟨ε, hε, hspec⟩ := hR.1.exists_right_affine le_rfl hc.2
    have h1 : rightSlopeOnIcc t b f t = rightSlopeOnIcc a b f t := by
      rw [rightSlopeOnIcc_eq_of_affine le_rfl hc.2 hε hspec,
          rightSlopeOnIcc_eq_of_affine hc.1.le hc.2 hε hspec]
    rw [← h1, hk]
  · obtain ⟨k, hk⟩ := hR.2 t ⟨hct.le, ht.2⟩
    refine ⟨k, ?_⟩
    obtain ⟨ε, hε, hspec⟩ := hR.1.exists_right_affine hct.le ht.2
    have h1 : rightSlopeOnIcc c b f t = rightSlopeOnIcc a b f t := by
      rw [rightSlopeOnIcc_eq_of_affine hct.le ht.2 hε hspec,
          rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hε hspec]
    rw [← h1, hk]

private lemma continuousOn_of_dist_eq_abs_sub {X : Type*} [PseudoMetricSpace X]
    {u v : ℝ} {γ : ℝ → X}
    (hγ : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (γ s) (γ t) = |t - s|) :
    ContinuousOn γ (Set.Icc u v) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy
  rw [dist_comm, hγ x hx y hy]
  exact hxy

private lemma isPiecewiseIntegralAffineOnIcc_of_openEdge {H : TropicalCurve.{u}}
    {F : H.graph.Point → ℝ} (hF : H.graph.IsPiecewiseIntegralAffine F)
    (e : H.BEdge) {u v : ℝ} (huv : u < v) {γ : ℝ → H.graph.Point}
    (hγ : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (γ s) (γ t) = |t - s|)
    (hsub : ∀ t ∈ Set.Ioo u v, γ t ∈ H.graph.openEdgeSet e) :
    IsPiecewiseAffineOnIcc u v (F ∘ γ) ∧
      ∀ t ∈ Set.Ico u v, rightSlopeOnIcc u v (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  have hcont_γ : ContinuousOn γ (Set.Icc u v) := continuousOn_of_dist_eq_abs_sub hγ
  have hsmall : ∀ p q : ℝ, p < q → p ∈ Set.Icc u v → q ∈ Set.Icc u v →
      q - p ≤ H.graph.edgeLen e / 4 →
      IsPiecewiseAffineOnIcc p q (F ∘ γ) ∧
        ∀ t ∈ Set.Ico p q, rightSlopeOnIcc p q (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro p q hpq hp hq hlen
    let c : ℝ → ℝ := fun t ↦ if h : γ t ∈ H.graph.openEdgeSet e then (Classical.choose h).1 else 0
    have hc_mem : ∀ t ∈ Set.Ioo p q, c t ∈ Set.Ioo 0 (H.graph.edgeLen e) := by
      intro t ht
      have hm := hsub t ⟨hp.1.trans_lt ht.1, lt_of_lt_of_le ht.2 hq.2⟩
      simp only [c, hm, ↓reduceDIte]
      exact (Classical.choose hm).2
    have hc_eq : ∀ t ∈ Set.Ioo p q, H.graph.edgeMap e (c t) = γ t := by
      intro t ht
      have hm := hsub t ⟨hp.1.trans_lt ht.1, lt_of_lt_of_le ht.2 hq.2⟩
      simp only [c, hm, ↓reduceDIte]
      rw [H.graph.edgeMap_coe_Ioo]
      exact Classical.choose_spec hm
    have hc_cont : ContinuousOn c (Set.Ioo p q) := by
      rw [Metric.continuousOn_iff]
      intro x₀ hx₀ ε hε
      let δ := min (ε / 2) (min (c x₀) (H.graph.edgeLen e - c x₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith)
        (half_pos (lt_min (hc_mem x₀ hx₀).1 (sub_pos.mpr (hc_mem x₀ hx₀).2)))
      refine ⟨δ, hδ, fun x hx hxx₀ ↦ ?_⟩
      rw [Real.dist_eq] at hxx₀ ⊢
      have hd := hγ x ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩
        x₀ ⟨hp.1.trans hx₀.1.le, hx₀.2.le.trans hq.2⟩
      rw [← hc_eq x hx, ← hc_eq x₀ hx₀] at hd
      have hmin := H.graph.min_abs_sub_le_dist_edgeMap e
        ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩ ⟨(hc_mem x₀ hx₀).1.le, (hc_mem x₀ hx₀).2.le⟩
      rw [hd] at hmin
      rcases min_le_iff.mp hmin with h1 | h2
      · rw [abs_sub_comm (c x₀) (c x), abs_sub_comm x₀ x] at h1
        linarith [min_le_left (ε / 2) (min (c x₀) (H.graph.edgeLen e - c x₀) / 2)]
      · exfalso
        rw [abs_sub_comm (c x₀) (c x), abs_sub_comm x₀ x] at h2
        have hδ2 : δ ≤ min (c x₀) (H.graph.edgeLen e - c x₀) / 2 :=
          min_le_right _ _
        have hmin1 := min_le_left (c x₀) (H.graph.edgeLen e - c x₀)
        have hmin2 := min_le_right (c x₀) (H.graph.edgeLen e - c x₀)
        rcases abs_cases (c x - c x₀) with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · linarith [(hc_mem x hx).2, (hc_mem x₀ hx₀).1]
        · linarith [(hc_mem x hx).1, (hc_mem x₀ hx₀).2]
    have hc_iso_oo : ∀ s ∈ Set.Ioo p q, ∀ t ∈ Set.Ioo p q, |c t - c s| = |t - s| := by
      intro s hs t ht
      have hd := hγ s ⟨hp.1.trans hs.1.le, hs.2.le.trans hq.2⟩
        t ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩
      rw [← hc_eq s hs, ← hc_eq t ht] at hd
      have hts : ∀ t' ∈ Set.Ioo p q, |t' - s| ≤ H.graph.edgeLen e / 4 := by
        intro t' ht'
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht'.1, ht'.2]
      have hgap : ∀ t' ∈ Set.Ioo p q,
          |c t' - c s| ≤ H.graph.edgeLen e / 4 ∨ 3 * H.graph.edgeLen e / 4 ≤ |c t' - c s| := by
        intro t' ht'
        have hd' := hγ s ⟨hp.1.trans hs.1.le, hs.2.le.trans hq.2⟩
          t' ⟨hp.1.trans ht'.1.le, ht'.2.le.trans hq.2⟩
        rw [← hc_eq s hs, ← hc_eq t' ht'] at hd'
        have hmin := H.graph.min_abs_sub_le_dist_edgeMap e
          ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩ ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
        rw [hd'] at hmin
        rcases min_le_iff.mp hmin with h1 | h2
        · exact Or.inl (h1.trans (hts t' ht'))
        · right; linarith [hts t' ht']
      have hle_quarter : |c t - c s| ≤ H.graph.edgeLen e / 4 := by
        let f_dist : ℝ → ℝ := fun t' ↦ |c t' - c s|
        have hf_cont : ContinuousOn f_dist (Set.Ioo p q) :=
          (hc_cont.sub continuousOn_const).abs
        let U₁ := {t' ∈ Set.Ioo p q | f_dist t' < H.graph.edgeLen e / 2}
        let U₂ := {t' ∈ Set.Ioo p q | H.graph.edgeLen e / 2 < f_dist t'}
        have hsub_union : Set.Ioo p q ⊆ U₁ ∪ U₂ := by
          intro t' ht'
          rcases hgap t' ht' with h1 | h2
          · exact Or.inl ⟨ht', by dsimp [f_dist]; linarith⟩
          · exact Or.inr ⟨ht', by dsimp [f_dist]; linarith⟩
        have hsU₁ : s ∈ U₁ := ⟨hs, by dsimp [f_dist]; simp [half_pos (H.graph.edgeLen_pos e)]⟩
        have hsub_left := (isConnected_Ioo hpq).isPreconnected.subset_left_of_subset_union
          (hf_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
          (hf_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2
            linarith [h1.2, h2.2])
          hsub_union ⟨s, hs, hsU₁⟩
        rcases hgap t ht with h1 | h2
        · exact h1
        · exfalso
          have hlt2 := (hsub_left ht).2
          simp only [Set.mem_preimage, Set.mem_Iio, f_dist] at hlt2
          linarith
      have hcs : |c t - c s| ≤ H.graph.edgeLen e / 2 := by linarith
      rwa [H.graph.dist_edgeMap_eq_abs_sub_of_le_half e
        ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩ ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩ hcs] at hd
    let m₀ := (p + q) / 2
    have hm₀ : m₀ ∈ Set.Ioo p q := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
    have hsign_oo : (∀ t ∈ Set.Ioo p q, c t = c m₀ + (t - m₀)) ∨
        (∀ t ∈ Set.Ioo p q, c t = c m₀ - (t - m₀)) := by
      let a₀ := p + (q - p) / 4
      let b₀ := q - (q - p) / 4
      have ha₀b₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
      have hsub0 : Set.Icc a₀ b₀ ⊆ Set.Ioo p q := fun t ht ↦
        ⟨by dsimp [a₀] at ht; linarith [ht.1], by dsimp [b₀] at ht; linarith [ht.2]⟩
      have hm₀0 : m₀ ∈ Set.Icc a₀ b₀ := ⟨by dsimp [m₀, a₀]; linarith, by dsimp [m₀, b₀]; linarith⟩
      rcases isometric_Icc_eq_add_or_sub ha₀b₀
          (fun s hs t ht ↦ hc_iso_oo s (hsub0 hs) t (hsub0 ht)) with h1 | h2
      · left; intro t ht
        let lo := min t a₀; let hi := max t b₀
        have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
        have hlo_p : p < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
        have hhi_q : hi < q := max_lt ht.2 (by dsimp [b₀]; linarith)
        have hsub1 : Set.Icc lo hi ⊆ Set.Ioo p q := fun x hx ↦
          ⟨hlo_p.trans_le hx.1, hx.2.trans_lt hhi_q⟩
        rcases isometric_Icc_eq_add_or_sub hlohi
            (fun s hs t' ht' ↦ hc_iso_oo s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
        · have ht1 := h1' t ⟨min_le_left _ _, le_max_left _ _⟩
          have hm1 := h1' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
          linarith
        · exfalso
          have ha1 := h1 a₀ ⟨le_rfl, ha₀b₀.le⟩
          have hb1 := h1 b₀ ⟨ha₀b₀.le, le_rfl⟩
          have ha2 := h2' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
          have hb2 := h2' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
          linarith
      · right; intro t ht
        let lo := min t a₀; let hi := max t b₀
        have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
        have hlo_p : p < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
        have hhi_q : hi < q := max_lt ht.2 (by dsimp [b₀]; linarith)
        have hsub1 : Set.Icc lo hi ⊆ Set.Ioo p q := fun x hx ↦
          ⟨hlo_p.trans_le hx.1, hx.2.trans_lt hhi_q⟩
        rcases isometric_Icc_eq_add_or_sub hlohi
            (fun s hs t' ht' ↦ hc_iso_oo s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
        · exfalso
          have ha1 := h2 a₀ ⟨le_rfl, ha₀b₀.le⟩
          have hb1 := h2 b₀ ⟨ha₀b₀.le, le_rfl⟩
          have ha2 := h1' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
          have hb2 := h1' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
          linarith
        · have ht2 := h2' t ⟨min_le_left _ _, le_max_left _ _⟩
          have hm2 := h2' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
          linarith
    rcases hsign_oo with hplus | hminus
    · let c₀ := c m₀ + (p - m₀)
      have hc_tendsto : ∀ x ∈ Set.Icc p q, Tendsto (fun t ↦ c₀ + (t - p)) (𝓝[Set.Ioo p q] x)
          (𝓝 (c₀ + (x - p))) := fun x _ ↦
        (ContinuousAt.tendsto (f := fun t ↦ c₀ + (t - p)) (x := x) (by fun_prop)).mono_left
          nhdsWithin_le_nhds
      have hc_ext_eq : ∀ x ∈ Set.Icc p q, H.graph.edgeMap e (c₀ + (x - p)) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo p q] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hx)
        have h1 : Tendsto (fun t ↦ H.graph.edgeMap e (c₀ + (t - p))) (𝓝[Set.Ioo p q] x)
            (𝓝 (H.graph.edgeMap e (c₀ + (x - p)))) :=
          (H.graph.continuous_edgeMap e).continuousAt.tendsto.comp (hc_tendsto x hx)
        have h2 : Tendsto γ (𝓝[Set.Ioo p q] x) (𝓝 (γ x)) :=
          (hcont_γ.continuousWithinAt ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩).mono
            (fun t ht ↦ ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩)
        have hev : (fun t ↦ H.graph.edgeMap e (c₀ + (t - p))) =ᶠ[𝓝[Set.Ioo p q] x] γ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hlin : c₀ + (t - p) = c t := by dsimp [c₀]; rw [hplus t ht]; ring
          rw [hlin, hc_eq t ht]
        exact tendsto_nhds_unique (h1.congr' hev) h2
      have hmap : ∀ t ∈ Set.Icc p q, c₀ + (t - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
        intro t ht
        have hmem_oo : ∀ s ∈ Set.Ioo p q, c₀ + (s - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
          intro s hs
          have hlin : c₀ + (s - p) = c s := by dsimp [c₀]; rw [hplus s hs]; ring
          rw [hlin]; exact ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩
        have hnhds : (𝓝[Set.Ioo p q] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact ht)
        exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
      obtain ⟨hPA, hslope⟩ := isPiecewiseIntegralAffineOnIcc_comp_add hpq (hF.1.1 e) (hF.2.1 e) hmap
      have hcongr : ∀ t ∈ Set.Icc p q, (F ∘ γ) t = F (H.graph.edgeMap e (c₀ + (t - p))) := by
        intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
      refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
      rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]
      exact hslope t ht
    · let c₀ := c m₀ - (p - m₀)
      have hc_tendsto : ∀ x ∈ Set.Icc p q, Tendsto (fun t ↦ c₀ - (t - p)) (𝓝[Set.Ioo p q] x)
          (𝓝 (c₀ - (x - p))) := fun x _ ↦
        (ContinuousAt.tendsto (f := fun t ↦ c₀ - (t - p)) (x := x) (by fun_prop)).mono_left
          nhdsWithin_le_nhds
      have hc_ext_eq : ∀ x ∈ Set.Icc p q, H.graph.edgeMap e (c₀ - (x - p)) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo p q] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact hx)
        have h1 : Tendsto (fun t ↦ H.graph.edgeMap e (c₀ - (t - p))) (𝓝[Set.Ioo p q] x)
            (𝓝 (H.graph.edgeMap e (c₀ - (x - p)))) :=
          (H.graph.continuous_edgeMap e).continuousAt.tendsto.comp (hc_tendsto x hx)
        have h2 : Tendsto γ (𝓝[Set.Ioo p q] x) (𝓝 (γ x)) :=
          (hcont_γ.continuousWithinAt ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩).mono
            (fun t ht ↦ ⟨hp.1.trans ht.1.le, ht.2.le.trans hq.2⟩)
        have hev : (fun t ↦ H.graph.edgeMap e (c₀ - (t - p))) =ᶠ[𝓝[Set.Ioo p q] x] γ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hlin : c₀ - (t - p) = c t := by dsimp [c₀]; rw [hminus t ht]; ring
          rw [hlin, hc_eq t ht]
        exact tendsto_nhds_unique (h1.congr' hev) h2
      have hmap : ∀ t ∈ Set.Icc p q, c₀ - (t - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
        intro t ht
        have hmem_oo : ∀ s ∈ Set.Ioo p q, c₀ - (s - p) ∈ Set.Icc 0 (H.graph.edgeLen e) := by
          intro s hs
          have hlin : c₀ - (s - p) = c s := by dsimp [c₀]; rw [hminus s hs]; ring
          rw [hlin]; exact ⟨(hc_mem s hs).1.le, (hc_mem s hs).2.le⟩
        have hnhds : (𝓝[Set.Ioo p q] t).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpq.ne]; exact ht)
        exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
      obtain ⟨hPA, hslope⟩ := isPiecewiseIntegralAffineOnIcc_comp_sub hpq (hF.1.1 e) (hF.2.1 e) hmap
      have hcongr : ∀ t ∈ Set.Icc p q, (F ∘ γ) t = F (H.graph.edgeMap e (c₀ - (t - p))) := by
        intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
      refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
      rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]
      exact hslope t ht
  have hLpos := H.graph.edgeLen_pos e
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - u) / (H.graph.edgeLen e / 4))
  have hNpos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have : (v - u) / (H.graph.edgeLen e / 4) < 0 := by simpa using hN
    linarith [div_pos (sub_pos.mpr huv) (by linarith : 0 < H.graph.edgeLen e / 4)]
  let step : ℝ := (v - u) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr huv) (Nat.cast_pos.mpr hNpos)
  have hstep_le : step ≤ H.graph.edgeLen e / 4 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ (by linarith : 0 < H.graph.edgeLen e / 4)).mp hN
    linarith
  have hind : ∀ k : ℕ, k < N →
      IsPiecewiseAffineOnIcc u (u + (k + 1 : ℕ) * step) (F ∘ γ) ∧
        ∀ t ∈ Set.Ico u (u + (k + 1 : ℕ) * step),
          rightSlopeOnIcc u (u + (k + 1 : ℕ) * step) (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hu1 : u < u + (1 : ℕ) * step := by push_cast; linarith
      have hq_le : u + (1 : ℕ) * step ≤ v := by
        push_cast
        have : step ≤ v - u := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
          nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hNpos]
        linarith
      exact hsmall u (u + (1 : ℕ) * step) hu1 (Set.left_mem_Icc.mpr huv.le)
        ⟨hu1.le, hq_le⟩ (by push_cast; linarith)
    | succ k ih =>
      intro hk
      have hsplit : u + (k + 1 : ℕ) * step ∈ Set.Ioo u (u + (k + 1 + 1 : ℕ) * step) := by
        push_cast
        constructor <;> nlinarith [show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.zero_le k]
      have hq_le : u + (k + 1 + 1 : ℕ) * step ≤ v := by
        have hkN : ((k + 1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        calc u + (k + 1 + 1 : ℕ) * step ≤ u + (N : ℝ) * step := by
              nlinarith [mul_le_mul_of_nonneg_right hkN hstep_pos.le]
          _ = v := by dsimp [step]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
      refine isPiecewiseIntegralAffineOnIcc_of_split hsplit (ih (Nat.lt_of_succ_lt hk)) ?_
      exact hsmall (u + (k + 1 : ℕ) * step) (u + (k + 1 + 1 : ℕ) * step) hsplit.2
        ⟨hsplit.1.le, hsplit.2.le.trans hq_le⟩
        ⟨(hsplit.1.trans hsplit.2).le, hq_le⟩ (by push_cast; linarith)
  have hend : u + ((N - 1 + 1 : ℕ) : ℝ) * step = v := by
    rw [Nat.sub_add_cancel hNpos]
    dsimp [step]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
  rw [← hend]
  exact hind (N - 1) (Nat.sub_lt hNpos zero_lt_one)

private lemma isPiecewiseIntegralAffineOnIcc_of_openRay {H : TropicalCurve.{u}}
    {F : H.graph.Point → ℝ} (hF : H.graph.IsPiecewiseIntegralAffine F)
    (r : H.Ray) {u v : ℝ} (huv : u < v) {γ : ℝ → H.graph.Point}
    (hγ : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (γ s) (γ t) = |t - s|)
    (hsub : ∀ t ∈ Set.Ioo u v, γ t ∈ H.graph.openRaySet r) :
    IsPiecewiseAffineOnIcc u v (F ∘ γ) ∧
      ∀ t ∈ Set.Ico u v, rightSlopeOnIcc u v (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  have hcont_γ : ContinuousOn γ (Set.Icc u v) := continuousOn_of_dist_eq_abs_sub hγ
  let c : ℝ → ℝ := fun t ↦ if h : γ t ∈ H.graph.openRaySet r then (Classical.choose h).1 else 0
  have hc_mem : ∀ t ∈ Set.Ioo u v, 0 < c t := by
    intro t ht; simp only [c, hsub t ht, ↓reduceDIte]; exact (Classical.choose (hsub t ht)).2
  have hc_eq : ∀ t ∈ Set.Ioo u v, H.graph.rayMap r (c t) = γ t := by
    intro t ht; simp only [c, hsub t ht, ↓reduceDIte]; rw [H.graph.rayMap_coe_Ioi]
    exact Classical.choose_spec (hsub t ht)
  have hc_iso : ∀ s ∈ Set.Ioo u v, ∀ t ∈ Set.Ioo u v, |c t - c s| = |t - s| := by
    intro s hs t ht
    have hd := hγ s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
    rw [← hc_eq s hs, ← hc_eq t ht, H.graph.dist_rayMap_eq_abs_sub r
      (hc_mem s hs).le (hc_mem t ht).le] at hd
    exact hd
  let m₀ := (u + v) / 2
  have hm₀ : m₀ ∈ Set.Ioo u v := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
  have hsign : (∀ t ∈ Set.Ioo u v, c t = c m₀ + (t - m₀)) ∨
      (∀ t ∈ Set.Ioo u v, c t = c m₀ - (t - m₀)) := by
    let a₀ := u + (v - u) / 4
    let b₀ := v - (v - u) / 4
    have ha₀b₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
    have hsub0 : Set.Icc a₀ b₀ ⊆ Set.Ioo u v := fun t ht ↦
      ⟨by dsimp [a₀] at ht; linarith [ht.1], by dsimp [b₀] at ht; linarith [ht.2]⟩
    have hm₀0 : m₀ ∈ Set.Icc a₀ b₀ := ⟨by dsimp [m₀, a₀]; linarith, by dsimp [m₀, b₀]; linarith⟩
    rcases isometric_Icc_eq_add_or_sub ha₀b₀
        (fun s hs t ht ↦ hc_iso s (hsub0 hs) t (hsub0 ht)) with h1 | h2
    · left; intro t ht
      let lo := min t a₀; let hi := max t b₀
      have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
      have hlo_u : u < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
      have hhi_v : hi < v := max_lt ht.2 (by dsimp [b₀]; linarith)
      have hsub1 : Set.Icc lo hi ⊆ Set.Ioo u v := fun x hx ↦
        ⟨hlo_u.trans_le hx.1, hx.2.trans_lt hhi_v⟩
      rcases isometric_Icc_eq_add_or_sub hlohi
          (fun s hs t' ht' ↦ hc_iso s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
      · have ht1 := h1' t ⟨min_le_left _ _, le_max_left _ _⟩
        have hm1 := h1' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
        linarith
      · exfalso
        have ha1 := h1 a₀ ⟨le_rfl, ha₀b₀.le⟩
        have hb1 := h1 b₀ ⟨ha₀b₀.le, le_rfl⟩
        have ha2 := h2' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
        have hb2 := h2' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
        linarith
    · right; intro t ht
      let lo := min t a₀; let hi := max t b₀
      have hlohi : lo < hi := (min_le_right t a₀).trans_lt (ha₀b₀.trans_le (le_max_right t b₀))
      have hlo_u : u < lo := lt_min ht.1 (by dsimp [a₀]; linarith)
      have hhi_v : hi < v := max_lt ht.2 (by dsimp [b₀]; linarith)
      have hsub1 : Set.Icc lo hi ⊆ Set.Ioo u v := fun x hx ↦
        ⟨hlo_u.trans_le hx.1, hx.2.trans_lt hhi_v⟩
      rcases isometric_Icc_eq_add_or_sub hlohi
          (fun s hs t' ht' ↦ hc_iso s (hsub1 hs) t' (hsub1 ht')) with h1' | h2'
      · exfalso
        have ha1 := h2 a₀ ⟨le_rfl, ha₀b₀.le⟩
        have hb1 := h2 b₀ ⟨ha₀b₀.le, le_rfl⟩
        have ha2 := h1' a₀ ⟨min_le_right _ _, ha₀b₀.le.trans (le_max_right _ _)⟩
        have hb2 := h1' b₀ ⟨(min_le_right _ _).trans ha₀b₀.le, le_max_right _ _⟩
        linarith
      · have ht2 := h2' t ⟨min_le_left _ _, le_max_left _ _⟩
        have hm2 := h2' m₀ ⟨(min_le_right _ _).trans hm₀0.1, hm₀0.2.trans (le_max_right _ _)⟩
        linarith
  let B := c m₀ + (v - u) + 1
  have hB_pos : 0 < B := by linarith [hc_mem m₀ hm₀]
  have hIcc := (hF.1.2 r).toIcc B
  have hintB : ∀ t ∈ Set.Ico 0 B,
      rightSlopeOnIcc 0 B (fun s ↦ F (H.graph.rayMap r s)) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro t ht
    rw [← rightSlopeOnIci_eq_Icc (hF.1.2 r) ht.1 ht.2]
    exact hF.2.2 r t ht.1
  rcases hsign with hplus | hminus
  · let c₀ := c m₀ + (u - m₀)
    have hc_tendsto : ∀ x ∈ Set.Icc u v, Tendsto (fun t ↦ c₀ + (t - u)) (𝓝[Set.Ioo u v] x)
        (𝓝 (c₀ + (x - u))) := fun x _ ↦
      (ContinuousAt.tendsto (f := fun t ↦ c₀ + (t - u)) (x := x) (by fun_prop)).mono_left
        nhdsWithin_le_nhds
    have hc_ext_eq : ∀ x ∈ Set.Icc u v, H.graph.rayMap r (c₀ + (x - u)) = γ x := by
      intro x hx
      have hnhds : (𝓝[Set.Ioo u v] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact hx)
      have h1 : Tendsto (fun t ↦ H.graph.rayMap r (c₀ + (t - u))) (𝓝[Set.Ioo u v] x)
          (𝓝 (H.graph.rayMap r (c₀ + (x - u)))) :=
        (H.graph.continuous_rayMap r).continuousAt.tendsto.comp (hc_tendsto x hx)
      have h2 : Tendsto γ (𝓝[Set.Ioo u v] x) (𝓝 (γ x)) :=
        (hcont_γ.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
      have hev : (fun t ↦ H.graph.rayMap r (c₀ + (t - u))) =ᶠ[𝓝[Set.Ioo u v] x] γ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hlin : c₀ + (t - u) = c t := by dsimp [c₀]; rw [hplus t ht]; ring
        rw [hlin, hc_eq t ht]
      exact tendsto_nhds_unique (h1.congr' hev) h2
    have hmap : ∀ t ∈ Set.Icc u v, c₀ + (t - u) ∈ Set.Icc 0 B := by
      intro t ht
      have hmem_oo : ∀ s ∈ Set.Ioo u v, c₀ + (s - u) ∈ Set.Icc 0 B := by
        intro s hs
        have hlin : c₀ + (s - u) = c s := by dsimp [c₀]; rw [hplus s hs]; ring
        rw [hlin]; refine ⟨(hc_mem s hs).le, ?_⟩
        rw [← hlin]; dsimp [c₀, B, m₀]; linarith [hs.1, hs.2]
      have hnhds : (𝓝[Set.Ioo u v] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact ht)
      exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
    obtain ⟨hPA, hslope⟩ := isPiecewiseIntegralAffineOnIcc_comp_add huv hIcc hintB hmap
    have hcongr : ∀ t ∈ Set.Icc u v, (F ∘ γ) t = F (H.graph.rayMap r (c₀ + (t - u))) := by
      intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
    refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
    rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]
    exact hslope t ht
  · let c₀ := c m₀ - (u - m₀)
    have hc_tendsto : ∀ x ∈ Set.Icc u v, Tendsto (fun t ↦ c₀ - (t - u)) (𝓝[Set.Ioo u v] x)
        (𝓝 (c₀ - (x - u))) := fun x _ ↦
      (ContinuousAt.tendsto (f := fun t ↦ c₀ - (t - u)) (x := x) (by fun_prop)).mono_left
        nhdsWithin_le_nhds
    have hc_ext_eq : ∀ x ∈ Set.Icc u v, H.graph.rayMap r (c₀ - (x - u)) = γ x := by
      intro x hx
      have hnhds : (𝓝[Set.Ioo u v] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact hx)
      have h1 : Tendsto (fun t ↦ H.graph.rayMap r (c₀ - (t - u))) (𝓝[Set.Ioo u v] x)
          (𝓝 (H.graph.rayMap r (c₀ - (x - u)))) :=
        (H.graph.continuous_rayMap r).continuousAt.tendsto.comp (hc_tendsto x hx)
      have h2 : Tendsto γ (𝓝[Set.Ioo u v] x) (𝓝 (γ x)) :=
        (hcont_γ.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
      have hev : (fun t ↦ H.graph.rayMap r (c₀ - (t - u))) =ᶠ[𝓝[Set.Ioo u v] x] γ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hlin : c₀ - (t - u) = c t := by dsimp [c₀]; rw [hminus t ht]; ring
        rw [hlin, hc_eq t ht]
      exact tendsto_nhds_unique (h1.congr' hev) h2
    have hmap : ∀ t ∈ Set.Icc u v, c₀ - (t - u) ∈ Set.Icc 0 B := by
      intro t ht
      have hmem_oo : ∀ s ∈ Set.Ioo u v, c₀ - (s - u) ∈ Set.Icc 0 B := by
        intro s hs
        have hlin : c₀ - (s - u) = c s := by dsimp [c₀]; rw [hminus s hs]; ring
        rw [hlin]; refine ⟨(hc_mem s hs).le, ?_⟩
        rw [← hlin]; dsimp [c₀, B, m₀]; linarith [hs.1, hs.2]
      have hnhds : (𝓝[Set.Ioo u v] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact ht)
      exact isClosed_Icc.mem_of_tendsto (hc_tendsto t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hmem_oo s hs)
    obtain ⟨hPA, hslope⟩ := isPiecewiseIntegralAffineOnIcc_comp_sub huv hIcc hintB hmap
    have hcongr : ∀ t ∈ Set.Icc u v, (F ∘ γ) t = F (H.graph.rayMap r (c₀ - (t - u))) := by
      intro t ht; dsimp only [Function.comp_apply]; rw [hc_ext_eq t ht]
    refine ⟨hPA.congr hcongr, fun t ht ↦ ?_⟩
    rw [rightSlopeOnIcc_congr hPA hcongr ht.1 ht.2]
    exact hslope t ht

private lemma isPiecewiseIntegralAffineOnIcc_of_avoid_vertexSet {H : TropicalCurve.{u}}
    {F : H.graph.Point → ℝ} (hF : H.graph.IsPiecewiseIntegralAffine F)
    {u v : ℝ} (huv : u < v) {γ : ℝ → H.graph.Point}
    (hγ : ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v, dist (γ s) (γ t) = |t - s|)
    (havoid : ∀ t ∈ Set.Ioo u v, ∀ w : H.V, γ t ≠ .vertex w) :
    IsPiecewiseAffineOnIcc u v (F ∘ γ) ∧
      ∀ t ∈ Set.Ico u v, rightSlopeOnIcc u v (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  have hcont_γ : ContinuousOn γ (Set.Icc u v) := continuousOn_of_dist_eq_abs_sub hγ
  let mid : ℝ := (u + v) / 2
  have hmid : mid ∈ Set.Ioo u v := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hconn : IsConnected (γ '' Set.Ioo u v) :=
    (isConnected_Ioo huv).image γ (hcont_γ.mono Set.Ioo_subset_Icc_self)
  cases hp : γ mid with
  | vertex w => exact absurd hp (havoid mid hmid w)
  | edge e s =>
    refine isPiecewiseIntegralAffineOnIcc_of_openEdge hF e huv hγ fun t ht ↦ ?_
    let U₂ : Set H.graph.Point :=
      (⋃ e' ≠ e, H.graph.openEdgeSet e') ∪ ⋃ r : H.Ray, H.graph.openRaySet r
    have hdisj : Disjoint (H.graph.openEdgeSet e) U₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨s', rfl⟩ (hE | hR)
      · simp only [Set.mem_iUnion] at hE
        rcases hE with ⟨e', hne, s'', h⟩; cases h; exact hne rfl
      · simp only [Set.mem_iUnion] at hR
        rcases hR with ⟨r, s'', h⟩; cases h
    have hopen1 : IsOpen (H.graph.openEdgeSet e) := H.graph.isOpen_openEdgeSet e
    have hopen2 : IsOpen U₂ :=
      (isOpen_iUnion fun e' ↦ isOpen_iUnion fun _ ↦ H.graph.isOpen_openEdgeSet e').union
        (isOpen_iUnion fun r ↦ H.graph.isOpen_openRaySet r)
    have hcov : γ '' Set.Ioo u v ⊆ H.graph.openEdgeSet e ∪ U₂ := by
      rintro _ ⟨t', ht', rfl⟩
      cases hq : γ t' with
      | vertex w => exact absurd hq (havoid t' ht' w)
      | edge e' s' =>
        by_cases he' : e' = e
        · subst he'; exact Or.inl (H.graph.edge_mem_openEdgeSet e' s')
        · exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨e', he', H.graph.edge_mem_openEdgeSet e' s'⟩))
      | ray r s' =>
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, H.graph.ray_mem_openRaySet r s'⟩))
    have hsub := hconn.isPreconnected.subset_left_of_subset_union hopen1 hopen2 hdisj hcov
      ⟨γ mid, ⟨mid, hmid, rfl⟩, by rw [hp]; exact H.graph.edge_mem_openEdgeSet e s⟩
    exact hsub ⟨t, ht, rfl⟩
  | ray r s =>
    refine isPiecewiseIntegralAffineOnIcc_of_openRay hF r huv hγ fun t ht ↦ ?_
    let U₂ : Set H.graph.Point :=
      (⋃ e : H.BEdge, H.graph.openEdgeSet e) ∪ ⋃ r' ≠ r, H.graph.openRaySet r'
    have hdisj : Disjoint (H.graph.openRaySet r) U₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨s', rfl⟩ (hE | hR)
      · simp only [Set.mem_iUnion] at hE
        rcases hE with ⟨e, s'', h⟩; cases h
      · simp only [Set.mem_iUnion] at hR
        rcases hR with ⟨r', hne, s'', h⟩; cases h; exact hne rfl
    have hopen1 : IsOpen (H.graph.openRaySet r) := H.graph.isOpen_openRaySet r
    have hopen2 : IsOpen U₂ :=
      (isOpen_iUnion fun e ↦ H.graph.isOpen_openEdgeSet e).union
        (isOpen_iUnion fun r' ↦ isOpen_iUnion fun _ ↦ H.graph.isOpen_openRaySet r')
    have hcov : γ '' Set.Ioo u v ⊆ H.graph.openRaySet r ∪ U₂ := by
      rintro _ ⟨t', ht', rfl⟩
      cases hq : γ t' with
      | vertex w => exact absurd hq (havoid t' ht' w)
      | edge e s' =>
        exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨e, H.graph.edge_mem_openEdgeSet e s'⟩))
      | ray r' s' =>
        by_cases hr' : r' = r
        · subst hr'; exact Or.inl (H.graph.ray_mem_openRaySet r' s')
        · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨r', hr', H.graph.ray_mem_openRaySet r' s'⟩))
    have hsub := hconn.isPreconnected.subset_left_of_subset_union hopen1 hopen2 hdisj hcov
      ⟨γ mid, ⟨mid, hmid, rfl⟩, by rw [hp]; exact H.graph.ray_mem_openRaySet r s⟩
    exact hsub ⟨t, ht, rfl⟩

private lemma isPiecewiseIntegralAffineOnIcc_comp_isometric {H : TropicalCurve.{u}}
    {F : H.graph.Point → ℝ} (hF : H.graph.IsPiecewiseIntegralAffine F)
    {a b : ℝ} (hab : a < b) {γ : ℝ → H.graph.Point}
    (hγ : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (γ s) (γ t) = |t - s|) :
    IsPiecewiseAffineOnIcc a b (F ∘ γ) ∧
      ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Fact.out (p := H.graph.HasPosInfEdgeLen)
  have hsmall : ∀ u v : ℝ, u < v → u ∈ Set.Icc a b → v ∈ Set.Icc a b → v - u < ℓ₀ →
      IsPiecewiseAffineOnIcc u v (F ∘ γ) ∧
        ∀ t ∈ Set.Ico u v, rightSlopeOnIcc u v (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro u v huv hu hv hlen
    by_cases hvtx : ∃ (t₀ : ℝ) (w : H.V), t₀ ∈ Set.Ioo u v ∧ γ t₀ = .vertex w
    · obtain ⟨t₀, w, ht₀, hw⟩ := hvtx
      have havoid_L : ∀ t ∈ Set.Ioo u t₀, ∀ w' : H.V, γ t ≠ .vertex w' := by
        intro t ht w' htw
        by_cases hww : w' = w
        · subst hww
          have hd := hγ t ⟨hu.1.trans ht.1.le, (ht.2.trans ht₀.2).le.trans hv.2⟩
            t₀ ⟨hu.1.trans ht₀.1.le, ht₀.2.le.trans hv.2⟩
          rw [htw, hw, dist_self] at hd
          linarith [ht.2, abs_of_pos (show t₀ - t > 0 by linarith [ht.2])]
        · have hd := hγ t ⟨hu.1.trans ht.1.le, (ht.2.trans ht₀.2).le.trans hv.2⟩
            t₀ ⟨hu.1.trans ht₀.1.le, ht₀.2.le.trans hv.2⟩
          rw [htw, hw] at hd
          have hsep := H.graph.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ hww
          have habs : |t₀ - t| ≤ v - u := by
            rw [abs_of_pos (by linarith [ht.2])]; linarith [ht.1, ht₀.2]
          linarith
      have havoid_R : ∀ t ∈ Set.Ioo t₀ v, ∀ w' : H.V, γ t ≠ .vertex w' := by
        intro t ht w' htw
        by_cases hww : w' = w
        · subst hww
          have hd := hγ t ⟨hu.1.trans (ht₀.1.trans ht.1).le, ht.2.le.trans hv.2⟩
            t₀ ⟨hu.1.trans ht₀.1.le, ht₀.2.le.trans hv.2⟩
          rw [htw, hw, dist_self] at hd
          linarith [ht.1, abs_of_neg (show t₀ - t < 0 by linarith [ht.1])]
        · have hd := hγ t ⟨hu.1.trans (ht₀.1.trans ht.1).le, ht.2.le.trans hv.2⟩
            t₀ ⟨hu.1.trans ht₀.1.le, ht₀.2.le.trans hv.2⟩
          rw [htw, hw] at hd
          have hsep := H.graph.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ hww
          have habs : |t₀ - t| ≤ v - u := by
            rw [abs_of_neg (by linarith [ht.1])]; linarith [ht₀.1, ht.2]
          linarith
      refine isPiecewiseIntegralAffineOnIcc_of_split ht₀ ?_ ?_
      · exact isPiecewiseIntegralAffineOnIcc_of_avoid_vertexSet hF ht₀.1
          (fun s hs t ht ↦ hγ s ⟨hu.1.trans hs.1, (hs.2.trans ht₀.2.le).trans hv.2⟩
            t ⟨hu.1.trans ht.1, (ht.2.trans ht₀.2.le).trans hv.2⟩) havoid_L
      · exact isPiecewiseIntegralAffineOnIcc_of_avoid_vertexSet hF ht₀.2
          (fun s hs t ht ↦ hγ s ⟨hu.1.trans (ht₀.1.le.trans hs.1), hs.2.trans hv.2⟩
            t ⟨hu.1.trans (ht₀.1.le.trans ht.1), ht.2.trans hv.2⟩) havoid_R
    · push Not at hvtx
      exact isPiecewiseIntegralAffineOnIcc_of_avoid_vertexSet hF (u := u) (v := v) huv
        (fun s hs t ht ↦ hγ s ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
          t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
        (fun t ht w hw ↦ hvtx t w ht hw)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ℓ₀)
  have hNpos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have : (b - a) / ℓ₀ < 0 := by simpa using hN
    linarith [div_pos (sub_pos.mpr hab) hℓ₀_pos]
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hNpos)
  have hstep_lt : step < ℓ₀ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hℓ₀_pos).mp hN
    linarith
  have hind : ∀ k : ℕ, k < N →
      IsPiecewiseAffineOnIcc a (a + (k + 1 : ℕ) * step) (F ∘ γ) ∧
        ∀ t ∈ Set.Ico a (a + (k + 1 : ℕ) * step),
          rightSlopeOnIcc a (a + (k + 1 : ℕ) * step) (F ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have ha1 : a < a + (1 : ℕ) * step := by push_cast; linarith
      have hq_le : a + (1 : ℕ) * step ≤ b := by
        push_cast
        have : step ≤ b - a := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
          nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hNpos]
        linarith
      exact hsmall a (a + (1 : ℕ) * step) ha1 (Set.left_mem_Icc.mpr hab.le)
        ⟨ha1.le, hq_le⟩ (by push_cast; linarith)
    | succ k ih =>
      intro hk
      have hsplit : a + (k + 1 : ℕ) * step ∈ Set.Ioo a (a + (k + 1 + 1 : ℕ) * step) := by
        push_cast
        constructor <;> nlinarith [show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast Nat.zero_le k]
      have hq_le : a + (k + 1 + 1 : ℕ) * step ≤ b := by
        have hkN : ((k + 1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        calc a + (k + 1 + 1 : ℕ) * step ≤ a + (N : ℝ) * step := by
              nlinarith [mul_le_mul_of_nonneg_right hkN hstep_pos.le]
          _ = b := by dsimp [step]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
      refine isPiecewiseIntegralAffineOnIcc_of_split hsplit (ih (Nat.lt_of_succ_lt hk)) ?_
      exact hsmall (a + (k + 1 : ℕ) * step) (a + (k + 1 + 1 : ℕ) * step) hsplit.2
        ⟨hsplit.1.le, hsplit.2.le.trans hq_le⟩
        ⟨(hsplit.1.trans hsplit.2).le, hq_le⟩ (by push_cast; linarith)
  have hend : a + ((N - 1 + 1 : ℕ) : ℝ) * step = b := by
    rw [Nat.sub_add_cancel hNpos]
    dsimp [step]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
  rw [← hend]
  exact hind (N - 1) (Nat.sub_lt hNpos zero_lt_one)

private lemma isPiecewiseIntegralAffine_comp_isometryEquiv {H₁ : TropicalCurve.{u}}
    {H₂ : TropicalCurve.{v}} (ι : H₁.graph.Point ≃ᵢ H₂.graph.Point)
    (hray : ∀ r₁ : H₁.Ray, ∃ (r₂ : H₂.Ray) (R₁ R₂ : ℝ), 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      ∀ t ≥ 0, ι (H₁.graph.rayMap r₁ (R₁ + t)) = H₂.graph.rayMap r₂ (R₂ + t))
    {F : H₂.graph.Point → ℝ} (hF : H₂.graph.IsPiecewiseIntegralAffine F) :
    H₁.graph.IsPiecewiseIntegralAffine (F ∘ ι) := by
  have hE : ∀ e : H₁.BEdge,
      IsPiecewiseAffineOnIcc 0 (H₁.graph.edgeLen e) (fun t ↦ (F ∘ ι) (H₁.graph.edgeMap e t)) ∧
      ∀ t ∈ Set.Ico 0 (H₁.graph.edgeLen e),
        rightSlopeOnIcc 0 (H₁.graph.edgeLen e) (fun s ↦ (F ∘ ι) (H₁.graph.edgeMap e s)) t ∈
          Set.range ((↑) : ℤ → ℝ) := by
    intro e
    let L := H₁.graph.edgeLen e
    have hLpos := H₁.graph.edgeLen_pos e
    have hiso_half : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ L → b - a ≤ L / 2 →
        IsPiecewiseAffineOnIcc a b (fun t ↦ (F ∘ ι) (H₁.graph.edgeMap e t)) ∧
        ∀ t ∈ Set.Ico a b,
          rightSlopeOnIcc a b (fun s ↦ (F ∘ ι) (H₁.graph.edgeMap e s)) t ∈
            Set.range ((↑) : ℤ → ℝ) := by
      intro a b ha hab hb hlen
      have hiso : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
          dist (ι (H₁.graph.edgeMap e s)) (ι (H₁.graph.edgeMap e t)) = |t - s| := by
        intro s hs t ht
        rw [ι.dist_eq, H₁.graph.dist_edgeMap_eq_abs_sub_of_le_half e
          ⟨ha.trans hs.1, hs.2.trans hb⟩ ⟨ha.trans ht.1, ht.2.trans hb⟩]
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      simpa [Function.comp_def] using isPiecewiseIntegralAffineOnIcc_comp_isometric hF hab hiso
    exact isPiecewiseIntegralAffineOnIcc_of_split ⟨by linarith, by linarith⟩
      (hiso_half 0 (L / 2) le_rfl (by linarith) (by linarith) (by linarith))
      (hiso_half (L / 2) L (by linarith) (by linarith) le_rfl (by linarith))
  have hR : ∀ r : H₁.Ray,
      IsPiecewiseAffineOnIci (fun t ↦ (F ∘ ι) (H₁.graph.rayMap r t)) ∧
      ∀ t ≥ 0, rightSlopeOnIci (fun s ↦ (F ∘ ι) (H₁.graph.rayMap r s)) t ∈
        Set.range ((↑) : ℤ → ℝ) := by
    intro r
    obtain ⟨r₂, R₁, R₂, hR₁, hR₂, htail⟩ := hray r
    obtain ⟨R_F, hR_F, _, m, c, hF_tail⟩ := hF.1.2 r₂
    let R₀ := max (R₁ + 1) (R₁ + R_F + 1)
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [le_max_left (R₁ + 1) (R₁ + R_F + 1)]
    have hiso : ∀ s ∈ Set.Icc 0 R₀, ∀ t ∈ Set.Icc 0 R₀,
        dist (ι (H₁.graph.rayMap r s)) (ι (H₁.graph.rayMap r t)) = |t - s| := by
      intro s hs t ht
      rw [ι.dist_eq, H₁.graph.dist_rayMap_eq_abs_sub r hs.1 ht.1]
    obtain ⟨hPA0, hslope0⟩ := isPiecewiseIntegralAffineOnIcc_comp_isometric hF hR₀_pos hiso
    obtain ⟨km, hkm⟩ := hF.2.2 r₂ R_F hR_F
    have hm_eq : rightSlopeOnIci (fun s ↦ F (H₂.graph.rayMap r₂ s)) R_F = m :=
      rightSlopeOnIcc_eq_of_eq_mul_add hR_F (le_max_right 1 (R_F + 1)) le_rfl (by linarith)
        fun s hs ↦ hF_tail s hs.1
    have htail' : ∀ t ≥ R₀, (F ∘ ι) (H₁.graph.rayMap r t) =
        (km : ℝ) * t + (c + (km : ℝ) * (R₂ - R₁)) := by
      intro t ht
      have htR₁ : 0 ≤ t - R₁ := by dsimp [R₀] at ht; linarith [le_max_left (R₁ + 1) (R₁ + R_F + 1)]
      have htRF : R_F ≤ R₂ + (t - R₁) := by
        dsimp [R₀] at ht; linarith [le_max_right (R₁ + 1) (R₁ + R_F + 1)]
      dsimp only [Function.comp_apply]
      have h1 := htail (t - R₁) htR₁
      rw [add_sub_cancel] at h1
      have h2 := hF_tail (R₂ + (t - R₁)) htRF
      dsimp only at h2
      rw [h1, h2, ← hm_eq, ← hkm]
      ring
    have hPAIci : IsPiecewiseAffineOnIci (fun t ↦ (F ∘ ι) (H₁.graph.rayMap r t)) :=
      ⟨R₀, hR₀_pos.le, hPA0, (km : ℝ), c + (km : ℝ) * (R₂ - R₁), htail'⟩
    refine ⟨hPAIci, fun t ht ↦ ?_⟩
    rcases lt_or_ge t R₀ with hlt | hge
    · rw [rightSlopeOnIci_eq_Icc hPAIci ht hlt]
      exact hslope0 t ⟨ht, hlt⟩
    · refine ⟨km, ?_⟩
      rw [rightSlopeOnIci_def]
      exact (rightSlopeOnIcc_eq_of_eq_mul_add (a := 0) (b := max 1 (t + 1))
        (u := R₀) (v := max 1 (t + 1)) (t := t)
        hR₀_pos.le (by dsimp [R₀] at hge ⊢; linarith [le_max_right 1 (t + 1)])
        hge (by dsimp [R₀] at hge ⊢; linarith [le_max_right 1 (t + 1)])
        fun s hs ↦ htail' s hs.1).symm
  exact ⟨⟨fun e ↦ (hE e).1, fun r ↦ (hR r).1⟩,
    fun e t ht ↦ (hE e).2 t ht, fun r t ht ↦ (hR r).2 t ht⟩

end IsometricPiecewiseAffine

/-! ### 2. Morphisms Between Tropical Curves (Section 2.4) -/

namespace TropicalCurve

/-- Cellular map condition for `φ : Γ.ExtPoint → Γ'.ExtPoint` relative to loopless subdivision
models `domSub : Γ.Subdivision` and `codSub : Γ'.Subdivision` (Chan's definition, Section 2.4):
vertices map to vertices, bounded edges map onto bounded edges (or contract to vertices) with
nonnegative integer degree `d ∈ ℕ`, and rays map onto rays (or contract to vertices) with
nonnegative integer degree `d ∈ ℕ`. -/
def CellularModelMap {Γ : TropicalCurve.{u}} {Γ' : TropicalCurve.{v}}
    (domSub : Γ.Subdivision) (codSub : Γ'.Subdivision) (φ : Γ.ExtPoint → Γ'.ExtPoint) : Prop :=
  let ψ : domSub.model.ExtPoint → codSub.model.ExtPoint :=
    codSub.extPointEquiv.symm ∘ φ ∘ domSub.extPointEquiv
  (∀ v : domSub.model.V, ∃ v' : codSub.model.V, ψ (.finite (.vertex v)) = .finite (.vertex v')) ∧
  (∀ e : domSub.model.BEdge,
    (∃ v' : codSub.model.V, ∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
      ψ (.finite (domSub.model.graph.edgeMap e t)) = .finite (.vertex v')) ∨
    ∃ (e' : codSub.model.BEdge) (d : ℕ), 0 < d ∧
      (d : ℝ) * domSub.model.graph.edgeLen e = codSub.model.graph.edgeLen e' ∧
      ((∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
          ψ (.finite (domSub.model.graph.edgeMap e t)) =
            .finite (codSub.model.graph.edgeMap e' ((d : ℝ) * t))) ∨
       (∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
          ψ (.finite (domSub.model.graph.edgeMap e t)) =
            .finite (codSub.model.graph.edgeMap e'
              (codSub.model.graph.edgeLen e' - (d : ℝ) * t))))) ∧
  (∀ r : domSub.model.Ray,
    (∃ v' : codSub.model.V, ψ (.infty r) = .finite (.vertex v') ∧
      ∀ t ≥ 0, ψ (.finite (domSub.model.graph.rayMap r t)) = .finite (.vertex v')) ∨
    ∃ (r' : codSub.model.Ray) (d : ℕ), 0 < d ∧ ψ (.infty r) = .infty r' ∧
      ∀ t ≥ 0, ψ (.finite (domSub.model.graph.rayMap r t)) =
        .finite (codSub.model.graph.rayMap r' ((d : ℝ) * t)))

/-- A continuous map `φ : Γ.ExtPoint → Γ'.ExtPoint` is a *morphism* (Section 2.4, Chan 2013) if
there exist loopless subdivisions `domSub` of `Γ` and `codSub` of `Γ'` realizing `φ` as a cellular
map of nonnegative integer edge/ray degrees. -/
def IsMorphism {Γ : TropicalCurve.{u}} {Γ' : TropicalCurve.{v}}
    (φ : Γ.ExtPoint → Γ'.ExtPoint) : Prop :=
  Continuous φ ∧ ∃ (domSub : Γ.Subdivision) (codSub : Γ'.Subdivision),
    CellularModelMap domSub codSub φ

/-- Morphism $\varphi : \Gamma \to \Gamma'$ between tropical curves. -/
@[ext] structure Morphism (Γ : TropicalCurve.{u}) (Γ' : TropicalCurve.{v}) : Type (max u v) where
  /-- Underlying continuous map $\Gamma \to \Gamma'$. -/
  toFun : Γ.ExtPoint → Γ'.ExtPoint
  /-- Continuity of the underlying map. -/
  continuous_toFun : Continuous toFun
  /-- Cellular model-map witness with nonnegative integer edge/ray degrees. -/
  isMorphism_toFun : IsMorphism toFun

instance {Γ : TropicalCurve.{u}} {Γ' : TropicalCurve.{v}} :
    CoeFun (Morphism Γ Γ') (fun _ ↦ Γ.ExtPoint → Γ'.ExtPoint) :=
  ⟨Morphism.toFun⟩

/-- Identity morphism $\mathrm{id}_\Gamma : \Gamma \to \Gamma$. -/
noncomputable def Morphism.id (Γ : TropicalCurve.{u}) : Morphism Γ Γ where
  toFun := _root_.id
  continuous_toFun := continuous_id
  isMorphism_toFun := by
    refine ⟨continuous_id, ?_⟩
    obtain ⟨sub, _⟩ := Γ.exists_loopless_subdivision_containing ∅
    refine ⟨sub, sub, ?_, ?_, ?_⟩
    · intro v
      refine ⟨v, ?_⟩
      dsimp only [Function.comp_apply, _root_.id]
      rw [Subdivision.extPointEquiv_finite, Subdivision.extPointEquiv_symm_finite,
        IsometryEquiv.symm_apply_apply]
    · intro e
      refine Or.inr ⟨e, 1, zero_lt_one, by simp, Or.inl fun t _ ↦ ?_⟩
      dsimp only [Function.comp_apply, _root_.id]
      rw [Subdivision.extPointEquiv_finite, Subdivision.extPointEquiv_symm_finite,
        IsometryEquiv.symm_apply_apply, Nat.cast_one, one_mul]
    · intro r
      refine Or.inr ⟨r, 1, zero_lt_one, ?_, fun t _ ↦ ?_⟩
      · dsimp only [Function.comp_apply, _root_.id]
        rw [Subdivision.extPointEquiv_infty, Subdivision.extPointEquiv_symm_infty,
          Equiv.symm_apply_apply]
      · dsimp only [Function.comp_apply, _root_.id]
        rw [Subdivision.extPointEquiv_finite, Subdivision.extPointEquiv_symm_finite,
          IsometryEquiv.symm_apply_apply, Nat.cast_one, one_mul]

/-! ### 3. Pullback $\boldsymbol{T}$-Algebra Homomorphism -/

lemma Morphism.maps_finite_to_finite {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (p : Γ₂.graph.Point) :
    ∃ q : Γ₁.graph.Point, φ (.finite p) = .finite q := by
  obtain ⟨_, domSub, codSub, hV, hE, hR⟩ := φ.isMorphism_toFun
  let p' := domSub.pointIso.symm p
  have hp_eq : φ (.finite p) =
      codSub.extPointEquiv
        ((codSub.extPointEquiv.symm ∘ φ.toFun ∘ domSub.extPointEquiv) (.finite p')) := by
    dsimp only [p', Function.comp_apply]
    rw [codSub.extPointEquiv.apply_symm_apply, Subdivision.extPointEquiv_finite,
      domSub.pointIso.apply_symm_apply]
  rw [hp_eq]
  cases hp' : p' with
  | vertex v =>
    obtain ⟨v', hv'⟩ := hV v
    rw [hv', Subdivision.extPointEquiv_finite]; exact ⟨codSub.pointIso (.vertex v'), rfl⟩
  | edge e s =>
    rw [← domSub.model.graph.edgeMap_coe_Ioo e s]
    rcases hE e with ⟨v', hv'⟩ | ⟨e', d, _, _, hf | hb⟩
    · rw [hv' s.1 ⟨s.2.1.le, s.2.2.le⟩, Subdivision.extPointEquiv_finite]
      exact ⟨codSub.pointIso (.vertex v'), rfl⟩
    · rw [hf s.1 ⟨s.2.1.le, s.2.2.le⟩, Subdivision.extPointEquiv_finite]
      exact ⟨codSub.pointIso (codSub.model.graph.edgeMap e' _), rfl⟩
    · rw [hb s.1 ⟨s.2.1.le, s.2.2.le⟩, Subdivision.extPointEquiv_finite]
      exact ⟨codSub.pointIso (codSub.model.graph.edgeMap e' _), rfl⟩
  | ray r s =>
    rw [← domSub.model.graph.rayMap_coe_Ioi r s]
    rcases hR r with ⟨v', _, hv'⟩ | ⟨r', d, _, _, hr⟩
    · rw [hv' s.1 s.2.le, Subdivision.extPointEquiv_finite]
      exact ⟨codSub.pointIso (.vertex v'), rfl⟩
    · rw [hr s.1 s.2.le, Subdivision.extPointEquiv_finite]
      exact ⟨codSub.pointIso (codSub.model.graph.rayMap r' _), rfl⟩

/-- Finite-locus restriction
$\varphi|_{\Gamma_2 \setminus \Gamma_{2\infty}} :
\Gamma_2 \setminus \Gamma_{2\infty} \to \Gamma_1 \setminus \Gamma_{1\infty}$ of a morphism. -/
noncomputable def Morphism.finiteMap {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (p : Γ₂.graph.Point) : Γ₁.graph.Point :=
  Classical.choose (φ.maps_finite_to_finite p)

@[simp] lemma Morphism.apply_finite {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (p : Γ₂.graph.Point) :
    φ (.finite p) = .finite (φ.finiteMap p) :=
  Classical.choose_spec (φ.maps_finite_to_finite p)

lemma Morphism.isPiecewiseIntegralAffine_comp {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) {F : Γ₁.graph.Point → ℝ}
    (hF : Γ₁.graph.IsPiecewiseIntegralAffine F) :
    Γ₂.graph.IsPiecewiseIntegralAffine (F ∘ φ.finiteMap) := by
  obtain ⟨_, domSub, codSub, _, hE, hR⟩ := φ.isMorphism_toFun
  have hF_cod : codSub.model.graph.IsPiecewiseIntegralAffine (F ∘ codSub.pointIso) :=
    isPiecewiseIntegralAffine_comp_isometryEquiv codSub.pointIso
      (fun r ↦ let ⟨R₀, R₁, hR₀, hR₁, htail⟩ := codSub.rayTail_compat r
        ⟨codSub.rayEquiv r, R₀, R₁, hR₀, hR₁, htail⟩) hF
  let ψ_fin : domSub.model.graph.Point → codSub.model.graph.Point :=
    fun p' ↦ codSub.pointIso.symm (φ.finiteMap (domSub.pointIso p'))
  have hψ_eq : ∀ p' : domSub.model.graph.Point,
      (codSub.extPointEquiv.symm ∘ φ.toFun ∘ domSub.extPointEquiv) (.finite p') =
        .finite (ψ_fin p') := fun p' ↦ by
    dsimp only [Function.comp_apply, ψ_fin]
    rw [Subdivision.extPointEquiv_finite, φ.apply_finite, Subdivision.extPointEquiv_symm_finite]
  have hPA_E : ∀ e : domSub.model.BEdge,
      IsPiecewiseAffineOnIcc 0 (domSub.model.graph.edgeLen e)
        (fun t ↦ ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.edgeMap e t)) := by
    intro e
    rcases hE e with ⟨v', hv'⟩ | ⟨e', d, hd, hlen, hf | hb⟩
    · refine (isPiecewiseAffineOnIcc_const 0 (domSub.model.graph.edgeLen e)
        (F (codSub.pointIso (.vertex v')))).congr fun t ht ↦ ?_
      have h1 := hv' t ht; rw [hψ_eq] at h1
      dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      obtain ⟨hcont', S', hS'sub, hS'⟩ := hF_cod.1.1 e'
      have hmap : ∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
          (d : ℝ) * t ∈ Set.Icc 0 (codSub.model.graph.edgeLen e') := fun t ht ↦
        ⟨mul_nonneg hd_pos.le ht.1, by rw [← hlen]; exact mul_le_mul_of_nonneg_left ht.2 hd_pos.le⟩
      have hcongr : ∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
          ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.edgeMap e t) =
            (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e' ((d : ℝ) * t)) := by
        intro t ht; have h1 := hf t ht; rw [hψ_eq] at h1
        dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
      refine IsPiecewiseAffineOnIcc.congr ?_ hcongr
      refine ⟨hcont'.comp (continuous_const.mul continuous_id).continuousOn hmap,
        S'.image (fun y ↦ y / (d : ℝ)), ?_, ?_⟩
      · rintro _ hmem; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mpr hmem)
        have hy' := hS'sub (Finset.mem_coe.mpr hy)
        exact ⟨div_pos hy'.1 hd_pos, (div_lt_iff₀' hd_pos).mpr (hlen ▸ hy'.2)⟩
      · intro u v hu0 huv hvL hdisj
        obtain ⟨m, c, hmc⟩ := hS' ((d : ℝ) * u) ((d : ℝ) * v)
          (mul_nonneg hd_pos.le hu0) (mul_lt_mul_of_pos_left huv hd_pos)
          (by rw [← hlen]; exact mul_le_mul_of_nonneg_left hvL hd_pos.le)
          (by
            rw [Set.disjoint_left]; intro y hyS hyoo
            exact Set.disjoint_left.mp hdisj
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyS))
              ⟨(lt_div_iff₀' hd_pos).mpr hyoo.1, (div_lt_iff₀' hd_pos).mpr hyoo.2⟩)
        refine ⟨m * (d : ℝ), c, fun t ht ↦ ?_⟩
        rw [hmc ((d : ℝ) * t) ⟨mul_le_mul_of_nonneg_left ht.1 hd_pos.le,
          mul_le_mul_of_nonneg_left ht.2 hd_pos.le⟩]; ring
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      obtain ⟨hcont', S', hS'sub, hS'⟩ := hF_cod.1.1 e'
      have hmap : ∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
          codSub.model.graph.edgeLen e' - (d : ℝ) * t ∈ Set.Icc 0 (codSub.model.graph.edgeLen e') :=
        fun t ht ↦ ⟨by rw [← hlen]; nlinarith [ht.2, hd_pos], by nlinarith [ht.1, hd_pos]⟩
      have hcongr : ∀ t ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
          ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.edgeMap e t) =
            (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e'
              (codSub.model.graph.edgeLen e' - (d : ℝ) * t)) := by
        intro t ht; have h1 := hb t ht; rw [hψ_eq] at h1
        dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
      refine IsPiecewiseAffineOnIcc.congr ?_ hcongr
      refine ⟨hcont'.comp
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hmap,
        S'.image (fun y ↦ (codSub.model.graph.edgeLen e' - y) / (d : ℝ)), ?_, ?_⟩
      · rintro _ hmem; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mpr hmem)
        have hy' := hS'sub (Finset.mem_coe.mp hy)
        refine ⟨div_pos (sub_pos.mpr hy'.2) hd_pos, ?_⟩
        rw [div_lt_iff₀' hd_pos, hlen]; linarith [hy'.1]
      · intro u v hu0 huv hvL hdisj
        obtain ⟨m, c, hmc⟩ := hS' (codSub.model.graph.edgeLen e' - (d : ℝ) * v)
          (codSub.model.graph.edgeLen e' - (d : ℝ) * u)
          (by rw [← hlen]; nlinarith [hvL, hd_pos])
          (by nlinarith [huv, hd_pos]) (by nlinarith [hu0, hd_pos])
          (by
            rw [Set.disjoint_left]; intro y hyS hyoo
            refine Set.disjoint_left.mp hdisj
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyS)) ⟨?_, ?_⟩
            · rw [lt_div_iff₀' hd_pos]; linarith [hyoo.2]
            · rw [div_lt_iff₀' hd_pos]; linarith [hyoo.1])
        refine ⟨-m * (d : ℝ), m * codSub.model.graph.edgeLen e' + c, fun t ht ↦ ?_⟩
        rw [hmc (codSub.model.graph.edgeLen e' - (d : ℝ) * t)
          ⟨by rw [← hlen]; nlinarith [ht.2, hd_pos], by nlinarith [ht.1, hd_pos]⟩]; ring
  have hPA_R : ∀ r : domSub.model.Ray,
      IsPiecewiseAffineOnIci
        (fun t ↦ ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.rayMap r t)) := by
    intro r
    rcases hR r with ⟨v', _, hr'⟩ | ⟨r', d, hd, _, hr'⟩
    · refine (isPiecewiseAffineOnIci_const (F (codSub.pointIso (.vertex v')))).congr fun t ht ↦ ?_
      have h1 := hr' t ht; rw [hψ_eq] at h1
      dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      obtain ⟨R', hR', hIcc', m, c, htail'⟩ := hF_cod.1.2 r'
      let R₀ := R' / (d : ℝ)
      have hR₀ : 0 ≤ R₀ := div_nonneg hR' hd_pos.le
      have hcongr : ∀ t ≥ 0, ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.rayMap r t) =
          (F ∘ codSub.pointIso) (codSub.model.graph.rayMap r' ((d : ℝ) * t)) := by
        intro t ht; have h1 := hr' t ht; rw [hψ_eq] at h1
        dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
      obtain ⟨hcont', S', hS'sub, hS'⟩ := hIcc'
      have hIcc0 : IsPiecewiseAffineOnIcc 0 R₀
          (fun t ↦ (F ∘ codSub.pointIso) (codSub.model.graph.rayMap r' ((d : ℝ) * t))) := by
        refine ⟨hcont'.comp (continuous_const.mul continuous_id).continuousOn (fun t ht ↦
            ⟨mul_nonneg hd_pos.le ht.1, (le_div_iff₀' hd_pos).mp ht.2⟩),
          S'.image (fun y ↦ y / (d : ℝ)), ?_, ?_⟩
        · rintro _ hmem; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mpr hmem)
          have hy' := hS'sub (Finset.mem_coe.mpr hy)
          exact ⟨div_pos hy'.1 hd_pos, (div_lt_div_iff_of_pos_right hd_pos).mpr hy'.2⟩
        · intro u v hu0 huv hvR hdisj
          obtain ⟨m', c', hmc⟩ := hS' ((d : ℝ) * u) ((d : ℝ) * v)
            (mul_nonneg hd_pos.le hu0) (mul_lt_mul_of_pos_left huv hd_pos)
            ((le_div_iff₀' hd_pos).mp hvR)
            (by
              rw [Set.disjoint_left]; intro y hyS hyoo
              exact Set.disjoint_left.mp hdisj
                (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyS))
                ⟨(lt_div_iff₀' hd_pos).mpr hyoo.1, (div_lt_iff₀' hd_pos).mpr hyoo.2⟩)
          refine ⟨m' * (d : ℝ), c', fun t ht ↦ ?_⟩
          rw [hmc ((d : ℝ) * t) ⟨mul_le_mul_of_nonneg_left ht.1 hd_pos.le,
            mul_le_mul_of_nonneg_left ht.2 hd_pos.le⟩]; ring
      refine IsPiecewiseAffineOnIci.congr ?_ hcongr
      refine ⟨R₀, hR₀, hIcc0, m * (d : ℝ), c, fun t ht ↦ ?_⟩
      rw [htail' ((d : ℝ) * t) ((div_le_iff₀' hd_pos).mp ht)]; ring
  have hF_dom : domSub.model.graph.IsPiecewiseIntegralAffine ((F ∘ codSub.pointIso) ∘ ψ_fin) := by
    refine ⟨⟨hPA_E, hPA_R⟩, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
    · rcases hE e with ⟨v', hv'⟩ | ⟨e', d, hd, hlen, hf | hb⟩
      · refine ⟨0, ?_⟩
        have hcongr : ∀ s ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
            ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.edgeMap e s) =
              F (codSub.pointIso (.vertex v')) := fun s hs ↦ by
          have h1 := hv' s hs; rw [hψ_eq] at h1
          dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
        rw [rightSlopeOnIcc_congr (isPiecewiseAffineOnIcc_const _ _ _) hcongr ht.1 ht.2,
          rightSlopeOnIcc_const _ ht.1 ht.2, Int.cast_zero]
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hcongr : ∀ s ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
            ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.edgeMap e s) =
              (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e' ((d : ℝ) * s)) := fun s hs ↦ by
          have h1 := hf s hs; rw [hψ_eq] at h1
          dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
        have hdt : (d : ℝ) * t ∈ Set.Ico 0 (codSub.model.graph.edgeLen e') :=
          ⟨mul_nonneg hd_pos.le ht.1, by rw [← hlen]; exact mul_lt_mul_of_pos_left ht.2 hd_pos⟩
        obtain ⟨k, hk⟩ := hF_cod.2.1 e' ((d : ℝ) * t) hdt
        refine ⟨(d : ℤ) * k, ?_⟩
        rw [rightSlopeOnIcc_congr ((hPA_E e).congr fun s hs ↦ (hcongr s hs).symm) hcongr ht.1 ht.2]
        obtain ⟨ε, hε, hspec⟩ := (hF_cod.1.1 e').exists_right_affine hdt.1 hdt.2
        let δ := min (domSub.model.graph.edgeLen e - t) (ε / (d : ℝ))
        have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) (div_pos hε hd_pos)
        have hslope : rightSlopeOnIcc 0 (domSub.model.graph.edgeLen e)
            (fun s ↦ (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e' ((d : ℝ) * s))) t =
            (d : ℝ) * rightSlopeOnIcc 0 (codSub.model.graph.edgeLen e')
              (fun u ↦ (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e' u)) ((d : ℝ) * t) := by
          refine rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ fun s hs ↦ ?_
          have hs_le : s ≤ domSub.model.graph.edgeLen e := hs.2.trans (min_le_left _ _)
          have hds_le : (d : ℝ) * s ≤ (d : ℝ) * t + ε := by
            have h1 := hs.2.trans (min_le_right _ _)
            have h2 := min_le_right (domSub.model.graph.edgeLen e - t) (ε / (d : ℝ))
            have h3 : (d : ℝ) * (s - t) ≤ ε := (le_div_iff₀' hd_pos).mp (by linarith)
            linarith
          have hs1 : (d : ℝ) * s ∈ Set.Icc ((d : ℝ) * t)
              (min (codSub.model.graph.edgeLen e') ((d : ℝ) * t + ε)) :=
            ⟨mul_le_mul_of_nonneg_left hs.1 hd_pos.le,
             le_min (by rw [← hlen]; exact mul_le_mul_of_nonneg_left hs_le hd_pos.le) hds_le⟩
          rw [hspec ((d : ℝ) * s) hs1]; ring
        rw [hslope, ← hk]; push_cast; ring
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hcongr : ∀ s ∈ Set.Icc 0 (domSub.model.graph.edgeLen e),
            ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.edgeMap e s) =
              (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e'
                (codSub.model.graph.edgeLen e' - (d : ℝ) * s)) := fun s hs ↦ by
          have h1 := hb s hs; rw [hψ_eq] at h1
          dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
        have hdt : codSub.model.graph.edgeLen e' - (d : ℝ) * t ∈
            Set.Ioc 0 (codSub.model.graph.edgeLen e') :=
          ⟨by rw [← hlen]; nlinarith [ht.2, hd_pos], by nlinarith [ht.1, hd_pos]⟩
        obtain ⟨k, hk⟩ := leftSlopeOnIcc_mem_int_of_rightSlope (hF_cod.1.1 e') (hF_cod.2.1 e') hdt
        refine ⟨-(d : ℤ) * k, ?_⟩
        rw [rightSlopeOnIcc_congr ((hPA_E e).congr fun s hs ↦ (hcongr s hs).symm) hcongr ht.1 ht.2]
        obtain ⟨ε, hε, hspec⟩ := (hF_cod.1.1 e').exists_left_affine hdt.1 hdt.2
        let δ := min (domSub.model.graph.edgeLen e - t) (ε / (d : ℝ))
        have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) (div_pos hε hd_pos)
        have hslope : rightSlopeOnIcc 0 (domSub.model.graph.edgeLen e)
            (fun s ↦ (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e'
              (codSub.model.graph.edgeLen e' - (d : ℝ) * s))) t =
            -(d : ℝ) * leftSlopeOnIcc 0 (codSub.model.graph.edgeLen e')
              (fun u ↦ (F ∘ codSub.pointIso) (codSub.model.graph.edgeMap e' u))
              (codSub.model.graph.edgeLen e' - (d : ℝ) * t) := by
          refine rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ fun s hs ↦ ?_
          have hs_le : s ≤ domSub.model.graph.edgeLen e := hs.2.trans (min_le_left _ _)
          have hds_ge : codSub.model.graph.edgeLen e' - (d : ℝ) * t - ε ≤
              codSub.model.graph.edgeLen e' - (d : ℝ) * s := by
            have h1 := hs.2.trans (min_le_right _ _)
            have h2 := min_le_right (domSub.model.graph.edgeLen e - t) (ε / (d : ℝ))
            have h3 : (d : ℝ) * (s - t) ≤ ε := (le_div_iff₀' hd_pos).mp (by linarith)
            linarith
          have hs1 : codSub.model.graph.edgeLen e' - (d : ℝ) * s ∈
              Set.Icc (max 0 (codSub.model.graph.edgeLen e' - (d : ℝ) * t - ε))
                (codSub.model.graph.edgeLen e' - (d : ℝ) * t) :=
            ⟨max_le (by rw [← hlen]; nlinarith [hs_le, hd_pos]) hds_ge,
             by nlinarith [hs.1, hd_pos]⟩
          rw [hspec (codSub.model.graph.edgeLen e' - (d : ℝ) * s) hs1]; ring
        rw [hslope, ← hk]; push_cast; ring
    · rcases hR r with ⟨v', _, hr'⟩ | ⟨r', d, hd, _, hr'⟩
      · refine ⟨0, ?_⟩
        let B := max 1 (t + 1)
        have htB : t < B := (by linarith : t < t + 1).trans_le (le_max_right 1 _)
        rw [rightSlopeOnIci_def]
        have hcongr : ∀ s ∈ Set.Icc 0 B,
            ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.rayMap r s) =
              F (codSub.pointIso (.vertex v')) := fun s hs ↦ by
          have h1 := hr' s hs.1; rw [hψ_eq] at h1
          dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
        rw [rightSlopeOnIcc_congr (isPiecewiseAffineOnIcc_const _ _ _) hcongr ht htB,
          rightSlopeOnIcc_const _ ht htB, Int.cast_zero]
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        obtain ⟨k, hk⟩ := hF_cod.2.2 r' ((d : ℝ) * t) (mul_nonneg hd_pos.le ht)
        refine ⟨(d : ℤ) * k, ?_⟩
        let B := max 1 (t + 1)
        have htB : t < B := (by linarith : t < t + 1).trans_le (le_max_right 1 _)
        rw [rightSlopeOnIci_def]
        have hcongr : ∀ s ∈ Set.Icc 0 B,
            ((F ∘ codSub.pointIso) ∘ ψ_fin) (domSub.model.graph.rayMap r s) =
              (F ∘ codSub.pointIso) (codSub.model.graph.rayMap r' ((d : ℝ) * s)) := fun s hs ↦ by
          have h1 := hr' s hs.1; rw [hψ_eq] at h1
          dsimp only [Function.comp_apply]; rw [ExtPoint.finite.inj h1]
        rw [rightSlopeOnIcc_congr (((hPA_R r).toIcc B).congr fun s hs ↦ (hcongr s hs).symm)
          hcongr ht htB]
        obtain ⟨ε, hε, hspec⟩ := ((hF_cod.1.2 r').toIcc ((d : ℝ) * B + 1)).exists_right_affine
          (mul_nonneg hd_pos.le ht) (by nlinarith [htB, hd_pos])
        let δ := min (B - t) (ε / (d : ℝ))
        have hδ : 0 < δ := lt_min (sub_pos.mpr htB) (div_pos hε hd_pos)
        have hslope : rightSlopeOnIcc 0 B
            (fun s ↦ (F ∘ codSub.pointIso) (codSub.model.graph.rayMap r' ((d : ℝ) * s))) t =
            (d : ℝ) * rightSlopeOnIci
              (fun u ↦ (F ∘ codSub.pointIso) (codSub.model.graph.rayMap r' u)) ((d : ℝ) * t) := by
          rw [rightSlopeOnIci_eq_Icc (B := (d : ℝ) * B + 1) (hF_cod.1.2 r')
            (mul_nonneg hd_pos.le ht) (by nlinarith [htB, hd_pos])]
          refine rightSlopeOnIcc_eq_of_affine ht htB hδ fun s hs ↦ ?_
          have hs_le : s ≤ B := hs.2.trans (min_le_left _ _)
          have hds_le : (d : ℝ) * s ≤ (d : ℝ) * t + ε := by
            have h1 := hs.2.trans (min_le_right _ _)
            have h2 := min_le_right (B - t) (ε / (d : ℝ))
            have h3 : (d : ℝ) * (s - t) ≤ ε := (le_div_iff₀' hd_pos).mp (by linarith)
            linarith
          have hs2 : (d : ℝ) * s ∈ Set.Icc ((d : ℝ) * t)
              (min ((d : ℝ) * B + 1) ((d : ℝ) * t + ε)) :=
            ⟨mul_le_mul_of_nonneg_left hs.1 hd_pos.le,
             le_min (by nlinarith [hs_le, hd_pos]) hds_le⟩
          rw [hspec ((d : ℝ) * s) hs2]; ring
        rw [hslope, ← hk]; push_cast; ring
  have hcomp_eq : F ∘ φ.finiteMap = ((F ∘ codSub.pointIso) ∘ ψ_fin) ∘ domSub.pointIso.symm := by
    ext p
    dsimp only [Function.comp_apply, ψ_fin]
    rw [IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply]
  rw [hcomp_eq]
  have hray_symm : ∀ r₁ : Γ₂.Ray, ∃ (r₂ : domSub.model.Ray) (R₁ R₂ : ℝ), 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      ∀ t ≥ 0, domSub.pointIso.symm (Γ₂.graph.rayMap r₁ (R₁ + t)) =
        domSub.model.graph.rayMap r₂ (R₂ + t) := by
    intro r₁
    obtain ⟨R₀, R₁, hR₀, hR₁, htail⟩ := domSub.rayTail_compat (domSub.rayEquiv.symm r₁)
    rw [Equiv.apply_symm_apply] at htail
    refine ⟨domSub.rayEquiv.symm r₁, R₁, R₀, hR₁, hR₀, fun t ht ↦ ?_⟩
    rw [← htail t ht, IsometryEquiv.symm_apply_apply]
  exact isPiecewiseIntegralAffine_comp_isometryEquiv domSub.pointIso.symm hray_symm hF_dom

/-- Underlying function of the pullback
$\varphi^* : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$
along a morphism $\varphi : \Gamma_2 \to \Gamma_1$. -/
noncomputable def Morphism.pullbackFun {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (f : Rat Γ₁) : Rat Γ₂ :=
  match f.toOption with
  | none => 0
  | some f' => ⟨some ⟨f'.toFun ∘ φ.finiteMap,
      φ.isPiecewiseIntegralAffine_comp f'.piecewiseIntegralAffine⟩⟩

@[simp] lemma Morphism.eval_pullbackFun {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (f : Rat Γ₁) (x : Γ₂.ExtPoint) :
    (φ.pullbackFun f).eval x = f.eval (φ x) := by
  have h := Γ₂.ext_of_finite_of_continuous (φ.pullbackFun f).continuous_eval
    (f.continuous_eval.comp φ.continuous_toFun) fun p ↦ by
      rcases f with ⟨_ | f'⟩
      · simp [Morphism.pullbackFun]
      · simp [Morphism.pullbackFun, Rat.eval_some, NonzeroRat.eval_finite]
  exact congrFun h x

/-- Pullback $\boldsymbol{T}$-algebra homomorphism
$\varphi^* : \mathrm{Rat}(\Gamma_1) \to_{\boldsymbol{T}} \mathrm{Rat}(\Gamma_2)$
induced by a morphism $\varphi : \Gamma_2 \to \Gamma_1$. -/
noncomputable def Morphism.pullback {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂ where
  toFun := φ.pullbackFun
  map_one' := Rat.ext_of_eval fun x ↦ by simp
  map_mul' f g := Rat.ext_of_finite_eval fun p ↦ by
    simp only [Morphism.eval_pullbackFun, Rat.eval_mul_finite, φ.apply_finite]
  map_zero' := rfl
  map_add' f g := Rat.ext_of_eval fun x ↦ by simp
  commutes' c := Rat.ext_of_eval fun x ↦ by
    simp only [Morphism.eval_pullbackFun]
    rcases hc : untrop c with _ | r
    · have hc0 : c = 0 := untrop_injective hc
      subst hc0; simp
    · have hcr : c = ofReal r := untrop_injective hc
      subst hcr; simp

@[simp] theorem Morphism.eval_pullback {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (f : Rat Γ₁) (x : Γ₂.ExtPoint) :
    (φ.pullback f).eval x = f.eval (φ x) :=
  φ.eval_pullbackFun f x

/-- Proposition 3.1: If $\varphi : \Gamma_2 \to \Gamma_1$ is a surjective morphism
between tropical curves, then its pullback
$\varphi^* : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$ is an injective
$\boldsymbol{T}$-algebra homomorphism. -/
theorem pullback_injective_of_surjective {Γ₂ : TropicalCurve.{u}} {Γ₁ : TropicalCurve.{v}}
    (φ : Morphism Γ₂ Γ₁) (hsurj : Function.Surjective φ) :
    Function.Injective φ.pullback := by
  intro f g hfg
  apply Rat.ext_of_eval
  intro x
  obtain ⟨x', rfl⟩ := hsurj x
  have h := congrArg (fun h : Rat Γ₂ ↦ h.eval x') hfg
  simpa using h

end TropicalCurve

end Papers.arxiv_2304_03508
