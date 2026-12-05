module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song JuAe, "Congruences on tropical
   rational function semifields and tropical curves", arXiv:2305.04204,
   https://arxiv.org/abs/2305.04204. Original paper copyright (c) 2023 Song JuAe, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04204.MainTheorem
import PaperLib.AlgebraicGeometry.Tropical.Curve.FiniteGeneration
import PaperLib.AlgebraicGeometry.Tropical.Curve.Subdivision

/-!
# Pullback Realization of Injective Semifield Homomorphisms (`arXiv:2305.04204`, Corollary 3.18)

Formalization of **Corollary 3.18** (`main.tex:712-800`) of Song JuAe, *Congruences on tropical
rational function semifields and tropical curves* (`arXiv:2305.04204`): every injective
`Trop`-algebra homomorphism `ψ : Γ₁.RatFunc →ₐ[Trop] Γ₂.RatFunc` between the rational function
semifields of two tropical curves is induced by a unique surjective morphism
`φ : Γ₂.ExtPoint → Γ₁.ExtPoint` via pullback `(ψ f).evalExt = f.evalExt ∘ φ`.

## Main declarations

* `Papers.arxiv_2305_04204.cor_3_18`: Corollary 3.18 (`main.tex:712-800`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04204

open AlgebraicGeometry.Tropical PaperLib.AlgebraicGeometry.Tropical Filter Topology

section CurvePullback

/-! ### Quotient isomorphism and evaluation bridge -/

private noncomputable def algEquivOfSurjective {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra Trop A] [Algebra Trop B] (φ : A →ₐ[Trop] B) (hsurj : Function.Surjective φ) :
    (RingCon.ker φ.toRingHom).Quotient ≃ₐ[Trop] B := by
  let E := RingCon.ker φ.toRingHom
  let f : E.Quotient →ₐ[Trop] B :=
    { toRingHom := E.lift φ.toRingHom (fun _ _ h ↦ h)
      commutes' := fun t ↦ φ.commutes t }
  refine AlgEquiv.ofBijective f ⟨?_, fun b ↦ ?_⟩
  · intro x y hxy
    have hsurjE : Function.Surjective (E.mkₐ Trop) := E.mkₐ_surjective
    obtain ⟨a₁, rfl⟩ := hsurjE x
    obtain ⟨a₂, rfl⟩ := hsurjE y
    exact Quotient.sound' hxy
  · obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨E.mkₐ Trop a, rfl⟩

private lemma algEquivOfSurjective_mkₐ {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra Trop A] [Algebra Trop B] (φ : A →ₐ[Trop] B) (hsurj : Function.Surjective φ) (a : A) :
    algEquivOfSurjective φ hsurj ((RingCon.ker φ.toRingHom).mkₐ Trop a) = φ a :=
  rfl

private lemma evalExt_finite_eq_tropToEReal {V B R : Type*} (Γ : TropicalCurve V B R)
    (h : Γ.RatFunc) (x : Γ.graph.Point) :
    h.evalExt (.finite x) = tropToEReal (TropicalCurve.RatFunc.evalFinite x h) := by
  cases h with
  | bot => simp [tropToEReal_def]
  | finite val hPIA => simp [tropToEReal_def]

/-! ### Compact cores and continuous extension along rays -/

private noncomputable def truncatedCore {V B R : Type*} (Γ : TropicalCurve V B R) (M : ℝ) :
    Set Γ.graph.Point :=
  Γ.graph.vertexSet ∪ Γ.graph.compactCore ∪ ⋃ r : R, Γ.graph.rayMap r '' Set.Icc 0 M

private lemma isCompact_truncatedCore {V B R : Type*} (Γ : TropicalCurve V B R) (M : ℝ) :
    IsCompact (truncatedCore Γ M) := by
  have := Γ.finiteV
  have := Γ.finiteBEdge
  have := Γ.finiteRay
  exact ((Set.finite_range MetricGraph.Point.vertex).isCompact.union
    Γ.graph.isCompact_compactCore).union
    (isCompact_iUnion fun r ↦ isCompact_Icc.image (Γ.graph.continuous_rayMap r))

private lemma notMem_truncatedCore_imp {V B R : Type*} (Γ : TropicalCurve V B R) {M : ℝ}
    {x : Γ.graph.Point} (hx : x ∉ truncatedCore Γ M) :
    ∃ (r : R) (s : Set.Ioi (0 : ℝ)), M < s.1 ∧ x = .ray r s := by
  cases x with
  | vertex v => exact (hx (Or.inl (Or.inl ⟨v, rfl⟩))).elim
  | edge e u =>
    exact (hx (Or.inl (Or.inr ((Γ.graph.mem_compactCore_iff).mpr
      ⟨e, Γ.graph.openEdgeSet_subset_closedEdgeSet e ⟨u, rfl⟩⟩)))).elim
  | ray r s =>
    refine ⟨r, s, ?_, rfl⟩
    by_contra hle
    push Not at hle
    exact hx (Or.inr (Set.mem_iUnion.mpr ⟨r, s.1, ⟨s.2.le, hle⟩, Γ.graph.rayMap_coe_Ioi r s⟩))

private lemma subset_openRaySet_of_isPreconnected {V B R : Type*} (Γ : TropicalCurve V B R)
    {S : Set Γ.graph.Point} (hS_conn : IsPreconnected S) (hS_ne : S.Nonempty)
    (hS_cov : S ⊆ ⋃ r : R, Γ.graph.openRaySet r) :
    ∃ r₀ : R, S ⊆ Γ.graph.openRaySet r₀ := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp (hS_cov hx₀)
  refine ⟨r₀, fun x hx ↦ ?_⟩
  let W : Set Γ.graph.Point := ⋃ (r : R) (_ : r ≠ r₀), Γ.graph.openRaySet r
  have hsub : S ⊆ Γ.graph.openRaySet r₀ ∪ W := fun y hy ↦ by
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hS_cov hy)
    by_cases hrr₀ : r = r₀
    · exact Or.inl (hrr₀ ▸ hr)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨r, hrr₀, hr⟩)
  refine (hsub hx).resolve_right fun hxW ↦ ?_
  have hW_open : IsOpen W :=
    isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ Γ.graph.isOpen_openRaySet r
  obtain ⟨z, -, hzU, hzW⟩ := hS_conn (Γ.graph.openRaySet r₀) W
    (Γ.graph.isOpen_openRaySet r₀) hW_open hsub ⟨x₀, hx₀, hr₀⟩ ⟨x, hx, hxW⟩
  obtain ⟨r, hrr₀, hzr⟩ := Set.mem_iUnion₂.mp hzW
  rcases hzU with ⟨_, rfl⟩
  rcases hzr with ⟨_, hEq⟩
  cases hEq
  exact hrr₀ rfl

private lemma exists_ray_limit {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    {Γ₁ : TropicalCurve V₁ B₁ R₁} {Γ₂ : TropicalCurve V₂ B₂ R₂} {n : ℕ}
    {φ₀ : Γ₂.graph.Point → Γ₁.graph.Point} (hφ₀_cont : Continuous φ₀)
    {θ₁ : Γ₁.graph.Point → Fin n → ℝ} (hθ₁_cont : Continuous θ₁) (hθ₁_inj : Function.Injective θ₁)
    (hcomp : ∀ i : Fin n, Γ₂.graph.IsPiecewiseIntegralAffine (fun y ↦ θ₁ (φ₀ y) i)) (r : R₂) :
    ∃ q : Γ₁.ExtPoint,
      Tendsto (fun t : ℝ ↦ TropicalCurve.ExtPoint.finite (φ₀ (Γ₂.graph.rayMap r t))) atTop (𝓝 q) ∧
      ∀ x : Γ₁.graph.Point, q = .finite x → x ∈ Set.range φ₀ := by
  have haff : ∀ i : Fin n, ∃ (R : ℝ) (m c : ℝ),
      0 ≤ R ∧ ∀ t ≥ R, θ₁ (φ₀ (Γ₂.graph.rayMap r t)) i = m * t + c := fun i ↦ by
    obtain ⟨R, hR, -, m, c, htail⟩ := (hcomp i).isPiecewiseAffine.2 r
    exact ⟨R, m, c, hR, htail⟩
  choose R m c hR_nn htail using haff
  have hR₀_ex : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ i : Fin n, R i ≤ R₀ := by
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · exact ⟨max 0 (Finset.univ.sup' hne R), le_max_left _ _,
        fun i ↦ (Finset.le_sup' R (Finset.mem_univ i)).trans (le_max_right _ _)⟩
    · exact ⟨0, le_rfl, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ hne⟩
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := hR₀_ex
  by_cases hm0 : ∀ i : Fin n, m i = 0
  · refine ⟨.finite (φ₀ (Γ₂.graph.rayMap r R₀)), ?_, fun x hx ↦ ?_⟩
    · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R₀, fun t ht ↦ ?_⟩)
      congr 1
      apply hθ₁_inj
      funext i
      rw [htail i t ((hR₀ i).trans ht), htail i R₀ (hR₀ i), hm0 i]
      ring
    · cases hx
      exact ⟨Γ₂.graph.rayMap r R₀, rfl⟩
  · push Not at hm0
    obtain ⟨i₀, hi₀⟩ := hm0
    have hm_pos : 0 < |m i₀| := abs_pos.mpr hi₀
    have havoid : ∀ M : ℝ, ∃ T ≥ R₀,
        ∀ t ≥ T, φ₀ (Γ₂.graph.rayMap r t) ∉ truncatedCore Γ₁ M := fun M ↦ by
      have hImg_cpt : IsCompact ((fun x ↦ θ₁ x i₀) '' truncatedCore Γ₁ M) :=
        (isCompact_truncatedCore Γ₁ M).image ((continuous_apply i₀).comp hθ₁_cont)
      obtain ⟨B, hB⟩ := hImg_cpt.isBounded.subset_closedBall (0 : ℝ)
      let T : ℝ := max R₀ ((B + |c i₀| + 1) / |m i₀|)
      refine ⟨T, le_max_left _ _, fun t ht hmem ↦ ?_⟩
      have hR₀t : R₀ ≤ t := (le_max_left _ _).trans ht
      have ht0 : 0 ≤ t := hR₀_nn.trans hR₀t
      have ht_bound : (B + |c i₀| + 1) / |m i₀| ≤ t := (le_max_right _ _).trans ht
      have hmul : B + |c i₀| + 1 ≤ |m i₀| * t := by
        have := (div_le_iff₀ hm_pos).mp ht_bound
        linarith
      have htri : |m i₀| * t - |c i₀| ≤ |m i₀ * t + c i₀| := by
        have h1 : |m i₀ * t| ≤ |m i₀ * t + c i₀| + |-c i₀| := by
          simpa [add_assoc] using abs_add_le (m i₀ * t + c i₀) (-c i₀)
        rw [abs_mul, abs_of_nonneg ht0, abs_neg] at h1
        linarith
      have hleB : |θ₁ (φ₀ (Γ₂.graph.rayMap r t)) i₀| ≤ B := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hB ⟨_, hmem, rfl⟩
      rw [htail i₀ t ((hR₀ i₀).trans hR₀t)] at hleB
      linarith
    obtain ⟨T₁, -, hT₁⟩ := havoid 1
    let S : Set Γ₁.graph.Point := (fun t ↦ φ₀ (Γ₂.graph.rayMap r t)) '' Set.Ici T₁
    have hS_conn : IsPreconnected S :=
      isPreconnected_Ici.image _ (hφ₀_cont.comp (Γ₂.graph.continuous_rayMap r)).continuousOn
    have hS_ne : S.Nonempty := ⟨φ₀ (Γ₂.graph.rayMap r T₁), T₁, le_rfl, rfl⟩
    have hS_cov : S ⊆ ⋃ r' : R₁, Γ₁.graph.openRaySet r' := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r', s, -, hs⟩ := notMem_truncatedCore_imp Γ₁ (hT₁ t ht)
      exact Set.mem_iUnion.mpr ⟨r', s, hs.symm⟩
    obtain ⟨r', hr'⟩ := subset_openRaySet_of_isPreconnected Γ₁ hS_conn hS_ne hS_cov
    refine ⟨.infty r', ?_, fun _ hx ↦ by cases hx⟩
    rw [tendsto_nhds]
    intro U hU hr'U
    obtain ⟨M, -, hM_tail⟩ := ((Γ₁.isOpen_extPoint_iff U).mp hU).2 r' hr'U
    obtain ⟨T₂, -, hT₂⟩ := havoid M
    refine Filter.eventually_atTop.mpr ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
    have ht₂ : T₂ ≤ t := (le_max_right _ _).trans ht
    have hmem_ray : φ₀ (Γ₂.graph.rayMap r t) ∈ Γ₁.graph.openRaySet r' := hr' ⟨t, ht₁, rfl⟩
    obtain ⟨s, hs⟩ := (Γ₁.graph.mem_openRaySet_iff r').mp hmem_ray
    obtain ⟨r'', s'', hs''_gt, hs''_eq⟩ := notMem_truncatedCore_imp Γ₁ (hT₂ t ht₂)
    have hEq : MetricGraph.Point.ray r' s = MetricGraph.Point.ray r'' s'' := hs.trans hs''_eq
    cases hEq
    dsimp only
    rw [← hs, ← Γ₁.graph.rayMap_coe_Ioi r' s]
    exact hM_tail s.1 hs''_gt

private lemma continuous_ext_of_ray_limits {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    {Γ₁ : TropicalCurve V₁ B₁ R₁} {Γ₂ : TropicalCurve V₂ B₂ R₂}
    {φ₀ : Γ₂.graph.Point → Γ₁.graph.Point} (hφ₀_cont : Continuous φ₀)
    {q : R₂ → Γ₁.ExtPoint}
    (hq : ∀ r : R₂,
      Tendsto (fun t : ℝ ↦ TropicalCurve.ExtPoint.finite (φ₀ (Γ₂.graph.rayMap r t))) atTop
        (𝓝 (q r))) :
    Continuous (fun p : Γ₂.ExtPoint ↦
      match p with
      | .finite y => TropicalCurve.ExtPoint.finite (φ₀ y)
      | .infty r => q r) := by
  rw [continuous_def]
  intro U hU
  rw [Γ₂.isOpen_extPoint_iff]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have hpre : TropicalCurve.ExtPoint.finite ⁻¹'
        ((fun p : Γ₂.ExtPoint ↦
          match p with
          | .finite y => TropicalCurve.ExtPoint.finite (φ₀ y)
          | .infty r => q r) ⁻¹' U) =
        φ₀ ⁻¹' (TropicalCurve.ExtPoint.finite ⁻¹' U) := rfl
    rw [hpre]
    exact hφ₀_cont.isOpen_preimage _ ((Γ₁.isOpen_extPoint_iff U).mp hU).1
  · have hev := (tendsto_nhds.mp (hq r)) U hU hr
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
    exact ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left 1 R),
      fun t ht ↦ hR t ((le_max_right 1 R).trans ht.le)⟩

/-! ### Corollary 3.18 (`main.tex:712-800`) -/

/-- Corollary 3.18 (`main.tex:712-800`): Every injective `Trop`-algebra homomorphism
`ψ : Γ₁.RatFunc →ₐ[Trop] Γ₂.RatFunc` between rational function semifields of tropical curves
is induced by a unique surjective morphism `φ : Γ₂.ExtPoint → Γ₁.ExtPoint` via pullback. -/
theorem cor_3_18 {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    (Γ₁ : AlgebraicGeometry.Tropical.TropicalCurve V₁ B₁ R₁)
    (Γ₂ : AlgebraicGeometry.Tropical.TropicalCurve V₂ B₂ R₂)
    (ψ : Γ₁.RatFunc →ₐ[Trop] Γ₂.RatFunc) (hψ : Function.Injective ψ) :
    ∃! φ : Γ₂.ExtPoint → Γ₁.ExtPoint,
      AlgebraicGeometry.Tropical.TropicalCurve.IsMorphism φ ∧
      Function.Surjective φ ∧
      ∀ f : Γ₁.RatFunc, (ψ f).evalExt = f.evalExt ∘ φ := by
  -- Step 1: Choose finite generating families for `Γ₁.RatFunc` and `Γ₂.RatFunc`.
  obtain ⟨n, f, hf, ψ₁', hψ₁'X, hψ₁'_surj⟩ := TropicalCurve.RatFunc.exists_finite_generators Γ₁
  obtain ⟨m, g, hg, ψ₂', hψ₂'X, hψ₂'_surj⟩ := TropicalCurve.RatFunc.exists_finite_generators Γ₂
  let ψ₁ : TropRatFunc n →ₐ[Trop] Γ₁.RatFunc := curveEvalHom Γ₁ f hf
  let ψ₂ : TropRatFunc m →ₐ[Trop] Γ₂.RatFunc := curveEvalHom Γ₂ g hg
  have hψ₁_surj : Function.Surjective ψ₁ := by
    have hEq : ψ₁' = ψ₁ := curveEvalHom_unique Γ₁ f hf hψ₁'X
    exact hEq ▸ hψ₁'_surj
  have hψ₂_surj : Function.Surjective ψ₂ := by
    have hEq : ψ₂' = ψ₂ := curveEvalHom_unique Γ₂ g hg hψ₂'X
    exact hEq ▸ hψ₂'_surj
  -- Step 2: Set up kernel congruences, varieties, coordinate maps, and induced quotient morphism.
  let E : RingCon (TropRatFunc n) := RingCon.ker ψ₁.toRingHom
  let F : RingCon (TropRatFunc m) := RingCon.ker ψ₂.toRingHom
  let θ₁ : Γ₁.graph.Point → Fin n → ℝ := curveCoordMap Γ₁ f
  let θ₂ : Γ₂.graph.Point → Fin m → ℝ := curveCoordMap Γ₂ g
  have hθ₁_sub : Set.range θ₁ ⊆ congruenceVariety E := prop_3_12_part2 Γ₁ f hf
  have hθ₁_cont : Continuous θ₁ := prop_3_12_part3 Γ₁ f hf
  obtain ⟨hV₁_sub, hθ₁_inj, hθ₁_iso, hθ₁_closed, hθ₁_ce⟩ := prop_3_12_part5 Γ₁ f hf hψ₁_surj
  have hθ₂_sub : Set.range θ₂ ⊆ congruenceVariety F := prop_3_12_part2 Γ₂ g hg
  have hθ₂_cont : Continuous θ₂ := prop_3_12_part3 Γ₂ g hg
  have hF_eq : F = vanishingCon (congruenceVariety F) := prop_3_12_part4 Γ₂ g hg
  obtain ⟨hV₂_sub, -, -, -, -⟩ := prop_3_12_part5 Γ₂ g hg hψ₂_surj
  let e₁ : E.Quotient ≃ₐ[Trop] Γ₁.RatFunc := algEquivOfSurjective ψ₁ hψ₁_surj
  let e₂ : F.Quotient ≃ₐ[Trop] Γ₂.RatFunc := algEquivOfSurjective ψ₂ hψ₂_surj
  let ψbar : E.Quotient →ₐ[Trop] F.Quotient := e₂.symm.toAlgHom.comp (ψ.comp e₁.toAlgHom)
  have hψbar_inj : Function.Injective ψbar := e₂.symm.injective.comp (hψ.comp e₁.injective)
  -- Step 3: Build the finite-part map `φ₀ : Γ₂.graph.Point → Γ₁.graph.Point`.
  let liftV₂ : Γ₂.graph.Point → congruenceVariety F := fun y ↦ ⟨θ₂ y, hθ₂_sub ⟨y, rfl⟩⟩
  have hφ₀_ex : ∀ y : Γ₂.graph.Point, ∃ x : Γ₁.graph.Point, θ₁ x = inducedMap ψbar (liftV₂ y) :=
    fun y ↦ hV₁_sub (theorem_3_15_part2 ψbar (liftV₂ y))
  choose φ₀ hθ₁φ₀ using hφ₀_ex
  have hφ₀_cont : Continuous φ₀ := by
    rw [hθ₁_ce.isEmbedding.isInducing.continuous_iff]
    have heq : θ₁ ∘ φ₀ = fun y ↦ inducedMap ψbar (liftV₂ y) := funext hθ₁φ₀
    rw [heq]
    exact (theorem_3_15_part3 ψbar).comp (hθ₂_cont.subtype_mk fun y ↦ hθ₂_sub ⟨y, rfl⟩)
  have hevalFinite : ∀ (h : Γ₁.RatFunc) (y : Γ₂.graph.Point),
      TropicalCurve.RatFunc.evalFinite y (ψ h) = TropicalCurve.RatFunc.evalFinite (φ₀ y) h := by
    intro h y
    obtain ⟨p, rfl⟩ := hψ₁_surj h
    obtain ⟨q, hq⟩ := hψ₂_surj (ψ (ψ₁ p))
    have hψbar_p : ψbar (E.mkₐ Trop p) = F.mkₐ Trop q := by
      apply e₂.injective
      change e₂ (e₂.symm (ψ (e₁ (E.mkₐ Trop p)))) = e₂ (F.mkₐ Trop q)
      rw [e₂.apply_symm_apply, algEquivOfSurjective_mkₐ, algEquivOfSurjective_mkₐ, hq]
    have hq_mk : Tropical.RatFunc.quotientEvalReal (liftV₂ y).2 (F.mkₐ Trop q) =
        Tropical.RatFunc.evalReal (θ₂ y) q :=
      Tropical.RatFunc.quotientEvalReal_mk (liftV₂ y).2 q
    rw [← hq, prop_3_12_part1 Γ₂ g hg q y, ← hq_mk, ← hψbar_p,
      theorem_3_15_part1 ψbar p (liftV₂ y), ← hθ₁φ₀ y, ← prop_3_12_part1 Γ₁ f hf p (φ₀ y)]
  have hcomp : ∀ i : Fin n, Γ₂.graph.IsPiecewiseIntegralAffine (fun y ↦ θ₁ (φ₀ y) i) := by
    intro i
    have hne : ψ (f i) ≠ 0 := fun h0 ↦ hf i (hψ (h0.trans (map_zero ψ).symm))
    cases hψfi : ψ (f i) with
    | bot => exact absurd (hψfi.trans TropicalCurve.RatFunc.zero_eq_bot.symm) hne
    | finite val hPIA =>
      have hfun : (fun y ↦ θ₁ (φ₀ y) i) = val := funext fun y ↦ by
        dsimp only [θ₁]
        rw [curveCoordMap_apply, ← hevalFinite (f i) y, hψfi]
        simp
      rwa [hfun]
  -- Step 4: Extend `φ₀` continuously to `φ : Γ₂.ExtPoint → Γ₁.ExtPoint`.
  have hlim : ∀ r : R₂, ∃ q : Γ₁.ExtPoint,
      Tendsto (fun t : ℝ ↦ TropicalCurve.ExtPoint.finite (φ₀ (Γ₂.graph.rayMap r t))) atTop (𝓝 q) ∧
      ∀ x : Γ₁.graph.Point, q = .finite x → x ∈ Set.range φ₀ :=
    fun r ↦ exists_ray_limit hφ₀_cont hθ₁_cont hθ₁_inj hcomp r
  choose q hq_tend hq_fin using hlim
  let φ : Γ₂.ExtPoint → Γ₁.ExtPoint
    | .finite y => .finite (φ₀ y)
    | .infty r => q r
  have hφ_cont : Continuous φ := continuous_ext_of_ray_limits hφ₀_cont hq_tend
  -- Step 5: Prove `Set.range (inducedMap ψbar)` is closed, deduce surjectivity of `φ₀` and `φ`.
  have hrange_eq :
      Set.range (inducedMap ψbar) = Set.range (fun y : Γ₂.graph.Point ↦ θ₁ (φ₀ y)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨y, hy⟩ := hV₂_sub w.2
      have hw : w = liftV₂ y := Subtype.ext hy.symm
      exact ⟨y, by dsimp only; rw [hθ₁φ₀ y, ← hw]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨liftV₂ y, (hθ₁φ₀ y).symm⟩
  have hrange_closed : IsClosed (Set.range (inducedMap ψbar)) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hzV₁ : z ∈ Set.range θ₁ := by
      have hsub : Set.range (inducedMap ψbar) ⊆ Set.range θ₁ :=
        (range_inducedMap_subset ψbar).trans hV₁_sub
      exact hθ₁_closed.closure_subset_iff.mpr hsub hz
    obtain ⟨x, rfl⟩ := hzV₁
    obtain ⟨u, hu, hu_tend⟩ := mem_closure_iff_seq_limit.mp hz
    have hu' : ∀ k, ∃ y : Γ₂.graph.Point, θ₁ (φ₀ y) = u k := fun k ↦ by
      have h := hu k
      rwa [hrange_eq] at h
    choose y hy using hu'
    have hθy_tend : Tendsto (fun k ↦ θ₁ (φ₀ (y k))) atTop (𝓝 (θ₁ x)) := by
      simpa only [hy] using hu_tend
    have hφ₀y_tend : Tendsto (fun k ↦ φ₀ (y k)) atTop (𝓝 x) :=
      hθ₁_ce.isEmbedding.isInducing.tendsto_nhds_iff.mpr hθy_tend
    have hφy_tend : Tendsto (fun k ↦ φ (.finite (y k))) atTop (𝓝 (.finite x)) :=
      Γ₁.continuous_extPoint_finite.continuousAt.tendsto.comp hφ₀y_tend
    let seq : ℕ → Γ₂.ExtPoint := fun k ↦ .finite (y k)
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_clusterPt (f := Filter.map seq atTop) (by simp)
    let L : Filter ℕ := atTop ⊓ Filter.comap seq (𝓝 p)
    have hLne : L.NeBot := by
      rw [← Filter.map_neBot_iff seq, show L = atTop ⊓ Filter.comap seq (𝓝 p) from rfl,
        Filter.push_pull, inf_comm]
      exact hp
    have hLseq : Tendsto seq L (𝓝 p) := tendsto_comap.mono_left inf_le_right
    have hLφ₁ : Tendsto (fun k ↦ φ (seq k)) L (𝓝 (φ p)) := hφ_cont.continuousAt.tendsto.comp hLseq
    have hLφ₂ : Tendsto (fun k ↦ φ (seq k)) L (𝓝 (.finite x)) := hφy_tend.mono_left inf_le_left
    have hφp : φ p = .finite x := tendsto_nhds_unique hLφ₁ hLφ₂
    have hx_range : x ∈ Set.range φ₀ := by
      cases p with
      | finite y₀ =>
        cases hφp
        exact ⟨y₀, rfl⟩
      | infty r => exact hq_fin r x hφp
    obtain ⟨y₀, rfl⟩ := hx_range
    rw [hrange_eq]
    exact ⟨y₀, rfl⟩
  have hV₁_in_range : congruenceVariety E ⊆ Set.range (inducedMap ψbar) :=
    theorem_3_15_part5 ψbar hψbar_inj hF_eq hrange_closed
  have hφ₀_surj : Function.Surjective φ₀ := fun x ↦ by
    have hx_mem : θ₁ x ∈ Set.range (fun y : Γ₂.graph.Point ↦ θ₁ (φ₀ y)) :=
      hrange_eq ▸ hV₁_in_range (hθ₁_sub ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := hx_mem
    exact ⟨y, hθ₁_inj hy⟩
  have hφ_surj : Function.Surjective φ := by
    have hfin_sub : Γ₁.finiteSet ⊆ Set.range φ := by
      intro p hp
      obtain ⟨x, rfl⟩ := (Γ₁.mem_finiteSet_iff).mp hp
      obtain ⟨y, rfl⟩ := hφ₀_surj x
      exact ⟨.finite y, rfl⟩
    have hrange_cpt : IsCompact (Set.range φ) := by
      rw [← Set.image_univ]
      exact isCompact_univ.image hφ_cont
    have huniv : Set.range φ = Set.univ := by
      refine Set.eq_univ_of_subset ?_ rfl
      rw [← Γ₁.dense_finiteSet.closure_eq]
      exact hrange_cpt.isClosed.closure_subset_iff.mpr hfin_sub
    exact Set.range_eq_univ.mp huniv
  -- Step 6: Verify `IsMorphism φ`, pullback identity, and uniqueness.
  have hφ_morph : TropicalCurve.IsMorphism φ :=
    TropicalCurve.isMorphism_of_comp_localLatticeIsometry hφ_cont (fun _ ↦ rfl)
      hθ₁_inj hθ₁_iso hcomp
  have hφ_pull : ∀ h : Γ₁.RatFunc, (ψ h).evalExt = h.evalExt ∘ φ := fun h ↦
    Continuous.ext_on Γ₂.dense_finiteSet (ψ h).continuous_evalExt
      (h.continuous_evalExt.comp hφ_cont) <| by
        intro p hp
        obtain ⟨y, rfl⟩ := (Γ₂.mem_finiteSet_iff).mp hp
        change (ψ h).evalExt (.finite y) = h.evalExt (.finite (φ₀ y))
        rw [evalExt_finite_eq_tropToEReal, evalExt_finite_eq_tropToEReal, hevalFinite h y]
  refine ⟨φ, ⟨hφ_morph, hφ_surj, hφ_pull⟩, ?_⟩
  rintro φ' ⟨hφ'_morph, -, hφ'_pull⟩
  refine Continuous.ext_on Γ₂.dense_finiteSet hφ'_morph.continuous hφ_cont ?_
  intro p hp
  obtain ⟨y, rfl⟩ := (Γ₂.mem_finiteSet_iff).mp hp
  let h : Γ₁.RatFunc := Γ₁.chipFiringPointInf (φ₀ y)
  have heq : h.evalExt (φ' (.finite y)) = h.evalExt (.finite (φ₀ y)) := by
    calc h.evalExt (φ' (.finite y))
        = (ψ h).evalExt (.finite y) := (congrFun (hφ'_pull h) (.finite y)).symm
      _ = h.evalExt (φ (.finite y)) := congrFun (hφ_pull h) (.finite y)
      _ = h.evalExt (.finite (φ₀ y)) := rfl
  have hself : h.evalExt (.finite (φ₀ y)) = ((0 : ℝ) : EReal) := by
    simp [h, TropicalCurve.chipFiringPointInf_def]
  rw [hself] at heq
  cases hval : φ' (.finite y) with
  | infty r' =>
    rw [hval, TropicalCurve.chipFiringPointInf_evalExt_infty] at heq
    exact absurd heq (EReal.bot_ne_coe 0)
  | finite x =>
    rw [hval] at heq
    have hx0 : -dist (φ₀ y) x = 0 := by
      simpa [h, TropicalCurve.chipFiringPointInf_def] using heq
    have hxeq : x = φ₀ y := (dist_eq_zero.mp (neg_eq_zero.mp hx0)).symm
    subst hxeq
    rfl

end CurvePullback

end Papers.arxiv_2305_04204
