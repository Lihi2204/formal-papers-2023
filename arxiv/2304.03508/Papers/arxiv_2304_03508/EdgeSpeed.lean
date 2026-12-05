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

public import Papers.arxiv_2304_03508.MetricGraphDist

/-!
# Local Integer-Speed Affine Structure Along Segments

Auxiliary finite-locus speed rigidity along unit-speed segments used in the proof of Claim 3.19
and Theorem 1.1 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function semifields of tropical curves* (`arXiv:2304.03508`):

- `constructedFiniteFun`: The finite-locus map
  $\varphi_{\mathrm{fin}} : \Gamma_2 \setminus \Gamma_{2\infty} \to
  \Gamma_1 \setminus \Gamma_{1\infty}$ underlying `constructedFun ψ hψ`.
- `continuous_constructedFiniteFun`: Continuity of $\varphi_{\mathrm{fin}}$.
- `exists_finset_constant_speed_Icc`: Along any unit-speed segment $\gamma : [a, b] \to \Gamma_2$
  whose interior avoids vertices of $\Gamma_2$, there is a finite set $B \subset (a, b)$ of
  breakpoints such that $\varphi_{\mathrm{fin}} \circ \gamma$ has constant nonnegative integer
  speed $d \in \mathbb{N}$ on every subinterval $[u, v] \subseteq [a, b]$ disjoint from $B$.

## Main declarations

- `constructedFiniteFun`
- `constructedFun_finite`
- `continuous_constructedFiniteFun`
- `exists_finset_constant_speed_Icc`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl15}` (piecewise constant integer expansion factor along edges).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### Local Integer-Speed Affine Structure Along Segments -/

section LocalEdgeSpeed

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Finite-locus map $\varphi_{\mathrm{fin}} : \Gamma_2 \setminus \Gamma_{2\infty} \to
\Gamma_1 \setminus \Gamma_{1\infty}$ underlying `constructedFun ψ hψ`. -/
noncomputable def constructedFiniteFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (q' : Γ₂.graph.Point) : Γ₁.graph.Point :=
  (Set.mem_iUnion.mp
    (finitePoints_subset_iUnion_maxPrimeFinite ψ hψ ⟨q', rfl⟩)).choose

lemma constructedFun_finite
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (q' : Γ₂.graph.Point) :
    constructedFun ψ hψ (.finite q') = .finite (constructedFiniteFun ψ hψ q') := by
  have h : (.finite q' : Γ₂.ExtPoint) ∈
      maxPrimeFinite ψ (constructedFiniteFun ψ hψ q') :=
    (Set.mem_iUnion.mp
      (finitePoints_subset_iUnion_maxPrimeFinite ψ hψ ⟨q', rfl⟩)).choose_spec
  exact constructedFun_eq_of_mem_maxPrime ψ hψ (by rw [maxPrime_finite]; exact h)

lemma continuous_constructedFiniteFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    Continuous (constructedFiniteFun ψ hψ) := by
  refine Γ₁.isOpenEmbedding_finitePoint.isInducing.continuous_iff.mpr ?_
  have heq : TropicalCurve.ExtPoint.finite ∘ constructedFiniteFun ψ hψ =
      constructedFun ψ hψ ∘ TropicalCurve.ExtPoint.finite := by
    ext q'; exact (constructedFun_finite ψ hψ q').symm
  rw [heq]
  exact (continuous_constructedFun ψ hψ).comp Γ₂.continuous_finitePoint

private lemma exists_dist_eq_linear_around_Icc
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    {a b : ℝ} (hab : a < b) {γ : ℝ → Γ₂.graph.Point}
    (hγ : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (γ s) (γ t) = |t - s|)
    (hsub : ∀ t ∈ Set.Ioo a b, ∀ v : Γ₂.V, γ t ≠ .vertex v)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc a b) :
    ∃ (δ : ℝ) (dL dR : ℕ), 0 < δ ∧
      (∀ t ∈ Set.Icc (max a (t₀ - δ)) t₀,
        dist (constructedFiniteFun ψ hψ (γ t₀)) (constructedFiniteFun ψ hψ (γ t)) =
          (dL : ℝ) * (t₀ - t)) ∧
      (∀ t ∈ Set.Icc t₀ (min b (t₀ + δ)),
        dist (constructedFiniteFun ψ hψ (γ t₀)) (constructedFiniteFun ψ hψ (γ t)) =
          (dR : ℝ) * (t - t₀)) := by
  let φ_fin := constructedFiniteFun ψ hψ
  let p₀ := φ_fin (γ t₀)
  obtain ⟨ε, hε, hvalid⟩ := exists_cfPoint_affine_level ψ hψ p₀
  have hvalidε : IsValidCfPointLevel ψ p₀ ε hε :=
    ⟨fun z' ↦ (hvalid ε hε le_rfl).1 z', fun z' h ↦ (hvalid ε hε le_rfl).2 z' h⟩
  let f := ψ (cfPoint Γ₁ p₀ ε hε)
  have hne0 : f ≠ 0 := fun h0 ↦
    cfPoint_ne_zero Γ₁ p₀ ε hε (hψ (h0.trans (map_zero ψ).symm))
  rcases hg : f with ⟨_ | g'⟩
  · exact absurd hg hne0
  · have hcont_γ : ContinuousOn γ (Set.Icc a b) := by
      rw [Metric.continuousOn_iff]
      intro x hx η hη
      refine ⟨η, hη, fun y hy hxy ↦ ?_⟩
      rw [Real.dist_eq] at hxy; rw [dist_comm, hγ x hx y hy]; exact hxy
    have hcont_φγ : ContinuousOn (φ_fin ∘ γ) (Set.Icc a b) :=
      (continuous_constructedFiniteFun ψ hψ).continuousOn.comp hcont_γ (fun _ _ ↦ Set.mem_univ _)
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousOn_iff.mp hcont_φγ t₀ ht₀ (ε / 2) (half_pos hε)
    have hPA : IsPiecewiseAffineOnIcc a b (g'.toFun ∘ γ) ∧
        ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b (g'.toFun ∘ γ) t ∈ Set.range ((↑) : ℤ → ℝ) := by
      rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hab
          (hcont_γ.mono Set.Ioo_subset_Icc_self) hsub with ⟨e, he⟩ | ⟨r, hr⟩
      · exact isPiecewiseIntegralAffineOnIcc_of_openEdge g'.piecewiseIntegralAffine e hab hγ he
      · exact isPiecewiseIntegralAffineOnIcc_of_openRay g'.piecewiseIntegralAffine r hab hγ hr
    have hf_dist : ∀ t ∈ Set.Icc a b, |t - t₀| < δ₀ →
        (g'.toFun (γ t) : ℝ) = -dist p₀ (φ_fin (γ t)) := by
      intro t ht htd
      have hd_lt : dist (φ_fin (γ t)) p₀ < ε / 2 := hball t ht (by rwa [Real.dist_eq])
      rw [dist_comm] at hd_lt
      have hev : f.eval (.finite (γ t)) = ((-dist p₀ (φ_fin (γ t)) : ℝ) : EReal) := by
        by_cases heq : p₀ = φ_fin (γ t)
        · rw [← heq, dist_self, neg_zero, EReal.coe_zero]
          refine (mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε (.finite (γ t))).mpr ?_
          have hm := mem_maxPrime_constructedFun ψ hψ (.finite (γ t))
          rw [constructedFun_finite] at hm
          change (.finite (γ t) : Γ₂.ExtPoint) ∈ maxPrime ψ (.finite (φ_fin (γ t))) at hm
          rwa [← heq, maxPrime_finite] at hm
        · have hd_pos : 0 < dist p₀ (φ_fin (γ t)) := dist_pos.mpr heq
          refine mem_maxPrimeFinite_sphere_subset ψ hψ p₀ ε hε hvalidε hd_pos (by linarith) ?_
          refine Set.mem_iUnion₂.mpr ⟨φ_fin (γ t), rfl, ?_⟩
          have hm := mem_maxPrime_constructedFun ψ hψ (.finite (γ t))
          rwa [constructedFun_finite, maxPrime_finite] at hm
      rw [hg, Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_eq_coe_iff] at hev
      exact hev
    have hgt0 : g'.toFun (γ t₀) = 0 := by
      have h := hf_dist t₀ ht₀ (by simp [hδ₀])
      simpa [p₀] using h
    have hR_branch : ∃ (δR : ℝ) (dR : ℕ), 0 < δR ∧
        ∀ t ∈ Set.Icc t₀ (min b (t₀ + δR)), dist p₀ (φ_fin (γ t)) = (dR : ℝ) * (t - t₀) := by
      by_cases ht₀b : t₀ < b
      · obtain ⟨εR, hεR, haffR⟩ := hPA.1.exists_right_affine ht₀.1 ht₀b
        obtain ⟨kR, hkR⟩ := hPA.2 t₀ ⟨ht₀.1, ht₀b⟩
        have hslopeR : rightSlopeOnIcc a b (g'.toFun ∘ γ) t₀ = (kR : ℝ) := hkR.symm
        let δR := min (δ₀ / 2) (min (b - t₀) εR)
        have hδR : 0 < δR := lt_min (half_pos hδ₀) (lt_min (sub_pos.mpr ht₀b) hεR)
        have hlin : ∀ t ∈ Set.Icc t₀ (min b (t₀ + δR)),
            g'.toFun (γ t) = (kR : ℝ) * (t - t₀) := by
          intro t ht
          have ht_aff : t ∈ Set.Icc t₀ (min b (t₀ + εR)) :=
            ⟨ht.1, ht.2.trans (min_le_min le_rfl (by
              have : δR ≤ min (b - t₀) εR := min_le_right _ _
              have : min (b - t₀) εR ≤ εR := min_le_right _ _
              linarith))⟩
          have h1 := haffR t ht_aff
          dsimp only [Function.comp_apply] at h1
          rw [h1, hslopeR, hgt0]
          ring
        have hkR_nonpos : kR ≤ 0 := by
          by_contra hpos
          push Not at hpos
          let t₁ := t₀ + δR / 2
          have ht₁ : t₁ ∈ Set.Icc t₀ (min b (t₀ + δR)) := by
            refine ⟨by dsimp [t₁]; linarith, le_min ?_ (by dsimp [t₁]; linarith)⟩
            have : δR ≤ min (b - t₀) εR := min_le_right _ _
            have : min (b - t₀) εR ≤ b - t₀ := min_le_left _ _
            dsimp [t₁]; linarith
          have ht₁_ab : t₁ ∈ Set.Icc a b := ⟨ht₀.1.trans ht₁.1, ht₁.2.trans (min_le_left _ _)⟩
          have ht₁_d₀ : |t₁ - t₀| < δ₀ := by
            have : δR ≤ δ₀ / 2 := min_le_left _ _
            dsimp [t₁]; rw [show t₀ + δR / 2 - t₀ = δR / 2 by ring, abs_of_pos (half_pos hδR)]
            linarith
          have hd1 := hf_dist t₁ ht₁_ab ht₁_d₀
          rw [hlin t₁ ht₁] at hd1
          have hkR_pos : (0 : ℝ) < (kR : ℝ) := Int.cast_pos.mpr hpos
          have hprod_pos : 0 < (kR : ℝ) * (t₁ - t₀) :=
            mul_pos hkR_pos (by dsimp [t₁]; linarith)
          linarith [dist_nonneg (x := p₀) (y := φ_fin (γ t₁))]
        let dR : ℕ := (-kR).toNat
        have hdR_cast : (dR : ℝ) = -(kR : ℝ) := by
          dsimp [dR]
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -kR)
        refine ⟨δR, dR, hδR, fun t ht ↦ ?_⟩
        have ht_ab : t ∈ Set.Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
        have ht_d₀ : |t - t₀| < δ₀ := by
          have : t - t₀ ≤ δR := by linarith [ht.2.trans (min_le_right b (t₀ + δR))]
          have : δR ≤ δ₀ / 2 := min_le_left _ _
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith
        have hd1 := hf_dist t ht_ab ht_d₀
        rw [hlin t ht] at hd1
        rw [hdR_cast]; linarith
      · refine ⟨1, 0, zero_lt_one, fun t ht ↦ ?_⟩
        have htb : t ≤ t₀ := ht.2.trans ((min_le_left b (t₀ + 1)).trans (not_lt.mp ht₀b))
        have hteq : t = t₀ := le_antisymm htb ht.1
        subst hteq; simp [p₀]
    have hL_branch : ∃ (δL : ℝ) (dL : ℕ), 0 < δL ∧
        ∀ t ∈ Set.Icc (max a (t₀ - δL)) t₀, dist p₀ (φ_fin (γ t)) = (dL : ℝ) * (t₀ - t) := by
      by_cases hat₀ : a < t₀
      · obtain ⟨εL, hεL, haffL⟩ := hPA.1.exists_left_affine hat₀ ht₀.2
        let s_mid := max a (t₀ - min (t₀ - a) εL)
        have hs_mid_lt : s_mid < t₀ := max_lt hat₀ (by
          have : 0 < min (t₀ - a) εL := lt_min (sub_pos.mpr hat₀) hεL
          linarith)
        have hs_mid_ge : a ≤ s_mid := le_max_left _ _
        obtain ⟨kL, hkL⟩ := hPA.2 s_mid ⟨hs_mid_ge, hs_mid_lt.trans_le ht₀.2⟩
        have hslope_eq : leftSlopeOnIcc a b (g'.toFun ∘ γ) t₀ = (kL : ℝ) := by
          have h1 : rightSlopeOnIcc a b (g'.toFun ∘ γ) s_mid =
              leftSlopeOnIcc a b (g'.toFun ∘ γ) t₀ := by
            refine rightSlopeOnIcc_eq_of_affine hs_mid_ge (hs_mid_lt.trans_le ht₀.2)
              (sub_pos.mpr hs_mid_lt) fun s hs ↦ ?_
            have h_in : s ∈ Set.Icc (max a (t₀ - εL)) t₀ := by
              refine ⟨max_le ((le_max_left a _).trans hs.1) ?_, ?_⟩
              · have : t₀ - min (t₀ - a) εL ≤ s_mid := le_max_right _ _
                have : min (t₀ - a) εL ≤ εL := min_le_right _ _
                linarith [hs.1]
              · have := hs.2.trans (min_le_right b (s_mid + (t₀ - s_mid)))
                linarith
            have h2 := haffL s h_in
            have h3 := haffL s_mid ⟨max_le hs_mid_ge (by
              have : t₀ - min (t₀ - a) εL ≤ s_mid := le_max_right _ _
              have : min (t₀ - a) εL ≤ εL := min_le_right _ _
              linarith), hs_mid_lt.le⟩
            dsimp only [Function.comp_apply] at h2 h3 ⊢
            linarith
          linarith [hkL]
        let δL := min (δ₀ / 2) (min (t₀ - a) εL)
        have hδL : 0 < δL := lt_min (half_pos hδ₀) (lt_min (sub_pos.mpr hat₀) hεL)
        have hlin : ∀ t ∈ Set.Icc (max a (t₀ - δL)) t₀,
            g'.toFun (γ t) = (kL : ℝ) * (t - t₀) := by
          intro t ht
          have ht_aff : t ∈ Set.Icc (max a (t₀ - εL)) t₀ :=
            ⟨(max_le_max_left a (by
              have : δL ≤ min (t₀ - a) εL := min_le_right _ _
              have : min (t₀ - a) εL ≤ εL := min_le_right _ _
              linarith)).trans ht.1, ht.2⟩
          have h1 := haffL t ht_aff
          dsimp only [Function.comp_apply] at h1
          rw [h1, hslope_eq, hgt0]
          ring
        have hkL_nonneg : 0 ≤ kL := by
          by_contra hneg
          push Not at hneg
          let t₁ := t₀ - δL / 2
          have ht₁ : t₁ ∈ Set.Icc (max a (t₀ - δL)) t₀ := by
            refine ⟨max_le (by dsimp [t₁]; linarith [hδL,
              (min_le_right (δ₀ / 2) _).trans (min_le_left (t₀ - a) εL)])
              (by dsimp [t₁]; linarith [hδL]), by dsimp [t₁]; linarith [hδL]⟩
          have ht₁_ab : t₁ ∈ Set.Icc a b :=
            ⟨(le_max_left a (t₀ - δL)).trans ht₁.1, ht₁.2.trans ht₀.2⟩
          have ht₁_d₀ : |t₁ - t₀| < δ₀ := by
            have : δL ≤ δ₀ / 2 := min_le_left _ _
            dsimp [t₁]; rw [show t₀ - δL / 2 - t₀ = -(δL / 2) by ring, abs_neg,
              abs_of_pos (half_pos hδL)]
            linarith
          have hd1 := hf_dist t₁ ht₁_ab ht₁_d₀
          rw [hlin t₁ ht₁] at hd1
          have hkL_neg : (kL : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
          have hprod_pos : 0 < (kL : ℝ) * (t₁ - t₀) :=
            mul_pos_of_neg_of_neg hkL_neg (by dsimp [t₁]; linarith)
          linarith [dist_nonneg (x := p₀) (y := φ_fin (γ t₁))]
        let dL : ℕ := kL.toNat
        have hdL_cast : (dL : ℝ) = (kL : ℝ) := by
          dsimp [dL]
          exact_mod_cast Int.toNat_of_nonneg hkL_nonneg
        refine ⟨δL, dL, hδL, fun t ht ↦ ?_⟩
        have ht_ab : t ∈ Set.Icc a b :=
          ⟨(le_max_left a (t₀ - δL)).trans ht.1, ht.2.trans ht₀.2⟩
        have ht_d₀ : |t - t₀| < δ₀ := by
          have : t₀ - δL ≤ t := (le_max_right a (t₀ - δL)).trans ht.1
          have : δL ≤ δ₀ / 2 := min_le_left _ _
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith
        have hd1 := hf_dist t ht_ab ht_d₀
        rw [hlin t ht] at hd1
        rw [hdL_cast]; linarith
      · refine ⟨1, 0, zero_lt_one, fun t ht ↦ ?_⟩
        have hat : t₀ ≤ t := ((not_lt.mp hat₀).trans (le_max_left a (t₀ - 1))).trans ht.1
        have hteq : t = t₀ := le_antisymm ht.2 hat
        rw [hteq]; simp [p₀]
    obtain ⟨δR, dR, hδR, hR_spec⟩ := hR_branch
    obtain ⟨δL, dL, hδL, hL_spec⟩ := hL_branch
    refine ⟨min δL δR, dL, dR, lt_min hδL hδR, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine hL_spec t ⟨(max_le_max_left a ?_).trans ht.1, ht.2⟩
      linarith [min_le_left δL δR]
    · refine hR_spec t ⟨ht.1, ht.2.trans (min_le_min le_rfl ?_)⟩
      linarith [min_le_right δL δR]

/-- Compactness refinement: along a unit-speed segment `[a, b]`, there is a finite set `B ⊂ (a, b)`
such that on every subinterval `[u, v] ⊆ [a, b]` disjoint from `B`, `φ_fin ∘ γ` has constant
nonnegative integer speed `d ∈ ℕ`. -/
lemma exists_finset_constant_speed_Icc
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    {a b : ℝ} (hab : a < b) {γ : ℝ → Γ₂.graph.Point}
    (hγ : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (γ s) (γ t) = |t - s|)
    (hsub : ∀ t ∈ Set.Ioo a b, ∀ v : Γ₂.V, γ t ≠ .vertex v) :
    ∃ B : Finset ℝ, (∀ x ∈ B, x ∈ Set.Ioo a b) ∧
      ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → Disjoint (↑B : Set ℝ) (Set.Ioo u v) →
        ∃ d : ℕ, ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
          dist (constructedFiniteFun ψ hψ (γ s)) (constructedFiniteFun ψ hψ (γ t)) =
            (d : ℝ) * |t - s| := by
  classical
  let φ_fin := constructedFiniteFun ψ hψ
  have hloc : ∀ t₀ ∈ Set.Icc a b, ∃ (δ : ℝ) (dL dR : ℕ), 0 < δ ∧
      (∀ t ∈ Set.Icc (max a (t₀ - δ)) t₀,
        dist (φ_fin (γ t₀)) (φ_fin (γ t)) = (dL : ℝ) * (t₀ - t)) ∧
      (∀ t ∈ Set.Icc t₀ (min b (t₀ + δ)),
        dist (φ_fin (γ t₀)) (φ_fin (γ t)) = (dR : ℝ) * (t - t₀)) :=
    fun t₀ ht₀ ↦ exists_dist_eq_linear_around_Icc ψ hψ hab hγ hsub t₀ ht₀
  choose δ dL dR hδ hL_spec hR_spec using fun t₀ : Set.Icc a b ↦ hloc t₀.1 t₀.2
  have hcover : Set.Icc a b ⊆ ⋃ t₀ : Set.Icc a b, Set.Ioo (t₀.1 - δ t₀) (t₀.1 + δ t₀) := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    exact ⟨by linarith [hδ ⟨t, ht⟩], by linarith [hδ ⟨t, ht⟩]⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t₀ : Set.Icc a b ↦ Set.Ioo (t₀.1 - δ t₀) (t₀.1 + δ t₀))
    (fun _ ↦ isOpen_Ioo) hcover
  let B_raw : Finset ℝ :=
    F.image (fun t₀ ↦ t₀.1) ∪
    F.image (fun t₀ ↦ t₀.1 - δ t₀) ∪
    F.image (fun t₀ ↦ t₀.1 + δ t₀)
  let B : Finset ℝ := B_raw.filter (fun x ↦ a < x ∧ x < b)
  refine ⟨B, fun x hx ↦ (Finset.mem_filter.mp hx).2, fun u v hau huv hvb hdisj ↦ ?_⟩
  let m := (u + v) / 2
  have hm_uv : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_ab : m ∈ Set.Icc a b := ⟨hau.trans hm_uv.1.le, hm_uv.2.le.trans hvb⟩
  obtain ⟨t₀, ht₀F, hm_ball⟩ := Set.mem_iUnion₂.mp (hF hm_ab)
  have ht₀_not_uv : t₀.1 ∉ Set.Ioo u v := by
    intro hm
    have hm' : u < t₀.1 ∧ t₀.1 < v := hm
    have hb : t₀.1 ∈ (↑B : Set ℝ) := by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht₀F)),
        by linarith [hm'.1], by linarith [hm'.2]⟩
    exact Set.disjoint_left.mp hdisj hb hm
  have hlo_not_uv : t₀.1 - δ t₀ ∉ Set.Ioo u v := by
    intro hm
    have hm' : u < t₀.1 - δ t₀ ∧ t₀.1 - δ t₀ < v := hm
    have hb : t₀.1 - δ t₀ ∈ (↑B : Set ℝ) := by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₀F)),
        by linarith [hm'.1], by linarith [hm'.2]⟩
    exact Set.disjoint_left.mp hdisj hb hm
  have hhi_not_uv : t₀.1 + δ t₀ ∉ Set.Ioo u v := by
    intro hm
    have hm' : u < t₀.1 + δ t₀ ∧ t₀.1 + δ t₀ < v := hm
    have hb : t₀.1 + δ t₀ ∈ (↑B : Set ℝ) := by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₀F),
        by linarith [hm'.1], by linarith [hm'.2]⟩
    exact Set.disjoint_left.mp hdisj hb hm
  have hlo_le_u : t₀.1 - δ t₀ ≤ u := by
    by_contra hlt; push Not at hlt
    exact hlo_not_uv ⟨hlt, hm_ball.1.trans hm_uv.2⟩
  have hv_le_hi : v ≤ t₀.1 + δ t₀ := by
    by_contra hlt; push Not at hlt
    exact hhi_not_uv ⟨hm_uv.1.trans hm_ball.2, hlt⟩
  have hside : v ≤ t₀.1 ∨ t₀.1 ≤ u := by
    by_contra hnot
    push Not at hnot
    exact ht₀_not_uv ⟨hnot.2, hnot.1⟩
  let d_side : ℕ := if v ≤ t₀.1 then dL t₀ else dR t₀
  have hdist_side : ∀ z ∈ Set.Ioo u v,
      dist (φ_fin (γ t₀.1)) (φ_fin (γ z)) = (d_side : ℝ) * |z - t₀.1| := by
    intro z hz
    rcases hside with hvt₀ | ht₀u
    · have hds : d_side = dL t₀ := ite_eq_left_iff.mpr fun h ↦ absurd hvt₀ h
      rw [hds, abs_of_nonpos (sub_nonpos.mpr (hz.2.le.trans hvt₀)), neg_sub]
      exact hL_spec t₀ z ⟨max_le (hau.trans hz.1.le) (by linarith [hz.1]), hz.2.le.trans hvt₀⟩
    · have hds : d_side = dR t₀ :=
        ite_eq_right_iff.mpr fun h ↦ absurd (huv.trans_le (h.trans ht₀u)) (lt_irrefl u)
      rw [hds, abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hz.1.le))]
      exact hR_spec t₀ z ⟨ht₀u.trans hz.1.le, le_min (hz.2.le.trans hvb) (by linarith [hz.2])⟩
  have h_all_oo : ∀ x ∈ Set.Ioo u v, ∀ y ∈ Set.Ioo u v,
      dist (φ_fin (γ x)) (φ_fin (γ y)) = (d_side : ℝ) * |y - x| := by
    by_cases hd0 : d_side = 0
    · intro x hx y hy
      have hx0 : φ_fin (γ x) = φ_fin (γ t₀.1) :=
        dist_eq_zero.mp (by rw [dist_comm, hdist_side x hx, hd0]; simp)
      have hy0 : φ_fin (γ y) = φ_fin (γ t₀.1) :=
        dist_eq_zero.mp (by rw [dist_comm, hdist_side y hy, hd0]; simp)
      rw [hx0, hy0, dist_self, hd0, Nat.cast_zero, zero_mul]
    · have hd_pos : 0 < d_side := Nat.pos_of_ne_zero hd0
      have hd_rpos : (0 : ℝ) < (d_side : ℝ) := Nat.cast_pos.mpr hd_pos
      have hinj_oo : Set.InjOn (fun z ↦ φ_fin (γ z)) (Set.Ioo u v) := by
        intro x hx y hy hxy
        have hd_eq : dist (φ_fin (γ t₀.1)) (φ_fin (γ x)) =
            dist (φ_fin (γ t₀.1)) (φ_fin (γ y)) :=
          congrArg (dist (φ_fin (γ t₀.1))) hxy
        rw [hdist_side x hx, hdist_side y hy] at hd_eq
        have habs_eq : |x - t₀.1| = |y - t₀.1| := mul_left_cancel₀ hd_rpos.ne' hd_eq
        rcases hside with hvt₀ | ht₀u
        · rw [abs_of_nonpos (sub_nonpos.mpr (hx.2.le.trans hvt₀)),
              abs_of_nonpos (sub_nonpos.mpr (hy.2.le.trans hvt₀))] at habs_eq
          linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hx.1.le)),
              abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hy.1.le))] at habs_eq
          linarith
      have hspeed_step : ∀ {α : ℝ → Γ₁.graph.Point} {η : ℝ} {d : ℕ}, 0 < η →
          ContinuousOn α (Set.Icc 0 η) →
          (∀ w ∈ Set.Icc 0 η, dist (α 0) (α w) = (d : ℝ) * w) →
          (∀ w ∈ Set.Icc 0 η,
            |dist (φ_fin (γ t₀.1)) (α w) - dist (φ_fin (γ t₀.1)) (α 0)| = (d_side : ℝ) * w) →
          d = d_side := by
        intro α η d hη hcont_α hα_d hα_side
        have hd_pos_α : 0 < d := by
          by_contra h0; push Not at h0
          have hd0' : d = 0 := Nat.eq_zero_of_le_zero h0
          have hαη : α η = α 0 :=
            dist_eq_zero.mp (by rw [dist_comm, hα_d η ⟨hη.le, le_rfl⟩, hd0']; simp)
          have hside_η := hα_side η ⟨hη.le, le_rfl⟩
          rw [hαη, sub_self, abs_zero] at hside_η
          linarith [mul_pos hd_rpos hη]
        have hd_rpos_α : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_α
        have hinj_α : Set.InjOn α (Set.Icc 0 η) := by
          intro w₁ hw₁ w₂ hw₂ h12
          have h1 := hα_side w₁ hw₁
          have h2 := hα_side w₂ hw₂
          rw [h12] at h1
          have hmul : (d_side : ℝ) * w₁ = (d_side : ℝ) * w₂ := h1.symm.trans h2
          exact mul_left_cancel₀ hd_rpos.ne' hmul
        have avoids_finset : ∀ (S : Finset ℝ), ∃ η' > 0, η' ≤ η ∧
            ∀ w ∈ Set.Ioc 0 η', w ∉ (↑S : Set ℝ) := by
          intro S
          let Spos := S.filter (fun z ↦ 0 < z)
          by_cases hne : Spos.Nonempty
          · refine ⟨min η (Spos.min' hne / 2), lt_min hη (half_pos (Finset.mem_filter.mp
              (Spos.min'_mem hne)).2), min_le_left _ _, fun w hw hwS ↦ ?_⟩
            have hw_sp : w ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwS, hw.1⟩
            have hle := Spos.min'_le w hw_sp
            have hle2 : w ≤ Spos.min' hne / 2 := hw.2.trans (min_le_right _ _)
            linarith [(Finset.mem_filter.mp (Spos.min'_mem hne)).2]
          · refine ⟨η, hη, le_rfl, fun w hw hwS ↦ hne ⟨w, Finset.mem_filter.mpr
              ⟨Finset.mem_coe.mp hwS, hw.1⟩⟩⟩
        let V_bad : Finset ℝ :=
          (Finset.univ.filter (fun v : Γ₁.V ↦ ∃ z ∈ Set.Icc 0 η, α z = .vertex v)).image
            (fun v ↦ if h : ∃ z ∈ Set.Icc 0 η, α z = .vertex v then h.choose else 0)
        obtain ⟨η₁, hη₁, hη₁_le, hno_vert⟩ := avoids_finset V_bad
        have hno_vert' : ∀ w ∈ Set.Ioc 0 η₁, ∀ v : Γ₁.V, α w ≠ .vertex v := by
          intro w hw v hαv
          have hex : ∃ z ∈ Set.Icc 0 η, α z = .vertex v :=
            ⟨w, ⟨hw.1.le, hw.2.trans hη₁_le⟩, hαv⟩
          have hz_eq : hex.choose = w :=
            hinj_α hex.choose_spec.1 ⟨hw.1.le, hw.2.trans hη₁_le⟩
              (hex.choose_spec.2.trans hαv.symm)
          apply hno_vert w hw
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hex⟩, ?_⟩
          simp only [hex, ↓reduceDIte, hz_eq]
        have hside_const_sign : ∀ {η' : ℝ}, 0 < η' → η' ≤ η →
            |dist (φ_fin (γ t₀.1)) (α η') - dist (φ_fin (γ t₀.1)) (α (η' / 2))| =
              (d_side : ℝ) * (η' / 2) := by
          intro η' hη' hη'_le
          let g_s : ℝ → ℝ := fun w ↦ dist (φ_fin (γ t₀.1)) (α w) - dist (φ_fin (γ t₀.1)) (α 0)
          have hg_cont : ContinuousOn g_s (Set.Ioc 0 η') := by
            have hcont_η' : ContinuousOn α (Set.Ioc 0 η') :=
              hcont_α.mono (fun (w : ℝ) (hw : w ∈ Set.Ioc 0 η') ↦ ⟨hw.1.le, hw.2.trans hη'_le⟩)
            have hc1 : ContinuousOn (fun w ↦ dist (φ_fin (γ t₀.1)) (α w)) (Set.Ioc 0 η') :=
              continuous_dist.comp_continuousOn (continuousOn_const.prodMk hcont_η')
            exact hc1.sub continuousOn_const
          have hg_nz : ∀ w ∈ Set.Ioc 0 η', g_s w ≠ 0 := by
            intro w hw h0
            have h1 := hα_side w ⟨hw.1.le, hw.2.trans hη'_le⟩
            dsimp [g_s] at h0
            rw [h0, abs_zero] at h1
            linarith [mul_pos hd_rpos hw.1]
          have hconn := (isConnected_Ioc hη').image g_s hg_cont
          have h0_not : (0 : ℝ) ∉ g_s '' Set.Ioc 0 η' := by
            rintro ⟨w, hw, hw0⟩; exact hg_nz w hw hw0
          have hhalf_mem : η' / 2 ∈ Set.Ioc 0 η' := ⟨half_pos hη', (half_lt_self hη').le⟩
          have hend_mem : η' ∈ Set.Ioc 0 η' := ⟨hη', le_rfl⟩
          have h1 := hα_side (η' / 2) ⟨(half_pos hη').le, (half_lt_self hη').le.trans hη'_le⟩
          have h2 := hα_side η' ⟨hη'.le, hη'_le⟩
          have hsame : (0 < g_s (η' / 2) ∧ 0 < g_s η') ∨ (g_s (η' / 2) < 0 ∧ g_s η' < 0) := by
            rcases lt_or_gt_of_ne (hg_nz (η' / 2) hhalf_mem) with hneg | hpos
            · right; refine ⟨hneg, ?_⟩
              by_contra hge; push Not at hge
              have hgt : 0 < g_s η' := lt_of_le_of_ne hge (hg_nz η' hend_mem).symm
              have hmem0 := hconn.isPreconnected.Icc_subset
                (Set.mem_image_of_mem g_s hhalf_mem) (Set.mem_image_of_mem g_s hend_mem)
                ⟨hneg.le, hgt.le⟩
              exact h0_not hmem0
            · left; refine ⟨hpos, ?_⟩
              by_contra hle; push Not at hle
              have hlt : g_s η' < 0 := lt_of_le_of_ne hle (hg_nz η' hend_mem)
              have hmem0 := hconn.isPreconnected.Icc_subset
                (Set.mem_image_of_mem g_s hend_mem) (Set.mem_image_of_mem g_s hhalf_mem)
                ⟨hlt.le, hpos.le⟩
              exact h0_not hmem0
          have hdiff : g_s η' - g_s (η' / 2) =
              dist (φ_fin (γ t₀.1)) (α η') - dist (φ_fin (γ t₀.1)) (α (η' / 2)) := by
            dsimp [g_s]; ring
          rw [← hdiff]
          rcases hsame with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
          · rw [abs_of_pos hp1] at h1; rw [abs_of_pos hp2] at h2
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg hn1] at h1; rw [abs_of_neg hn2] at h2
            rw [abs_of_nonpos (by linarith)]; linarith
        have hconn_oo : IsConnected (Set.Ioo 0 η₁) := isConnected_Ioo hη₁
        have hcl_oo : closure (Set.Ioo 0 η₁) = Set.Icc 0 η₁ := closure_Ioo hη₁.ne
        have hmid_oo : η₁ / 2 ∈ Set.Ioo 0 η₁ := ⟨half_pos hη₁, half_lt_self hη₁⟩
        have hcont_oo : ContinuousOn α (Set.Ioo 0 η₁) :=
          hcont_α.mono (fun z hz ↦ ⟨hz.1.le, hz.2.le.trans hη₁_le⟩)
        have hopen_sub : ∀ {U : Set Γ₁.graph.Point}, IsOpen U →
            IsOpen {z ∈ Set.Ioo 0 η₁ | α z ∈ U} := fun hU ↦
          isOpen_iff_mem_nhds.mpr fun z hz ↦
            Filter.inter_mem (isOpen_Ioo.mem_nhds hz.1)
              ((hcont_oo.continuousAt (isOpen_Ioo.mem_nhds hz.1)).preimage_mem_nhds
                (hU.mem_nhds hz.2))
        cases hmid_α : α (η₁ / 2) with
        | vertex v => exact absurd hmid_α (hno_vert' (η₁ / 2) ⟨hmid_oo.1, hmid_oo.2.le⟩ v)
        | edge e s_mid =>
          have h_all_e : ∀ w ∈ Set.Ioo 0 η₁, α w ∈ Γ₁.graph.openEdgeSet e := by
            intro w hw
            by_contra hnot
            have hopen1 : IsOpen {z ∈ Set.Ioo 0 η₁ | α z ∈ Γ₁.graph.openEdgeSet e} :=
              hopen_sub (Γ₁.graph.isOpen_openEdgeSet e)
            have hopen2 : IsOpen {z ∈ Set.Ioo 0 η₁ | α z ∉ Γ₁.graph.openEdgeSet e} := by
              have : {z ∈ Set.Ioo 0 η₁ | α z ∉ Γ₁.graph.openEdgeSet e} =
                  Set.Ioo 0 η₁ ∩
                    ((⋃ (e' : Γ₁.BEdge) (_ : e' ≠ e),
                      {z ∈ Set.Ioo 0 η₁ | α z ∈ Γ₁.graph.openEdgeSet e'}) ∪
                     (⋃ r' : Γ₁.Ray, {z ∈ Set.Ioo 0 η₁ | α z ∈ Γ₁.graph.openRaySet r'})) := by
                ext z
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
                refine ⟨fun ⟨hz, hne⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hor⟩ ↦ ⟨hz, fun h ↦ ?_⟩⟩
                · cases hαz : α z with
                  | vertex v => exact absurd hαz (hno_vert' z ⟨hz.1, hz.2.le⟩ v)
                  | edge e' s' =>
                    exact Or.inl ⟨e', fun h ↦ hne (h ▸ ⟨s', hαz.symm⟩), hz, ⟨s', rfl⟩⟩
                  | ray r' s' => exact Or.inr ⟨r', hz, ⟨s', rfl⟩⟩
                · rcases h with ⟨s₁, hs₁⟩
                  rcases hor with ⟨e', he'e, _, ⟨s₂, hs₂⟩⟩ | ⟨r', _, ⟨s₂, hs₂⟩⟩
                  · rw [← hs₁] at hs₂; cases hs₂; exact he'e rfl
                  · rw [← hs₁] at hs₂; cases hs₂
              rw [this]
              refine isOpen_Ioo.inter (IsOpen.union
                (isOpen_iUnion fun e' ↦ isOpen_iUnion fun _ ↦
                  hopen_sub (Γ₁.graph.isOpen_openEdgeSet e'))
                (isOpen_iUnion fun r' ↦
                  hopen_sub (Γ₁.graph.isOpen_openRaySet r')))
            have hsub1 := hconn_oo.isPreconnected.subset_left_of_subset_union hopen1 hopen2
              (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
              (fun z hz ↦ by_cases (fun h : α z ∈ Γ₁.graph.openEdgeSet e ↦ Or.inl ⟨hz, h⟩)
                (fun h ↦ Or.inr ⟨hz, h⟩))
              ⟨η₁ / 2, hmid_oo, ⟨hmid_oo, ⟨s_mid, hmid_α.symm⟩⟩⟩
            exact hnot (hsub1 hw).2
          have hcl_e : ∀ w ∈ Set.Icc 0 η₁, α w ∈ Γ₁.graph.closedEdgeSet e := by
            intro w hw
            have hnhds : (𝓝[Set.Ioo 0 η₁] w).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [hcl_oo]; exact hw)
            have hcw : ContinuousWithinAt α (Set.Ioo 0 η₁) w :=
              (hcont_α.continuousWithinAt ⟨hw.1, hw.2.trans hη₁_le⟩).mono
                (fun (z : ℝ) (hz : z ∈ Set.Ioo 0 η₁) ↦ ⟨hz.1.le, hz.2.le.trans hη₁_le⟩)
            exact (Γ₁.graph.isClosed_closedEdgeSet e).mem_of_tendsto hcw
              (by filter_upwards [self_mem_nhdsWithin] with z hz
                  exact Γ₁.graph.openEdgeSet_subset_closedEdgeSet e (h_all_e z hz))
          let L := Γ₁.graph.edgeLen e
          have hLpos : 0 < L := Γ₁.graph.edgeLen_pos e
          let D := dist (.vertex (Γ₁.graph.src e) : Γ₁.graph.Point) (.vertex (Γ₁.graph.tgt e))
          have hD_nn : 0 ≤ D := dist_nonneg
          let s_raw : ℝ → ℝ := fun w ↦
            if h : α w ∈ Γ₁.graph.closedEdgeSet e then h.choose else 0
          have hs_raw_mem : ∀ w ∈ Set.Icc 0 η₁, s_raw w ∈ Set.Icc 0 L := by
            intro w hw
            have h := hcl_e w hw
            simp only [s_raw, h, ↓reduceDIte]; exact h.choose_spec.1
          have hs_raw_eq : ∀ w ∈ Set.Icc 0 η₁, Γ₁.graph.edgeMap e (s_raw w) = α w := by
            intro w hw
            have h := hcl_e w hw
            simp only [s_raw, h, ↓reduceDIte]; exact h.choose_spec.2
          have hs_raw_cont_ioc : ContinuousOn s_raw (Set.Ioc 0 (η₁ / 2)) := by
            rw [Metric.continuousOn_iff]
            intro w₁ hw₁ ε' hε'
            have hw₁_oo1 : w₁ ∈ Set.Ioo 0 η₁ :=
              ⟨hw₁.1, hw₁.2.trans_lt (half_lt_self hη₁)⟩
            have hw₁_cc1 : w₁ ∈ Set.Icc 0 η₁ := ⟨hw₁_oo1.1.le, hw₁_oo1.2.le⟩
            have hw₁_ooL : s_raw w₁ ∈ Set.Ioo 0 L := by
              rcases h_all_e w₁ hw₁_oo1 with ⟨s', hs'⟩
              have hs_eq' : Γ₁.graph.edgeMap e (s_raw w₁) = Γ₁.graph.edgeMap e s'.1 :=
                (hs_raw_eq w₁ hw₁_cc1).trans
                  (hs'.symm.trans (Γ₁.graph.edgeMap_coe_Ioo e s').symm)
              rcases eq_or_lt_of_le (hs_raw_mem w₁ hw₁_cc1).1 with h0' | h0'
              · rw [← h0', Γ₁.graph.edgeMap_zero, Γ₁.graph.edgeMap_coe_Ioo] at hs_eq'; cases hs_eq'
              · rcases eq_or_lt_of_le (hs_raw_mem w₁ hw₁_cc1).2 with hL' | hL'
                · rw [hL', Γ₁.graph.edgeMap_edgeLen, Γ₁.graph.edgeMap_coe_Ioo] at hs_eq'
                  cases hs_eq'
                · exact ⟨h0', hL'⟩
            let r_end := min ε' (min (s_raw w₁) (L - s_raw w₁))
            have hr_end : 0 < r_end :=
              lt_min hε' (lt_min hw₁_ooL.1 (sub_pos.mpr hw₁_ooL.2))
            have hcont_η₁ : ContinuousOn α (Set.Icc 0 η₁) :=
              hcont_α.mono (fun (z : ℝ) (hz : z ∈ Set.Icc 0 η₁) ↦ ⟨hz.1, hz.2.trans hη₁_le⟩)
            obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousOn_iff.mp hcont_η₁ w₁ hw₁_cc1 r_end hr_end
            refine ⟨δ₁, hδ₁, fun w₂ hw₂ hw12 ↦ ?_⟩
            have hw₂_cc1 : w₂ ∈ Set.Icc 0 η₁ :=
              ⟨hw₂.1.le, hw₂.2.trans (half_lt_self hη₁).le⟩
            have hd_lt := hball₁ w₂ hw₂_cc1 hw12
            rw [← hs_raw_eq w₂ hw₂_cc1, ← hs_raw_eq w₁ hw₁_cc1,
              Γ₁.graph.dist_edgeMap_eq_min e (hs_raw_mem w₂ hw₂_cc1) (hs_raw_mem w₁ hw₁_cc1)]
              at hd_lt
            have hdet : min (s_raw w₁) (L - s_raw w₁) ≤
                L - |s_raw w₂ - s_raw w₁| + D := by
              rcases le_total (s_raw w₁) (s_raw w₂) with h12 | h21
              · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
                linarith [(hs_raw_mem w₂ hw₂_cc1).2, min_le_left (s_raw w₁) (L - s_raw w₁)]
              · rw [abs_of_nonpos (sub_nonpos.mpr h21)]
                linarith [(hs_raw_mem w₂ hw₂_cc1).1, min_le_right (s_raw w₁) (L - s_raw w₁)]
            have hlt1 : r_end ≤ min (s_raw w₁) (L - s_raw w₁) := min_le_right _ _
            have hlt_B : min |s_raw w₁ - s_raw w₂| (L - |s_raw w₁ - s_raw w₂| + D) <
                L - |s_raw w₁ - s_raw w₂| + D := by
              dsimp only [L, D] at hd_lt ⊢
              rw [abs_sub_comm] at hdet
              exact hd_lt.trans_le (hlt1.trans hdet)
            have hA_lt_B := (min_lt_iff.mp hlt_B).resolve_right (lt_irrefl _)
            rw [min_eq_left hA_lt_B.le, abs_sub_comm] at hd_lt
            rw [Real.dist_eq]
            exact hd_lt.trans_le (min_le_left _ _)
          have h_edge_chart : ∃ (η₂ : ℝ) (s : ℝ → ℝ),
              0 < η₂ ∧ η₂ ≤ η ∧
              (∀ w ∈ Set.Icc 0 η₂, s w ∈ Set.Icc 0 L) ∧
              (∀ w ∈ Set.Icc 0 η₂, Γ₁.graph.edgeMap e (s w) = α w) ∧
              (∀ w ∈ Set.Icc 0 η₂, |s w - s 0| = (d : ℝ) * w) ∧
              ContinuousOn s (Set.Icc 0 η₂) := by
            have h0_cc1 : 0 ∈ Set.Icc 0 η₁ := ⟨le_rfl, hη₁.le⟩
            have hcont_of_abs : ∀ (η₂ : ℝ) (s : ℝ → ℝ), 0 < η₂ → η₂ ≤ η₁ / 2 →
                (∀ w ∈ Set.Ioc 0 η₂, s w = s_raw w) →
                (∀ w ∈ Set.Icc 0 η₂, |s w - s 0| = (d : ℝ) * w) →
                ContinuousOn s (Set.Icc 0 η₂) := by
              intro η₂ s hη₂ hη₂_half hagree habs
              rw [Metric.continuousOn_iff]
              intro w₁ hw₁ ε' hε'
              rcases eq_or_lt_of_le hw₁.1 with rfl | hw₁_pos
              · refine ⟨ε' / (d : ℝ), div_pos hε' hd_rpos_α, fun w₂ hw₂ hw12 ↦ ?_⟩
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hw₂.1] at hw12
                rw [Real.dist_eq, habs w₂ hw₂]
                exact (mul_lt_mul_of_pos_left hw12 hd_rpos_α).trans_eq
                  (mul_div_cancel₀ ε' hd_rpos_α.ne')
              · obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousOn_iff.mp
                  (hs_raw_cont_ioc.mono
                    (fun (z : ℝ) (hz : z ∈ Set.Ioc 0 η₂) ↦ ⟨hz.1, hz.2.trans hη₂_half⟩))
                  w₁ ⟨hw₁_pos, hw₁.2⟩ ε' hε'
                refine ⟨min (w₁ / 2) δ₁, lt_min (half_pos hw₁_pos) hδ₁, fun w₂ hw₂ hw12 ↦ ?_⟩
                rw [Real.dist_eq] at hw12
                have hw₂_pos : 0 < w₂ := by
                  have := (abs_lt.mp (hw12.trans_le (min_le_left _ _))).1; linarith
                rw [hagree w₁ ⟨hw₁_pos, hw₁.2⟩, hagree w₂ ⟨hw₂_pos, hw₂.2⟩]
                exact hball₁ w₂ ⟨hw₂_pos, hw₂.2⟩
                  (hw12.trans_le (min_le_right _ _))
            have hraw_min : ∀ {η₂ : ℝ}, η₂ ≤ η₁ / 2 → ∀ w ∈ Set.Icc 0 η₂,
                min |s_raw w - s_raw 0| (L - |s_raw w - s_raw 0| + D) = (d : ℝ) * w := by
              intro η₂ hη₂_half w hw
              have hw1 : w ∈ Set.Icc 0 η₁ :=
                ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩
              have hd := hα_d w ⟨hw.1, hw.2.trans
                (hη₂_half.trans ((half_lt_self hη₁).le.trans hη₁_le))⟩
              rw [← hs_raw_eq 0 h0_cc1, ← hs_raw_eq w hw1,
                Γ₁.graph.dist_edgeMap_eq_min e (hs_raw_mem 0 h0_cc1) (hs_raw_mem w hw1)] at hd
              exact hd
            by_cases hs0_oo : s_raw 0 ∈ Set.Ioo 0 L
            · let m₀ := min (s_raw 0) (L - s_raw 0)
              have hm₀ : 0 < m₀ := lt_min hs0_oo.1 (sub_pos.mpr hs0_oo.2)
              let η₂ := min (η₁ / 2) (m₀ / (2 * ((d : ℝ) + 1)))
              have hη₂ : 0 < η₂ := lt_min (half_pos hη₁) (div_pos hm₀ (by linarith))
              have hη₂_half : η₂ ≤ η₁ / 2 := min_le_left _ _
              have hη₂_le_η : η₂ ≤ η := hη₂_half.trans ((half_lt_self hη₁).le.trans hη₁_le)
              have hdη₂ : (d : ℝ) * η₂ < m₀ := by
                have h1 : η₂ ≤ m₀ / (2 * ((d : ℝ) + 1)) := min_le_right _ _
                have h2 : η₂ * (2 * ((d : ℝ) + 1)) ≤ m₀ := (le_div_iff₀ (by linarith)).mp h1
                nlinarith [hη₂, hm₀]
              have habs : ∀ w ∈ Set.Icc 0 η₂, |s_raw w - s_raw 0| = (d : ℝ) * w := by
                intro w hw
                have hw1 : w ∈ Set.Icc 0 η₁ :=
                  ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩
                have hm := hraw_min hη₂_half w hw
                have hdw_lt : (d : ℝ) * w < m₀ :=
                  (mul_le_mul_of_nonneg_left hw.2 hd_rpos_α.le).trans_lt hdη₂
                have hother : m₀ ≤ L - |s_raw w - s_raw 0| + D := by
                  rcases le_total (s_raw 0) (s_raw w) with h12 | h21
                  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
                    linarith [(hs_raw_mem w hw1).2, min_le_left (s_raw 0) (L - s_raw 0)]
                  · rw [abs_of_nonpos (sub_nonpos.mpr h21)]
                    linarith [(hs_raw_mem w hw1).1, min_le_right (s_raw 0) (L - s_raw 0)]
                have hlt_B : min |s_raw w - s_raw 0| (L - |s_raw w - s_raw 0| + D) <
                    L - |s_raw w - s_raw 0| + D := hm.symm ▸ hdw_lt.trans_le hother
                have hA_lt := (min_lt_iff.mp hlt_B).resolve_right (lt_irrefl _)
                rw [min_eq_left hA_lt.le] at hm
                exact hm
              exact ⟨η₂, s_raw, hη₂, hη₂_le_η,
                fun w hw ↦ hs_raw_mem w ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩,
                fun w hw ↦ hs_raw_eq w ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩,
                habs, hcont_of_abs η₂ s_raw hη₂ hη₂_half (fun _ _ ↦ rfl) habs⟩
            · let η₂ := min (η₁ / 2) (L / (4 * ((d : ℝ) + 1)))
              have hη₂ : 0 < η₂ := lt_min (half_pos hη₁) (div_pos hLpos (by linarith))
              have hη₂_half : η₂ ≤ η₁ / 2 := min_le_left _ _
              have hη₂_le_η : η₂ ≤ η := hη₂_half.trans ((half_lt_self hη₁).le.trans hη₁_le)
              have hdη₂ : (d : ℝ) * η₂ < L / 4 := by
                have h1 : η₂ ≤ L / (4 * ((d : ℝ) + 1)) := min_le_right _ _
                have h2 : η₂ * (4 * ((d : ℝ) + 1)) ≤ L := (le_div_iff₀ (by linarith)).mp h1
                nlinarith [hη₂, hLpos]
              have h_ne_half : ∀ w ∈ Set.Ioc 0 η₂, |s_raw w - s_raw 0| ≠ L / 2 := by
                intro w hw hhalf
                have hm := hraw_min hη₂_half w ⟨hw.1.le, hw.2⟩
                rw [hhalf] at hm
                have hdw : (d : ℝ) * w < L / 4 :=
                  (mul_le_mul_of_nonneg_left hw.2 hd_rpos_α.le).trans_lt hdη₂
                have hmin_ge : L / 2 ≤ min (L / 2) (L - L / 2 + D) :=
                  le_min le_rfl (by linarith)
                linarith
              have hcont_abs : ContinuousOn (fun w ↦ |s_raw w - s_raw 0|) (Set.Ioc 0 η₂) :=
                ((hs_raw_cont_ioc.mono
                  (fun (z : ℝ) (hz : z ∈ Set.Ioc 0 η₂) ↦ ⟨hz.1, hz.2.trans hη₂_half⟩)).sub
                  continuousOn_const).abs
              have hconn2 := (isConnected_Ioc hη₂).image
                (fun w ↦ |s_raw w - s_raw 0|) hcont_abs
              have hhalf_not : L / 2 ∉ (fun w ↦ |s_raw w - s_raw 0|) '' Set.Ioc 0 η₂ := by
                rintro ⟨w, hw, hw0⟩; exact h_ne_half w hw hw0
              have hend2 : η₂ ∈ Set.Ioc 0 η₂ := ⟨hη₂, le_rfl⟩
              rcases lt_or_gt_of_ne (h_ne_half η₂ hend2) with hlt_half | hgt_half
              · have habs : ∀ w ∈ Set.Icc 0 η₂, |s_raw w - s_raw 0| = (d : ℝ) * w := by
                  intro w hw
                  rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
                  · simp
                  · have hw_ioc : w ∈ Set.Ioc 0 η₂ := ⟨hw_pos, hw.2⟩
                    have hw_lt : |s_raw w - s_raw 0| < L / 2 := by
                      by_contra hge; push Not at hge
                      have hw_gt : L / 2 < |s_raw w - s_raw 0| :=
                        lt_of_le_of_ne hge (h_ne_half w hw_ioc).symm
                      exact hhalf_not (hconn2.isPreconnected.Icc_subset
                        (Set.mem_image_of_mem _ hend2) (Set.mem_image_of_mem _ hw_ioc)
                        ⟨hlt_half.le, hw_gt.le⟩)
                    have hm := hraw_min hη₂_half w hw
                    have hdw : (d : ℝ) * w < L / 4 :=
                      (mul_le_mul_of_nonneg_left hw.2 hd_rpos_α.le).trans_lt hdη₂
                    have hlt_B : min |s_raw w - s_raw 0| (L - |s_raw w - s_raw 0| + D) <
                        L - |s_raw w - s_raw 0| + D := by linarith [hm]
                    have hA_lt := (min_lt_iff.mp hlt_B).resolve_right (lt_irrefl _)
                    rw [min_eq_left hA_lt.le] at hm
                    exact hm
                exact ⟨η₂, s_raw, hη₂, hη₂_le_η,
                  fun w hw ↦ hs_raw_mem w ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩,
                  fun w hw ↦ hs_raw_eq w ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩,
                  habs, hcont_of_abs η₂ s_raw hη₂ hη₂_half (fun _ _ ↦ rfl) habs⟩
              · have h_far : ∀ w ∈ Set.Ioc 0 η₂,
                    L - |s_raw w - s_raw 0| + D = (d : ℝ) * w := by
                  intro w hw
                  have hw_gt : L / 2 < |s_raw w - s_raw 0| := by
                    by_contra hle; push Not at hle
                    have hw_lt : |s_raw w - s_raw 0| < L / 2 :=
                      lt_of_le_of_ne hle (h_ne_half w hw)
                    exact hhalf_not (hconn2.isPreconnected.Icc_subset
                      (Set.mem_image_of_mem _ hw) (Set.mem_image_of_mem _ hend2)
                      ⟨hw_lt.le, hgt_half.le⟩)
                  have hm := hraw_min hη₂_half w ⟨hw.1.le, hw.2⟩
                  have hdw : (d : ℝ) * w < L / 4 :=
                    (mul_le_mul_of_nonneg_left hw.2 hd_rpos_α.le).trans_lt hdη₂
                  have hlt_A : min |s_raw w - s_raw 0| (L - |s_raw w - s_raw 0| + D) <
                      |s_raw w - s_raw 0| := by linarith [hm]
                  have hB_lt := (min_lt_iff.mp hlt_A).resolve_left (lt_irrefl _)
                  rw [min_eq_right hB_lt.le] at hm
                  exact hm
                have hD0 : D = 0 := by
                  by_contra hD_ne
                  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD_ne)
                  let w₀ := min η₂ (D / (2 * ((d : ℝ) + 1)))
                  have hw₀_ioc : w₀ ∈ Set.Ioc 0 η₂ :=
                    ⟨lt_min hη₂ (div_pos hD_pos (by linarith)), min_le_left _ _⟩
                  have hw₁ : w₀ ∈ Set.Icc 0 η₁ :=
                    ⟨hw₀_ioc.1.le, hw₀_ioc.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩
                  have habs_le : |s_raw w₀ - s_raw 0| ≤ L := by
                    rw [abs_le]; constructor <;>
                      linarith [(hs_raw_mem 0 h0_cc1).1, (hs_raw_mem 0 h0_cc1).2,
                        (hs_raw_mem w₀ hw₁).1, (hs_raw_mem w₀ hw₁).2]
                  have hdw₀ : (d : ℝ) * w₀ < D := by
                    have h1 : w₀ ≤ D / (2 * ((d : ℝ) + 1)) := min_le_right _ _
                    have h2 : w₀ * (2 * ((d : ℝ) + 1)) ≤ D := (le_div_iff₀ (by linarith)).mp h1
                    nlinarith [hw₀_ioc.1, hD_pos]
                  linarith [h_far w₀ hw₀_ioc]
                have hsrc_tgt : Γ₁.graph.src e = Γ₁.graph.tgt e :=
                  Point.vertex.inj (dist_eq_zero.mp hD0)
                have hend_eq : Γ₁.graph.edgeMap e L = Γ₁.graph.edgeMap e 0 := by
                  rw [Γ₁.graph.edgeMap_edgeLen, Γ₁.graph.edgeMap_zero, hsrc_tgt]
                let s0_alt : ℝ := L - s_raw 0
                let s : ℝ → ℝ := fun w ↦ if w = 0 then s0_alt else s_raw w
                have hs0_cases : s_raw 0 = 0 ∨ s_raw 0 = L := by
                  rcases eq_or_lt_of_le (hs_raw_mem 0 h0_cc1).1 with h0' | h0'
                  · exact Or.inl h0'.symm
                  · rcases eq_or_lt_of_le (hs_raw_mem 0 h0_cc1).2 with hL' | hL'
                    · exact Or.inr hL'
                    · exact absurd ⟨h0', hL'⟩ hs0_oo
                have hs_eq0 : Γ₁.graph.edgeMap e s0_alt = α 0 := by
                  rcases hs0_cases with h0' | hL'
                  · dsimp [s0_alt]; rw [h0', sub_zero, hend_eq]
                    conv_lhs => rw [← h0']
                    exact hs_raw_eq 0 h0_cc1
                  · dsimp [s0_alt]; rw [hL', sub_self, ← hend_eq]
                    conv_lhs => rw [← hL']
                    exact hs_raw_eq 0 h0_cc1
                have hs_mem' : ∀ w ∈ Set.Icc 0 η₂, s w ∈ Set.Icc 0 L := by
                  intro w hw
                  dsimp [s]; split_ifs with hw0
                  · dsimp [s0_alt]
                    exact ⟨sub_nonneg.mpr (hs_raw_mem 0 h0_cc1).2,
                      sub_le_self L (hs_raw_mem 0 h0_cc1).1⟩
                  · exact hs_raw_mem w ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩
                have hs_eq' : ∀ w ∈ Set.Icc 0 η₂, Γ₁.graph.edgeMap e (s w) = α w := by
                  intro w hw
                  dsimp [s]; split_ifs with hw0
                  · subst hw0; exact hs_eq0
                  · exact hs_raw_eq w ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩
                have habs : ∀ w ∈ Set.Icc 0 η₂, |s w - s 0| = (d : ℝ) * w := by
                  intro w hw
                  rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
                  · simp
                  · have hw_ne : w ≠ 0 := hw_pos.ne'
                    have hf := h_far w ⟨hw_pos, hw.2⟩
                    rw [hD0, add_zero] at hf
                    have hs_val : s w - s 0 = s_raw w - (L - s_raw 0) := by
                      simp [s, hw_ne, s0_alt]
                    rw [hs_val]
                    rcases hs0_cases with h0' | hL'
                    · rw [h0', sub_zero] at hf ⊢
                      rw [abs_of_nonneg (hs_raw_mem w
                        ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩).1] at hf
                      rw [abs_of_nonpos (sub_nonpos.mpr (hs_raw_mem w
                        ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩).2)]
                      linarith
                    · rw [hL'] at hf ⊢
                      rw [sub_self, sub_zero]
                      rw [abs_of_nonpos (sub_nonpos.mpr (hs_raw_mem w
                        ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩).2)] at hf
                      rw [abs_of_nonneg (hs_raw_mem w
                        ⟨hw.1, hw.2.trans (hη₂_half.trans (half_lt_self hη₁).le)⟩).1]
                      linarith
                exact ⟨η₂, s, hη₂, hη₂_le_η, hs_mem', hs_eq', habs,
                  hcont_of_abs η₂ s hη₂ hη₂_half
                    (fun w hw ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw.1.ne') habs⟩
          obtain ⟨η₂, s, hη₂, hη₂_le_η, hs_mem, hs_eq, hs_abs, hs_cont⟩ := h_edge_chart
          have hs_mon : (∀ w ∈ Set.Icc 0 η₂, s w = s 0 + (d : ℝ) * w) ∨
              (∀ w ∈ Set.Icc 0 η₂, s w = s 0 - (d : ℝ) * w) :=
            linear_of_continuousOn_abs_sub_eq hη₂ hd_rpos_α hs_cont hs_abs
          have hs_inj : Set.InjOn s (Set.Icc 0 η₂) := by
            intro w₁ hw₁ w₂ hw₂ h12
            rcases hs_mon with hplus | hminus
            · rw [hplus w₁ hw₁, hplus w₂ hw₂] at h12
              exact mul_left_cancel₀ hd_rpos_α.ne' (add_left_cancel h12)
            · rw [hminus w₁ hw₁, hminus w₂ hw₂] at h12
              have : (d : ℝ) * w₁ = (d : ℝ) * w₂ := by linarith
              exact mul_left_cancel₀ hd_rpos_α.ne' this
          have avoids_s_vals : ∀ (T : Finset ℝ), ∃ η₃ > 0, η₃ ≤ η₂ ∧
              ∀ w ∈ Set.Ioc 0 η₃, s w ∉ (↑T : Set ℝ) := by
            intro T
            let W_bad : Finset ℝ :=
              (T.attach.filter (fun y : {y : ℝ // y ∈ T} ↦ ∃ w ∈ Set.Icc 0 η₂, s w = y.1)).image
                (fun y ↦ if h : ∃ w ∈ Set.Icc 0 η₂, s w = y.1 then h.choose else 0)
            let Wpos := W_bad.filter (fun z ↦ 0 < z)
            by_cases hne : Wpos.Nonempty
            · refine ⟨min η₂ (Wpos.min' hne / 2), lt_min hη₂ (half_pos (Finset.mem_filter.mp
                (Wpos.min'_mem hne)).2), min_le_left _ _, fun w hw hsw ↦ ?_⟩
              have hex : ∃ z ∈ Set.Icc 0 η₂, s z = s w :=
                ⟨w, ⟨hw.1.le, hw.2.trans (min_le_left _ _)⟩, rfl⟩
              have hz_eq : hex.choose = w :=
                hs_inj hex.choose_spec.1 ⟨hw.1.le, hw.2.trans (min_le_left _ _)⟩
                  hex.choose_spec.2
              have hw_wb : w ∈ W_bad := by
                rw [Finset.mem_image]
                refine ⟨⟨s w, Finset.mem_coe.mp hsw⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hex⟩, ?_⟩
                simp only [hex, ↓reduceDIte, hz_eq]
              have hw_sp : w ∈ Wpos := Finset.mem_filter.mpr ⟨hw_wb, hw.1⟩
              have hle := Wpos.min'_le w hw_sp
              have hle2 : w ≤ Wpos.min' hne / 2 := hw.2.trans (min_le_right _ _)
              linarith [(Finset.mem_filter.mp (Wpos.min'_mem hne)).2]
            · refine ⟨η₂, hη₂, le_rfl, fun w hw hsw ↦ ?_⟩
              have hex : ∃ z ∈ Set.Icc 0 η₂, s z = s w := ⟨w, ⟨hw.1.le, hw.2⟩, rfl⟩
              have hz_eq : hex.choose = w := hs_inj hex.choose_spec.1 ⟨hw.1.le, hw.2⟩
                hex.choose_spec.2
              have hw_wb : w ∈ W_bad := by
                rw [Finset.mem_image]
                refine ⟨⟨s w, Finset.mem_coe.mp hsw⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hex⟩, ?_⟩
                simp only [hex, ↓reduceDIte, hz_eq]
              exact hne ⟨w, Finset.mem_filter.mpr ⟨hw_wb, hw.1⟩⟩
          let o := φ_fin (γ t₀.1)
          by_cases ho_e : o ∈ Γ₁.graph.openEdgeSet e
          · rcases ho_e with ⟨s₀, hs₀⟩
            let D := dist (.vertex (Γ₁.graph.src e) : Γ₁.graph.Point) (.vertex (Γ₁.graph.tgt e))
            let T_breaks : Finset ℝ := {s₀.1, s₀.1 + (L + D) / 2, s₀.1 - (L + D) / 2}
            obtain ⟨η₃, hη₃, hη₃_le, hno_brk⟩ := avoids_s_vals T_breaks
            have hη₃_le_η : η₃ ≤ η := hη₃_le.trans hη₂_le_η
            have hhalf_ioc : η₃ / 2 ∈ Set.Ioc 0 η₃ := ⟨half_pos hη₃, (half_lt_self hη₃).le⟩
            have hend_ioc : η₃ ∈ Set.Ioc 0 η₃ := ⟨hη₃, le_rfl⟩
            have h_dist_formula : ∀ w ∈ Set.Ioc 0 η₃,
                dist o (α w) = min |s w - s₀.1| (L - |s w - s₀.1| + D) := by
              intro w hw
              rw [← hs_eq w ⟨hw.1.le, hw.2.trans hη₃_le⟩, ← hs₀, ← Γ₁.graph.edgeMap_coe_Ioo e s₀,
                Γ₁.graph.dist_edgeMap_eq_min e ⟨s₀.2.1.le, s₀.2.2.le⟩
                  (hs_mem w ⟨hw.1.le, hw.2.trans hη₃_le⟩)]
            have h_ne_s₀ : ∀ w ∈ Set.Ioc 0 η₃, s w - s₀.1 ≠ 0 := by
              intro w hw h0
              apply hno_brk w hw
              simp [T_breaks, sub_eq_zero.mp h0]
            have h_ne_mid : ∀ w ∈ Set.Ioc 0 η₃, |s w - s₀.1| - (L - |s w - s₀.1| + D) ≠ 0 := by
              intro w hw h0
              apply hno_brk w hw
              have habs_val : |s w - s₀.1| = (L + D) / 2 := by linarith
              simp only [T_breaks, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              rcases le_total s₀.1 (s w) with hge | hle
              · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at habs_val
                right; left; linarith
              · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs_val
                right; right; linarith
            have hs_const_sign : (∀ w ∈ Set.Ioc 0 η₃, 0 < s w - s₀.1) ∨
                (∀ w ∈ Set.Ioc 0 η₃, s w - s₀.1 < 0) := by
              have hconn := (isConnected_Ioc hη₃).image (fun w ↦ s w - s₀.1)
                ((hs_cont.sub continuousOn_const).mono
                  (fun w hw ↦ ⟨hw.1.le, hw.2.trans hη₃_le⟩))
              have h0_not : (0 : ℝ) ∉ (fun w ↦ s w - s₀.1) '' Set.Ioc 0 η₃ := by
                rintro ⟨w, hw, hw0⟩; exact h_ne_s₀ w hw hw0
              rcases lt_or_gt_of_ne (h_ne_s₀ η₃ hend_ioc) with hneg | hpos
              · right; intro w hw
                by_contra hge; push Not at hge
                have hw_gt : 0 < s w - s₀.1 := lt_of_le_of_ne hge (h_ne_s₀ w hw).symm
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem _ hend_ioc) (Set.mem_image_of_mem _ hw)
                  ⟨hneg.le, hw_gt.le⟩)
              · left; intro w hw
                by_contra hle; push Not at hle
                have hw_lt : s w - s₀.1 < 0 := lt_of_le_of_ne hle (h_ne_s₀ w hw)
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem _ hw) (Set.mem_image_of_mem _ hend_ioc)
                  ⟨hw_lt.le, hpos.le⟩)
            have hm_const_sign :
                (∀ w ∈ Set.Ioc 0 η₃, |s w - s₀.1| ≤ L - |s w - s₀.1| + D) ∨
                (∀ w ∈ Set.Ioc 0 η₃, L - |s w - s₀.1| + D ≤ |s w - s₀.1|) := by
              let f_m : ℝ → ℝ := fun w ↦ |s w - s₀.1| - (L - |s w - s₀.1| + D)
              have hcont_m : ContinuousOn f_m (Set.Ioc 0 η₃) :=
                (((hs_cont.sub continuousOn_const).abs).sub
                  (continuousOn_const.sub ((hs_cont.sub continuousOn_const).abs) |>.add
                    continuousOn_const)).mono (fun w hw ↦ ⟨hw.1.le, hw.2.trans hη₃_le⟩)
              have hconn := (isConnected_Ioc hη₃).image f_m hcont_m
              have h0_not : (0 : ℝ) ∉ f_m '' Set.Ioc 0 η₃ := by
                rintro ⟨w, hw, hw0⟩; exact h_ne_mid w hw hw0
              rcases lt_or_gt_of_ne (h_ne_mid η₃ hend_ioc) with hneg | hpos
              · left; intro w hw
                by_contra hgt; push Not at hgt
                have hw_gt : 0 < f_m w := by dsimp [f_m]; linarith
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem f_m hend_ioc) (Set.mem_image_of_mem f_m hw)
                  ⟨hneg.le, hw_gt.le⟩)
              · right; intro w hw
                by_contra hlt; push Not at hlt
                have hw_lt : f_m w < 0 := by dsimp [f_m]; linarith
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem f_m hw) (Set.mem_image_of_mem f_m hend_ioc)
                  ⟨hw_lt.le, hpos.le⟩)
            have hs_step : |s η₃ - s (η₃ / 2)| = (d : ℝ) * (η₃ / 2) := by
              have h1 : η₃ / 2 ∈ Set.Icc 0 η₂ :=
                ⟨(half_pos hη₃).le, (half_lt_self hη₃).le.trans hη₃_le⟩
              have h2 : η₃ ∈ Set.Icc 0 η₂ := ⟨hη₃.le, hη₃_le⟩
              rcases hs_mon with hplus | hminus
              · rw [hplus η₃ h2, hplus (η₃ / 2) h1]
                have : s 0 + (d : ℝ) * η₃ - (s 0 + (d : ℝ) * (η₃ / 2)) =
                    (d : ℝ) * (η₃ / 2) := by ring
                rw [this, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₃))]
              · rw [hminus η₃ h2, hminus (η₃ / 2) h1]
                have : s 0 - (d : ℝ) * η₃ - (s 0 - (d : ℝ) * (η₃ / 2)) =
                    -((d : ℝ) * (η₃ / 2)) := by ring
                rw [this, abs_neg, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₃))]
            have hdiff_d : |dist o (α η₃) - dist o (α (η₃ / 2))| = (d : ℝ) * (η₃ / 2) := by
              rw [h_dist_formula η₃ hend_ioc, h_dist_formula (η₃ / 2) hhalf_ioc]
              rcases hm_const_sign with hm1 | hm2
              · rw [min_eq_left (hm1 η₃ hend_ioc), min_eq_left (hm1 (η₃ / 2) hhalf_ioc)]
                rcases hs_const_sign with hs1 | hs2
                · rw [abs_of_pos (hs1 η₃ hend_ioc), abs_of_pos (hs1 (η₃ / 2) hhalf_ioc)]
                  have : s η₃ - s₀.1 - (s (η₃ / 2) - s₀.1) = s η₃ - s (η₃ / 2) := by ring
                  rw [this]; exact hs_step
                · rw [abs_of_neg (hs2 η₃ hend_ioc), abs_of_neg (hs2 (η₃ / 2) hhalf_ioc)]
                  have : -(s η₃ - s₀.1) - -(s (η₃ / 2) - s₀.1) = -(s η₃ - s (η₃ / 2)) := by ring
                  rw [this, abs_neg]; exact hs_step
              · rw [min_eq_right (hm2 η₃ hend_ioc), min_eq_right (hm2 (η₃ / 2) hhalf_ioc)]
                rcases hs_const_sign with hs1 | hs2
                · rw [abs_of_pos (hs1 η₃ hend_ioc), abs_of_pos (hs1 (η₃ / 2) hhalf_ioc)]
                  have : L - (s η₃ - s₀.1) + D - (L - (s (η₃ / 2) - s₀.1) + D) =
                      -(s η₃ - s (η₃ / 2)) := by ring
                  rw [this, abs_neg]; exact hs_step
                · rw [abs_of_neg (hs2 η₃ hend_ioc), abs_of_neg (hs2 (η₃ / 2) hhalf_ioc)]
                  have : L - -(s η₃ - s₀.1) + D - (L - -(s (η₃ / 2) - s₀.1) + D) =
                      s η₃ - s (η₃ / 2) := by ring
                  rw [this]; exact hs_step
            have hdiff_side := hside_const_sign hη₃ hη₃_le_η
            have hmul_eq : (d : ℝ) * (η₃ / 2) = (d_side : ℝ) * (η₃ / 2) :=
              hdiff_d.symm.trans hdiff_side
            exact Nat.cast_injective (mul_right_cancel₀ (half_pos hη₃).ne' hmul_eq)
          · let A := dist o (.vertex (Γ₁.graph.src e))
            let B := dist o (.vertex (Γ₁.graph.tgt e)) + L
            obtain ⟨η₃, hη₃, hη₃_le, hno_brk⟩ := avoids_s_vals {(B - A) / 2}
            have hη₃_le_η : η₃ ≤ η := hη₃_le.trans hη₂_le_η
            have hhalf_ioc : η₃ / 2 ∈ Set.Ioc 0 η₃ := ⟨half_pos hη₃, (half_lt_self hη₃).le⟩
            have hend_ioc : η₃ ∈ Set.Ioc 0 η₃ := ⟨hη₃, le_rfl⟩
            have h_dist_formula : ∀ w ∈ Set.Ioc 0 η₃, dist o (α w) = min (A + s w) (B - s w) := by
              intro w hw
              rw [← hs_eq w ⟨hw.1.le, hw.2.trans hη₃_le⟩,
                dist_edgeMap_of_notMem_openEdgeSet Γ₁ o e ho_e
                  (hs_mem w ⟨hw.1.le, hw.2.trans hη₃_le⟩)]
              simp [A, B, L, sub_eq_add_neg, add_assoc, add_left_comm]
            have hm_const_sign :
                (∀ w ∈ Set.Ioc 0 η₃, A + s w ≤ B - s w) ∨
                (∀ w ∈ Set.Ioc 0 η₃, B - s w ≤ A + s w) := by
              let f_m : ℝ → ℝ := fun w ↦ (A + s w) - (B - s w)
              have hcont_m : ContinuousOn f_m (Set.Ioc 0 η₃) :=
                ((continuousOn_const.add hs_cont).sub
                  (continuousOn_const.sub hs_cont)).mono
                  (fun w hw ↦ ⟨hw.1.le, hw.2.trans hη₃_le⟩)
              have h_nz : ∀ w ∈ Set.Ioc 0 η₃, f_m w ≠ 0 := by
                intro w hw h0
                apply hno_brk w hw
                simp only [Finset.coe_singleton, Set.mem_singleton_iff]
                dsimp [f_m] at h0; linarith
              have hconn := (isConnected_Ioc hη₃).image f_m hcont_m
              have h0_not : (0 : ℝ) ∉ f_m '' Set.Ioc 0 η₃ := by
                rintro ⟨w, hw, hw0⟩; exact h_nz w hw hw0
              rcases lt_or_gt_of_ne (h_nz η₃ hend_ioc) with hneg | hpos
              · left; intro w hw
                by_contra hgt; push Not at hgt
                have hw_gt : 0 < f_m w := by dsimp [f_m]; linarith
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem f_m hend_ioc) (Set.mem_image_of_mem f_m hw)
                  ⟨hneg.le, hw_gt.le⟩)
              · right; intro w hw
                by_contra hlt; push Not at hlt
                have hw_lt : f_m w < 0 := by dsimp [f_m]; linarith
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem f_m hw) (Set.mem_image_of_mem f_m hend_ioc)
                  ⟨hw_lt.le, hpos.le⟩)
            have hs_step : |s η₃ - s (η₃ / 2)| = (d : ℝ) * (η₃ / 2) := by
              have h1 : η₃ / 2 ∈ Set.Icc 0 η₂ :=
                ⟨(half_pos hη₃).le, (half_lt_self hη₃).le.trans hη₃_le⟩
              have h2 : η₃ ∈ Set.Icc 0 η₂ := ⟨hη₃.le, hη₃_le⟩
              rcases hs_mon with hplus | hminus
              · rw [hplus η₃ h2, hplus (η₃ / 2) h1]
                have : s 0 + (d : ℝ) * η₃ - (s 0 + (d : ℝ) * (η₃ / 2)) =
                    (d : ℝ) * (η₃ / 2) := by ring
                rw [this, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₃))]
              · rw [hminus η₃ h2, hminus (η₃ / 2) h1]
                have : s 0 - (d : ℝ) * η₃ - (s 0 - (d : ℝ) * (η₃ / 2)) =
                    -((d : ℝ) * (η₃ / 2)) := by ring
                rw [this, abs_neg, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₃))]
            have hdiff_d : |dist o (α η₃) - dist o (α (η₃ / 2))| = (d : ℝ) * (η₃ / 2) := by
              rw [h_dist_formula η₃ hend_ioc, h_dist_formula (η₃ / 2) hhalf_ioc]
              rcases hm_const_sign with hm1 | hm2
              · rw [min_eq_left (hm1 η₃ hend_ioc), min_eq_left (hm1 (η₃ / 2) hhalf_ioc)]
                have : A + s η₃ - (A + s (η₃ / 2)) = s η₃ - s (η₃ / 2) := by ring
                rw [this]; exact hs_step
              · rw [min_eq_right (hm2 η₃ hend_ioc), min_eq_right (hm2 (η₃ / 2) hhalf_ioc)]
                have : B - s η₃ - (B - s (η₃ / 2)) = -(s η₃ - s (η₃ / 2)) := by ring
                rw [this, abs_neg]; exact hs_step
            have hdiff_side := hside_const_sign hη₃ hη₃_le_η
            have hmul_eq : (d : ℝ) * (η₃ / 2) = (d_side : ℝ) * (η₃ / 2) :=
              hdiff_d.symm.trans hdiff_side
            exact Nat.cast_injective (mul_right_cancel₀ (half_pos hη₃).ne' hmul_eq)
        | ray r s_mid =>
          have h_all_r : ∀ w ∈ Set.Ioo 0 η₁, α w ∈ Γ₁.graph.openRaySet r := by
            intro w hw
            by_contra hnot
            have hopen1 : IsOpen {z ∈ Set.Ioo 0 η₁ | α z ∈ Γ₁.graph.openRaySet r} :=
              hopen_sub (Γ₁.graph.isOpen_openRaySet r)
            have hopen2 : IsOpen {z ∈ Set.Ioo 0 η₁ | α z ∉ Γ₁.graph.openRaySet r} := by
              have : {z ∈ Set.Ioo 0 η₁ | α z ∉ Γ₁.graph.openRaySet r} =
                  Set.Ioo 0 η₁ ∩
                    ((⋃ e' : Γ₁.BEdge, {z ∈ Set.Ioo 0 η₁ | α z ∈ Γ₁.graph.openEdgeSet e'}) ∪
                     (⋃ (r' : Γ₁.Ray) (_ : r' ≠ r),
                       {z ∈ Set.Ioo 0 η₁ | α z ∈ Γ₁.graph.openRaySet r'})) := by
                ext z
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
                refine ⟨fun ⟨hz, hne⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hor⟩ ↦ ⟨hz, fun h ↦ ?_⟩⟩
                · cases hαz : α z with
                  | vertex v => exact absurd hαz (hno_vert' z ⟨hz.1, hz.2.le⟩ v)
                  | edge e' s' => exact Or.inl ⟨e', hz, ⟨s', rfl⟩⟩
                  | ray r' s' =>
                    exact Or.inr ⟨r', fun h ↦ hne (h ▸ ⟨s', hαz.symm⟩), hz, ⟨s', rfl⟩⟩
                · rcases h with ⟨s₁, hs₁⟩
                  rcases hor with ⟨e', _, ⟨s₂, hs₂⟩⟩ | ⟨r', hr'r, _, ⟨s₂, hs₂⟩⟩
                  · rw [← hs₁] at hs₂; cases hs₂
                  · rw [← hs₁] at hs₂; cases hs₂; exact hr'r rfl
              rw [this]
              refine isOpen_Ioo.inter (IsOpen.union
                (isOpen_iUnion fun e' ↦ hopen_sub (Γ₁.graph.isOpen_openEdgeSet e'))
                (isOpen_iUnion fun r' ↦ isOpen_iUnion fun _ ↦
                  hopen_sub (Γ₁.graph.isOpen_openRaySet r')))
            have hsub1 := hconn_oo.isPreconnected.subset_left_of_subset_union hopen1 hopen2
              (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
              (fun z hz ↦ by_cases (fun h : α z ∈ Γ₁.graph.openRaySet r ↦ Or.inl ⟨hz, h⟩)
                (fun h ↦ Or.inr ⟨hz, h⟩))
              ⟨η₁ / 2, hmid_oo, ⟨hmid_oo, ⟨s_mid, hmid_α.symm⟩⟩⟩
            exact hnot (hsub1 hw).2
          have hcl_r : ∀ w ∈ Set.Icc 0 η₁, α w ∈ Γ₁.graph.closedRaySet r := by
            intro w hw
            have hnhds : (𝓝[Set.Ioo 0 η₁] w).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by rw [hcl_oo]; exact hw)
            have hcw : ContinuousWithinAt α (Set.Ioo 0 η₁) w :=
              (hcont_α.continuousWithinAt ⟨hw.1, hw.2.trans hη₁_le⟩).mono
                (fun (z : ℝ) (hz : z ∈ Set.Ioo 0 η₁) ↦ ⟨hz.1.le, hz.2.le.trans hη₁_le⟩)
            exact (Γ₁.graph.isClosed_closedRaySet r).mem_of_tendsto hcw
              (by filter_upwards [self_mem_nhdsWithin] with z hz
                  exact Γ₁.graph.openRaySet_subset_closedRaySet r (h_all_r z hz))
          let s : ℝ → ℝ := fun w ↦
            if h : α w ∈ Γ₁.graph.closedRaySet r then h.choose else 0
          have hs_mem : ∀ w ∈ Set.Icc 0 η₁, 0 ≤ s w := by
            intro w hw
            have h := hcl_r w hw
            simp only [s, h, ↓reduceDIte]; exact h.choose_spec.1
          have hs_eq : ∀ w ∈ Set.Icc 0 η₁, Γ₁.graph.rayMap r (s w) = α w := by
            intro w hw
            have h := hcl_r w hw
            simp only [s, h, ↓reduceDIte]; exact h.choose_spec.2
          have hs_abs : ∀ w ∈ Set.Icc 0 η₁, |s w - s 0| = (d : ℝ) * w := by
            intro w hw
            have h0 : 0 ∈ Set.Icc 0 η₁ := ⟨le_rfl, hη₁.le⟩
            have hd := hα_d w ⟨hw.1, hw.2.trans hη₁_le⟩
            rw [← hs_eq 0 h0, ← hs_eq w hw,
              Γ₁.graph.dist_rayMap_eq_abs_sub r (hs_mem 0 h0) (hs_mem w hw)] at hd
            exact hd
          have hs_cont : ContinuousOn s (Set.Icc 0 η₁) := by
            rw [Metric.continuousOn_iff]
            intro w₁ hw₁ ε' hε'
            have hcont_η₁ : ContinuousOn α (Set.Icc 0 η₁) :=
              hcont_α.mono (fun (z : ℝ) (hz : z ∈ Set.Icc 0 η₁) ↦ ⟨hz.1, hz.2.trans hη₁_le⟩)
            obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousOn_iff.mp hcont_η₁ w₁ hw₁ ε' hε'
            refine ⟨δ₁, hδ₁, fun w₂ hw₂ hw12 ↦ ?_⟩
            have hd_lt := hball₁ w₂ hw₂ hw12
            rw [← hs_eq w₂ hw₂, ← hs_eq w₁ hw₁,
              Γ₁.graph.dist_rayMap_eq_abs_sub r (hs_mem w₂ hw₂) (hs_mem w₁ hw₁)] at hd_lt
            rw [Real.dist_eq, abs_sub_comm]; exact hd_lt
          have hs_mon : (∀ w ∈ Set.Icc 0 η₁, s w = s 0 + (d : ℝ) * w) ∨
              (∀ w ∈ Set.Icc 0 η₁, s w = s 0 - (d : ℝ) * w) :=
            linear_of_continuousOn_abs_sub_eq hη₁ hd_rpos_α hs_cont hs_abs
          have hs_inj : Set.InjOn s (Set.Icc 0 η₁) := by
            intro w₁ hw₁ w₂ hw₂ h12
            rcases hs_mon with hplus | hminus
            · rw [hplus w₁ hw₁, hplus w₂ hw₂] at h12
              exact mul_left_cancel₀ hd_rpos_α.ne' (add_left_cancel h12)
            · rw [hminus w₁ hw₁, hminus w₂ hw₂] at h12
              have : (d : ℝ) * w₁ = (d : ℝ) * w₂ := by linarith
              exact mul_left_cancel₀ hd_rpos_α.ne' this
          let o := φ_fin (γ t₀.1)
          by_cases ho_r : o ∈ Γ₁.graph.openRaySet r
          · rcases ho_r with ⟨s₀, hs₀⟩
            let η₃ := if hne : 0 < |s₀.1 - s 0| / (d : ℝ) ∧ |s₀.1 - s 0| / (d : ℝ) ≤ η₁
              then |s₀.1 - s 0| / (2 * (d : ℝ)) else η₁
            have hη₃ : 0 < η₃ := by
              dsimp [η₃]; split_ifs with h
              · have hpos_num : 0 < |s₀.1 - s 0| := (div_pos_iff_of_pos_right hd_rpos_α).mp h.1
                exact div_pos hpos_num (by linarith)
              · exact hη₁
            have hη₃_le_η₁ : η₃ ≤ η₁ := by
              dsimp [η₃]; split_ifs with h
              · have : |s₀.1 - s 0| / (2 * (d : ℝ)) = (|s₀.1 - s 0| / (d : ℝ)) / 2 := by ring
                linarith [h.1, h.2]
              · exact le_rfl
            have hη₃_le_η : η₃ ≤ η := hη₃_le_η₁.trans hη₁_le
            have hno_s₀ : ∀ w ∈ Set.Ioc 0 η₃, s w ≠ s₀.1 := by
              intro w hw hsw
              have h1 := hs_abs w ⟨hw.1.le, hw.2.trans hη₃_le_η₁⟩
              rw [hsw] at h1
              have hpos_diff : 0 < |s₀.1 - s 0| := by
                have := mul_pos hd_rpos_α hw.1; linarith
              have hw_eq : w = |s₀.1 - s 0| / (d : ℝ) :=
                (eq_div_iff hd_rpos_α.ne').mpr (by linarith)
              have hw_le_η₁ : w ≤ η₁ := (Set.mem_Ioc.mp hw).2.trans hη₃_le_η₁
              have hcond : 0 < |s₀.1 - s 0| / (d : ℝ) ∧ |s₀.1 - s 0| / (d : ℝ) ≤ η₁ :=
                ⟨div_pos hpos_diff hd_rpos_α, hw_eq ▸ hw_le_η₁⟩
              have hη₃_val : η₃ = |s₀.1 - s 0| / (2 * (d : ℝ)) := by
                dsimp [η₃]; split_ifs; rfl
              have : |s₀.1 - s 0| / (2 * (d : ℝ)) = (|s₀.1 - s 0| / (d : ℝ)) / 2 := by ring
              linarith [hw.2, hcond.1]
            have hhalf_ioc : η₃ / 2 ∈ Set.Ioc 0 η₃ := ⟨half_pos hη₃, (half_lt_self hη₃).le⟩
            have hend_ioc : η₃ ∈ Set.Ioc 0 η₃ := ⟨hη₃, le_rfl⟩
            have hs_const_sign : (∀ w ∈ Set.Ioc 0 η₃, 0 < s w - s₀.1) ∨
                (∀ w ∈ Set.Ioc 0 η₃, s w - s₀.1 < 0) := by
              have hconn := (isConnected_Ioc hη₃).image (fun w ↦ s w - s₀.1)
                ((hs_cont.sub continuousOn_const).mono
                  (fun w hw ↦ ⟨hw.1.le, hw.2.trans hη₃_le_η₁⟩))
              have h0_not : (0 : ℝ) ∉ (fun w ↦ s w - s₀.1) '' Set.Ioc 0 η₃ := by
                rintro ⟨w, hw, hw0⟩; exact hno_s₀ w hw (sub_eq_zero.mp hw0)
              rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hno_s₀ η₃ hend_ioc)) with hneg | hpos
              · right; intro w hw
                by_contra hge; push Not at hge
                have hw_gt : 0 < s w - s₀.1 :=
                  lt_of_le_of_ne hge (sub_ne_zero.mpr (hno_s₀ w hw)).symm
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem _ hend_ioc) (Set.mem_image_of_mem _ hw)
                  ⟨hneg.le, hw_gt.le⟩)
              · left; intro w hw
                by_contra hle; push Not at hle
                have hw_lt : s w - s₀.1 < 0 :=
                  lt_of_le_of_ne hle (sub_ne_zero.mpr (hno_s₀ w hw))
                exact h0_not (hconn.isPreconnected.Icc_subset
                  (Set.mem_image_of_mem _ hw) (Set.mem_image_of_mem _ hend_ioc)
                  ⟨hw_lt.le, hpos.le⟩)
            have hs_step : |s η₃ - s (η₃ / 2)| = (d : ℝ) * (η₃ / 2) := by
              have h1 : η₃ / 2 ∈ Set.Icc 0 η₁ :=
                ⟨(half_pos hη₃).le, (half_lt_self hη₃).le.trans hη₃_le_η₁⟩
              have h2 : η₃ ∈ Set.Icc 0 η₁ := ⟨hη₃.le, hη₃_le_η₁⟩
              rcases hs_mon with hplus | hminus
              · rw [hplus η₃ h2, hplus (η₃ / 2) h1]
                have : s 0 + (d : ℝ) * η₃ - (s 0 + (d : ℝ) * (η₃ / 2)) =
                    (d : ℝ) * (η₃ / 2) := by ring
                rw [this, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₃))]
              · rw [hminus η₃ h2, hminus (η₃ / 2) h1]
                have : s 0 - (d : ℝ) * η₃ - (s 0 - (d : ℝ) * (η₃ / 2)) =
                    -((d : ℝ) * (η₃ / 2)) := by ring
                rw [this, abs_neg, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₃))]
            have hdiff_d : |dist o (α η₃) - dist o (α (η₃ / 2))| = (d : ℝ) * (η₃ / 2) := by
              have hd1 : dist o (α η₃) = |s η₃ - s₀.1| := by
                rw [← hs_eq η₃ ⟨hη₃.le, hη₃_le_η₁⟩, ← hs₀, ← Γ₁.graph.rayMap_coe_Ioi r s₀,
                  Γ₁.graph.dist_rayMap_eq_abs_sub r s₀.2.le (hs_mem η₃ ⟨hη₃.le, hη₃_le_η₁⟩),
                  abs_sub_comm]
              have hd2 : dist o (α (η₃ / 2)) = |s (η₃ / 2) - s₀.1| := by
                rw [← hs_eq (η₃ / 2) ⟨(half_pos hη₃).le, (half_lt_self hη₃).le.trans hη₃_le_η₁⟩,
                  ← hs₀, ← Γ₁.graph.rayMap_coe_Ioi r s₀,
                  Γ₁.graph.dist_rayMap_eq_abs_sub r s₀.2.le
                    (hs_mem (η₃ / 2) ⟨(half_pos hη₃).le, (half_lt_self hη₃).le.trans hη₃_le_η₁⟩),
                  abs_sub_comm]
              rw [hd1, hd2]
              rcases hs_const_sign with hs1 | hs2
              · rw [abs_of_pos (hs1 η₃ hend_ioc), abs_of_pos (hs1 (η₃ / 2) hhalf_ioc)]
                have : s η₃ - s₀.1 - (s (η₃ / 2) - s₀.1) = s η₃ - s (η₃ / 2) := by ring
                rw [this]; exact hs_step
              · rw [abs_of_neg (hs2 η₃ hend_ioc), abs_of_neg (hs2 (η₃ / 2) hhalf_ioc)]
                have : -(s η₃ - s₀.1) - -(s (η₃ / 2) - s₀.1) = -(s η₃ - s (η₃ / 2)) := by ring
                rw [this, abs_neg]; exact hs_step
            have hdiff_side := hside_const_sign hη₃ hη₃_le_η
            have hmul_eq : (d : ℝ) * (η₃ / 2) = (d_side : ℝ) * (η₃ / 2) :=
              hdiff_d.symm.trans hdiff_side
            exact Nat.cast_injective (mul_right_cancel₀ (half_pos hη₃).ne' hmul_eq)
          · have hd1 : dist o (α η₁) = dist o (.vertex (Γ₁.graph.rayOrigin r)) + s η₁ := by
              rw [← hs_eq η₁ ⟨hη₁.le, le_rfl⟩,
                dist_rayMap_of_notMem_openRaySet Γ₁ o r ho_r (hs_mem η₁ ⟨hη₁.le, le_rfl⟩)]
            have hd2 : dist o (α (η₁ / 2)) =
                dist o (.vertex (Γ₁.graph.rayOrigin r)) + s (η₁ / 2) := by
              rw [← hs_eq (η₁ / 2) ⟨(half_pos hη₁).le, (half_lt_self hη₁).le⟩,
                dist_rayMap_of_notMem_openRaySet Γ₁ o r ho_r
                  (hs_mem (η₁ / 2) ⟨(half_pos hη₁).le, (half_lt_self hη₁).le⟩)]
            have hs_step : |s η₁ - s (η₁ / 2)| = (d : ℝ) * (η₁ / 2) := by
              have h1 : η₁ / 2 ∈ Set.Icc 0 η₁ := ⟨(half_pos hη₁).le, (half_lt_self hη₁).le⟩
              have h2 : η₁ ∈ Set.Icc 0 η₁ := ⟨hη₁.le, le_rfl⟩
              rcases hs_mon with hplus | hminus
              · rw [hplus η₁ h2, hplus (η₁ / 2) h1]
                have : s 0 + (d : ℝ) * η₁ - (s 0 + (d : ℝ) * (η₁ / 2)) =
                    (d : ℝ) * (η₁ / 2) := by ring
                rw [this, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₁))]
              · rw [hminus η₁ h2, hminus (η₁ / 2) h1]
                have : s 0 - (d : ℝ) * η₁ - (s 0 - (d : ℝ) * (η₁ / 2)) =
                    -((d : ℝ) * (η₁ / 2)) := by ring
                rw [this, abs_neg, abs_of_pos (mul_pos hd_rpos_α (half_pos hη₁))]
            have hdiff_d : |dist o (α η₁) - dist o (α (η₁ / 2))| = (d : ℝ) * (η₁ / 2) := by
              rw [hd1, hd2]
              have : dist o (.vertex (Γ₁.graph.rayOrigin r)) + s η₁ -
                  (dist o (.vertex (Γ₁.graph.rayOrigin r)) + s (η₁ / 2)) =
                  s η₁ - s (η₁ / 2) := by ring
              rw [this]; exact hs_step
            have hdiff_side := hside_const_sign hη₁ hη₁_le
            have hmul_eq : (d : ℝ) * (η₁ / 2) = (d_side : ℝ) * (η₁ / 2) :=
              hdiff_d.symm.trans hdiff_side
            exact Nat.cast_injective (mul_right_cancel₀ (half_pos hη₁).ne' hmul_eq)
      have hcont_γ : ContinuousOn γ (Set.Icc a b) := by
        rw [Metric.continuousOn_iff]
        intro p hp ε' hε'
        refine ⟨ε', hε', fun q hq hpq ↦ ?_⟩
        rw [Real.dist_eq] at hpq; rw [dist_comm, hγ p hp q hq]; exact hpq
      have hcont_φγ : ContinuousOn (fun z ↦ φ_fin (γ z)) (Set.Icc a b) :=
        (continuous_constructedFiniteFun ψ hψ).continuousOn.comp hcont_γ (fun _ _ ↦ Set.mem_univ _)
      have hlocal_dside : ∀ x ∈ Set.Ioo u v, ∃ η > 0,
          ∀ t ∈ Set.Icc (max u (x - η)) (min v (x + η)),
            dist (φ_fin (γ x)) (φ_fin (γ t)) = (d_side : ℝ) * |t - x| := by
        intro x hx
        obtain ⟨δx, dLx, dRx, hδx, hLx, hRx⟩ := hloc x ⟨hau.trans hx.1.le, hx.2.le.trans hvb⟩
        let η := min δx (min (x - u) (v - x))
        have hη : 0 < η := lt_min hδx (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
        have hη_le_δ : η ≤ δx := min_le_left _ _
        have hη_le_xu : η ≤ x - u := (min_le_right _ _).trans (min_le_left _ _)
        have hη_le_vx : η ≤ v - x := (min_le_right _ _).trans (min_le_right _ _)
        have hdR_eq : dRx = d_side := by
          refine hspeed_step (α := fun w ↦ φ_fin (γ (x + w))) (η := η / 2) (d := dRx) (half_pos hη)
            (hcont_φγ.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦
              ⟨by linarith [hau, hx.1, hw.1], by linarith [hvb, hx.2, hw.2, hη_le_vx, hη]⟩)
            (fun w hw ↦ ?_) (fun w hw ↦ ?_)
          · simpa using hRx (x + w) ⟨by linarith [hw.1], le_min
              (by linarith [hx.2, hw.2, hη_le_vx, hη]) (by linarith [hw.2, hη_le_δ, hη])⟩
          · rw [add_zero]
            have hxw : x + w ∈ Set.Ioo u v :=
              ⟨by linarith [hx.1, hw.1], by linarith [hx.2, hw.2, hη_le_vx, hη]⟩
            rw [hdist_side (x + w) hxw, hdist_side x hx]
            rcases hside with hvt₀ | ht₀u
            · rw [abs_of_nonpos (sub_nonpos.mpr (hxw.2.le.trans hvt₀)),
                  abs_of_nonpos (sub_nonpos.mpr (hx.2.le.trans hvt₀))]
              have : (d_side : ℝ) * -(x + w - t₀.1) - (d_side : ℝ) * -(x - t₀.1) =
                  -((d_side : ℝ) * w) := by ring
              rw [this, abs_neg, abs_of_nonneg (mul_nonneg hd_rpos.le hw.1)]
            · rw [abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hxw.1.le)),
                  abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hx.1.le))]
              have : (d_side : ℝ) * (x + w - t₀.1) - (d_side : ℝ) * (x - t₀.1) =
                  (d_side : ℝ) * w := by ring
              rw [this, abs_of_nonneg (mul_nonneg hd_rpos.le hw.1)]
        have hdL_eq : dLx = d_side := by
          refine hspeed_step (α := fun w ↦ φ_fin (γ (x - w))) (η := η / 2) (d := dLx) (half_pos hη)
            (hcont_φγ.comp (continuous_const.sub continuous_id).continuousOn fun w hw ↦
              ⟨by linarith [hau, hx.1, hw.2, hη_le_xu, hη], by linarith [hvb, hx.2, hw.1]⟩)
            (fun w hw ↦ ?_) (fun w hw ↦ ?_)
          · simpa using hLx (x - w) ⟨max_le (by linarith [hau, hx.1, hw.2, hη_le_xu, hη])
              (by linarith [hw.2, hη_le_δ, hη]), by linarith [hw.1]⟩
          · rw [sub_zero]
            have hxw : x - w ∈ Set.Ioo u v :=
              ⟨by linarith [hx.1, hw.2, hη_le_xu, hη], by linarith [hx.2, hw.1]⟩
            rw [hdist_side (x - w) hxw, hdist_side x hx]
            rcases hside with hvt₀ | ht₀u
            · rw [abs_of_nonpos (sub_nonpos.mpr (hxw.2.le.trans hvt₀)),
                  abs_of_nonpos (sub_nonpos.mpr (hx.2.le.trans hvt₀))]
              have : (d_side : ℝ) * -(x - w - t₀.1) - (d_side : ℝ) * -(x - t₀.1) =
                  (d_side : ℝ) * w := by ring
              rw [this, abs_of_nonneg (mul_nonneg hd_rpos.le hw.1)]
            · rw [abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hxw.1.le)),
                  abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hx.1.le))]
              have : (d_side : ℝ) * (x - w - t₀.1) - (d_side : ℝ) * (x - t₀.1) =
                  -((d_side : ℝ) * w) := by ring
              rw [this, abs_neg, abs_of_nonneg (mul_nonneg hd_rpos.le hw.1)]
        refine ⟨η, hη, fun t ht ↦ ?_⟩
        rcases le_total t x with htx | hxt
        · rw [abs_of_nonpos (sub_nonpos.mpr htx), neg_sub, ← hdL_eq]
          exact hLx t ⟨max_le ((hau.trans (le_max_left u _)).trans ht.1)
            (by linarith [(le_max_right u (x - η)).trans ht.1]), htx⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hxt), ← hdR_eq]
          exact hRx t ⟨hxt, le_min (ht.2.trans ((min_le_left v _).trans hvb))
            (by linarith [ht.2.trans (min_le_right v (x + η))])⟩
      intro x hx y hy
      revert x y
      suffices hle : ∀ x ∈ Set.Ioo u v, ∀ y ∈ Set.Ioo u v, x ≤ y →
          dist (φ_fin (γ x)) (φ_fin (γ y)) = (d_side : ℝ) * |y - x| by
        intro x hx y hy
        rcases le_total x y with hxy | hyx
        · exact hle x hx y hy hxy
        · rw [dist_comm, abs_sub_comm]; exact hle y hy x hx hyx
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        apply le_antisymm
        · let S_lip := {z ∈ Set.Icc x y | dist (φ_fin (γ x)) (φ_fin (γ z)) ≤ (d_side : ℝ) * (z - x)}
          have hS_cl : IsClosed S_lip := by
            have hcont1 : ContinuousOn (fun z ↦ dist (φ_fin (γ x)) (φ_fin (γ z))) (Set.Icc x y) :=
              continuous_dist.comp_continuousOn (continuousOn_const.prodMk
                (hcont_φγ.mono fun (z : ℝ) (hz : z ∈ Set.Icc x y) ↦
                  ⟨hau.trans (hx.1.le.trans hz.1), hz.2.trans (hy.2.le.trans hvb)⟩))
            have hcont2 : ContinuousOn (fun z : ℝ ↦ (d_side : ℝ) * (z - x)) (Set.Icc x y) :=
              (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
            have hpre := (hcont1.sub hcont2).preimage_isClosed_of_isClosed
              isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
            convert hpre using 1; ext z; simp [S_lip]
          have hx_mem : x ∈ S_lip := ⟨⟨le_rfl, hxy⟩, by simp⟩
          let z_sup := sSup S_lip
          have hz_mem : z_sup ∈ S_lip :=
            hS_cl.csSup_mem ⟨x, hx_mem⟩
              (⟨y, fun (z : ℝ) (hz : z ∈ S_lip) ↦ hz.1.2⟩ : BddAbove S_lip)
          have hz_eq_y : z_sup = y := by
            by_contra hne_y
            have hz_lt_y : z_sup < y := lt_of_le_of_ne hz_mem.1.2 hne_y
            have hz_uv : z_sup ∈ Set.Ioo u v := ⟨hx.1.trans_le hz_mem.1.1, hz_lt_y.trans hy.2⟩
            obtain ⟨η, hη, hspec⟩ := hlocal_dside z_sup hz_uv
            let δ₁ := min (η / 2) ((y - z_sup) / 2)
            have hδ₁ : 0 < δ₁ := lt_min (half_pos hη) (half_pos (sub_pos.mpr hz_lt_y))
            let z' := z_sup + δ₁
            have hz'_2 : z' ∈ Set.Icc (max u (z_sup - η)) (min v (z_sup + η)) := by
              change z_sup + δ₁ ∈ Set.Icc (max u (z_sup - η)) (min v (z_sup + η))
              exact ⟨max_le (by linarith [hz_uv.1]) (by linarith),
                le_min (by linarith [hy.2, min_le_right (η / 2) ((y - z_sup) / 2)])
                  (by linarith [min_le_left (η / 2) ((y - z_sup) / 2)])⟩
            have hstep : dist (φ_fin (γ z_sup)) (φ_fin (γ z')) = (d_side : ℝ) * δ₁ := by
              have h1 := hspec z' hz'_2
              rw [show z' - z_sup = δ₁ by dsimp [z']; ring, abs_of_pos hδ₁] at h1
              exact h1
            have hz'_in : z' ∈ Set.Icc x y :=
              ⟨hz_mem.1.1.trans (by dsimp [z']; linarith),
                by dsimp [z']; linarith [min_le_right (η / 2) ((y - z_sup) / 2)]⟩
            have hz'_reach : z' ∈ S_lip := by
              have hring : (d_side : ℝ) * (z' - x) =
                  (d_side : ℝ) * (z_sup - x) + (d_side : ℝ) * δ₁ := by dsimp [z']; ring
              have hdist_zsup := hz_mem.2
              refine ⟨hz'_in, ?_⟩
              have htri := dist_triangle (φ_fin (γ x)) (φ_fin (γ z_sup)) (φ_fin (γ z'))
              linarith
            have hle_sup :=
              le_csSup (⟨y, fun (z : ℝ) (hz : z ∈ S_lip) ↦ hz.1.2⟩ : BddAbove S_lip) hz'_reach
            dsimp [z'] at hle_sup; linarith
          rw [← hz_eq_y]; exact hz_mem.2
        · rcases hside with hvt₀ | ht₀u
          · have htri := dist_triangle (φ_fin (γ t₀.1)) (φ_fin (γ y)) (φ_fin (γ x))
            rw [dist_comm (φ_fin (γ y)) (φ_fin (γ x)), hdist_side x hx, hdist_side y hy] at htri
            rw [abs_of_nonpos (sub_nonpos.mpr (hx.2.le.trans hvt₀)),
                abs_of_nonpos (sub_nonpos.mpr (hy.2.le.trans hvt₀))] at htri
            have hring : (d_side : ℝ) * -(x - t₀.1) =
                (d_side : ℝ) * -(y - t₀.1) + (d_side : ℝ) * (y - x) := by ring
            linarith
          · have htri := dist_triangle (φ_fin (γ t₀.1)) (φ_fin (γ x)) (φ_fin (γ y))
            rw [hdist_side x hx, hdist_side y hy] at htri
            rw [abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hx.1.le)),
                abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hy.1.le))] at htri
            have hring : (d_side : ℝ) * (y - t₀.1) =
                (d_side : ℝ) * (x - t₀.1) + (d_side : ℝ) * (y - x) := by ring
            linarith
  refine ⟨d_side, fun s hs t ht ↦ ?_⟩
  have hcont_d : ContinuousOn
      (fun p : ℝ × ℝ ↦ dist (φ_fin (γ p.1)) (φ_fin (γ p.2)) - (d_side : ℝ) * |p.2 - p.1|)
      (Set.Icc u v ×ˢ Set.Icc u v) := by
    have hcont_γ' : ContinuousOn γ (Set.Icc u v) := by
      rw [Metric.continuousOn_iff]
      intro p hp ε' hε'
      refine ⟨ε', hε', fun q hq hpq ↦ ?_⟩
      rw [Real.dist_eq] at hpq; rw [dist_comm, hγ p ⟨hau.trans hp.1, hp.2.trans hvb⟩
        q ⟨hau.trans hq.1, hq.2.trans hvb⟩]; exact hpq
    have h1 := ((continuous_constructedFiniteFun ψ hψ).continuousOn.comp hcont_γ'
      (fun _ _ ↦ Set.mem_univ _)).prodMap ((continuous_constructedFiniteFun ψ hψ).continuousOn.comp
      hcont_γ' (fun _ _ ↦ Set.mem_univ _))
    exact (continuous_dist.comp_continuousOn h1).sub
      ((continuous_const.mul (continuous_snd.sub continuous_fst).abs).continuousOn)
  have hcl_prod : closure (Set.Ioo u v ×ˢ Set.Ioo u v) = Set.Icc u v ×ˢ Set.Icc u v := by
    rw [closure_prod_eq, closure_Ioo huv.ne]
  have hpre : IsClosed
      ((Set.Icc u v ×ˢ Set.Icc u v) ∩
        (fun p : ℝ × ℝ ↦
          dist (φ_fin (γ p.1)) (φ_fin (γ p.2)) - (d_side : ℝ) * |p.2 - p.1|) ⁻¹' {0}) :=
    hcont_d.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton
  have hsub_pre : Set.Ioo u v ×ˢ Set.Ioo u v ⊆
      (Set.Icc u v ×ˢ Set.Icc u v) ∩
        (fun p : ℝ × ℝ ↦
          dist (φ_fin (γ p.1)) (φ_fin (γ p.2)) - (d_side : ℝ) * |p.2 - p.1|) ⁻¹' {0} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self hy⟩, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    exact h_all_oo x hx y hy
  have hmem := hpre.closure_subset_iff.mpr hsub_pre (hcl_prod ▸ Set.mk_mem_prod hs ht)
  have h0 : dist (φ_fin (γ s)) (φ_fin (γ t)) - (d_side : ℝ) * |t - s| = 0 :=
    Set.mem_singleton_iff.mp hmem.2
  exact sub_eq_zero.mp h0

end LocalEdgeSpeed

end Papers.arxiv_2304_03508
