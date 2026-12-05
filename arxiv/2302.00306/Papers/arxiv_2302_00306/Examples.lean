module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00306.GromovHausdorffInjective

/-!
# Petaloid structure of $(\mathcal{U}_R, \mathrm{NA})$ and main construction theorems (Section 4)

This module proves that the Gromov–Hausdorff $R$-ultrametric space `(U_R, NA)` is $R$-petaloid with
pieces `U_S` for `S ∈ TEN(R)` (`thm:petaloidexam` (3)), and assembles the combined statements of
Theorems `thm:univ4` and `thm:petaloidexam` from Section 4 of Yoshito Ishiki, *Uniqueness and
homogeneity of non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`),
together with explicit non-vacuity witnesses on the uncountable range set `[0, ∞)`.

## Main declarations

* `ultrametricGHSpaceSubspace`, `ultrametricGHSpaceSubspaceEquiv`: the `S`-piece `U_S ⊆ U_R`
  and its isometric equivalence with `(U_S, NA_S)`.
* `isPetaloid_ultrametricGHSpace` (`thm:petaloidexam` (3)): `(U_R, NA)` is $R$-petaloid.
* `finiteRUltrametricInjective_and_completeSpace_examples` (`thm:univ4` (1)–(4), arbitrary `R`):
  all four spaces `(C₀(Γ, R), ▽)`, `(Cpu(X, R), UD_X^R)`, `(U_R, NA)`, and `(G(R, ω₀), △)` are
  $\mathscr{N}(R)$-injective and complete for every range set `R`.
* `urysohnUniversalUltrametric_examples` (`thm:univ4` (1)–(4), countable `R`): when `R` is
  countable, all four spaces are separable and hence $R$-Urysohn universal ultrametric spaces.
* `petaloid_examples` (`thm:petaloidexam` (1)–(4)): all four spaces are $R$-petaloid for every
  range set `R` (in particular, every uncountable range set).
* `isRangeSet_Ici_zero`, `nonVacuous_petaloid_on_Ici_zero`: unconditional non-vacuity verification
  on the uncountable range set `[0, ∞)` and `CantorSpace`.

## Source correspondence

* Theorem `thm:univ4` (`Unique.tex`, lines 1669–1703):
  `finiteRUltrametricInjective_and_completeSpace_examples`, `urysohnUniversalUltrametric_examples`.
* Theorem `thm:petaloidexam` (`Unique.tex`, lines 1732–1736, 1793–1805):
  `isPetaloid_ultrametricGHSpace`, `petaloid_examples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

/-- The `S`-piece `Π_{U_R}(S) = U_S` inside `U_R` for `S ∈ TEN(R)`. -/
def ultrametricGHSpaceSubspace (R : Set ℝ) (S : tenuousRangeSubsets R) :
    Set (UltrametricGHSpace R) :=
  { p : UltrametricGHSpace R | IsRValuedDist S.1 p.1.Rep }

/-- Canonical isometric equivalence between the piece `U_S ⊆ U_R` and `(U_S, NA_S)`. -/
noncomputable def ultrametricGHSpaceSubspaceEquiv {R : Set ℝ} (hR : IsRangeSet R)
    (S : tenuousRangeSubsets R) :
    @IsometryEquiv ↑(ultrametricGHSpaceSubspace R S)
      (UltrametricGHSpace S.1)
      (@Subtype.metricSpace (UltrametricGHSpace R) (fun p ↦ p ∈ ultrametricGHSpaceSubspace R S)
        (metricSpaceUltrametricGHSpace hR)).toPseudoEMetricSpace
      (metricSpaceUltrametricGHSpace
        (mem_tenuousRangeSubsets_iff.mp S.2).2.1).toPseudoEMetricSpace := by
  have hSR : S.1 ⊆ R := (mem_tenuousRangeSubsets_iff.mp S.2).1
  have hS_rng : IsRangeSet S.1 := (mem_tenuousRangeSubsets_iff.mp S.2).2.1
  let toF : ↑(ultrametricGHSpaceSubspace R S) → UltrametricGHSpace S.1 :=
    fun p ↦ ⟨p.1.1, p.1.2.1, p.2⟩
  let invF : UltrametricGHSpace S.1 → ↑(ultrametricGHSpaceSubspace R S) :=
    fun q ↦ ⟨⟨q.1, q.2.1, q.2.2.mono hSR⟩, q.2.2⟩
  let hiso : @Isometry ↑(ultrametricGHSpaceSubspace R S) (UltrametricGHSpace S.1)
      (@Subtype.metricSpace (UltrametricGHSpace R) (fun p ↦ p ∈ ultrametricGHSpaceSubspace R S)
        (metricSpaceUltrametricGHSpace hR)).toPseudoEMetricSpace
      (metricSpaceUltrametricGHSpace hS_rng).toPseudoEMetricSpace toF := by
    refine @Isometry.of_dist_eq _ _
      (@Subtype.metricSpace (UltrametricGHSpace R) (fun p ↦ p ∈ ultrametricGHSpaceSubspace R S)
        (metricSpaceUltrametricGHSpace hR)).toPseudoMetricSpace
      (metricSpaceUltrametricGHSpace hS_rng).toPseudoMetricSpace toF fun p₁ p₂ ↦ ?_
    change @dist (UltrametricGHSpace S.1)
        (metricSpaceUltrametricGHSpace hS_rng).toDist (toF p₁) (toF p₂) =
      @dist (UltrametricGHSpace R)
        (metricSpaceUltrametricGHSpace hR).toDist p₁.1 p₂.1
    rw [dist_ultrametricGHSpace hS_rng, dist_ultrametricGHSpace hR]
    let r := naGromovHausdorffDist (toF p₁) (toF p₂)
    have hrS : r ∈ S.1 := naGromovHausdorffDist_mem_range hS_rng (toF p₁) (toF p₂)
    have hrR : r ∈ R := hSR hrS
    have hr : 0 ≤ r := hS_rng.nonneg hrS
    obtain ⟨φ_r⟩ :=
      (naGromovHausdorffDist_le_iff_ballQuotient_iso hS_rng (toF p₁) (toF p₂) hrS).mp le_rfl
    refine ((naGromovHausdorffDist_eq_iff hR p₁.1 p₂.1 hrR).mpr ⟨⟨φ_r⟩, ?_⟩).symm
    intro s hsR _ hsr
    refine ⟨fun φ_s ↦ ?_⟩
    let _ := p₁.1.2.1
    let _ := p₂.1.2.1
    let Im1 : Set ℝ := Set.range (fun a : p₁.1.1.Rep × p₁.1.1.Rep ↦ dist a.1 a.2)
    let Im2 : Set ℝ := Set.range (fun a : p₂.1.1.Rep × p₂.1.1.Rep ↦ dist a.1 a.2)
    let S_set : Set ℝ := (Im1 ∪ Im2) ∩ Set.Iic s
    have hS_comp : IsCompact S_set :=
      ((isCompact_range continuous_dist).union (isCompact_range continuous_dist)).inter_right
        isClosed_Iic
    have hS_ne : S_set.Nonempty :=
      ⟨0, Or.inl ⟨(Classical.arbitrary _, Classical.arbitrary _), dist_self _⟩, hR.nonneg hsR⟩
    let s' := sSup S_set
    have hs'_mem : s' ∈ S_set := hS_comp.sSup_mem hS_ne
    have hs'S : s' ∈ S.1 := by
      rcases hs'_mem.1 with ⟨a, ha⟩ | ⟨a, ha⟩
      · rw [← ha]; exact isRValuedDist_iff.mp p₁.2 a.1 a.2
      · rw [← ha]; exact isRValuedDist_iff.mp p₂.2 a.1 a.2
    have hs'_le : s' ≤ s := hs'_mem.2
    have hno : ∀ t ∈ Im1 ∪ Im2, t ≤ s → t ≤ s' := fun t ht htle ↦
      le_csSup hS_comp.bddAbove ⟨ht, htle⟩
    let e1 := BallQuotient.congrOfNoDistBetween (X := p₁.1.1.Rep) (hS_rng.nonneg hs'S)
      (hR.nonneg hsR) hs'_le (fun x₁ x₂ h ↦ hno _ (Or.inl ⟨(x₁, x₂), rfl⟩) h)
    let e2 := BallQuotient.congrOfNoDistBetween (X := p₂.1.1.Rep) (hS_rng.nonneg hs'S)
      (hR.nonneg hsR) hs'_le (fun y₁ y₂ h ↦ hno _ (Or.inr ⟨(y₁, y₂), rfl⟩) h)
    have hle_s' := (naGromovHausdorffDist_le_iff_ballQuotient_iso hS_rng (toF p₁) (toF p₂) hs'S).mpr
      ⟨(e1.trans φ_s).trans e2.symm⟩
    change r ≤ s' at hle_s'
    linarith
  exact @IsometryEquiv.mk _ _
    (@Subtype.metricSpace (UltrametricGHSpace R) (fun p ↦ p ∈ ultrametricGHSpaceSubspace R S)
      (metricSpaceUltrametricGHSpace hR)).toPseudoEMetricSpace
    (metricSpaceUltrametricGHSpace hS_rng).toPseudoEMetricSpace
    ⟨toF, invF, fun _ ↦ rfl, fun _ ↦ rfl⟩ hiso

/-- Property `(P4)` for `(U_R, NA)` (`Unique.tex`, lines 1793–1805): for `S, T ∈ TEN(R)` and
`p ∈ U_T`, `infDist p U_S ∈ (T \ S) ∪ {0}`. -/
theorem ultrametricGHSpaceInfDist_mem {R : Set ℝ} (hR : IsRangeSet R)
    (S T : tenuousRangeSubsets R) (p : UltrametricGHSpace R)
    (hpT : p ∈ ultrametricGHSpaceSubspace R T) :
    @Metric.infDist (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace
      p (ultrametricGHSpaceSubspace R S) ∈ insert (0 : ℝ) (T.1 \ S.1) := by
  have _ := isUltrametricDist_ultrametricGHSpace hR
  have hSR : S.1 ⊆ R := (mem_tenuousRangeSubsets_iff.mp S.2).1
  have hTR : T.1 ⊆ R := (mem_tenuousRangeSubsets_iff.mp T.2).1
  have hS_rng : IsRangeSet S.1 := (mem_tenuousRangeSubsets_iff.mp S.2).2.1
  have hT_ten : IsTenuous T.1 := (mem_tenuousRangeSubsets_iff.mp T.2).2.2
  have hT_nonneg : T.1 ⊆ Set.Ici 0 :=
    (isRangeSet_iff.mp (mem_tenuousRangeSubsets_iff.mp T.2).2.1).1
  let ImX : Set ℝ := Set.range (fun a : p.1.Rep × p.1.Rep ↦ dist a.1 a.2)
  have hIm_sub_T : ImX ⊆ T.1 := by
    rintro _ ⟨a, rfl⟩
    exact isRValuedDist_iff.mp hpT a.1 a.2
  by_cases hpS : IsRValuedDist S.1 p.1.Rep
  · rw [@Metric.infDist_zero_of_mem _
      (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace _ _ hpS]
    exact Or.inl rfl
  · have hnot_sub : ¬ ImX ⊆ S.1 := fun hsub ↦
      hpS (isRValuedDist_iff.mpr fun x y ↦ hsub ⟨(x, y), rfl⟩)
    obtain ⟨y₀, hy₀_Im, hy₀_notS⟩ := Set.not_subset.mp hnot_sub
    have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦ hy₀_notS (h0 ▸ hS_rng.zero_mem)
    have hy₀_pos : 0 < y₀ := lt_of_le_of_ne (hT_nonneg (hIm_sub_T hy₀_Im)) hy₀_ne0.symm
    let E : Set ℝ := (ImX ∩ Set.Ici y₀) \ S.1
    have hE_fin : E.Finite :=
      (((isTenuous_iff_isClosed_and_finite_inter_Ici hT_nonneg).mp hT_ten).2 y₀ hy₀_pos).subset
        (fun t ht ↦ ⟨hIm_sub_T ht.1.1, ht.1.2⟩)
    have hE_ne : E.Nonempty := ⟨y₀, ⟨hy₀_Im, le_rfl⟩, hy₀_notS⟩
    obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = sSup E := ⟨_, rfl⟩
    have hr_mem : r ∈ E := hr_def ▸ hE_fin.isCompact.sSup_mem hE_ne
    have hr_pos : 0 < r := lt_of_lt_of_le hy₀_pos hr_mem.1.2
    have hr_nonneg : 0 ≤ r := hr_pos.le
    have hr_notS : r ∉ S.1 := hr_mem.2
    have hr_gt_S : ∀ t ∈ ImX, r < t → t ∈ S.1 := by
      intro t ht hrt
      by_contra htS
      have htE : t ∈ E := ⟨⟨ht, (hr_mem.1.2.trans hrt.le)⟩, htS⟩
      have hle := le_csSup hE_fin.bddAbove htE
      rw [← hr_def] at hle
      linarith
    obtain ⟨⟨x₁, x₂⟩, hxr_eq⟩ := hr_mem.1.1
    change dist x₁ x₂ = r at hxr_eq
    have hBS_val : IsRValuedDist S.1 (BallQuotient p.1.Rep hr_nonneg) := by
      rw [isRValuedDist_iff]
      intro u v
      induction u using BallQuotient.ind with
      | _ a =>
        induction v using BallQuotient.ind with
        | _ b =>
          rw [BallQuotient.dist_mk]
          split_ifs with hle
          · exact hS_rng.zero_mem
          · exact hr_gt_S (dist a b) ⟨(a, b), rfl⟩ (lt_of_not_ge hle)
    have instFinB : Finite (BallQuotient p.1.Rep hr_nonneg) := BallQuotient.finite_of_pos hr_pos
    have instCompB : CompactSpace (BallQuotient p.1.Rep hr_nonneg) :=
      @Finite.compactSpace _ _ instFinB
    obtain ⟨q, hq_def⟩ : ∃ q : UltrametricGHSpace R,
        q = toUltrametricGHSpace (BallQuotient p.1.Rep hr_nonneg) (hBS_val.mono hSR) :=
      ⟨_, rfl⟩
    obtain ⟨eqB⟩ := hq_def ▸
      toUltrametricGHSpace_rep_isometryEquiv (BallQuotient p.1.Rep hr_nonneg) (hBS_val.mono hSR)
    have hqS : q ∈ ultrametricGHSpaceSubspace R S := by
      change IsRValuedDist S.1 q.1.Rep
      rw [isRValuedDist_iff]
      intro u v
      rw [← eqB.dist_eq u v]
      exact isRValuedDist_iff.mp hBS_val (eqB u) (eqB v)
    have hrR : r ∈ R := hTR (hIm_sub_T hr_mem.1.1)
    have hpq_dist : @dist (UltrametricGHSpace R)
        (metricSpaceUltrametricGHSpace hR).toDist p q = r := by
      let e1 :
          BallQuotient q.1.Rep hr_nonneg ≃ᵢ
            BallQuotient (BallQuotient p.1.Rep hr_nonneg) hr_nonneg :=
        BallQuotient.congr eqB hr_nonneg
      let e2 : BallQuotient (BallQuotient p.1.Rep hr_nonneg) hr_nonneg ≃ᵢ
          BallQuotient p.1.Rep hr_nonneg :=
        BallQuotient.equivOfSeparated hr_nonneg
          (fun a b hne ↦ BallQuotient.dist_gt_of_ne hr_nonneg hne)
      rw [dist_ultrametricGHSpace hR]
      refine (naGromovHausdorffDist_eq_iff hR p q hrR).mpr ⟨⟨(e1.trans e2).symm⟩, ?_⟩
      intro s hsR _ hsr
      refine ⟨fun φ_s ↦ ?_⟩
      have hne_s : BallQuotient.mk (hR.nonneg hsR) x₁ ≠ BallQuotient.mk (hR.nonneg hsR) x₂ := by
        intro hq
        have hle : dist x₁ x₂ ≤ s := BallQuotient.exact (hR.nonneg hsR) hq
        linarith
      have hd_eq : dist (φ_s (BallQuotient.mk (hR.nonneg hsR) x₁))
          (φ_s (BallQuotient.mk (hR.nonneg hsR) x₂)) = r := by
        rw [φ_s.dist_eq, BallQuotient.dist_mk, ite_eq_right (by linarith), hxr_eq]
      have hd_in_S : dist (φ_s (BallQuotient.mk (hR.nonneg hsR) x₁))
          (φ_s (BallQuotient.mk (hR.nonneg hsR) x₂)) ∈ S.1 :=
        isRValuedDist_iff.mp (BallQuotient.isRValuedDist hS_rng hqS (hR.nonneg hsR)) _ _
      rw [hd_eq] at hd_in_S
      exact hr_notS hd_in_S
    have hinf_eq :
        @Metric.infDist (UltrametricGHSpace R)
          (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace
          p (ultrametricGHSpaceSubspace R S) = r := by
      let instPM := (metricSpaceUltrametricGHSpace hR).toPseudoMetricSpace
      apply le_antisymm
      · exact (@Metric.infDist_le_dist_of_mem _ instPM
          (ultrametricGHSpaceSubspace R S) p q hqS).trans hpq_dist.le
      · refine (@Metric.le_infDist _ instPM
          (ultrametricGHSpaceSubspace R S) p r ⟨q, hqS⟩).mpr fun w hwS ↦ ?_
        by_contra! hlt
        obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = naGromovHausdorffDist p w := ⟨_, rfl⟩
        have hd_lt_r : d < r := by
          rw [hd_def, ← dist_ultrametricGHSpace hR]
          exact hlt
        have hdR : d ∈ R := hd_def ▸ naGromovHausdorffDist_mem_range hR p w
        obtain ⟨φ_d⟩ :=
          (naGromovHausdorffDist_le_iff_ballQuotient_iso hR p w hdR).mp hd_def.symm.le
        have hne_d : BallQuotient.mk (hR.nonneg hdR) x₁ ≠ BallQuotient.mk (hR.nonneg hdR) x₂ := by
          intro hq
          have hle : dist x₁ x₂ ≤ d := BallQuotient.exact (hR.nonneg hdR) hq
          linarith
        have hd_eq : dist (φ_d (BallQuotient.mk (hR.nonneg hdR) x₁))
            (φ_d (BallQuotient.mk (hR.nonneg hdR) x₂)) = r := by
          rw [φ_d.dist_eq, BallQuotient.dist_mk, ite_eq_right (by linarith), hxr_eq]
        have hd_in_S : dist (φ_d (BallQuotient.mk (hR.nonneg hdR) x₁))
            (φ_d (BallQuotient.mk (hR.nonneg hdR) x₂)) ∈ S.1 :=
          isRValuedDist_iff.mp (BallQuotient.isRValuedDist hS_rng hwS (hR.nonneg hdR)) _ _
        rw [hd_eq] at hd_in_S
        exact hr_notS hd_in_S
    rw [hinf_eq]
    exact Or.inr ⟨hIm_sub_T hr_mem.1.1, hr_notS⟩

/-- **Theorem `thm:petaloidexam` (3) (`Unique.tex`, lines 1732, 1793–1805)**:
For every range set `R` (in particular, every uncountable range set), `(U_R, NA)` is $R$-petaloid
with pieces `Π_{U_R}(S) = U_S`. -/
theorem isPetaloid_ultrametricGHSpace {R : Set ℝ} (hR : IsRangeSet R) :
    @IsPetaloid R (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR) := by
  let _ := metricSpaceUltrametricGHSpace hR
  rw [isPetaloid_iff]
  refine ⟨isUltrametricDist_ultrametricGHSpace hR,
    isRValuedDist_ultrametricGHSpace hR, ⟨?_⟩⟩
  refine
    { piece := ultrametricGHSpaceSubspace R
      urysohn := fun S ↦
        @IsUrysohnUniversalUltrametric.of_isometryEquiv S.1 ↑(ultrametricGHSpaceSubspace R S)
          (UltrametricGHSpace S.1) _
          (metricSpaceUltrametricGHSpace (mem_tenuousRangeSubsets_iff.mp S.2).2.1)
          (ultrametricGHSpaceSubspaceEquiv hR S)
          ((@isUrysohnUniversalUltrametric_iff S.1 (UltrametricGHSpace S.1)
            (metricSpaceUltrametricGHSpace (mem_tenuousRangeSubsets_iff.mp S.2).2.1)).mpr
            ⟨isUltrametricDist_ultrametricGHSpace (mem_tenuousRangeSubsets_iff.mp S.2).2.1,
             isRValuedDist_ultrametricGHSpace (mem_tenuousRangeSubsets_iff.mp S.2).2.1,
             separableSpace_ultrametricGHSpace_of_countable
               (mem_tenuousRangeSubsets_iff.mp S.2).2.1
               (mem_tenuousRangeSubsets_iff.mp S.2).2.2.countable,
             completeSpace_ultrametricGHSpace (mem_tenuousRangeSubsets_iff.mp S.2).2.1,
             isFiniteRUltrametricInjective_ultrametricGHSpace
               (mem_tenuousRangeSubsets_iff.mp S.2).2.1⟩)
      iUnion_eq := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        let X := p.1.Rep
        let instUX : IsUltrametricDist X := p.2.1
        let ImX : Set ℝ := Set.range (fun a : X × X ↦ dist a.1 a.2)
        have hImR : ImX ⊆ R := by
          rintro _ ⟨a, rfl⟩; exact isRValuedDist_iff.mp p.2.2 a.1 a.2
        have h0 : (0 : ℝ) ∈ ImX :=
          ⟨(Classical.arbitrary X, Classical.arbitrary X), dist_self _⟩
        let S_p : tenuousRangeSubsets R := ⟨ImX, by
          rw [mem_tenuousRangeSubsets_iff]
          exact ⟨hImR, isRangeSet_iff.mpr ⟨hImR.trans (isRangeSet_iff.mp hR).1, h0⟩,
            isTenuous_range_dist_of_compact⟩⟩
        exact ⟨S_p, isRValuedDist_iff.mpr fun x y ↦ ⟨(x, y), rfl⟩⟩
      inter_eq := fun S T ↦ by
        ext p
        simp only [ultrametricGHSpaceSubspace, Set.mem_inter_iff, Set.mem_ofPred_eq,
          isRValuedDist_iff]
        exact ⟨fun ⟨hS, hT⟩ x y ↦ ⟨hS x y, hT x y⟩,
          fun hST ↦ ⟨fun x y ↦ (hST x y).1, fun x y ↦ (hST x y).2⟩⟩
      infDist_mem := fun S T p hpT ↦ ultrametricGHSpaceInfDist_mem hR S T p hpT }

/-- **Theorem `thm:univ4`, general range-set part (`Unique.tex`, lines 1669–1703)**:
For every range set `R` (without any countability assumption), all four canonical constructions
`(C₀(Γ, R), ▽)`, `(Cpu(X, R), UD_X^R)` (for any compact ultrametrizable space `X` with an
accumulation point), `(U_R, NA)`, and `(G(R, ω₀), △)` are $\mathscr{N}(R)$-injective and
complete. -/
theorem finiteRUltrametricInjective_and_completeSpace_examples {R : Set ℝ} (hR : IsRangeSet R)
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X) :
    (@IsFiniteRUltrametricInjective R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR) ∧
      @CompleteSpace (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR).toUniformSpace) ∧
    (@IsFiniteRUltrametricInjective R (ContinuousPseudoUltrametric X hR)
        (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) ∧
      @CompleteSpace (ContinuousPseudoUltrametric X hR)
        (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R
          hR).toUniformSpace) ∧
    (@IsFiniteRUltrametricInjective R (UltrametricGHSpace R)
        (metricSpaceUltrametricGHSpace hR) ∧
      @CompleteSpace (UltrametricGHSpace R)
        (metricSpaceUltrametricGHSpace hR).toUniformSpace) ∧
    (@IsFiniteRUltrametricInjective R (Cofunction R) (metricSpaceCofunction hR) ∧
      @CompleteSpace (Cofunction R) (metricSpaceCofunction hR).toUniformSpace) :=
  ⟨⟨isFiniteRUltrametricInjective_continuousMapZero hR,
    completeSpace_continuousMapZero hR⟩,
   ⟨isFiniteRUltrametricInjective_continuousPseudoUltrametric X hX hR,
    @completeSpace_continuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR⟩,
   ⟨isFiniteRUltrametricInjective_ultrametricGHSpace hR,
    completeSpace_ultrametricGHSpace hR⟩,
   ⟨isFiniteRUltrametricInjective_cofunction hR,
    completeSpace_cofunction hR⟩⟩

/-- **Theorem `thm:univ4`, countable/separable part (`Unique.tex`, lines 1669–1703)**:
When the range set `R` is countable (including finite), all four canonical constructions
`(C₀(Γ, R), ▽)`, `(Cpu(X, R), UD_X^R)` (for any compact ultrametrizable space `X` with an
accumulation point), `(U_R, NA)`, and `(G(R, ω₀), △)` are separable, and hence are $R$-Urysohn
universal ultrametric spaces. For arbitrary (possibly uncountable) range sets `R`, see
`finiteRUltrametricInjective_and_completeSpace_examples`. -/
theorem urysohnUniversalUltrametric_examples {R : Set ℝ} (hR : IsRangeSet R)
    (hR_cnt : R.Countable)
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X) :
    @IsUrysohnUniversalUltrametric R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR) ∧
    @IsUrysohnUniversalUltrametric R (ContinuousPseudoUltrametric X hR)
      (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) ∧
    @IsUrysohnUniversalUltrametric R (UltrametricGHSpace R)
      (metricSpaceUltrametricGHSpace hR) ∧
    @IsUrysohnUniversalUltrametric R (Cofunction R) (metricSpaceCofunction hR) :=
  ⟨isUrysohnUniversalUltrametric_continuousMapZero hR hR_cnt,
   isUrysohnUniversalUltrametric_continuousPseudoUltrametric X hX hR hR_cnt,
   isUrysohnUniversalUltrametric_ultrametricGHSpace hR hR_cnt,
   isUrysohnUniversalUltrametric_cofunction hR hR_cnt⟩

/-- **Theorem `thm:petaloidexam` (`Unique.tex`, lines 1732–1736)**:
For every range set `R` (in particular, every uncountable range set), all four spaces
`(C₀(Γ, R), ▽)`, `(Cpu(X, R), UD_X^R)`, `(U_R, NA)`, and `(G(R, ω₀), △)` are $R$-petaloid. -/
theorem petaloid_examples {R : Set ℝ} (hR : IsRangeSet R)
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X) :
    @IsPetaloid R (ContinuousMapZero hR) (metricSpaceContinuousMapZero hR) ∧
    @IsPetaloid R (ContinuousPseudoUltrametric X hR)
      (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) ∧
    @IsPetaloid R (UltrametricGHSpace R) (metricSpaceUltrametricGHSpace hR) ∧
    @IsPetaloid R (Cofunction R) (metricSpaceCofunction hR) :=
  ⟨isPetaloid_continuousMapZero hR,
   isPetaloid_continuousPseudoUltrametric X hX hR,
   isPetaloid_ultrametricGHSpace hR,
   isPetaloid_cofunction hR⟩

/-- `[0, ∞)` is a range set (`Unique.tex`, Section 1). -/
lemma isRangeSet_Ici_zero : IsRangeSet (Set.Ici (0 : ℝ)) :=
  isRangeSet_iff.mpr ⟨Set.Subset.rfl, le_rfl⟩

/-- Unconditional joint intended-domain non-vacuity witness: on the uncountable range set `[0, ∞)`
and the Cantor space `Γ = CantorSpace`, all four canonical constructions are simultaneously
inhabited and `[0, ∞)`-petaloid (hence complete, $\mathscr{N}([0, \infty))$-injective, compactly
ultrahomogeneous, and pairwise isometric). -/
theorem nonVacuous_petaloid_on_Ici_zero :
    Nonempty (ContinuousMapZero isRangeSet_Ici_zero) ∧
    Nonempty (ContinuousPseudoUltrametric CantorSpace isRangeSet_Ici_zero) ∧
    Nonempty (UltrametricGHSpace (Set.Ici (0 : ℝ))) ∧
    Nonempty (Cofunction (Set.Ici (0 : ℝ))) ∧
    @IsPetaloid (Set.Ici (0 : ℝ)) (ContinuousMapZero isRangeSet_Ici_zero)
      (metricSpaceContinuousMapZero isRangeSet_Ici_zero) ∧
    @IsPetaloid (Set.Ici (0 : ℝ)) (ContinuousPseudoUltrametric CantorSpace isRangeSet_Ici_zero)
      (metricSpaceContinuousPseudoUltrametric CantorSpace isRangeSet_Ici_zero) ∧
    @IsPetaloid (Set.Ici (0 : ℝ)) (UltrametricGHSpace (Set.Ici (0 : ℝ)))
      (metricSpaceUltrametricGHSpace isRangeSet_Ici_zero) ∧
    @IsPetaloid (Set.Ici (0 : ℝ)) (Cofunction (Set.Ici (0 : ℝ)))
      (metricSpaceCofunction isRangeSet_Ici_zero) := by
  let instU_Unit : IsUltrametricDist Unit := ⟨fun _ _ _ ↦ by simp⟩
  refine ⟨⟨ContinuousMapZero.zero isRangeSet_Ici_zero⟩,
    ⟨ContinuousPseudoUltrametric.zero CantorSpace isRangeSet_Ici_zero⟩,
    ⟨toUltrametricGHSpace Unit
      (isRValuedDist_iff.mpr fun _ _ ↦ by rw [dist_self]; exact le_rfl)⟩,
    ⟨Cofunction.zero _⟩,
    petaloid_examples isRangeSet_Ici_zero CantorSpace
      isCompactUltrametrizableWithAccPt_cantorSpace⟩

end Papers.arxiv_2302_00306
