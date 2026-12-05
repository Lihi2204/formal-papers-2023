module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Earnest Akofor, "On Quasiconvexity of
   Precompact-Subset Spaces", arXiv:2308.07725, https://arxiv.org/abs/2308.07725, DOI:
   https://doi.org/10.1007/s41478-024-00827-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07725.CompactPathRep

/-!
# Closed-Thickening Path Representations (`QGeodNote` and `QGeodEquiv2`)

Section 3 closed-thickening bounds and representations for `ClosedBoundeds X`, together with
the compact and proper specializations of `QGeodEquiv2` and a counterexample showing that the
unrestricted `ClosedBoundeds X` claim fails in noncompact geodesic metric spaces.

## Main declarations
- `mem_closedThickening_of_isQuasigeodesicPath`,
  `mem_closedThickening_of_lipschitzWith`: closed-thickening containment bounds (`QGeodNote`).
- `exists_maximal_lipschitzPaths_closedThickening_of_compacts`,
  `exists_maximal_lipschitzPaths_closedThickening_of_properSpace`: compact and proper
  representations (`QGeodEquiv2`).
- `QGeodCounterexample`, `not_qGeodEquiv2_closedBoundeds`: complete geodesic metric space
  and closed bounded sets `A, B : ClosedBoundeds QGeodCounterexample` disproving the general
  `ClosedBoundeds X` claim of `QGeodEquiv2`.

## Source correspondence
- `main.tex`: Section 3.

## Formalization Notes
- **`QGeodEquiv2` noncompact counterexample (`main.tex:589-596`)**: `\label{QGeodEquiv2}` states
  a maximal `L`-Lipschitz path representation for arbitrary `A, B ∈ BCl(X)` whenever
  `γ t = A_{tL} ∩ B_{(1-t)L}` is a `λ`-quasigeodesic (`λ > 1`), citing the compact case
  `A, B ∈ K(X)` parenthetically. The proof implicitly requires compactness to attain infimal
  distances to `A` and `B`; `not_qGeodEquiv2_closedBoundeds` refutes the unrestricted
  `ClosedBoundeds X` statement while `exists_maximal_lipschitzPaths_closedThickening_of_compacts`
  and `exists_maximal_lipschitzPaths_closedThickening_of_properSpace` provide the repaired forms.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2308_07725

/-! ### Closed-Thickening Bounds (`QGeodNote`) and Repaired `QGeodEquiv2` -/

section ClosedThickeningRepresentation

private lemma closure_slice_eq_of_isDenselyCompleteRel {Z : Type*} [TopologicalSpace Z]
    {A B : Set Z} {S : Set C(I, Z)} (hA : IsClosed A) (hB : IsClosed B)
    (hEnd : ∀ c ∈ S, c 0 ∈ A ∧ c 1 ∈ B)
    (hRel : IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} A B) :
    closure {c 0 | c ∈ S} = A ∧ closure {c 1 | c ∈ S} = B := by
  rw [isDenselyCompleteRel_iff] at hRel
  refine ⟨Subset.antisymm (closure_minimal (by rintro _ ⟨c, hc, rfl⟩; exact (hEnd c hc).1) hA)
    (hRel.2.1.trans (closure_mono ?_)),
    Subset.antisymm (closure_minimal (by rintro _ ⟨c, hc, rfl⟩; exact (hEnd c hc).2) hB)
    (hRel.2.2.trans (closure_mono ?_))⟩
  · rintro a ⟨-, b, -, c, hc, hceq⟩; exact ⟨c, hc, congrArg Prod.fst hceq⟩
  · rintro b ⟨-, a, -, c, hc, hceq⟩; exact ⟨c, hc, congrArg Prod.snd hceq⟩

private lemma hausdorffEDist_slice_le {Z : Type*} [PseudoMetricSpace Z] {L : ℝ}
    (S : Set C(I, Z)) (hLip : ∀ c ∈ S, LipschitzWith L.toNNReal c) (s t : I) :
    Metric.hausdorffEDist {c s | c ∈ S} {c t | c ∈ S} ≤ L.toNNReal * edist s t :=
  Metric.hausdorffEDist_le_of_mem_edist
    (fun _ ⟨c, hc, h⟩ ↦ ⟨c t, ⟨c, hc, rfl⟩, h ▸ hLip c hc s t⟩)
    (fun _ ⟨c, hc, h⟩ ↦ ⟨c s, ⟨c, hc, rfl⟩, by rw [← h, edist_comm s t]; exact hLip c hc t s⟩)

/-- Closed-thickening containment (`QGeodNote`) for a `λ`-quasigeodesic path in
`ClosedBoundeds X`: every slice `γ t` lies inside `(γ 0)_{tL} ∩ (γ 1)_{(1-t)L}` where
`L = λ * dist (γ 0) (γ 1)`. -/
theorem mem_closedThickening_of_isQuasigeodesicPath {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {γ : C(I, ClosedBoundeds X)} (hγ : IsQuasigeodesicPath lam γ) (t : I) :
    (γ t : Set X) ⊆
      ((γ 0).closedThickening
        (mul_nonneg t.2.1 (mul_nonneg hγ.pos.le (dist_nonneg : 0 ≤ dist (γ 0) (γ 1)))) : Set X) ∩
      ((γ 1).closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2)
        (mul_nonneg hγ.pos.le (dist_nonneg : 0 ≤ dist (γ 0) (γ 1)))) : Set X) := fun _ hx ↦
  ⟨ClosedBoundeds.mem_closedThickening_of_dist_le _ (by
      have h := hγ.dist_le t 0; rw [Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at h
      exact h.trans_eq (mul_comm _ _)) hx,
    ClosedBoundeds.mem_closedThickening_of_dist_le _ (by
      have h := hγ.dist_le t 1
      rw [Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h
      exact h.trans_eq (mul_comm _ _)) hx⟩

/-- Closed-thickening containment (`QGeodNote`) for an `L`-Lipschitz path in `X` (`0 ≤ L`)
starting in `A` and ending in `B`. -/
theorem mem_closedThickening_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) {A B : ClosedBoundeds X} {c : C(I, X)}
    (hc : LipschitzWith L.toNNReal c) (ha : c 0 ∈ A) (hb : c 1 ∈ B) (t : I) :
    c t ∈ Metric.closedBall (c 0) ((t : ℝ) * L) ∩ Metric.closedBall (c 1) ((1 - (t : ℝ)) * L) ∧
    c t ∈ (A.closedThickening (mul_nonneg t.2.1 hL) : Set X) ∩
      (B.closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2) hL) : Set X) := by
  have hd0 : dist (c t) (c 0) ≤ (t : ℝ) * L := by
    have h := hc.dist_le_mul t 0; rw [Real.coe_toNNReal L hL, Subtype.dist_eq, Real.dist_eq,
      Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at h; exact h.trans_eq (mul_comm L t)
  have hd1 : dist (c t) (c 1) ≤ (1 - (t : ℝ)) * L := by
    have h := hc.dist_le_mul t 1; rw [Real.coe_toNNReal L hL, Subtype.dist_eq, Real.dist_eq,
      Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h
    exact h.trans_eq (mul_comm L (1 - t))
  exact ⟨⟨Metric.mem_closedBall.mpr hd0, Metric.mem_closedBall.mpr hd1⟩,
    ⟨ClosedBoundeds.mem_closedThickening_of_mem_dist_le _ ha hd0,
      ClosedBoundeds.mem_closedThickening_of_mem_dist_le _ hb hd1⟩⟩

private lemma lipschitzWith_of_mem_geodesicPaths_le {X : Type*} [PseudoMetricSpace X]
    {x y : X} {r : ℝ} (hxy : dist x y ≤ r) {p : C(I, X)}
    (hp : p ∈ TauCeti.geodesicPaths X) (hp0 : p 0 = x) (hp1 : p 1 = y) :
    LipschitzWith r.toNNReal p :=
  LipschitzWith.of_dist_le' fun u v ↦ by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h := (TauCeti.mem_geodesicPaths_iff.mp hp) u v; rw [hp0, hp1] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) |>.trans_eq (mul_comm _ _)

private lemma exists_lipschitzWith_concat_at {X : Type*} [PseudoMetricSpace X] {L : ℝ}
    (hL : 0 ≤ L) {s : I} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) {a x b : X}
    {p₁ p₂ : C(I, X)} (hp₁0 : p₁ 0 = a) (hp₁1 : p₁ 1 = x) (hp₂0 : p₂ 0 = x) (hp₂1 : p₂ 1 = b)
    (hp₁ : LipschitzWith ((s : ℝ) * L).toNNReal p₁)
    (hp₂ : LipschitzWith ((1 - (s : ℝ)) * L).toNNReal p₂) :
    ∃ c : C(I, X), LipschitzWith L.toNNReal c ∧ c 0 = a ∧ c 1 = b ∧ c s = x := by
  have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  let β₁ : I → I := fun t ↦ projIcc 0 1 zero_le_one ((t : ℝ) / (s : ℝ))
  let β₂ : I → I := fun t ↦ projIcc 0 1 zero_le_one (((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)))
  have hβ₁_s : β₁ s = 1 := by simp [β₁, div_self hs0.ne']
  have hβ₂_s : β₂ s = 0 := by simp [β₂]
  have hβ₁_mem : ∀ {u : I}, (u : ℝ) ≤ s → (β₁ u : ℝ) = u / s := fun {u} hus ↦ congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨div_nonneg u.2.1 hs0.le, (div_le_one hs0).mpr hus⟩)
  have hβ₂_mem : ∀ {u : I}, (s : ℝ) ≤ u → (β₂ u : ℝ) = (u - s) / (1 - s) := fun {u} hsu ↦
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨div_nonneg (sub_nonneg.mpr hsu) h1s.le, (div_le_one h1s).mpr (sub_le_sub_right u.2.2 _)⟩)
  let c : C(I, X) := ⟨fun t ↦ if (t : ℝ) ≤ (s : ℝ) then p₁ (β₁ t) else p₂ (β₂ t),
    Continuous.if_le (p₁.continuous.comp (continuous_projIcc.comp
      (continuous_subtype_val.div_const _))) (p₂.continuous.comp (continuous_projIcc.comp
      ((continuous_subtype_val.sub continuous_const).div_const _))) continuous_subtype_val
      continuous_const fun t ht ↦ by rw [Subtype.ext ht, hβ₁_s, hβ₂_s, hp₁1, hp₂0]⟩
  have hc_le : ∀ {t : I}, (t : ℝ) ≤ s → c t = p₁ (β₁ t) := fun h ↦ by
    simp only [c, ContinuousMap.coe_mk, h, ↓reduceIte]
  have hc_ge : ∀ {t : I}, (s : ℝ) ≤ (t : ℝ) → c t = p₂ (β₂ t) := fun {t} ht ↦ by
    rcases eq_or_lt_of_le ht with hts | hlt
    · rw [Subtype.ext hts.symm, hc_le le_rfl, hβ₁_s, hβ₂_s, hp₁1, hp₂0]
    · simp only [c, ContinuousMap.coe_mk, not_le.mpr hlt, ↓reduceIte]
  have hc0 : c 0 = a := by rw [hc_le (show ((0 : I) : ℝ) ≤ s from hs0.le)]; simp [β₁, hp₁0]
  have hc1 : c 1 = b := by
    rw [hc_ge (show (s : ℝ) ≤ (1 : I) from hs1.le)]; simp [β₂, div_self h1s.ne', hp₂1]
  have hc_lip : LipschitzWith L.toNNReal c := by
    refine Path.lipschitzWith_of_partition ⟨c, hc0, hc1⟩ ![0, s, 1] rfl rfl
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> [exact s.2.1; exact s.2.2])
      L.toNNReal fun i u hu v hv ↦ ?_
    rw [Real.coe_toNNReal L hL]; fin_cases i
    · change dist (c u) (c v) ≤ L * dist u v; rw [hc_le hu.2, hc_le hv.2]
      have hsub := hp₁.dist_le_mul (β₁ u) (β₁ v)
      rw [Real.coe_toNNReal _ (mul_nonneg hs0.le hL), Subtype.dist_eq, Real.dist_eq,
        hβ₁_mem hu.2, hβ₁_mem hv.2, ← sub_div, abs_div, abs_of_pos hs0] at hsub
      exact hsub.trans_eq (by rw [Subtype.dist_eq, Real.dist_eq]; field_simp [hs0.ne'])
    · change dist (c u) (c v) ≤ L * dist u v; rw [hc_ge hu.1, hc_ge hv.1]
      have hsub := hp₂.dist_le_mul (β₂ u) (β₂ v)
      rw [Real.coe_toNNReal _ (mul_nonneg h1s.le hL), Subtype.dist_eq, Real.dist_eq,
        hβ₂_mem hu.1, hβ₂_mem hv.1, show ((u : ℝ) - s) / (1 - s) - ((v : ℝ) - s) / (1 - s) =
          ((u : ℝ) - v) / (1 - s) by ring, abs_div, abs_of_pos h1s] at hsub
      exact hsub.trans_eq (by rw [Subtype.dist_eq, Real.dist_eq]; field_simp [h1s.ne'])
  exact ⟨c, hc_lip, hc0, hc1, by rw [hc_le le_rfl, hβ₁_s, hp₁1]⟩

private lemma exists_path_through_closedThickening_of_compacts {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {L : ℝ} (hL : 0 ≤ L) (A B : NonemptyCompacts X) (t : I) {x : X}
    (hxA : x ∈ (A.toClosedBoundeds.closedThickening (mul_nonneg t.2.1 hL) : Set X))
    (hxB : x ∈ (B.toClosedBoundeds.closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2) hL) :
      Set X)) : ∃ c : C(I, X), LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B ∧ c t = x := by
  obtain ⟨a, ha, hinfA⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty x
  obtain ⟨b, hb, hinfB⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  have hax : dist a x ≤ (t : ℝ) * L := by
    rw [dist_comm, ← hinfA]; simpa only [NonemptyCompacts.coe_toClosedBoundeds] using
      (ClosedBoundeds.mem_closedThickening (mul_nonneg t.2.1 hL)).mp (SetLike.mem_coe.mp hxA)
  have hxb : dist x b ≤ (1 - (t : ℝ)) * L := by
    rw [← hinfB]; simpa only [NonemptyCompacts.coe_toClosedBoundeds] using
      (ClosedBoundeds.mem_closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2) hL)).mp
        (SetLike.mem_coe.mp hxB)
  obtain ⟨p₁, hp₁_geod, hp₁0, hp₁1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths a x
  obtain ⟨p₂, hp₂_geod, hp₂0, hp₂1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths x b
  have hp₁_lip := lipschitzWith_of_mem_geodesicPaths_le hax hp₁_geod hp₁0 hp₁1
  have hp₂_lip := lipschitzWith_of_mem_geodesicPaths_le hxb hp₂_geod hp₂0 hp₂1
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0_pos
  · have hteq : t = 0 := Subtype.ext ht0.symm; subst hteq
    have hxa : x = a := dist_eq_zero.mp (le_antisymm (by simpa [dist_comm] using hax) dist_nonneg)
    exact ⟨p₂, by simpa only [Icc.coe_zero, sub_zero, one_mul] using hp₂_lip,
      hp₂0.symm ▸ hxa.symm ▸ ha, hp₂1.symm ▸ hb, hp₂0⟩
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1_lt
  · have hteq : t = 1 := Subtype.ext ht1; subst hteq
    have hxb0 : x = b := dist_eq_zero.mp (le_antisymm (by simpa using hxb) dist_nonneg)
    exact ⟨p₁, by simpa only [Icc.coe_one, one_mul] using hp₁_lip,
      hp₁0.symm ▸ ha, hp₁1.symm ▸ hxb0 ▸ hb, hp₁1⟩
  exact (exists_lipschitzWith_concat_at hL ht0_pos ht1_lt hp₁0 hp₁1 hp₂0 hp₂1 hp₁_lip hp₂_lip).imp
    fun c ⟨hlip, hc0, hc1, hct⟩ ↦ ⟨hlip, hc0 ▸ ha, hc1 ▸ hb, hct⟩

/-- Closed-thickening representation (`QGeodEquiv2`) for `A, B : NonemptyCompacts X` in a geodesic
metric space `[TauCeti.IsGeodesicSpace X]` (`1 ≤ lam`): setting `L := lam * dist A B`,
`γ t := A_{tL} ∩ B_{(1-t)L}` defines a `λ`-quasigeodesic path `γ : C(I, ClosedBoundeds X)` and
admits a maximal collection `S` of `L`-Lipschitz paths in `X` from `A` to `B` with densely complete
endpoint relation and pointwise closure representation `closure {c t | c ∈ S} = (γ t : Set X)`. -/
theorem exists_maximal_lipschitzPaths_closedThickening_of_compacts {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {lam : ℝ} (hlam : 1 ≤ lam) (A B : NonemptyCompacts X) :
    let L : ℝ := lam * dist A B
    ∃ γ : C(I, ClosedBoundeds X),
      γ 0 = A.toClosedBoundeds ∧ γ 1 = B.toClosedBoundeds ∧ IsQuasigeodesicPath lam γ ∧
      (∀ t : I, (γ t : Set X) =
        (A.toClosedBoundeds.closedThickening (mul_nonneg t.2.1
          (mul_nonneg (zero_le_one.trans hlam) (dist_nonneg : 0 ≤ dist A B))) : Set X) ∩
        (B.toClosedBoundeds.closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2)
          (mul_nonneg (zero_le_one.trans hlam) (dist_nonneg : 0 ≤ dist A B))) : Set X)) ∧
      ∃ S : Set C(I, X), (∀ c ∈ S, LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) ∧
        IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
        (∀ t : I, closure {c t | c ∈ S} = (γ t : Set X)) ∧
        (∀ S' : Set C(I, X), S ⊆ S' →
          (∀ c ∈ S', LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) →
          (∀ t : I, closure {c t | c ∈ S'} ⊆ (γ t : Set X)) → S' = S) := by
  intro L
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans hlam) (dist_nonneg : 0 ≤ dist A B)
  let S : Set C(I, X) := {c : C(I, X) | LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B}
  have mkGeod : ∀ (a b : X), a ∈ A → b ∈ B → dist a b ≤ dist A B →
      ∃ c ∈ S, (c 0, c 1) = (a, b) := fun a b ha hb hab ↦
    let ⟨c, hc_geod, hc0, hc1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths a b
    ⟨c, ⟨lipschitzWith_of_mem_geodesicPaths_le (hab.trans (le_mul_of_one_le_left dist_nonneg hlam))
      hc_geod hc0 hc1, hc0.symm ▸ ha, hc1.symm ▸ hb⟩, Prod.ext hc0 hc1⟩
  have hRel_comp : IsCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) :=
    isCompleteRel_iff.mpr ⟨by rintro _ ⟨c, hc, rfl⟩; exact ⟨hc.2.1, hc.2.2⟩,
      fun a ha ↦ by
        obtain ⟨b, hb, hab⟩ := (isCompleteRel_iff.mp
          (isCompleteRel_nonemptyCompactsProximalRel A B)).2.1 a ha
        exact ⟨b, hb, mkGeod a b ha hb hab.2⟩,
      fun b hb ↦ by
        obtain ⟨a, ha, hab⟩ := (isCompleteRel_iff.mp
          (isCompleteRel_nonemptyCompactsProximalRel A B)).2.2 b hb
        exact ⟨a, ha, mkGeod a b ha hb hab.2⟩⟩
  have hS_ne : S.Nonempty := let ⟨a, ha⟩ := A.nonempty
    let ⟨_, _, c, hcS, _⟩ := (isCompleteRel_iff.mp hRel_comp).2.1 a ha; ⟨c, hcS⟩
  let γFun : I → ClosedBoundeds X := fun t ↦
    let A_t := A.toClosedBoundeds.closedThickening (mul_nonneg t.2.1 hL)
    let B_t := B.toClosedBoundeds.closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2) hL)
    ⟨(A_t : Set X) ∩ (B_t : Set X), ⟨hS_ne.some t, (mem_closedThickening_of_lipschitzWith hL
        hS_ne.some_mem.1 hS_ne.some_mem.2.1 hS_ne.some_mem.2.2 t).2⟩,
      A_t.isClosed.inter B_t.isClosed, A_t.isBounded.subset inter_subset_left⟩
  have hSlice_eq : ∀ t : I, {c t | c ∈ S} = (γFun t : Set X) := fun t ↦ by
    ext x; refine ⟨by rintro ⟨c, hc, rfl⟩; exact (mem_closedThickening_of_lipschitzWith hL hc.1
        hc.2.1 hc.2.2 t).2, fun ⟨hxA, hxB⟩ ↦ ?_⟩
    obtain ⟨c, hcLip, hc0, hc1, hct⟩ :=
      exists_path_through_closedThickening_of_compacts hL A B t hxA hxB
    exact ⟨c, ⟨hcLip, hc0, hc1⟩, hct⟩
  have hLip_γ : LipschitzWith L.toNNReal γFun := fun s t ↦ by
    rw [ClosedBoundeds.edist_eq_hausdorffEDist, ← hSlice_eq s, ← hSlice_eq t]
    exact hausdorffEDist_slice_le S (fun _ hc ↦ hc.1) s t
  let γ : C(I, ClosedBoundeds X) := ⟨γFun, hLip_γ.continuous⟩
  have hSlice_cl : ∀ t : I, closure {c t | c ∈ S} = (γ t : Set X) := fun t ↦ by
    change closure {c t | c ∈ S} = (γFun t : Set X); rw [hSlice_eq t, (γFun t).isClosed.closure_eq]
  have hEnds := closure_slice_eq_of_isDenselyCompleteRel A.isCompact.isClosed B.isCompact.isClosed
    (S := S) (fun c hc ↦ ⟨hc.2.1, hc.2.2⟩) hRel_comp.isDenselyCompleteRel
  have hγ0 : γ 0 = A.toClosedBoundeds := SetLike.coe_injective
    (by change (γFun 0 : Set X) = A; rw [← (γFun 0).isClosed.closure_eq, ← hSlice_eq 0, hEnds.1])
  have hγ1 : γ 1 = B.toClosedBoundeds := SetLike.coe_injective
    (by change (γFun 1 : Set X) = B; rw [← (γFun 1).isClosed.closure_eq, ← hSlice_eq 1, hEnds.2])
  refine ⟨γ, hγ0, hγ1, ⟨hlam, fun s t ↦ ?_⟩, fun _ ↦ rfl, S, fun _ hc ↦ hc,
    hRel_comp.isDenselyCompleteRel, hSlice_cl, fun S' hSS' hEnd' _ ↦
    Subset.antisymm (fun c hc ↦ hEnd' c hc) hSS'⟩
  have h := hLip_γ.dist_le_mul s t; rw [Real.coe_toNNReal L hL, Subtype.dist_eq, Real.dist_eq] at h
  simpa only [γ, ContinuousMap.coe_mk, hγ0, hγ1,
    TopologicalSpace.NonemptyCompacts.isometry_toClosedBoundeds.dist_eq] using h

/-- Proper-space specialization of
`exists_maximal_lipschitzPaths_closedThickening_of_compacts` for `A, B : ClosedBoundeds X`. -/
theorem exists_maximal_lipschitzPaths_closedThickening_of_properSpace {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsGeodesicSpace X] {lam : ℝ} (hlam : 1 ≤ lam)
    (A B : ClosedBoundeds X) :
    let L : ℝ := lam * dist A B
    ∃ γ : C(I, ClosedBoundeds X), γ 0 = A ∧ γ 1 = B ∧ IsQuasigeodesicPath lam γ ∧
      (∀ t : I, (γ t : Set X) = (A.closedThickening (mul_nonneg t.2.1 (mul_nonneg
          (zero_le_one.trans hlam) (dist_nonneg : 0 ≤ dist A B))) : Set X) ∩
        (B.closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg
          (zero_le_one.trans hlam) (dist_nonneg : 0 ≤ dist A B))) : Set X)) ∧
      ∃ S : Set C(I, X), (∀ c ∈ S, LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) ∧
        IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
        (∀ t : I, closure {c t | c ∈ S} = (γ t : Set X)) ∧
        (∀ S' : Set C(I, X), S ⊆ S' → (∀ c ∈ S', LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) →
          (∀ t : I, closure {c t | c ∈ S'} ⊆ (γ t : Set X)) → S' = S) := by
  have hA_eq : A.toPrecompactClosed.toNonemptyCompacts.toClosedBoundeds = A :=
    SetLike.coe_injective (by
      simp only [TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds,
        PrecompactClosed.coe_toNonemptyCompacts, ClosedBoundeds.coe_toPrecompactClosed])
  have hB_eq : B.toPrecompactClosed.toNonemptyCompacts.toClosedBoundeds = B :=
    SetLike.coe_injective (by
      simp only [TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds,
        PrecompactClosed.coe_toNonemptyCompacts, ClosedBoundeds.coe_toPrecompactClosed])
  have hdist_eq :
      dist A.toPrecompactClosed.toNonemptyCompacts B.toPrecompactClosed.toNonemptyCompacts =
        dist A B := by
    rw [PrecompactClosed.dist_toNonemptyCompacts, ClosedBoundeds.dist_toPrecompactClosed]
  simpa only [hA_eq, hB_eq, hdist_eq, PrecompactClosed.coe_toNonemptyCompacts,
    ClosedBoundeds.coe_toPrecompactClosed, PrecompactClosed.mem_toNonemptyCompacts,
    ClosedBoundeds.mem_toPrecompactClosed] using
    exists_maximal_lipschitzPaths_closedThickening_of_compacts hlam
      A.toPrecompactClosed.toNonemptyCompacts B.toPrecompactClosed.toNonemptyCompacts

end ClosedThickeningRepresentation

/-! ### Noncompact Geodesic Counterexample for `QGeodEquiv2` -/

section QGeodCounterexample

/-- Leg length `1 / 2 + 1 / (n + 2)` from the spine endpoints to `A` and `B` on branch `n`. -/
noncomputable def QGeodCounterexample.legLen (n : ℕ) : ℝ := 1 / 2 + 1 / ((n + 2 : ℕ) : ℝ)

private lemma half_lt_legLen (n : ℕ) : 1 / 2 < QGeodCounterexample.legLen n := by
  have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  simp only [QGeodCounterexample.legLen]; linarith [div_pos one_pos hn]

private lemma legLen_le_one (n : ℕ) : QGeodCounterexample.legLen n ≤ 1 := by
  have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hdiv : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  simp only [QGeodCounterexample.legLen]; linarith

/-- Circumference `3 + 2 / (n + 2)` of the `n`-th circle glued to `[0, 1]`. -/
noncomputable def QGeodCounterexample.perim (n : ℕ) : ℝ := 3 + 2 / ((n + 2 : ℕ) : ℝ)

private lemma perim_def (n : ℕ) : QGeodCounterexample.perim n = 3 + 2 / ((n + 2 : ℕ) : ℝ) := rfl

private lemma perim_eq (n : ℕ) :
    QGeodCounterexample.perim n = 2 + 2 * QGeodCounterexample.legLen n := by
  simp only [QGeodCounterexample.perim, QGeodCounterexample.legLen]; ring

private lemma three_lt_perim (n : ℕ) : 3 < QGeodCounterexample.perim n := by
  have := half_lt_legLen n; linarith [perim_eq n]

private lemma perim_le_four (n : ℕ) : QGeodCounterexample.perim n ≤ 4 := by
  have := legLen_le_one n; linarith [perim_eq n]

/-- Noncompact geodesic metric space obtained by gluing circles of circumference
`3 + 2 / (n + 2)` along a shared spine interval `[0, 1]`. -/
inductive QGeodCounterexample : Type where
  | spine (a : Icc (0 : ℝ) 1) : QGeodCounterexample
  | arc (n : ℕ) (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) : QGeodCounterexample

namespace QGeodCounterexample

/-- Circle distance `min |a - b| (P - |a - b|)` on a circle of circumference `P`. -/
noncomputable def cDist (P a b : ℝ) : ℝ := min |a - b| (P - |a - b|)

private lemma cDist_nonneg {P a b : ℝ} (ha0 : 0 ≤ a) (haP : a ≤ P) (hb0 : 0 ≤ b) (hbP : b ≤ P) :
    0 ≤ cDist P a b := by
  refine le_min (abs_nonneg _) (sub_nonneg.mpr ?_)
  rw [abs_le]; constructor <;> linarith

private lemma cDist_self {P : ℝ} (hP : 0 ≤ P) (a : ℝ) : cDist P a a = 0 := by
  simp [cDist, hP]

private lemma cDist_comm (P a b : ℝ) : cDist P a b = cDist P b a := by
  simp only [cDist, abs_sub_comm]

private lemma cDist_eq_zero_iff {P a b : ℝ} (ha0 : 0 ≤ a) (haP : a < P) (hb0 : 0 ≤ b)
    (hbP : b < P) : cDist P a b = 0 ↔ a = b := by
  have hP : 0 ≤ P := ha0.trans haP.le
  rw [cDist, min_eq_iff]; constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact sub_eq_zero.mp (abs_eq_zero.mp h)
    · have hab : |a - b| < P := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  · rintro rfl; left; simp [hP]

private lemma cDist_le_abs (P a b : ℝ) : cDist P a b ≤ |a - b| := min_le_left _ _

private lemma cDist_eq_abs_of_two_mul {P a b : ℝ} (h : 2 * |a - b| ≤ P) :
    cDist P a b = |a - b| := min_eq_left (by linarith)

private lemma cDist_triangle {P a b c : ℝ} (ha0 : 0 ≤ a) (haP : a ≤ P) (hb0 : 0 ≤ b)
    (hbP : b ≤ P) (hc0 : 0 ≤ c) (hcP : c ≤ P) :
    cDist P a c ≤ cDist P a b + cDist P b c := by
  have h1 : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  have h2 : |b - c| ≤ |a - b| + |a - c| := by rw [abs_sub_comm a b]; exact abs_sub_le b a c
  have h3 : |a - b| ≤ |a - c| + |b - c| := by rw [abs_sub_comm b c]; exact abs_sub_le a c b
  simp only [cDist]
  rcases le_total |a - b| (P - |a - b|) with hA | hA <;>
    rcases le_total |b - c| (P - |b - c|) with hB | hB
  · rw [min_eq_left hA, min_eq_left hB]; exact (min_le_left _ _).trans h1
  · rw [min_eq_left hA, min_eq_right hB]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hA, min_eq_left hB]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hA, min_eq_right hB]
    refine (min_le_left _ _).trans ?_
    have hw : |a - c| ≤ P := abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
    · have : |a - c| = |a - b| + |b - c| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
          abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
        ring
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcb), abs_le]
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hbc), abs_le]
      constructor <;> linarith
    · have : |a - c| = |a - b| + |b - c| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hcb),
          abs_of_nonneg (sub_nonneg.mpr (hcb.trans hba))]
        ring
      linarith

private lemma cDist_spine_arc_eq_min {n : ℕ} {a u : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hu1 : 1 ≤ u) (_huP : u ≤ perim n) :
    cDist (perim n) a u =
      min (a + cDist (perim n) 0 u) ((1 - a) + cDist (perim n) 1 u) := by
  have hau : |a - u| = u - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha1.trans hu1))]
  have h0u : |0 - u| = u := by rw [zero_sub, abs_neg, abs_of_nonneg (zero_le_one.trans hu1)]
  have h1u : |1 - u| = u - 1 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu1)]
  simp only [cDist, hau, h0u, h1u]
  refine le_antisymm (le_min ?_ ?_) (le_min ?_ ?_)
  · rw [add_min]
    refine le_min ?_ ?_
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  · rw [add_min]
    refine le_min ?_ ?_
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  · exact min_le_of_right_le (by linarith [min_le_left (u - 1) (perim n - (u - 1))])
  · exact min_le_of_left_le (by linarith [min_le_right u (perim n - u)])

/-- Distance from a point in `QGeodCounterexample` to the left spine hub `0`. -/
noncomputable def dL : QGeodCounterexample → ℝ
  | .spine a => a.1
  | .arc n u => cDist (perim n) u.1 0

/-- Distance from a point in `QGeodCounterexample` to the right spine hub `1`. -/
noncomputable def dR : QGeodCounterexample → ℝ
  | .spine a => 1 - a.1
  | .arc n u => cDist (perim n) u.1 1

/-- Explicit amalgamated circle metric on `QGeodCounterexample`. -/
noncomputable def qDist : QGeodCounterexample → QGeodCounterexample → ℝ
  | .spine a, .spine b => |a.1 - b.1|
  | .spine a, .arc n u => cDist (perim n) a.1 u.1
  | .arc n u, .spine b => cDist (perim n) u.1 b.1
  | .arc n u, .arc m v =>
      if n = m then cDist (perim n) u.1 v.1
      else min (dL (.arc n u) + dL (.arc m v)) (dR (.arc n u) + dR (.arc m v))

private noncomputable def coord : QGeodCounterexample → ℝ
  | .spine a => a.1
  | .arc _ u => u.1

private lemma dL_nonneg (x : QGeodCounterexample) : 0 ≤ dL x := by
  cases x with
  | spine a => exact a.2.1
  | arc n u =>
    have hP := three_lt_perim n
    exact cDist_nonneg (by linarith [u.2.1]) (by rw [perim_def]; exact u.2.2.le) le_rfl
      (by linarith)

private lemma dR_nonneg (x : QGeodCounterexample) : 0 ≤ dR x := by
  cases x with
  | spine a => exact sub_nonneg.mpr a.2.2
  | arc n u =>
    have hP := three_lt_perim n
    exact cDist_nonneg (by linarith [u.2.1]) (by rw [perim_def]; exact u.2.2.le) zero_le_one
      (by linarith)

private lemma dL_arc_pos {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    0 < dL (.arc n u) := by
  simp only [dL, cDist, sub_zero, abs_of_pos (by linarith [u.2.1] : 0 < u.1), perim]
  exact lt_min (by linarith [u.2.1]) (sub_pos.mpr u.2.2)

private lemma dR_arc_pos {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    0 < dR (.arc n u) := by
  have hP := three_lt_perim n
  simp only [dR, cDist, abs_of_pos (sub_pos.mpr u.2.1)]
  exact lt_min (sub_pos.mpr u.2.1) (by rw [perim_def]; linarith [u.2.1, u.2.2])

private lemma hub_triangle (z : QGeodCounterexample) :
    1 ≤ dL z + dR z ∧ dL z ≤ 1 + dR z ∧ dR z ≤ 1 + dL z := by
  cases z with
  | spine a =>
    simp only [dL, dR]; constructor <;> [linarith; constructor <;> linarith [a.2.1, a.2.2]]
  | arc n u =>
    have hP := three_lt_perim n
    have huP : u.1 ≤ perim n := by rw [perim_def]; exact u.2.2.le
    have h01 : cDist (perim n) 0 1 = 1 :=
      (cDist_eq_abs_of_two_mul (by rw [zero_sub, abs_neg, abs_one]; linarith)).trans
        (by norm_num)
    have ht1 := cDist_triangle le_rfl (by linarith) (by linarith [u.2.1]) huP zero_le_one
      (by linarith)
    have ht2 := cDist_triangle (by linarith [u.2.1]) huP zero_le_one (by linarith) le_rfl
      (by linarith)
    have ht3 := cDist_triangle (by linarith [u.2.1]) huP le_rfl (by linarith) zero_le_one
      (by linarith)
    rw [h01, cDist_comm (perim n) 0 u.1] at ht1
    rw [cDist_comm (perim n) 1 0, h01] at ht2
    rw [h01] at ht3
    exact ⟨ht1, ht2.trans_eq (add_comm _ _), ht3.trans_eq (add_comm _ _)⟩

private lemma qDist_le_hubs (x y : QGeodCounterexample) :
    qDist x y ≤ dL x + dL y ∧ qDist x y ≤ dR x + dR y := by
  cases x with
  | spine a =>
    cases y with
    | spine b =>
      simp only [qDist, dL, dR]
      refine ⟨(abs_sub_le a.1 0 b.1).trans (by rw [sub_zero, zero_sub, abs_neg,
        abs_of_nonneg a.2.1, abs_of_nonneg b.2.1]), ?_⟩
      refine (abs_sub_le a.1 1 b.1).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr a.2.2), abs_sub_comm 1 b.1,
        abs_of_nonpos (sub_nonpos.mpr b.2.2)]
      linarith
    | arc n u =>
      have huP : u.1 ≤ perim n := by rw [perim_def]; exact u.2.2.le
      have hc := cDist_spine_arc_eq_min a.2.1 a.2.2 u.2.1.le huP
      simp only [qDist, dL, dR]
      rw [cDist_comm (perim n) 0 u.1, cDist_comm (perim n) 1 u.1] at hc
      rw [hc]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  | arc n u =>
    cases y with
    | spine b =>
      have huP : u.1 ≤ perim n := by rw [perim_def]; exact u.2.2.le
      have hc := cDist_spine_arc_eq_min b.2.1 b.2.2 u.2.1.le huP
      simp only [qDist, dL, dR, cDist_comm (perim n) u.1 b.1]
      rw [cDist_comm (perim n) 0 u.1, cDist_comm (perim n) 1 u.1] at hc
      rw [hc]
      exact ⟨(min_le_left _ _).trans_eq (add_comm _ _),
        (min_le_right _ _).trans_eq (add_comm _ _)⟩
    | arc m v =>
      by_cases hnm : n = m
      · subst hnm
        have hP := three_lt_perim n
        have huP : u.1 ≤ perim n := by rw [perim_def]; exact u.2.2.le
        have hvP : v.1 ≤ perim n := by rw [perim_def]; exact v.2.2.le
        simp only [qDist, ↓reduceIte, dL, dR]
        exact ⟨(cDist_triangle (by linarith [u.2.1]) huP le_rfl (by linarith)
            (by linarith [v.2.1]) hvP).trans_eq (by rw [cDist_comm (perim n) 0 v.1]),
          (cDist_triangle (by linarith [u.2.1]) huP zero_le_one (by linarith)
            (by linarith [v.2.1]) hvP).trans_eq (by rw [cDist_comm (perim n) 1 v.1])⟩
      · simp only [qDist, hnm, ↓reduceIte]; exact ⟨min_le_left _ _, min_le_right _ _⟩

private lemma qDist_spine_arc {n : ℕ} (a : Icc (0 : ℝ) 1)
    (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    qDist (.spine a) (.arc n u) = min (dL (.spine a) + dL (.arc n u))
      (dR (.spine a) + dR (.arc n u)) := by
  have huP : u.1 ≤ perim n := by rw [perim_def]; exact u.2.2.le
  simp only [qDist, dL, dR]
  rw [cDist_comm (perim n) u.1 0, cDist_comm (perim n) u.1 1]
  exact cDist_spine_arc_eq_min a.2.1 a.2.2 u.2.1.le huP

private lemma qDist_arc_spine {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ)))
    (b : Icc (0 : ℝ) 1) :
    qDist (.arc n u) (.spine b) = min (dL (.arc n u) + dL (.spine b))
      (dR (.arc n u) + dR (.spine b)) := by
  have huP : u.1 ≤ perim n := by rw [perim_def]; exact u.2.2.le
  simp only [qDist, dL, dR, cDist_comm (perim n) u.1 b.1]
  rw [cDist_comm (perim n) u.1 0, cDist_comm (perim n) u.1 1,
    cDist_spine_arc_eq_min b.2.1 b.2.2 u.2.1.le huP]
  simp only [add_comm]

private lemma dL_dR_le_spine_arc (n : ℕ) (x y : QGeodCounterexample)
    (hx : (∃ a, x = .spine a) ∨ (∃ u, x = .arc n u))
    (hy : (∃ b, y = .spine b) ∨ (∃ v, y = .arc n v)) :
    qDist x y = cDist (perim n) (coord x) (coord y) ∧
    dL x ≤ qDist x y + dL y ∧ dR x ≤ qDist x y + dR y := by
  have hP := three_lt_perim n
  have h_pos : ∀ z, ((∃ a, z = .spine a) ∨ (∃ u, z = .arc n u)) →
      0 ≤ coord z ∧ coord z ≤ perim n ∧
      dL z = cDist (perim n) (coord z) 0 ∧ dR z = cDist (perim n) (coord z) 1 := by
    rintro z (⟨a, rfl⟩ | ⟨u, rfl⟩)
    · refine ⟨a.2.1, by simp only [coord]; linarith [a.2.2], ?_, ?_⟩
      · have h2 : 2 * |a.1 - 0| ≤ perim n := by
          rw [sub_zero, abs_of_nonneg a.2.1]; linarith [a.2.2]
        simpa [dL, coord, abs_of_nonneg a.2.1] using (cDist_eq_abs_of_two_mul h2).symm
      · have h2 : 2 * |a.1 - 1| ≤ perim n := by
          rw [abs_of_nonpos (sub_nonpos.mpr a.2.2)]; linarith [a.2.1]
        have h1 : |a.1 - 1| = 1 - a.1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr a.2.2)]; ring
        simpa [dR, coord, h1] using (cDist_eq_abs_of_two_mul h2).symm
    · exact ⟨by simp only [coord]; linarith [u.2.1],
        by simp only [coord]; rw [perim_def]; exact u.2.2.le, rfl, rfl⟩
  rcases h_pos x hx with ⟨hx0, hxP, hxL, hxR⟩
  rcases h_pos y hy with ⟨hy0, hyP, hyL, hyR⟩
  have hdist : qDist x y = cDist (perim n) (coord x) (coord y) := by
    rcases hx with ⟨a, rfl⟩ | ⟨u, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨v, rfl⟩
    · have h2 : 2 * |a.1 - b.1| ≤ perim n := by
        have h1 : |a.1 - b.1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩
        linarith
      exact (cDist_eq_abs_of_two_mul h2).symm
    · rfl
    · rfl
    · simp [qDist, coord]
  refine ⟨hdist, ?_, ?_⟩
  · rw [hxL, hyL, hdist]
    exact cDist_triangle hx0 hxP hy0 hyP le_rfl (by linarith)
  · rw [hxR, hyR, hdist]
    exact cDist_triangle hx0 hxP hy0 hyP zero_le_one (by linarith)

private lemma qDist_triangle_via_hubs (x y z : QGeodCounterexample)
    (hxy : qDist x y = min (dL x + dL y) (dR x + dR y))
    (hyz : qDist y z = min (dL y + dL z) (dR y + dR z)) :
    qDist x z ≤ qDist x y + qDist y z := by
  rcases qDist_le_hubs x z with ⟨hLxz, hRxz⟩
  rcases hub_triangle y with ⟨hy1, hyL, hyR⟩
  rw [hxy, hyz]
  rcases le_total (dL x + dL y) (dR x + dR y) with h1 | h1 <;>
    rcases le_total (dL y + dL z) (dR y + dR z) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; linarith [dL_nonneg y]
  · rw [min_eq_left h1, min_eq_right h2]
    rcases hub_triangle z with ⟨-, hzL, -⟩; linarith
  · rw [min_eq_right h1, min_eq_left h2]
    rcases hub_triangle z with ⟨-, -, hzR⟩; linarith
  · rw [min_eq_right h1, min_eq_right h2]; linarith [dR_nonneg y]

/-- Symmetry of `qDist`. -/
theorem qDist_comm (x y : QGeodCounterexample) : qDist x y = qDist y x := by
  cases x with
  | spine a =>
    cases y with
    | spine b => simp [qDist, abs_sub_comm]
    | arc n u => simp [qDist, cDist_comm]
  | arc n u =>
    cases y with
    | spine b => simp [qDist, cDist_comm]
    | arc m v =>
      by_cases hnm : n = m
      · subst hnm; simp [qDist, cDist_comm]
      · simp [qDist, hnm, Ne.symm hnm, add_comm]

/-- Triangle inequality for `qDist`. -/
theorem qDist_triangle (x y z : QGeodCounterexample) :
    qDist x z ≤ qDist x y + qDist y z := by
  have same_branch : ∀ n, ((∃ a, x = .spine a) ∨ (∃ u, x = .arc n u)) →
      ((∃ b, y = .spine b) ∨ (∃ v, y = .arc n v)) →
      ((∃ c, z = .spine c) ∨ (∃ w, z = .arc n w)) →
      qDist x z ≤ qDist x y + qDist y z := fun n hx hy hz ↦ by
    have hP := three_lt_perim n
    have h_pos : ∀ p, ((∃ a, p = .spine a) ∨ (∃ u, p = .arc n u)) →
        0 ≤ coord p ∧ coord p ≤ perim n := by
      rintro p (⟨a, rfl⟩ | ⟨u, rfl⟩)
      · exact ⟨a.2.1, by simp only [coord]; linarith [a.2.2]⟩
      · exact ⟨by simp only [coord]; linarith [u.2.1],
          by simp only [coord]; rw [perim_def]; exact u.2.2.le⟩
    rw [(dL_dR_le_spine_arc n x z hx hz).1, (dL_dR_le_spine_arc n x y hx hy).1,
      (dL_dR_le_spine_arc n y z hy hz).1]
    exact cDist_triangle (h_pos x hx).1 (h_pos x hx).2 (h_pos y hy).1 (h_pos y hy).2
      (h_pos z hz).1 (h_pos z hz).2
  cases x with
  | spine a =>
    cases y with
    | spine b =>
      cases z with
      | spine c => exact same_branch 0 (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, rfl⟩) (Or.inl ⟨c, rfl⟩)
      | arc k w => exact same_branch k (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, rfl⟩) (Or.inr ⟨w, rfl⟩)
    | arc m v =>
      cases z with
      | spine c => exact same_branch m (Or.inl ⟨a, rfl⟩) (Or.inr ⟨v, rfl⟩) (Or.inl ⟨c, rfl⟩)
      | arc k w =>
        by_cases hmk : m = k
        · subst hmk; exact same_branch m (Or.inl ⟨a, rfl⟩) (Or.inr ⟨v, rfl⟩) (Or.inr ⟨w, rfl⟩)
        · have hbr := dL_dR_le_spine_arc m (.spine a) (.arc m v) (Or.inl ⟨a, rfl⟩) (Or.inr ⟨v, rfl⟩)
          have hyz : qDist (.arc m v) (.arc k w) =
              min (dL (.arc m v) + dL (.arc k w)) (dR (.arc m v) + dR (.arc k w)) := by
            simp [qDist, hmk]
          rw [qDist_spine_arc a w, hyz, add_min]
          exact le_min ((min_le_left _ _).trans (by linarith [hbr.2.1]))
            ((min_le_right _ _).trans (by linarith [hbr.2.2]))
  | arc n u =>
    cases y with
    | spine b =>
      cases z with
      | spine c => exact same_branch n (Or.inr ⟨u, rfl⟩) (Or.inl ⟨b, rfl⟩) (Or.inl ⟨c, rfl⟩)
      | arc k w =>
        by_cases hnk : n = k
        · subst hnk; exact same_branch n (Or.inr ⟨u, rfl⟩) (Or.inl ⟨b, rfl⟩) (Or.inr ⟨w, rfl⟩)
        · exact qDist_triangle_via_hubs (.arc n u) (.spine b) (.arc k w)
            (qDist_arc_spine u b) (qDist_spine_arc b w)
    | arc m v =>
      cases z with
      | spine c =>
        by_cases hnm : n = m
        · subst hnm; exact same_branch n (Or.inr ⟨u, rfl⟩) (Or.inr ⟨v, rfl⟩) (Or.inl ⟨c, rfl⟩)
        · have hbr := dL_dR_le_spine_arc m (.spine c) (.arc m v) (Or.inl ⟨c, rfl⟩) (Or.inr ⟨v, rfl⟩)
          have hxy : qDist (.arc n u) (.arc m v) =
              min (dL (.arc n u) + dL (.arc m v)) (dR (.arc n u) + dR (.arc m v)) := by
            simp [qDist, hnm]
          rw [qDist_arc_spine u c, hxy, min_add]
          rw [qDist_comm (.spine c) (.arc m v)] at hbr
          exact le_min ((min_le_left _ _).trans (by linarith [hbr.2.1]))
            ((min_le_right _ _).trans (by linarith [hbr.2.2]))
      | arc k w =>
        by_cases hnm : n = m <;> by_cases hmk : m = k
        · subst hnm hmk; exact same_branch n (Or.inr ⟨u, rfl⟩) (Or.inr ⟨v, rfl⟩) (Or.inr ⟨w, rfl⟩)
        · subst hnm
          have hbr := dL_dR_le_spine_arc n (.arc n u) (.arc n v)
            (Or.inr ⟨u, rfl⟩) (Or.inr ⟨v, rfl⟩)
          have hnk : n ≠ k := hmk
          have hxz : qDist (.arc n u) (.arc k w) =
              min (dL (.arc n u) + dL (.arc k w)) (dR (.arc n u) + dR (.arc k w)) := by
            simp [qDist, hnk]
          have hyz : qDist (.arc n v) (.arc k w) =
              min (dL (.arc n v) + dL (.arc k w)) (dR (.arc n v) + dR (.arc k w)) := by
            simp [qDist, hmk]
          rw [hxz, hyz, add_min]
          exact le_min ((min_le_left _ _).trans (by linarith [hbr.2.1]))
            ((min_le_right _ _).trans (by linarith [hbr.2.2]))
        · subst hmk
          have hbr := dL_dR_le_spine_arc m (.arc m w) (.arc m v)
            (Or.inr ⟨w, rfl⟩) (Or.inr ⟨v, rfl⟩)
          have hxz : qDist (.arc n u) (.arc m w) =
              min (dL (.arc n u) + dL (.arc m w)) (dR (.arc n u) + dR (.arc m w)) := by
            simp [qDist, hnm]
          have hxy : qDist (.arc n u) (.arc m v) =
              min (dL (.arc n u) + dL (.arc m v)) (dR (.arc n u) + dR (.arc m v)) := by
            simp [qDist, hnm]
          rw [hxz, hxy, min_add]
          rw [qDist_comm (.arc m w) (.arc m v)] at hbr
          exact le_min ((min_le_left _ _).trans (by linarith [hbr.2.1]))
            ((min_le_right _ _).trans (by linarith [hbr.2.2]))
        · have hxy : qDist (.arc n u) (.arc m v) =
              min (dL (.arc n u) + dL (.arc m v)) (dR (.arc n u) + dR (.arc m v)) := by
            simp [qDist, hnm]
          have hyz : qDist (.arc m v) (.arc k w) =
              min (dL (.arc m v) + dL (.arc k w)) (dR (.arc m v) + dR (.arc k w)) := by
            simp [qDist, hmk]
          exact qDist_triangle_via_hubs _ _ _ hxy hyz

/-- Reflexivity of `qDist`. -/
theorem qDist_self (x : QGeodCounterexample) : qDist x x = 0 := by
  cases x with
  | spine a => simp [qDist]
  | arc n u =>
    simp only [qDist, ↓reduceIte]
    exact cDist_self (by linarith [three_lt_perim n]) u.1

/-- Definiteness of `qDist`. -/
theorem eq_of_qDist_eq_zero {x y : QGeodCounterexample} (h : qDist x y = 0) : x = y := by
  cases x with
  | spine a =>
    cases y with
    | spine b =>
      simp only [qDist, abs_eq_zero, sub_eq_zero] at h
      exact congrArg spine (Subtype.ext h)
    | arc n u =>
      simp only [qDist] at h
      have hP := three_lt_perim n
      have hu := (cDist_eq_zero_iff a.2.1 (by linarith [a.2.2]) (by linarith [u.2.1])
        (by rw [perim_def]; exact u.2.2)).mp h
      linarith [a.2.2, u.2.1]
  | arc n u =>
    cases y with
    | spine b =>
      simp only [qDist] at h
      have hP := three_lt_perim n
      have hu := (cDist_eq_zero_iff (by linarith [u.2.1]) (by rw [perim_def]; exact u.2.2)
        b.2.1 (by linarith [b.2.2])).mp h
      linarith [u.2.1, b.2.2]
    | arc m v =>
      by_cases hnm : n = m
      · subst hnm; simp only [qDist, ↓reduceIte] at h
        have hP := three_lt_perim n
        have huv := (cDist_eq_zero_iff (by linarith [u.2.1]) (by rw [perim_def]; exact u.2.2)
          (by linarith [v.2.1]) (by rw [perim_def]; exact v.2.2)).mp h
        exact congrArg (arc n) (Subtype.ext huv)
      · simp only [qDist, hnm, ↓reduceIte, min_eq_iff] at h
        have hL := add_pos (dL_arc_pos u) (dL_arc_pos v)
        have hR := add_pos (dR_arc_pos u) (dR_arc_pos v)
        rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith

/-- Metric space structure on `QGeodCounterexample`. -/
noncomputable instance instMetricSpace : MetricSpace QGeodCounterexample where
  dist := qDist
  dist_self := qDist_self
  dist_comm := qDist_comm
  dist_triangle := qDist_triangle
  eq_of_dist_eq_zero := eq_of_qDist_eq_zero

private lemma dist_eq_qDist (x y : QGeodCounterexample) : dist x y = qDist x y := rfl

private lemma dL_eq_dist_spine_zero (x : QGeodCounterexample) :
    dist x (.spine ⟨0, le_rfl, zero_le_one⟩) = dL x := by
  cases x with
  | spine a => simp [dist_eq_qDist, qDist, dL, abs_of_nonneg a.2.1]
  | arc n u => rfl

private lemma dR_eq_dist_spine_one (x : QGeodCounterexample) :
    dist x (.spine ⟨1, zero_le_one, le_rfl⟩) = dR x := by
  cases x with
  | spine a =>
    simp only [dist_eq_qDist, qDist, dR]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr a.2.2)]
  | arc n u => rfl

private noncomputable def circlePt (n : ℕ) (u : ℝ) : QGeodCounterexample :=
  if h1 : u ≤ 1 then .spine ⟨max 0 u, le_max_left _ _, max_le zero_le_one h1⟩
  else if hP : u < perim n then .arc n ⟨u, lt_of_not_ge h1, by rw [← perim_def]; exact hP⟩
  else .spine ⟨0, le_rfl, zero_le_one⟩

private lemma circlePt_zero (n : ℕ) : circlePt n 0 = .spine ⟨0, le_rfl, zero_le_one⟩ := by
  simp only [circlePt, zero_le_one, ↓reduceDIte, max_self]

private lemma circlePt_perim (n : ℕ) :
    circlePt n (perim n) = .spine ⟨0, le_rfl, zero_le_one⟩ := by
  have h1 : ¬ perim n ≤ 1 := by linarith [three_lt_perim n]
  simp [circlePt, h1]

private lemma circlePt_spine (n : ℕ) (a : Icc (0 : ℝ) 1) : circlePt n a.1 = .spine a := by
  simp [circlePt, a.2.2, max_eq_right a.2.1]

private lemma circlePt_arc {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    circlePt n u.1 = .arc n u := by
  have h1 : ¬ u.1 ≤ 1 := not_le.mpr u.2.1
  have hP : u.1 < perim n := by rw [perim_def]; exact u.2.2
  simp [circlePt, h1, hP]

private lemma cDist_perim_left {n : ℕ} {v : ℝ} (hv : v ∈ Icc 0 (perim n)) :
    cDist (perim n) (perim n) v = cDist (perim n) 0 v := by
  simp only [cDist, abs_of_nonneg (sub_nonneg.mpr hv.2), zero_sub, abs_neg,
    abs_of_nonneg hv.1, sub_sub_cancel, min_comm]

private lemma dist_circlePt_eq {n : ℕ} {u v : ℝ} (hu : u ∈ Icc 0 (perim n))
    (hv : v ∈ Icc 0 (perim n)) : dist (circlePt n u) (circlePt n v) = cDist (perim n) u v := by
  have hP := three_lt_perim n
  have hcoord : ∀ w ∈ Icc 0 (perim n), w < perim n →
      ∃ z : QGeodCounterexample, circlePt n w = z ∧
        ((∃ a, z = .spine a) ∨ (∃ t, z = .arc n t)) ∧ coord z = w := by
    intro w hw hlt
    by_cases hw1 : w ≤ 1
    · refine ⟨.spine ⟨w, hw.1, hw1⟩, by simp [circlePt, hw1, max_eq_right hw.1],
        Or.inl ⟨_, rfl⟩, rfl⟩
    · refine ⟨.arc n ⟨w, lt_of_not_ge hw1, by rw [← perim_def]; exact hlt⟩,
        by simp [circlePt, hw1, hlt], Or.inr ⟨_, rfl⟩, rfl⟩
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt <;> rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
  · simp [circlePt_perim, cDist_self (by linarith : 0 ≤ perim n)]
  · obtain ⟨zv, hzv, hyv, hcv⟩ := hcoord v hv hv_lt
    rw [circlePt_perim, cDist_perim_left hv, hzv, dist_eq_qDist,
      (dL_dR_le_spine_arc n (.spine ⟨0, le_rfl, zero_le_one⟩) zv (Or.inl ⟨_, rfl⟩) hyv).1, hcv]
    rfl
  · obtain ⟨zu, hzu, hxu, hcu⟩ := hcoord u hu hu_lt
    rw [circlePt_perim, dist_comm, cDist_comm, cDist_perim_left hu, hzu, dist_eq_qDist,
      (dL_dR_le_spine_arc n (.spine ⟨0, le_rfl, zero_le_one⟩) zu (Or.inl ⟨_, rfl⟩) hxu).1, hcu]
    rfl
  · obtain ⟨zu, hzu, hxu, hcu⟩ := hcoord u hu hu_lt
    obtain ⟨zv, hzv, hyv, hcv⟩ := hcoord v hv hv_lt
    rw [hzu, hzv, dist_eq_qDist, (dL_dR_le_spine_arc n zu zv hxu hyv).1, hcu, hcv]

private lemma exists_circleSeg {n : ℕ} {u v : ℝ} (hu : u ∈ Icc 0 (perim n))
    (hv : v ∈ Icc 0 (perim n)) :
    ∃ γ : Path (circlePt n u) (circlePt n v),
      eVariationOn γ univ ≤ ENNReal.ofReal |u - v| := by
  let f : I → QGeodCounterexample := fun t ↦ circlePt n ((1 - (t : ℝ)) * u + (t : ℝ) * v)
  have hf_mem : ∀ t : I, (1 - (t : ℝ)) * u + (t : ℝ) * v ∈ Icc 0 (perim n) := fun t ↦
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hu.1) (mul_nonneg t.2.1 hv.1),
      (add_le_add (mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left hv.2 t.2.1)).trans_eq (by ring)⟩
  have hf_lip : LipschitzWith (Real.toNNReal |u - v|) f :=
    LipschitzWith.of_dist_le' fun s t ↦ by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact (dist_circlePt_eq (hf_mem s) (hf_mem t)).le.trans ((cDist_le_abs _ _ _).trans_eq (by
        rw [show (1 - (s : ℝ)) * u + (s : ℝ) * v - ((1 - (t : ℝ)) * u + (t : ℝ) * v) =
          (v - u) * ((s : ℝ) - t) by ring, abs_mul, abs_sub_comm v u]))
  have hf0 : f 0 = circlePt n u := by simp [f]
  have hf1 : f 1 = circlePt n v := by simp [f]
  let γ : Path (circlePt n u) (circlePt n v) := ⟨⟨f, hf_lip.continuous⟩, hf0, hf1⟩
  refine ⟨γ, hf_lip.eVariationOn_path_le.trans_eq ?_⟩
  rfl

private lemma exists_circleGeodPath {n : ℕ} {u v : ℝ} (hu : u ∈ Icc 0 (perim n))
    (hv : v ∈ Icc 0 (perim n)) :
    ∃ γ : Path (circlePt n u) (circlePt n v),
      eVariationOn γ univ ≤ ENNReal.ofReal (cDist (perim n) u v) := by
  have hP0 : (0 : ℝ) ∈ Icc 0 (perim n) := ⟨le_rfl, (three_lt_perim n).le.trans' (by norm_num)⟩
  have hPP : perim n ∈ Icc 0 (perim n) := ⟨hP0.2, le_rfl⟩
  rcases le_total |u - v| (perim n - |u - v|) with hshort | hlong
  · obtain ⟨γ, hγ⟩ := exists_circleSeg hu hv
    exact ⟨γ, hγ.trans_eq (by rw [cDist, min_eq_left hshort])⟩
  · rcases le_total u v with huv | hvu
    · obtain ⟨γ₁, h₁⟩ := exists_circleSeg hu hP0
      obtain ⟨γ₂, h₂⟩ := exists_circleSeg hPP hv
      let γ₂' : Path (circlePt n 0) (circlePt n v) :=
        γ₂.cast ((circlePt_zero n).trans (circlePt_perim n).symm) rfl
      have h₂' : eVariationOn γ₂' univ ≤ ENNReal.ofReal |perim n - v| := by
        simpa only [γ₂', Path.cast_coe] using h₂
      refine ⟨γ₁.trans γ₂', (Path.eVariationOn_trans γ₁ γ₂').trans_le ((add_le_add h₁ h₂').trans_eq
        ?_)⟩
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), cDist, min_eq_right hlong,
        sub_zero, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hv.2),
        abs_of_nonpos (sub_nonpos.mpr huv)]
      congr 1; ring
    · obtain ⟨γ₁, h₁⟩ := exists_circleSeg hu hPP
      obtain ⟨γ₂, h₂⟩ := exists_circleSeg hP0 hv
      let γ₁' : Path (circlePt n u) (circlePt n 0) :=
        γ₁.cast rfl ((circlePt_zero n).trans (circlePt_perim n).symm)
      have h₁' : eVariationOn γ₁' univ ≤ ENNReal.ofReal |u - perim n| := by
        simpa only [γ₁', Path.cast_coe] using h₁
      refine ⟨γ₁'.trans γ₂, (Path.eVariationOn_trans γ₁' γ₂).trans_le ((add_le_add h₁' h₂).trans_eq
        ?_)⟩
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), cDist, min_eq_right hlong,
        abs_sub_comm u (perim n), abs_of_nonneg (sub_nonneg.mpr hu.2), zero_sub, abs_neg,
        abs_of_nonneg hv.1, abs_of_nonneg (sub_nonneg.mpr hvu)]
      congr 1; ring

/-- `QGeodCounterexample` is a geodesic metric space. -/
instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace QGeodCounterexample := by
  rw [← isQuasiconvexSpaceWith_one_iff_isGeodesicSpace,
    isQuasiconvexSpaceWith_iff_exists_eVariationOn_le le_rfl]
  have same_branch : ∀ n (x y : QGeodCounterexample),
      ((∃ a, x = .spine a) ∨ (∃ u, x = .arc n u)) →
      ((∃ b, y = .spine b) ∨ (∃ v, y = .arc n v)) →
      ∃ γ : Path x y, eVariationOn γ univ ≤ ENNReal.ofReal (1 * dist x y) := by
    intro n x y hx hy
    have hmem : ∀ z, ((∃ a, z = .spine a) ∨ (∃ w, z = .arc n w)) →
        coord z ∈ Icc 0 (perim n) ∧ circlePt n (coord z) = z := by
      rintro z (⟨a, rfl⟩ | ⟨w, rfl⟩)
      · exact ⟨⟨a.2.1, by simp only [coord]; linarith [a.2.2, three_lt_perim n]⟩,
          circlePt_spine n a⟩
      · exact ⟨⟨by simp only [coord]; linarith [w.2.1],
          by simp only [coord]; rw [perim_def]; exact w.2.2.le⟩, circlePt_arc w⟩
    obtain ⟨γ, hγ⟩ := exists_circleGeodPath (hmem x hx).1 (hmem y hy).1
    refine ⟨γ.cast (hmem x hx).2.symm (hmem y hy).2.symm, ?_⟩
    rw [Path.cast_coe, one_mul, dist_eq_qDist, (dL_dR_le_spine_arc n x y hx hy).1]
    exact hγ
  intro x y
  cases x with
  | spine a =>
    cases y with
    | spine b => exact same_branch 0 _ _ (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, rfl⟩)
    | arc m v => exact same_branch m _ _ (Or.inl ⟨a, rfl⟩) (Or.inr ⟨v, rfl⟩)
  | arc n u =>
    cases y with
    | spine b => exact same_branch n _ _ (Or.inr ⟨u, rfl⟩) (Or.inl ⟨b, rfl⟩)
    | arc m v =>
      by_cases hnm : n = m
      · subst hnm; exact same_branch n _ _ (Or.inr ⟨u, rfl⟩) (Or.inr ⟨v, rfl⟩)
      · let z₀ : QGeodCounterexample := .spine ⟨0, le_rfl, zero_le_one⟩
        let z₁ : QGeodCounterexample := .spine ⟨1, zero_le_one, le_rfl⟩
        rcases le_total (dL (.arc n u) + dL (.arc m v)) (dR (.arc n u) + dR (.arc m v)) with hL | hR
        · obtain ⟨γ₁, h₁⟩ := same_branch n (.arc n u) z₀ (Or.inr ⟨u, rfl⟩) (Or.inl ⟨_, rfl⟩)
          obtain ⟨γ₂, h₂⟩ := same_branch m z₀ (.arc m v) (Or.inl ⟨_, rfl⟩) (Or.inr ⟨v, rfl⟩)
          refine ⟨γ₁.trans γ₂, (Path.eVariationOn_trans γ₁ γ₂).trans_le ((add_le_add h₁ h₂).trans_eq
            ?_)⟩
          rw [one_mul, one_mul, one_mul, dL_eq_dist_spine_zero, dist_comm z₀,
            dL_eq_dist_spine_zero, ← ENNReal.ofReal_add (dL_nonneg _) (dL_nonneg _),
            dist_eq_qDist]
          simp [qDist, hnm, min_eq_left hL]
        · obtain ⟨γ₁, h₁⟩ := same_branch n (.arc n u) z₁ (Or.inr ⟨u, rfl⟩) (Or.inl ⟨_, rfl⟩)
          obtain ⟨γ₂, h₂⟩ := same_branch m z₁ (.arc m v) (Or.inl ⟨_, rfl⟩) (Or.inr ⟨v, rfl⟩)
          refine ⟨γ₁.trans γ₂, (Path.eVariationOn_trans γ₁ γ₂).trans_le ((add_le_add h₁ h₂).trans_eq
            ?_)⟩
          rw [one_mul, one_mul, one_mul, dR_eq_dist_spine_one, dist_comm z₁,
            dR_eq_dist_spine_one, ← ENNReal.ofReal_add (dR_nonneg _) (dR_nonneg _),
            dist_eq_qDist]
          simp [qDist, hnm, min_eq_right hR]

private noncomputable def ptA (n : ℕ) : QGeodCounterexample :=
  .arc n ⟨2 + legLen n, by linarith [half_lt_legLen n], by
    rw [← perim_def, perim_eq]; linarith [half_lt_legLen n]⟩

private noncomputable def ptB (n : ℕ) : QGeodCounterexample :=
  .arc n ⟨1 + legLen n, by linarith [half_lt_legLen n], by
    rw [← perim_def, perim_eq]; linarith [half_lt_legLen n]⟩

private lemma dL_ptA (n : ℕ) : dL (ptA n) = legLen n := by
  have h1 := half_lt_legLen n
  simp only [dL, ptA, cDist, sub_zero, abs_of_pos (by linarith : 0 < 2 + legLen n), perim_eq]
  rw [min_eq_right (by linarith)]; ring

private lemma dR_ptA (n : ℕ) : dR (ptA n) = 1 + legLen n := by
  have h1 := half_lt_legLen n
  simp only [dR, ptA, cDist, abs_of_pos (by linarith : 0 < 2 + legLen n - 1), perim_eq]
  rw [min_eq_left (by linarith)]; ring

private lemma dL_ptB (n : ℕ) : dL (ptB n) = 1 + legLen n := by
  have h1 := half_lt_legLen n
  simp only [dL, ptB, cDist, sub_zero, abs_of_pos (by linarith : 0 < 1 + legLen n), perim_eq]
  rw [min_eq_left (by linarith)]

private lemma dR_ptB (n : ℕ) : dR (ptB n) = legLen n := by
  have h1 := half_lt_legLen n
  simp only [dR, ptB, cDist, abs_of_pos (by linarith : 0 < 1 + legLen n - 1), perim_eq]
  rw [min_eq_left (by linarith)]; ring

private lemma dist_ptA_ptB_same (n : ℕ) : dist (ptA n) (ptB n) = 1 := by
  have hP := three_lt_perim n
  simp only [dist_eq_qDist, qDist, ptA, ptB, ↓reduceIte, cDist]
  have hsub : (2 + legLen n) - (1 + legLen n) = 1 := by ring
  rw [hsub, abs_one, min_eq_left (by linarith)]

private lemma dist_ptA_ptB_ne {n m : ℕ} (hnm : n ≠ m) :
    dist (ptA n) (ptB m) = 1 + legLen n + legLen m := by
  simp only [dist_eq_qDist, qDist, ptA, ptB, hnm, ↓reduceIte]
  change min (dL (ptA n) + dL (ptB m)) (dR (ptA n) + dR (ptB m)) = _
  rw [dL_ptA, dL_ptB, dR_ptA, dR_ptB, min_eq_left (by linarith)]; ring

private lemma dist_ptA_ptA_ne {n m : ℕ} (hnm : n ≠ m) :
    dist (ptA n) (ptA m) = legLen n + legLen m := by
  simp only [dist_eq_qDist, qDist, ptA, hnm, ↓reduceIte]
  change min (dL (ptA n) + dL (ptA m)) (dR (ptA n) + dR (ptA m)) = _
  rw [dL_ptA, dL_ptA, dR_ptA, dR_ptA, min_eq_left (by linarith)]

private lemma dist_ptB_ptB_ne {n m : ℕ} (hnm : n ≠ m) :
    dist (ptB n) (ptB m) = legLen n + legLen m := by
  simp only [dist_eq_qDist, qDist, ptB, hnm, ↓reduceIte]
  change min (dL (ptB n) + dL (ptB m)) (dR (ptB n) + dR (ptB m)) = _
  rw [dL_ptB, dL_ptB, dR_ptB, dR_ptB, min_eq_right (by linarith)]

private lemma dist_spine_ptA (a : Icc (0 : ℝ) 1) (n : ℕ) :
    dist (.spine a) (ptA n) = a.1 + legLen n := by
  rw [dist_eq_qDist, ptA, qDist_spine_arc]
  change min (dL (.spine a) + dL (ptA n)) (dR (.spine a) + dR (ptA n)) = _
  rw [dL_ptA, dR_ptA]; simp only [dL, dR]; rw [min_eq_left (by linarith [a.2.2])]

private lemma dist_spine_ptB (a : Icc (0 : ℝ) 1) (n : ℕ) :
    dist (.spine a) (ptB n) = 1 - a.1 + legLen n := by
  rw [dist_eq_qDist, ptB, qDist_spine_arc]
  change min (dL (.spine a) + dL (ptB n)) (dR (.spine a) + dR (ptB n)) = _
  rw [dL_ptB, dR_ptB]; simp only [dL, dR]; rw [min_eq_right (by linarith [a.2.1])]

private lemma dist_arc_ptA_same {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    dist (.arc n u) (ptA n) = |u.1 - (2 + legLen n)| := by
  have huP : u.1 < 2 + 2 * legLen n := by rw [← perim_eq, perim_def]; exact u.2.2
  simp only [dist_eq_qDist, qDist, ptA, ↓reduceIte]
  refine cDist_eq_abs_of_two_mul ?_
  rw [perim_eq]; have habs : |u.1 - (2 + legLen n)| ≤ 1 + legLen n :=
    abs_le.mpr ⟨by linarith [u.2.1, half_lt_legLen n], by linarith [half_lt_legLen n]⟩
  linarith

private lemma dist_arc_ptB_same {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    dist (.arc n u) (ptB n) = |u.1 - (1 + legLen n)| := by
  have huP : u.1 < 2 + 2 * legLen n := by rw [← perim_eq, perim_def]; exact u.2.2
  simp only [dist_eq_qDist, qDist, ptB, ↓reduceIte]
  refine cDist_eq_abs_of_two_mul ?_
  rw [perim_eq]; have habs : |u.1 - (1 + legLen n)| ≤ 1 + legLen n :=
    abs_le.mpr ⟨by linarith [u.2.1, half_lt_legLen n], by linarith [half_lt_legLen n]⟩
  linarith

private lemma isClosed_range_of_one_lt_dist {f : ℕ → QGeodCounterexample}
    (hsep : ∀ n m, n ≠ m → 1 < dist (f n) (f m)) : IsClosed (range f) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hnear : ∃ n, dist x (f n) < 1 / 2
  · obtain ⟨n, hn⟩ := hnear
    have hpos : 0 < dist x (f n) := dist_pos.mpr fun h ↦ hx ⟨n, h.symm⟩
    refine ⟨dist x (f n), hpos, fun y hy ⟨m, hm⟩ ↦ ?_⟩
    rw [Metric.mem_ball, ← hm] at hy
    by_cases hnm : n = m
    · subst hnm; rw [dist_comm] at hy; linarith
    · have h1 := hsep n m hnm
      have htri := dist_triangle (f n) x (f m)
      rw [dist_comm (f n) x] at htri
      rw [dist_comm] at hy
      linarith
  · push Not at hnear
    refine ⟨1 / 2, by norm_num, fun y hy ⟨m, hm⟩ ↦ ?_⟩
    rw [Metric.mem_ball, ← hm, dist_comm] at hy
    linarith [hnear m]

private noncomputable def setA : ClosedBoundeds QGeodCounterexample :=
  ⟨range ptA, ⟨ptA 0, mem_range_self 0⟩,
    isClosed_range_of_one_lt_dist fun n m hnm ↦ by
      rw [dist_ptA_ptA_ne hnm]; linarith [half_lt_legLen n, half_lt_legLen m],
    (Metric.isBounded_iff_subset_closedBall (.spine ⟨0, le_rfl, zero_le_one⟩)).mpr
      ⟨1, by rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dL_eq_dist_spine_zero, dL_ptA]
             exact legLen_le_one n⟩⟩

private noncomputable def setB : ClosedBoundeds QGeodCounterexample :=
  ⟨range ptB, ⟨ptB 0, mem_range_self 0⟩,
    isClosed_range_of_one_lt_dist fun n m hnm ↦ by
      rw [dist_ptB_ptB_ne hnm]; linarith [half_lt_legLen n, half_lt_legLen m],
    (Metric.isBounded_iff_subset_closedBall (.spine ⟨1, zero_le_one, le_rfl⟩)).mpr
      ⟨1, by rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dR_eq_dist_spine_one, dR_ptB]
             exact legLen_le_one n⟩⟩

private lemma dist_setA_setB : dist setA setB = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ClosedBoundeds.dist_le_iff_infDist zero_le_one]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (Metric.infDist_le_dist_of_mem (mem_range_self n)).trans_eq (dist_ptA_ptB_same n)
    · rintro _ ⟨n, rfl⟩
      exact (Metric.infDist_le_dist_of_mem (mem_range_self n)).trans_eq
        (by rw [dist_comm]; exact dist_ptA_ptB_same n)
  · refine le_trans ?_ (ClosedBoundeds.infDist_le_dist_of_mem (s := setA) (t := setB)
      (mem_range_self 0))
    refine (Metric.le_infDist (range_nonempty ptB)).mpr ?_
    rintro _ ⟨m, rfl⟩
    by_cases hm : 0 = m
    · subst hm; exact (dist_ptA_ptB_same 0).ge
    · rw [dist_ptA_ptB_ne hm]; linarith [half_lt_legLen 0, half_lt_legLen m]

private lemma infDist_spine_setA (a : Icc (0 : ℝ) 1) :
    infDist (.spine a) (setA : Set QGeodCounterexample) = a.1 + 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hle := Metric.infDist_le_dist_of_mem (x := QGeodCounterexample.spine a)
      (mem_range_self (f := ptA) (N + 1))
    rw [dist_spine_ptA, legLen] at hle
    have hdiv : 1 / ((N + 1 + 2 : ℕ) : ℝ) < ε := by
      have hlt : 1 / ((N + 1 + 2 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; linarith
      exact hlt.trans_lt hN
    change infDist (QGeodCounterexample.spine a) (range ptA) ≤ _
    linarith
  · refine (Metric.le_infDist (range_nonempty ptA)).mpr ?_
    rintro _ ⟨n, rfl⟩
    rw [dist_spine_ptA]; linarith [half_lt_legLen n]

private lemma infDist_spine_setB (a : Icc (0 : ℝ) 1) :
    infDist (.spine a) (setB : Set QGeodCounterexample) = 3 / 2 - a.1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hle := Metric.infDist_le_dist_of_mem (x := QGeodCounterexample.spine a)
      (mem_range_self (f := ptB) (N + 1))
    rw [dist_spine_ptB, legLen] at hle
    have hdiv : 1 / ((N + 1 + 2 : ℕ) : ℝ) < ε := by
      have hlt : 1 / ((N + 1 + 2 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; linarith
      exact hlt.trans_lt hN
    change infDist (QGeodCounterexample.spine a) (range ptB) ≤ _
    linarith
  · refine (Metric.le_infDist (range_nonempty ptB)).mpr ?_
    rintro _ ⟨n, rfl⟩
    rw [dist_spine_ptB]; linarith [half_lt_legLen n]

private lemma one_lt_dL_add_dR_arc {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    1 < dL (.arc n u) + dR (.arc n u) := by
  have hP := three_lt_perim n
  have huP : u.1 < perim n := by rw [perim_def]; exact u.2.2
  simp only [dL, dR, cDist, sub_zero, abs_of_pos (by linarith [u.2.1] : 0 < u.1),
    abs_of_pos (sub_pos.mpr u.2.1)]
  rcases min_cases u.1 (perim n - u.1) with ⟨hL, _⟩ | ⟨hL, _⟩ <;>
    rcases min_cases (u.1 - 1) (perim n - (u.1 - 1)) with ⟨hR, _⟩ | ⟨hR, _⟩ <;>
    linarith [u.2.1]

private lemma infDist_arc_setA_ge {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    min |u.1 - (2 + legLen n)| (dL (.arc n u) + 1 / 2) ≤
      infDist (.arc n u) (setA : Set QGeodCounterexample) := by
  refine (Metric.le_infDist (range_nonempty ptA)).mpr ?_
  rintro _ ⟨m, rfl⟩
  by_cases hnm : n = m
  · subst hnm; rw [dist_arc_ptA_same]; exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    simp only [dist_eq_qDist, qDist, ptA, hnm, ↓reduceIte]
    change _ ≤ min (dL (.arc n u) + dL (ptA m)) (dR (.arc n u) + dR (ptA m))
    rw [dL_ptA, dR_ptA]
    have hhub := (hub_triangle (.arc n u)).2.1
    exact le_min (by linarith [half_lt_legLen m]) (by linarith [half_lt_legLen m])

private lemma infDist_arc_setB_ge {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) :
    min |u.1 - (1 + legLen n)| (dR (.arc n u) + 1 / 2) ≤
      infDist (.arc n u) (setB : Set QGeodCounterexample) := by
  refine (Metric.le_infDist (range_nonempty ptB)).mpr ?_
  rintro _ ⟨m, rfl⟩
  by_cases hnm : n = m
  · subst hnm; rw [dist_arc_ptB_same]; exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    simp only [dist_eq_qDist, qDist, ptB, hnm, ↓reduceIte]
    change _ ≤ min (dL (.arc n u) + dL (ptB m)) (dR (.arc n u) + dR (ptB m))
    rw [dL_ptB, dR_ptB]
    have hhub := (hub_triangle (.arc n u)).2.2
    exact le_min (by linarith [half_lt_legLen m]) (by linarith [half_lt_legLen m])

private noncomputable def loArc (n : ℕ) (t : I) : ℝ :=
  max (2 + legLen n - 2 * (t : ℝ)) (2 * (t : ℝ) + legLen n - 1)

private noncomputable def hiArc (n : ℕ) (t : I) : ℝ :=
  min (2 + legLen n + 2 * (t : ℝ)) (3 + legLen n - 2 * (t : ℝ))

private lemma loArc_le_hiArc (n : ℕ) (t : I) : loArc n t ≤ hiArc n t := by
  simp only [loArc, hiArc]
  exact max_le (le_min (by linarith [t.2.1]) (by linarith))
    (le_min (by linarith) (by linarith [t.2.2]))

private lemma one_lt_loArc (n : ℕ) (t : I) : 1 < loArc n t := by
  simp only [loArc, lt_max_iff]
  rcases le_total (t : ℝ) (3 / 4) with ht | ht
  · left; linarith [half_lt_legLen n]
  · right; linarith [half_lt_legLen n]

private lemma hiArc_lt_perim (n : ℕ) (t : I) : hiArc n t < perim n := by
  rw [perim_eq]; simp only [hiArc, min_lt_iff]
  rcases le_total (t : ℝ) (1 / 4) with ht | ht
  · left; linarith [half_lt_legLen n]
  · right; linarith [half_lt_legLen n]

private lemma abs_loArc_sub_le (n : ℕ) (s t : I) : |loArc n s - loArc n t| ≤ 2 * |(s : ℝ) - t| := by
  simp only [loArc]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show (2 + legLen n - 2 * (s : ℝ)) - (2 + legLen n - 2 * (t : ℝ)) =
      -2 * ((s : ℝ) - t) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [show (2 * (s : ℝ) + legLen n - 1) - (2 * (t : ℝ) + legLen n - 1) =
      2 * ((s : ℝ) - t) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma abs_hiArc_sub_le (n : ℕ) (s t : I) : |hiArc n s - hiArc n t| ≤ 2 * |(s : ℝ) - t| := by
  simp only [hiArc]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show (2 + legLen n + 2 * (s : ℝ)) - (2 + legLen n + 2 * (t : ℝ)) =
      2 * ((s : ℝ) - t) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [show (3 + legLen n - 2 * (s : ℝ)) - (3 + legLen n - 2 * (t : ℝ)) =
      -2 * ((s : ℝ) - t) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma mem_thickening_arc_iff {n : ℕ} (u : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ))) (t : I) :
    (infDist (.arc n u) (setA : Set QGeodCounterexample) ≤ 2 * (t : ℝ) ∧
      infDist (.arc n u) (setB : Set QGeodCounterexample) ≤ 2 * (1 - (t : ℝ))) ↔
    u.1 ∈ Icc (loArc n t) (hiArc n t) := by
  constructor
  · rintro ⟨hA, hB⟩
    have hA' := (infDist_arc_setA_ge u).trans hA
    have hB' := (infDist_arc_setB_ge u).trans hB
    have hL := half_lt_legLen n
    have hP := perim_eq n
    have hA_main : |u.1 - (2 + legLen n)| ≤ 2 * (t : ℝ) := by
      rcases min_le_iff.mp hA' with h1 | h2
      · exact h1
      · rcases min_le_iff.mp hB' with h3 | h4
        · have h3' := abs_le.mp h3
          simp only [dL, cDist, sub_zero, abs_of_pos (by linarith [u.2.1] : 0 < u.1)] at h2
          rcases min_le_iff.mp (by linarith : min u.1 (perim n - u.1) ≤ 2 * (t : ℝ) - 1 / 2) with
            hL1 | hL2 <;> linarith
        · exfalso; linarith [one_lt_dL_add_dR_arc u]
    have hB_main : |u.1 - (1 + legLen n)| ≤ 2 * (1 - (t : ℝ)) := by
      rcases min_le_iff.mp hB' with h3 | h4
      · exact h3
      · have hA1 := abs_le.mp hA_main
        simp only [dR, cDist, abs_of_pos (sub_pos.mpr u.2.1)] at h4
        rcases min_le_iff.mp
          (by linarith : min (u.1 - 1) (perim n - (u.1 - 1)) ≤ 2 * (1 - (t : ℝ)) - 1 / 2) with
          hR1 | hR2 <;> linarith
    have h1 := abs_le.mp hA_main
    have h2 := abs_le.mp hB_main
    exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  · intro hu
    have h1 : |u.1 - (2 + legLen n)| ≤ 2 * (t : ℝ) := by
      rw [abs_le]; constructor <;>
        [linarith [(le_max_left _ _).trans hu.1]; linarith [hu.2.trans (min_le_left _ _)]]
    have h2 : |u.1 - (1 + legLen n)| ≤ 2 * (1 - (t : ℝ)) := by
      rw [abs_le]; constructor <;>
        [linarith [(le_max_right _ _).trans hu.1]; linarith [hu.2.trans (min_le_right _ _)]]
    exact ⟨(Metric.infDist_le_dist_of_mem (mem_range_self n)).trans
        (by rw [dist_arc_ptA_same]; exact h1),
      (Metric.infDist_le_dist_of_mem (mem_range_self n)).trans
        (by rw [dist_arc_ptB_same]; exact h2)⟩

private lemma mem_thickening_spine_iff (a : Icc (0 : ℝ) 1) (t : I) :
    (infDist (.spine a) (setA : Set QGeodCounterexample) ≤ 2 * (t : ℝ) ∧
      infDist (.spine a) (setB : Set QGeodCounterexample) ≤ 2 * (1 - (t : ℝ))) ↔
    a.1 = 2 * (t : ℝ) - 1 / 2 := by
  rw [infDist_spine_setA, infDist_spine_setB]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

private noncomputable def gammaSlice (t : I) : ClosedBoundeds QGeodCounterexample :=
  let h1 : 0 ≤ (t : ℝ) * (2 * dist setA setB) := by rw [dist_setA_setB]; linarith [t.2.1]
  let h2 : 0 ≤ (1 - (t : ℝ)) * (2 * dist setA setB) := by rw [dist_setA_setB]; linarith [t.2.2]
  let A_t := setA.closedThickening h1
  let B_t := setB.closedThickening h2
  ⟨(A_t : Set QGeodCounterexample) ∩ (B_t : Set QGeodCounterexample),
    ⟨.arc 0 ⟨loArc 0 t, one_lt_loArc 0 t, by
      rw [← perim_def]; exact (loArc_le_hiArc 0 t).trans_lt (hiArc_lt_perim 0 t)⟩, by
      have hm := (mem_thickening_arc_iff (n := 0) ⟨loArc 0 t, one_lt_loArc 0 t, by
        rw [← perim_def]; exact (loArc_le_hiArc 0 t).trans_lt (hiArc_lt_perim 0 t)⟩ t).mpr
        ⟨le_rfl, loArc_le_hiArc 0 t⟩
      refine ⟨(ClosedBoundeds.mem_closedThickening h1).mpr ?_,
        (ClosedBoundeds.mem_closedThickening h2).mpr ?_⟩
      · rw [dist_setA_setB]; linarith [hm.1]
      · rw [dist_setA_setB]; linarith [hm.2]⟩,
    A_t.isClosed.inter B_t.isClosed, A_t.isBounded.subset inter_subset_left⟩

private lemma mem_gammaSlice_iff (t : I) (x : QGeodCounterexample) :
    x ∈ gammaSlice t ↔
      infDist x (setA : Set QGeodCounterexample) ≤ 2 * (t : ℝ) ∧
      infDist x (setB : Set QGeodCounterexample) ≤ 2 * (1 - (t : ℝ)) := by
  have h1 : 0 ≤ (t : ℝ) * (2 * dist setA setB) := by rw [dist_setA_setB]; linarith [t.2.1]
  have h2 : 0 ≤ (1 - (t : ℝ)) * (2 * dist setA setB) := by rw [dist_setA_setB]; linarith [t.2.2]
  change x ∈ (setA.closedThickening h1 : Set QGeodCounterexample) ∩
    (setB.closedThickening h2 : Set QGeodCounterexample) ↔ _
  simp only [mem_inter_iff, SetLike.mem_coe, ClosedBoundeds.mem_closedThickening, dist_setA_setB]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma infDist_gammaSlice_le (s t : I) {x : QGeodCounterexample} (hx : x ∈ gammaSlice s) :
    infDist x (gammaSlice t : Set QGeodCounterexample) ≤ 2 * |(s : ℝ) - t| := by
  have hx' := (mem_gammaSlice_iff s x).mp hx
  cases x with
  | arc n u =>
    have hu := (mem_thickening_arc_iff u s).mp hx'
    let v : ℝ := projIcc (loArc n t) (hiArc n t) (loArc_le_hiArc n t) u.1
    have hv_mem : v ∈ Icc (loArc n t) (hiArc n t) := Subtype.mem _
    let v' : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ)) :=
      ⟨v, (one_lt_loArc n t).trans_le hv_mem.1, by
        rw [← perim_def]; exact hv_mem.2.trans_lt (hiArc_lt_perim n t)⟩
    have hv_gamma : QGeodCounterexample.arc n v' ∈ gammaSlice t :=
      (mem_gammaSlice_iff t _).mpr ((mem_thickening_arc_iff v' t).mpr hv_mem)
    refine (Metric.infDist_le_dist_of_mem hv_gamma).trans ?_
    have hdist : dist (QGeodCounterexample.arc n u) (QGeodCounterexample.arc n v') ≤ |u.1 - v| := by
      simp only [dist_eq_qDist, qDist, ↓reduceIte]; exact cDist_le_abs _ _ _
    refine hdist.trans ?_
    rcases le_total u.1 (loArc n t) with hlo | hge
    · have hv_eq : v = loArc n t := congrArg Subtype.val (projIcc_of_le_left _ hlo)
      rw [hv_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
      have h1 : loArc n t - u.1 ≤ loArc n t - loArc n s := sub_le_sub_left hu.1 _
      exact h1.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_loArc_sub_le n s t))
    · rcases le_total (hiArc n t) u.1 with hhi | hle
      · have hv_eq : v = hiArc n t := congrArg Subtype.val (projIcc_of_right_le _ hhi)
        rw [hv_eq, abs_of_nonneg (sub_nonneg.mpr hhi)]
        have h1 : u.1 - hiArc n t ≤ hiArc n s - hiArc n t := sub_le_sub_right hu.2 _
        exact h1.trans ((le_abs_self _).trans (abs_hiArc_sub_le n s t))
      · have hv_eq : v = u.1 := congrArg Subtype.val (projIcc_of_mem _ ⟨hge, hle⟩)
        rw [hv_eq, sub_self, abs_zero]; positivity
  | spine a =>
    have ha : a.1 = 2 * (s : ℝ) - 1 / 2 := (mem_thickening_spine_iff a s).mp hx'
    rcases lt_or_ge (t : ℝ) (1 / 4) with ht1 | ht1
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let n : ℕ := N + 1
      let u' : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ)) :=
        ⟨hiArc n t, (one_lt_loArc n t).trans_le (loArc_le_hiArc n t),
          by rw [← perim_def]; exact hiArc_lt_perim n t⟩
      have hu_gamma : QGeodCounterexample.arc n u' ∈ gammaSlice t :=
        (mem_gammaSlice_iff t _).mpr
          ((mem_thickening_arc_iff u' t).mpr ⟨loArc_le_hiArc n t, le_rfl⟩)
      have hle := Metric.infDist_le_dist_of_mem (x := QGeodCounterexample.spine a) hu_gamma
      have hhub := (qDist_le_hubs (.spine a) (.arc n u')).1
      have hhi : hiArc n t = 2 + legLen n + 2 * (t : ℝ) := by
        simp only [hiArc]; exact min_eq_left (by linarith)
      have hhi_pos : 0 < hiArc n t := by linarith [one_lt_loArc n t, loArc_le_hiArc n t]
      have hdL : dL (.arc n u') ≤ perim n - hiArc n t := by
        simp only [dL, cDist, sub_zero, u', abs_of_pos hhi_pos]
        exact min_le_right _ _
      have hdiv : 1 / ((n + 2 : ℕ) : ℝ) < ε := by
        have hlt : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          simp only [n]; push_cast; linarith
        exact hlt.trans_lt hN
      have hs_gt : (t : ℝ) < (s : ℝ) := by linarith [a.2.1]
      have habs : |(s : ℝ) - t| = (s : ℝ) - t := abs_of_pos (sub_pos.mpr hs_gt)
      have hdl_sp : dL (.spine a) = a.1 := rfl
      have hperim := perim_eq n
      have hleg : legLen n = 1 / 2 + 1 / ((n + 2 : ℕ) : ℝ) := rfl
      rw [dist_eq_qDist] at hle
      linarith
    · rcases le_or_gt (t : ℝ) (3 / 4) with ht2 | ht2
      · let b : Icc (0 : ℝ) 1 := ⟨2 * (t : ℝ) - 1 / 2, by linarith, by linarith⟩
        have hb : QGeodCounterexample.spine b ∈ gammaSlice t :=
          (mem_gammaSlice_iff t _).mpr ((mem_thickening_spine_iff b t).mpr rfl)
        refine (Metric.infDist_le_dist_of_mem hb).trans ?_
        simp only [dist_eq_qDist, qDist, b, ha]
        rw [show (2 * (s : ℝ) - 1 / 2) - (2 * (t : ℝ) - 1 / 2) = 2 * ((s : ℝ) - t) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        let n : ℕ := N + 1
        let u' : Ioo (1 : ℝ) (3 + 2 / ((n + 2 : ℕ) : ℝ)) :=
          ⟨loArc n t, one_lt_loArc n t,
            by rw [← perim_def]; exact (loArc_le_hiArc n t).trans_lt (hiArc_lt_perim n t)⟩
        have hu_gamma : QGeodCounterexample.arc n u' ∈ gammaSlice t :=
          (mem_gammaSlice_iff t _).mpr ((mem_thickening_arc_iff u' t).mpr
            ⟨le_rfl, loArc_le_hiArc n t⟩)
        have hle := Metric.infDist_le_dist_of_mem (x := QGeodCounterexample.spine a) hu_gamma
        have hhub := (qDist_le_hubs (.spine a) (.arc n u')).2
        have hlo : loArc n t = 2 * (t : ℝ) + legLen n - 1 := by
          simp only [loArc]; exact max_eq_right (by linarith)
        have hdR : dR (.arc n u') ≤ loArc n t - 1 := by
          simp only [dR, cDist, u', abs_of_pos (sub_pos.mpr (one_lt_loArc n t))]
          exact min_le_left _ _
        have hdiv : 1 / ((n + 2 : ℕ) : ℝ) < ε := by
          have hlt : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            simp only [n]; push_cast; linarith
          exact hlt.trans_lt hN
        have ht_gt : (s : ℝ) < (t : ℝ) := by linarith [a.2.2]
        have habs : |(s : ℝ) - t| = (t : ℝ) - s := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht_gt)]
        have hdr_sp : dR (.spine a) = 1 - a.1 := rfl
        have hleg : legLen n = 1 / 2 + 1 / ((n + 2 : ℕ) : ℝ) := rfl
        rw [dist_eq_qDist] at hle
        linarith

private lemma gammaSlice_zero : gammaSlice 0 = setA := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_gammaSlice_iff]
  simp only [Icc.coe_zero, mul_zero, sub_zero, mul_one]
  refine ⟨fun h ↦ setA.mem_iff_infDist_zero.mpr (le_antisymm h.1 infDist_nonneg),
    fun hx ↦ ⟨by rw [setA.mem_iff_infDist_zero.mp hx], ?_⟩⟩
  exact (ClosedBoundeds.infDist_le_dist_of_mem hx).trans (by rw [dist_setA_setB]; norm_num)

private lemma gammaSlice_one : gammaSlice 1 = setB := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_gammaSlice_iff]
  simp only [Icc.coe_one, mul_one, sub_self, mul_zero]
  refine ⟨fun h ↦ setB.mem_iff_infDist_zero.mpr (le_antisymm h.2 infDist_nonneg),
    fun hx ↦ ⟨?_, by rw [setB.mem_iff_infDist_zero.mp hx]⟩⟩
  exact (ClosedBoundeds.infDist_le_dist_of_mem hx).trans
    (by rw [dist_comm, dist_setA_setB]; norm_num)

private lemma gammaSlice_lipschitz : LipschitzWith 2 gammaSlice :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq,
      ClosedBoundeds.dist_le_iff_infDist (by positivity)]
    exact ⟨fun _ hx ↦ infDist_gammaSlice_le s t hx,
      fun _ hy ↦ (infDist_gammaSlice_le t s hy).trans_eq (by rw [abs_sub_comm])⟩

end QGeodCounterexample

/-- Counterexample to the unrestricted `ClosedBoundeds X` claim of `Proposition \ref{QGeodEquiv2}`
(`main.tex:589-596`): in the geodesic metric space `QGeodCounterexample`, there exist
`A, B : ClosedBoundeds QGeodCounterexample`, `lam > 1` (`lam = 2`), and a `lam`-quasigeodesic
`γ : C(I, ClosedBoundeds QGeodCounterexample)` with `γ 0 = A`, `γ 1 = B`, and
`γ t = A_{tL} ∩ B_{(1-t)L}` (`L = lam * dist A B`), such that no family `S` of `L`-Lipschitz paths
in `QGeodCounterexample` from `A` to `B` satisfies `∀ t, closure {c t | c ∈ S} = (γ t : Set _)`. -/
theorem not_qGeodEquiv2_closedBoundeds :
    ∃ (A B : ClosedBoundeds QGeodCounterexample) (lam : ℝ) (hlam : 1 < lam)
      (γ : C(I, ClosedBoundeds QGeodCounterexample)),
      γ 0 = A ∧ γ 1 = B ∧ IsQuasigeodesicPath lam γ ∧
      (∀ t : I, (γ t : Set QGeodCounterexample) =
        (A.closedThickening (mul_nonneg t.2.1 (mul_nonneg
          (le_of_lt (zero_lt_one.trans hlam)) (dist_nonneg : 0 ≤ dist A B))) :
          Set QGeodCounterexample) ∩
        (B.closedThickening (mul_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg
          (le_of_lt (zero_lt_one.trans hlam)) (dist_nonneg : 0 ≤ dist A B))) :
          Set QGeodCounterexample)) ∧
      ¬ ∃ S : Set C(I, QGeodCounterexample),
        (∀ c ∈ S, LipschitzWith (lam * dist A B).toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) ∧
        ∀ t : I, closure {c t | c ∈ S} = (γ t : Set QGeodCounterexample) := by
  let γ : C(I, ClosedBoundeds QGeodCounterexample) :=
    ⟨QGeodCounterexample.gammaSlice, QGeodCounterexample.gammaSlice_lipschitz.continuous⟩
  have hγ0 : γ 0 = QGeodCounterexample.setA := QGeodCounterexample.gammaSlice_zero
  have hγ1 : γ 1 = QGeodCounterexample.setB := QGeodCounterexample.gammaSlice_one
  refine ⟨QGeodCounterexample.setA, QGeodCounterexample.setB, 2, by norm_num, γ, hγ0, hγ1,
    ⟨by norm_num, fun s t ↦ ?_⟩, fun _ ↦ rfl, ?_⟩
  · have h := QGeodCounterexample.gammaSlice_lipschitz.dist_le_mul s t
    rw [NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq] at h
    simpa only [γ, ContinuousMap.coe_mk, hγ0, hγ1, QGeodCounterexample.dist_setA_setB, mul_one]
      using h
  · rintro ⟨S, hS, hrep⟩
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let ptMid : QGeodCounterexample := .spine ⟨1 / 2, by norm_num, by norm_num⟩
    have hmid_mem : ptMid ∈ (γ mid : Set QGeodCounterexample) := by
      change ptMid ∈ QGeodCounterexample.gammaSlice mid
      rw [QGeodCounterexample.mem_gammaSlice_iff, QGeodCounterexample.mem_thickening_spine_iff]
      norm_num [mid]
    rw [← hrep mid, Metric.mem_closure_iff] at hmid_mem
    obtain ⟨_, ⟨c, hcS, rfl⟩, hlt⟩ := hmid_mem (1 / 2) (by norm_num)
    obtain ⟨hcLip, hc0, hc1⟩ := hS c hcS
    obtain ⟨n, hn⟩ : ∃ n, QGeodCounterexample.ptA n = c 0 := hc0
    obtain ⟨m, hm⟩ : ∃ m, QGeodCounterexample.ptB m = c 1 := hc1
    have hd0 : dist (c 0) (c mid) ≤ 1 := by
      have h := hcLip.dist_le_mul 0 mid
      rw [QGeodCounterexample.dist_setA_setB, mul_one, Real.coe_toNNReal 2 (by norm_num),
        Subtype.dist_eq, Real.dist_eq] at h
      have h0 : |(0 : ℝ) - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
      change dist (c 0) (c mid) ≤ 2 * |(0 : ℝ) - (1 / 2 : ℝ)| at h
      linarith
    have hd1 : dist (c mid) (c 1) ≤ 1 := by
      have h := hcLip.dist_le_mul mid 1
      rw [QGeodCounterexample.dist_setA_setB, mul_one, Real.coe_toNNReal 2 (by norm_num),
        Subtype.dist_eq, Real.dist_eq] at h
      have h1 : |(1 / 2 : ℝ) - (1 : ℝ)| = 1 / 2 := by norm_num
      change dist (c mid) (c 1) ≤ 2 * |(1 / 2 : ℝ) - (1 : ℝ)| at h
      linarith
    cases hcm : c mid with
    | spine a =>
      rw [← hn, hcm, dist_comm, QGeodCounterexample.dist_spine_ptA] at hd0
      rw [← hm, hcm, QGeodCounterexample.dist_spine_ptB] at hd1
      linarith [half_lt_legLen n, half_lt_legLen m]
    | arc k u =>
      rw [hcm, QGeodCounterexample.dist_eq_qDist, QGeodCounterexample.qDist_spine_arc] at hlt
      have hL := QGeodCounterexample.dL_nonneg (.arc k u)
      have hR := QGeodCounterexample.dR_nonneg (.arc k u)
      have hmin : 1 / 2 ≤ min (QGeodCounterexample.dL ptMid + QGeodCounterexample.dL (.arc k u))
          (QGeodCounterexample.dR ptMid + QGeodCounterexample.dR (.arc k u)) := by
        refine le_min ?_ ?_ <;> [change 1 / 2 ≤ 1 / 2 + _; change 1 / 2 ≤ 1 - 1 / 2 + _] <;>
          linarith
      linarith

end QGeodCounterexample

end Papers.arxiv_2308_07725
