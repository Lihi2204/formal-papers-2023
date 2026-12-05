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
# Quasiconvexity and Geodesic Obstructions in Finite-Subset Spaces

Section 4 results on Lipschitz paths, geodesic bounds, non-geodesicity, and quasiconvexity constants
for `FiniteSubset X n`, `NonemptyFinset X`, and `CoFiniteSubset X n`:
- Necessary and sufficient endpoint-relation criteria for Lipschitz and quasigeodesic paths in
  `FiniteSubset X n`;
- Midpoints, spaced pairs, and the `2 ≤ quasiconvexConst (FiniteSubset X n)` / non-geodesicity
  obstruction for `3 ≤ n`;
- Minimal-cardinality proximal complete relations (`R.card ≤ x.val.card + y.val.card - 2` when
  `2 ≤ x.val.card, y.val.card`), geodesicity of `FiniteSubset X 2` and `NonemptyFinset X`,
  and the `l^1` coordinate-axes witness showing `CoFiniteSubset X 2` is not geodesic;
- `2`-quasiconvexity of `FiniteSubset X n` when `X` is geodesic, and sharp `λ`-quasiconvexity
  bounds for `FiniteSubset X n` when `X` is `λ`-quasiconvex.

## Main declarations
- `exists_lipschitzPath_finiteSubset_iff`, `isProximalRelWith_of_lipschitzPaths`,
  `exists_proximalRelWith_of_isQuasigeodesicPath_finiteSubset`,
  `exists_isQuasigeodesicPath_finiteSubset_of_proximalRelWith`.
- `IsMidpoint`, `IsSpacedPairWith`, `IsSpacedPair`, `isSpacedPairWith_iff_closedBall`,
  `isSpacedPairWith_subset_compl_of_one_lt`, `exists_isSpacedPair_finiteSubset`,
  `two_le_of_isQuasiconvexSpaceWith_finiteSubset`, `two_le_quasiconvexConst_finiteSubset`,
  `not_isGeodesicSpace_finiteSubset`, `not_exists_geodesicPath_finiteSubset_via_repr`.
- `exists_proximalRel_isCompleteRel_ncard_le`, `not_isCompleteRel_erase_pair_two`,
  `exists_geodesicPath_finiteSubset_of_two_mul_sub_two`,
  `isGeodesicSpace_finiteSubset_two_iff`, `isGeodesicSpace_nonemptyFinset`.
- `CoordinateAxes`, `isGeodesicSpace_coordinateAxes`,
  `not_exists_geodesicPath_coFiniteSubset_coordinateAxes`,
  `not_isGeodesicSpace_coFiniteSubset_coordinateAxes`.
- `finiteSubsetIsometryEquivOne`, `isQuasiconvexSpaceWith_two_finiteSubset`,
  `quasiconvexConst_finiteSubset_eq_two`, `isQuasiconvexSpaceWith_finiteSubset_one`,
  `isQuasiconvexSpaceWith_finiteSubset_two`, `isQuasiconvexSpaceWith_two_mul_finiteSubset`,
  `quasiconvexConst_finiteSubset_one`, `quasiconvexConst_finiteSubset_two`,
  `two_le_quasiconvexConst_finiteSubset_of_isQuasiconvexSpaceWith`,
  `quasiconvexConst_finiteSubset_bounds`, `quasiconvexConst_finiteSubset_bounds_of_eq`.

## Source correspondence
- `main.tex`: Section 4 (`\label{FSSpGeodesics}`:
  `\label{QGeodExistFS}`).

## Formalization Notes
- **`GeodExistLmm2` pair-deletion proof step (`main.tex:705`)**: the proof of
  `\label{GeodExistLmm2}` constructs a proximal complete relation `R` with `|R| ≤ |x| + |y|` and
  claims that deleting two explicitly named pairs leaves a complete relation of size
  `≤ |x| + |y| - 2`. As witnessed by `not_isCompleteRel_erase_pair_two` (`x = y = {0, 1}` in `ℝ`
  and `R = {(0, 0), (1, 1)}`), removing two pairs from a proximal complete relation can destroy
  completeness when `R` already attains `|x| + |y| - 2`;
  `exists_proximalRel_isCompleteRel_ncard_le` instead chooses a cardinality-minimal proximal
  complete relation `R`, which is reduced and satisfies `R.card ≤ x.val.card + y.val.card - 2`
  whenever `2 ≤ x.val.card, y.val.card`. -/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2308_07725

/-! ### Lipschitz and Quasigeodesic Paths in `FiniteSubset X n` -/
section FiniteSubsetPaths
private lemma ncard_eval_slice_le {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (hRfin : R.Finite) (hRne : R.Nonempty) (c : R → C(I, X)) (t : I) :
    Set.ncard {c r t | r : R} ≤ R.ncard := by
  classical
  obtain ⟨p₀, hp₀⟩ := hRne
  let φ : X × X → X := fun p ↦ if hp : p ∈ R then c ⟨p, hp⟩ t else c ⟨p₀, hp₀⟩ t
  have himg : {c r t | r : R} = φ '' R := Set.ext fun _ ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, (dite_eq_left r.2).trans hr⟩,
      fun ⟨p, hp, hpf⟩ ↦ ⟨⟨p, hp⟩, (dite_eq_left hp).symm.trans hpf⟩⟩
  exact himg ▸ Set.ncard_image_le hRfin

private lemma exists_mem_finiteSubset_of_lipschitzPaths {X : Type*} [MetricSpace X] {n : ℕ}
    {L : ℝ} (hL : 0 ≤ L) {x y : FiniteSubset X n} {R : Set (X × X)}
    (hComp : IsCompleteRel R x.toSet y.toSet) {c : R → C(I, X)}
    (hc : ∀ r : R, LipschitzWith L.toNNReal (c r) ∧ c r 0 = r.1.1 ∧ c r 1 = r.1.2)
    (hCard : ∀ t : I, Set.ncard {c r t | r : R} ≤ n) :
    ∃ γ : C(I, FiniteSubset X n), γ 0 = x ∧ γ 1 = y ∧ LipschitzWith L.toNNReal γ := by
  classical
  obtain ⟨hRsub, hRleft, hRright⟩ := isCompleteRel_iff.mp hComp
  have _ : Finite R := ((x.toSet_finite.prod y.toSet_finite).subset hRsub).to_subtype
  have hSfin : ∀ t : I, ({c r t | r : R} : Set X).Finite := fun t ↦
    Set.finite_range (fun r : R ↦ c r t)
  have hSne : ∀ t : I, ({c r t | r : R} : Set X).Nonempty := fun t ↦ by
    obtain ⟨a, ha⟩ := x.toSet_nonempty; obtain ⟨b, -, hab⟩ := hRleft a ha
    exact ⟨c ⟨(a, b), hab⟩ t, ⟨(a, b), hab⟩, rfl⟩
  let γFun : I → FiniteSubset X n := fun t ↦ ⟨(hSfin t).toFinset,
    (hSfin t).toFinset_nonempty.mpr (hSne t),
    by simpa only [← Set.ncard_coe_finset, (hSfin t).coe_toFinset] using hCard t⟩
  have hγ_lip : LipschitzWith L.toNNReal γFun := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [Real.coe_toNNReal L hL, FiniteSubset.dist_le_iff (mul_nonneg hL dist_nonneg)]
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rcases (hSfin s).mem_toFinset.mp hu with ⟨r, rfl⟩
      exact ⟨c r t, (hSfin t).mem_toFinset.mpr ⟨r, rfl⟩,
        by simpa only [Real.coe_toNNReal L hL] using (hc r).1.dist_le_mul s t⟩
    · rcases (hSfin t).mem_toFinset.mp hv with ⟨r, rfl⟩
      refine ⟨c r s, (hSfin s).mem_toFinset.mpr ⟨r, rfl⟩, ?_⟩
      rw [dist_comm (c r s) (c r t), dist_comm s t]
      simpa only [Real.coe_toNNReal L hL] using (hc r).1.dist_le_mul t s
  refine ⟨⟨γFun, hγ_lip.continuous⟩, FiniteSubset.toSet_injective ?_,
    FiniteSubset.toSet_injective ?_, hγ_lip⟩
  · ext a; simp only [ContinuousMap.coe_mk, γFun, FiniteSubset.toSet_def,
      (hSfin 0).coe_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ (hc r).2.1 ▸ (hRsub r.2).1, fun ha ↦ ?_⟩
    obtain ⟨b, -, hab⟩ := hRleft a ha; exact ⟨⟨(a, b), hab⟩, (hc ⟨(a, b), hab⟩).2.1⟩
  · ext b; simp only [ContinuousMap.coe_mk, γFun, FiniteSubset.toSet_def,
      (hSfin 1).coe_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ (hc r).2.2 ▸ (hRsub r.2).2, fun hb ↦ ?_⟩
    obtain ⟨a, -, hab⟩ := hRright b hb; exact ⟨⟨(a, b), hab⟩, (hc ⟨(a, b), hab⟩).2.2⟩
/-- Criterion for `L`-Lipschitz paths in `FiniteSubset X n`. -/
theorem exists_lipschitzPath_finiteSubset_iff {X : Type*} [MetricSpace X] {n : ℕ}
    {L : ℝ} (hL : 0 ≤ L) (x y : FiniteSubset X n) :
    (∃ γ : C(I, FiniteSubset X n), γ 0 = x ∧ γ 1 = y ∧ LipschitzWith L.toNNReal γ) ↔
      ∃ R : Set (X × X), IsCompleteRel R x.toSet y.toSet ∧ ∃ c : R → C(I, X),
        (∀ r : R, LipschitzWith L.toNNReal (c r) ∧ c r 0 = r.1.1 ∧ c r 1 = r.1.2) ∧
        ∀ t : I, Set.ncard {c r t | r : R} ≤ n := by
  classical
  refine ⟨?_, fun ⟨R, hComp, c, hc, hCard⟩ ↦
    exists_mem_finiteSubset_of_lipschitzPaths hL hComp hc hCard⟩
  rintro ⟨γ, hγ0, hγ1, hγ_lip⟩
  let γC : C(I, NonemptyCompacts X) := ⟨fun t ↦ (γ t).toNonemptyCompacts,
    FiniteSubset.isometry_toNonemptyCompacts.continuous.comp γ.continuous⟩
  have hγC_lip : LipschitzWith L.toNNReal γC := fun s t ↦
    (FiniteSubset.isometry_toNonemptyCompacts.edist_eq _ _).trans_le (hγ_lip s t)
  have hA : ∀ a : x.toSet, ∃ c : C(I, X),
      LipschitzWith L.toNNReal c ∧ c 0 = a.1 ∧ c 1 ∈ y.toSet ∧ ∀ t : I, c t ∈ (γ t).toSet :=
    fun a ↦ by
      obtain ⟨c, hc_lip, hc0, hc1, hcmem⟩ := exists_lipschitzPath_mem_of_nonemptyCompacts hL γC
        hγC_lip (show a.1 ∈ (γC 0 : Set X) by
          change a.1 ∈ ((γ 0).toNonemptyCompacts : Set X)
          rw [FiniteSubset.coe_toNonemptyCompacts, hγ0]; exact a.2)
      refine ⟨c, hc_lip, hc0, ?_, fun t ↦ ?_⟩
      · change c 1 ∈ ((γ 1).toNonemptyCompacts : Set X) at hc1
        rwa [FiniteSubset.coe_toNonemptyCompacts, hγ1] at hc1
      · have ht := hcmem t
        change c t ∈ ((γ t).toNonemptyCompacts : Set X) at ht
        rwa [FiniteSubset.coe_toNonemptyCompacts] at ht
  have hB : ∀ b : y.toSet, ∃ c : C(I, X),
      LipschitzWith L.toNNReal c ∧ c 0 ∈ x.toSet ∧ c 1 = b.1 ∧ ∀ t : I, c t ∈ (γ t).toSet :=
    fun b ↦ by
      obtain ⟨c, hc_lip, hc0, hc1, hcmem⟩ := exists_lipschitzPath_mem_of_nonemptyCompacts_target
        hL γC hγC_lip (show b.1 ∈ (γC 1 : Set X) by
          change b.1 ∈ ((γ 1).toNonemptyCompacts : Set X)
          rw [FiniteSubset.coe_toNonemptyCompacts, hγ1]; exact b.2)
      refine ⟨c, hc_lip, ?_, hc1, fun t ↦ ?_⟩
      · change c 0 ∈ ((γ 0).toNonemptyCompacts : Set X) at hc0
        rwa [FiniteSubset.coe_toNonemptyCompacts, hγ0] at hc0
      · have ht := hcmem t
        change c t ∈ ((γ t).toNonemptyCompacts : Set X) at ht
        rwa [FiniteSubset.coe_toNonemptyCompacts] at ht
  let pA : x.toSet → C(I, X) := fun a ↦ (hA a).choose
  let pB : y.toSet → C(I, X) := fun b ↦ (hB b).choose
  let R : Set (X × X) :=
    {((pA a) 0, (pA a) 1) | a : x.toSet} ∪ {((pB b) 0, (pB b) 1) | b : y.toSet}
  have hRcomp : IsCompleteRel R x.toSet y.toSet := isCompleteRel_iff.mpr
    ⟨by rintro p (⟨a, rfl⟩ | ⟨b, rfl⟩)
        · exact ⟨(hA a).choose_spec.2.1 ▸ a.2, (hA a).choose_spec.2.2.1⟩
        · exact ⟨(hB b).choose_spec.2.1, (hB b).choose_spec.2.2.1 ▸ b.2⟩,
     fun a ha ↦ ⟨(pA ⟨a, ha⟩) 1, (hA ⟨a, ha⟩).choose_spec.2.2.1,
       Or.inl ⟨⟨a, ha⟩, Prod.ext (hA ⟨a, ha⟩).choose_spec.2.1 rfl⟩⟩,
     fun b hb ↦ ⟨(pB ⟨b, hb⟩) 0, (hB ⟨b, hb⟩).choose_spec.2.1,
       Or.inr ⟨⟨b, hb⟩, Prod.ext rfl (hB ⟨b, hb⟩).choose_spec.2.2.1⟩⟩⟩
  let c : R → C(I, X) := fun r ↦
    if h : ∃ a : x.toSet, ((pA a) 0, (pA a) 1) = r.1 then pA h.choose
    else pB (r.2.elim (fun h1 ↦ False.elim (h h1)) id).choose
  have hc_spec : ∀ r : R, LipschitzWith L.toNNReal (c r) ∧ c r 0 = r.1.1 ∧ c r 1 = r.1.2 ∧
      ∀ t : I, c r t ∈ (γ t).toSet := fun r ↦ by
    dsimp only [c]; split_ifs with h
    · exact ⟨(hA h.choose).choose_spec.1, congrArg Prod.fst h.choose_spec,
        congrArg Prod.snd h.choose_spec, (hA h.choose).choose_spec.2.2.2⟩
    · let h2 := r.2.elim (fun h1 ↦ False.elim (h h1)) id
      exact ⟨(hB h2.choose).choose_spec.1, congrArg Prod.fst h2.choose_spec,
        congrArg Prod.snd h2.choose_spec, (hB h2.choose).choose_spec.2.2.2⟩
  refine ⟨R, hRcomp, c, fun r ↦ ⟨(hc_spec r).1, (hc_spec r).2.1, (hc_spec r).2.2.1⟩, fun t ↦ ?_⟩
  have hsub : {c r t | r : R} ⊆ (γ t).toSet := by rintro _ ⟨r, rfl⟩; exact (hc_spec r).2.2.2 t
  exact (Set.ncard_le_ncard hsub (γ t).toSet_finite).trans <|
    by simpa only [FiniteSubset.toSet_def, Set.ncard_coe_finset] using (γ t).card_le
/-- If `1 ≤ lam` and `R ⊆ x.toSet ×ˢ y.toSet` is joined by `(lam * dist x y)`-Lipschitz paths,
then `R` is `lam`-proximal. -/
theorem isProximalRelWith_of_lipschitzPaths {X : Type*} [PseudoMetricSpace X] {n : ℕ} {lam : ℝ}
    (hlam : 1 ≤ lam) {x y : FiniteSubset X n} {R : Set (X × X)} (hsub : R ⊆ x.toSet ×ˢ y.toSet)
    {c : R → C(I, X)} (hc : ∀ r : R, LipschitzWith (lam * dist x y).toNNReal (c r) ∧
      c r 0 = r.1.1 ∧ c r 1 = r.1.2) : IsProximalRelWith lam R x.toSet y.toSet := by
  refine isProximalRelWith_iff.mpr ⟨hsub, hlam, fun p hp ↦ ?_⟩
  have h01 := (hc ⟨p, hp⟩).1.dist_le_mul 0 1
  have hnn : 0 ≤ lam * dist x y := mul_nonneg (zero_le_one.trans hlam) dist_nonneg
  rw [(hc ⟨p, hp⟩).2.1, (hc ⟨p, hp⟩).2.2, Real.coe_toNNReal _ hnn,
    Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, Icc.coe_one, zero_sub, abs_neg, abs_one,
    mul_one] at h01
  simpa only [FiniteSubset.dist_def, FiniteSubset.toSet_def] using h01
/-- Every `lam`-quasigeodesic path in `FiniteSubset X n` admits a `lam`-proximal complete relation
with `(lam * dist x y)`-Lipschitz component paths of slice cardinality `≤ n`. -/
theorem exists_proximalRelWith_of_isQuasigeodesicPath_finiteSubset {X : Type*} [MetricSpace X]
    {n : ℕ} {lam : ℝ} {x y : FiniteSubset X n} {γ : C(I, FiniteSubset X n)}
    (hγ0 : γ 0 = x) (hγ1 : γ 1 = y) (hγ : IsQuasigeodesicPath lam γ) :
    ∃ R : Set (X × X), IsCompleteRel R x.toSet y.toSet ∧
      IsProximalRelWith lam R x.toSet y.toSet ∧ ∃ c : R → C(I, X),
        (∀ r : R, LipschitzWith (lam * dist x y).toNNReal (c r) ∧
          c r 0 = r.1.1 ∧ c r 1 = r.1.2) ∧ ∀ t : I, Set.ncard {c r t | r : R} ≤ n := by
  have hL : 0 ≤ lam * dist x y := mul_nonneg hγ.pos.le dist_nonneg
  obtain ⟨R, hComp, c, hc, hCard⟩ := (exists_lipschitzPath_finiteSubset_iff hL x y).mp
    ⟨γ, hγ0, hγ1, by simpa only [hγ0, hγ1] using hγ.lipschitzWith⟩
  exact ⟨R, hComp, isProximalRelWith_of_lipschitzPaths hγ.one_le (isCompleteRel_iff.mp hComp).1 hc,
    c, hc, hCard⟩

private lemma exists_lipschitz_component_paths {X : Type*} [MetricSpace X] {lam L : ℝ}
    (hX : IsQuasiconvexSpaceWith lam X) (hL : 0 ≤ L) {R : Set (X × X)} {d : ℝ}
    (hL_eq : L = lam * d) (hbound : ∀ r : R, dist r.1.1 r.1.2 ≤ d) :
    ∃ c : R → C(I, X), ∀ r : R,
      LipschitzWith L.toNNReal (c r) ∧ c r 0 = r.1.1 ∧ c r 1 = r.1.2 := by
  have hpath : ∀ r : R, ∃ c : C(I, X), c 0 = r.1.1 ∧ c 1 = r.1.2 ∧ IsQuasigeodesicPath lam c :=
    fun r ↦ hX.exists_isQuasigeodesicPath r.1.1 r.1.2
  refine ⟨fun r ↦ (hpath r).choose, fun r ↦ ?_⟩
  obtain ⟨hc0, hc1, hc_q⟩ := (hpath r).choose_spec
  refine ⟨LipschitzWith.of_dist_le_mul fun s t ↦ ?_, hc0, hc1⟩
  rw [Real.coe_toNNReal L hL, hL_eq, Subtype.dist_eq, Real.dist_eq]
  have h1 := hc_q.dist_le s t; rw [hc0, hc1] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hbound r) (zero_le_one.trans hX.one_le)) (abs_nonneg _))
/-- Sufficient condition for `(lam * alp)`-quasigeodesics in `FiniteSubset X m` (`n ≤ m`) from an
`alp`-proximal complete relation of cardinality at most `m`. -/
theorem exists_isQuasigeodesicPath_finiteSubset_of_proximalRelWith {X : Type*} [MetricSpace X]
    {lam alp : ℝ} (hX : IsQuasiconvexSpaceWith lam X) {n m : ℕ} (hnm : n ≤ m)
    {x y : FiniteSubset X n} {R : Set (X × X)} (hComp : IsCompleteRel R x.toSet y.toSet)
    (hProx : IsProximalRelWith alp R x.toSet y.toSet) (hCard : R.ncard ≤ m) :
    ∃ γ : C(I, FiniteSubset X m),
      γ 0 = x.castLE hnm ∧ γ 1 = y.castLE hnm ∧ IsQuasigeodesicPath (lam * alp) γ := by
  classical
  obtain ⟨hRsub, hRleft, -⟩ := isCompleteRel_iff.mp hComp
  have h1prod : 1 ≤ lam * alp := one_le_mul_of_one_le_of_one_le hX.one_le hProx.2.1
  have hL : 0 ≤ lam * alp * dist (x.castLE hnm) (y.castLE hnm) :=
    mul_nonneg (zero_le_one.trans h1prod) dist_nonneg
  obtain ⟨c, hc⟩ := exists_lipschitz_component_paths hX hL (d := alp * dist (x.castLE hnm)
    (y.castLE hnm)) (by ring) fun r ↦ hProx.2.2 r.1 r.2
  have hRfin : R.Finite := (x.toSet_finite.prod y.toSet_finite).subset hRsub
  have hRne : R.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := x.toSet_nonempty; obtain ⟨b₀, -, hab₀⟩ := hRleft a₀ ha₀
    exact ⟨(a₀, b₀), hab₀⟩
  obtain ⟨γ, hγ0, hγ1, hγ_lip⟩ :=
    (exists_lipschitzPath_finiteSubset_iff hL (x.castLE hnm) (y.castLE hnm)).mpr
      ⟨R, by simpa only [FiniteSubset.castLE_toSet] using hComp, c, hc,
        fun t ↦ (ncard_eval_slice_le hRfin hRne c t).trans hCard⟩
  refine ⟨γ, hγ0, hγ1, h1prod, fun s t ↦ ?_⟩
  have hd := hγ_lip.dist_le_mul s t
  rwa [Real.coe_toNNReal _ hL, ← hγ0, ← hγ1, Subtype.dist_eq, Real.dist_eq] at hd
end FiniteSubsetPaths

/-! ### Midpoints, Spaced Pairs, and Geodesic Failure for `3 ≤ n` -/
section MidpointsAndSpacedPairs
/-- `z` is a midpoint between `x` and `y` if `dist x z = dist z y` and
`dist x y = dist x z + dist z y`. -/
def IsMidpoint {X : Type*} [Dist X] (x y z : X) : Prop :=
  dist x z = dist z y ∧ dist x y = dist x z + dist z y
/-- Definitional unfolding of `IsMidpoint`. -/
theorem isMidpoint_def {X : Type*} [Dist X] (x y z : X) :
    IsMidpoint x y z = (dist x z = dist z y ∧ dist x y = dist x z + dist z y) := rfl
@[simp, grind =] theorem isMidpoint_iff {X : Type*} [Dist X] {x y z : X} :
    IsMidpoint x y z ↔ dist x z = dist z y ∧ dist x y = dist x z + dist z y := Iff.rfl
/-- Symmetry of `IsMidpoint` in the endpoints. -/
theorem IsMidpoint.symm {X : Type*} [PseudoMetricSpace X] {x y z : X} (h : IsMidpoint x y z) :
    IsMidpoint y x z :=
  ⟨by rw [dist_comm y z, dist_comm z x]; exact h.1.symm,
    by rw [dist_comm y x, dist_comm y z, dist_comm z x, add_comm]; exact h.2⟩
/-- A midpoint `z` between `x` and `y` satisfies `dist x y = 2 * dist x z`. -/
theorem IsMidpoint.two_mul_left {X : Type*} [Dist X] {x y z : X} (h : IsMidpoint x y z) :
    dist x y = 2 * dist x z := by rw [h.2, h.1, two_mul]
/-- A `(sig, D)`-spaced pair `z₁, z₂` in `Z` (`0 < sig`) satisfies
`sig * dist z₁ z₂ ≤ max (dist z₁ z) (dist z z₂)` for all `z ∈ D`. -/
def IsSpacedPairWith {Z : Type*} [PseudoMetricSpace Z] (sig : ℝ) (D : Set Z) (z₁ z₂ : Z) : Prop :=
  0 < sig ∧ ∀ z ∈ D, sig * dist z₁ z₂ ≤ max (dist z₁ z) (dist z z₂)
/-- Definitional unfolding of `IsSpacedPairWith`. -/
theorem isSpacedPairWith_def {Z : Type*} [PseudoMetricSpace Z] (sig : ℝ) (D : Set Z) (z₁ z₂ : Z) :
    IsSpacedPairWith sig D z₁ z₂ =
      (0 < sig ∧ ∀ z ∈ D, sig * dist z₁ z₂ ≤ max (dist z₁ z) (dist z z₂)) := rfl
@[simp, grind =] theorem isSpacedPairWith_iff {Z : Type*} [PseudoMetricSpace Z] {sig : ℝ}
    {D : Set Z} {z₁ z₂ : Z} : IsSpacedPairWith sig D z₁ z₂ ↔
      0 < sig ∧ ∀ z ∈ D, sig * dist z₁ z₂ ≤ max (dist z₁ z) (dist z z₂) := Iff.rfl
/-- A `(1, Set.univ)`-spaced pair in `Z`. -/
def IsSpacedPair {Z : Type*} [PseudoMetricSpace Z] (z₁ z₂ : Z) : Prop :=
  IsSpacedPairWith 1 univ z₁ z₂
/-- Definitional unfolding of `IsSpacedPair`. -/
theorem isSpacedPair_def {Z : Type*} [PseudoMetricSpace Z] (z₁ z₂ : Z) :
    IsSpacedPair z₁ z₂ = IsSpacedPairWith 1 univ z₁ z₂ := rfl
@[simp, grind =] theorem isSpacedPair_iff {Z : Type*} [PseudoMetricSpace Z] {z₁ z₂ : Z} :
    IsSpacedPair z₁ z₂ ↔ ∀ z : Z, dist z₁ z₂ ≤ max (dist z₁ z) (dist z z₂) := by
  simp [isSpacedPair_def, isSpacedPairWith_iff]
/-- Equivalence between `(sig, D)`-spaced pairs and empty intersections of closed `r`-balls for
`0 < r < sig * dist z₁ z₂`. -/
theorem isSpacedPairWith_iff_closedBall {Z : Type*} [PseudoMetricSpace Z] {sig : ℝ}
    (hsig : 0 < sig) {D : Set Z} {z₁ z₂ : Z} :
    IsSpacedPairWith sig D z₁ z₂ ↔ ∀ r : ℝ, 0 < r → r < sig * dist z₁ z₂ →
      Metric.closedBall z₁ r ∩ D ∩ Metric.closedBall z₂ r = ∅ := by
  refine ⟨fun hsp r _ hr ↦ eq_empty_iff_forall_notMem.mpr fun z ⟨⟨hz₁, hzD⟩, hz₂⟩ ↦ ?_,
    fun hempty ↦ ⟨hsig, fun z hzD ↦ ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_comm] at hz₁; rw [Metric.mem_closedBall] at hz₂
    linarith [hsp.2 z hzD, max_le hz₁ hz₂]
  · by_contra hlt; push Not at hlt
    let m := max (dist z₁ z) (dist z z₂); let r := (m + sig * dist z₁ z₂) / 2
    have hm_nn : 0 ≤ m := le_max_of_le_left dist_nonneg
    have hm_le_r : m ≤ r := by change m ≤ (m + sig * dist z₁ z₂) / 2; linarith
    have hz_mem : z ∈ Metric.closedBall z₁ r ∩ D ∩ Metric.closedBall z₂ r :=
      ⟨⟨by rw [Metric.mem_closedBall, dist_comm]; exact (le_max_left _ _).trans hm_le_r, hzD⟩,
        by rw [Metric.mem_closedBall]; exact (le_max_right _ _).trans hm_le_r⟩
    rw [hempty r (by change 0 < (_ + _) / 2; linarith)
      (by change (_ + _) / 2 < _; linarith)] at hz_mem; exact hz_mem
/-- When `1 < sig` and `0 < dist z₁ z₂`, a `(sig, D)`-spaced pair satisfies
`D ⊆ ({z₁, z₂} : Set Z)ᶜ`. -/
theorem isSpacedPairWith_subset_compl_of_one_lt {Z : Type*} [PseudoMetricSpace Z] {sig : ℝ}
    (hsig : 1 < sig) {D : Set Z} {z₁ z₂ : Z} (hpos : 0 < dist z₁ z₂)
    (hsp : IsSpacedPairWith sig D z₁ z₂) : D ⊆ ({z₁, z₂} : Set Z)ᶜ := by
  intro z hzD hz_pair; have hle := hsp.2 z hzD
  rcases hz_pair with rfl | rfl
  · rw [dist_self, max_eq_right dist_nonneg] at hle; linarith [mul_lt_mul_of_pos_right hsig hpos]
  · rw [dist_self, max_eq_left dist_nonneg] at hle; linarith [mul_lt_mul_of_pos_right hsig hpos]
end MidpointsAndSpacedPairs

section GeodesicFailureWitness
private def gridIdxX : ℕ → ℕ | 0 => 0 | 1 => 2 | 2 => 6 | j + 3 => 5 * (j + 2)
private def gridIdxY : ℕ → ℕ | 0 => 1 | 1 => 5 | 2 => 7 | j + 3 => 5 * (j + 2) + 1
private def gridIdxSep : ℕ → ℕ | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 7 | k + 4 => 5 * (k + 2)
private lemma gridIdxX_le {n j : ℕ} (hj : j < n) : gridIdxX j ≤ 5 * n := by
  rcases j with _ | _ | _ | j <;> simp [gridIdxX] <;> omega
private lemma gridIdxY_le {n j : ℕ} (hj : j < n) : gridIdxY j ≤ 5 * n := by
  rcases j with _ | _ | _ | j <;> simp [gridIdxY] <;> omega
private lemma gridIdxSep_le {n k : ℕ} (hk : k < n + 1) : gridIdxSep k ≤ 5 * n := by
  rcases k with _ | _ | _ | _ | k <;> simp [gridIdxSep] <;> omega
private lemma gridIdxSep_gap {k₁ k₂ : ℕ} (h : k₁ < k₂) : gridIdxSep k₁ + 2 ≤ gridIdxSep k₂ := by
  rcases k₁ with _ | _ | _ | _ | k₁ <;> rcases k₂ with _ | _ | _ | _ | k₂ <;>
    simp [gridIdxSep] <;> omega
private lemma gridIdxX_partner {n j : ℕ} (hn : 3 ≤ n) (hj : j < n) :
    ∃ j' : Fin n, gridIdxX j + 1 = gridIdxY j' ∨ gridIdxY j' + 1 = gridIdxX j := by
  rcases j with _ | _ | _ | j
  · exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inr rfl⟩
  · exact ⟨⟨1, by omega⟩, Or.inr rfl⟩
  · exact ⟨⟨j + 3, hj⟩, Or.inl rfl⟩
private lemma gridIdxY_partner {n j : ℕ} (hn : 3 ≤ n) (hj : j < n) :
    ∃ j' : Fin n, gridIdxX j' + 1 = gridIdxY j ∨ gridIdxY j + 1 = gridIdxX j' := by
  rcases j with _ | _ | _ | j
  · exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
  · exact ⟨⟨2, by omega⟩, Or.inr rfl⟩
  · exact ⟨⟨2, by omega⟩, Or.inl rfl⟩
  · exact ⟨⟨j + 3, hj⟩, Or.inl rfl⟩
private lemma gridIdxSep_mem {n k : ℕ} (hn : 3 ≤ n) (hk : k < n + 1) :
    (∃ j : Fin n, gridIdxX j = gridIdxSep k) ∨ (∃ j : Fin n, gridIdxY j = gridIdxSep k) := by
  rcases k with _ | _ | _ | _ | k
  · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
  · exact Or.inl ⟨⟨1, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨1, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨2, by omega⟩, rfl⟩
  · exact Or.inl ⟨⟨k + 3, by omega⟩, rfl⟩
private noncomputable def gridPt (n m : ℕ) (hm : m ≤ 5 * n) : I :=
  ⟨(m : ℝ) / (5 * (n : ℝ)), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)⟩
private lemma gridPt_dist_eq_one {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 5 * n) (hm₂ : m₂ ≤ 5 * n)
    (h : m₁ + 1 = m₂ ∨ m₂ + 1 = m₁) :
    |(gridPt n m₁ hm₁ : ℝ) - gridPt n m₂ hm₂| = 1 / (5 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : (0 : ℝ) < 5 * (n : ℝ) := by linarith
  rcases h with rfl | rfl <;> simp [gridPt, ← sub_div, abs_div, abs_of_pos hpos]

private lemma finiteSubset_grid_pair_bound {X : Type*} [MetricSpace X] {n : ℕ} (hn : 3 ≤ n)
    {γ : C(I, X)} {d θ : ℝ} (hd : 0 < d) (hup : ∀ s t : I, dist (γ s) (γ t) ≤ d * |(s : ℝ) - t|)
    (hlo : ∀ s t : I, (|(s : ℝ) - t| - θ / (5 * (n : ℝ))) * d ≤ dist (γ s) (γ t)) :
    ∃ x y : FiniteSubset X n, ∃ p : Fin (n + 1) → X, let eps : ℝ := d / (5 * (n : ℝ))
      0 < eps ∧ dist x y ≤ eps ∧ (γ (gridPt n 0 (by omega)) ∈ x.val ∧
        ∀ b ∈ y.val, ∃ m, 1 ≤ m ∧ ∃ hm : m ≤ 5 * n, b = γ (gridPt n m hm)) ∧
      (∀ k : Fin (n + 1), p k ∈ x.val ∨ p k ∈ y.val) ∧
      (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → (2 - θ) * eps ≤ dist (p k₁) (p k₂)) ∧
      ∀ z : FiniteSubset X n, dist x z < (1 - θ / 2) * eps → dist z y < (1 - θ / 2) * eps →
        False := by
  classical
  let x : FiniteSubset X n := ⟨Finset.univ.image fun j : Fin n ↦ γ (gridPt n (gridIdxX j)
    (gridIdxX_le j.2)), Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _,
    Finset.card_image_le.trans (by simp)⟩
  let y : FiniteSubset X n := ⟨Finset.univ.image fun j : Fin n ↦ γ (gridPt n (gridIdxY j)
    (gridIdxY_le j.2)), Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _,
    Finset.card_image_le.trans (by simp)⟩
  let p : Fin (n + 1) → X := fun k ↦ γ (gridPt n (gridIdxSep k) (gridIdxSep_le k.2))
  let eps : ℝ := d / (5 * (n : ℝ)); have hNpos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  have heps_pos : 0 < eps := div_pos hd hNpos
  have hxy : dist x y ≤ eps := by
    rw [FiniteSubset.dist_le_iff heps_pos.le]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [x, Finset.mem_image, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨j, rfl⟩; obtain ⟨j', hj'⟩ := gridIdxX_partner hn j.2
      refine ⟨γ (gridPt n (gridIdxY j') (gridIdxY_le j'.2)),
        Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩, ?_⟩
      have hu := hup (gridPt n (gridIdxX j) (gridIdxX_le j.2))
        (gridPt n (gridIdxY j') (gridIdxY_le j'.2))
      rw [gridPt_dist_eq_one _ _ hj'] at hu; simpa only [eps, mul_one_div] using hu
    · simp only [y, Finset.mem_image, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨j, rfl⟩; obtain ⟨j', hj'⟩ := gridIdxY_partner hn j.2
      refine ⟨γ (gridPt n (gridIdxX j') (gridIdxX_le j'.2)),
        Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩, ?_⟩
      have hu := hup (gridPt n (gridIdxX j') (gridIdxX_le j'.2))
        (gridPt n (gridIdxY j) (gridIdxY_le j.2))
      rw [gridPt_dist_eq_one _ _ hj'] at hu; simpa only [eps, mul_one_div] using hu
  have h0y : γ (gridPt n 0 (by omega)) ∈ x.val ∧
      ∀ b ∈ y.val, ∃ m, 1 ≤ m ∧ ∃ hm : m ≤ 5 * n, b = γ (gridPt n m hm) := by
    refine ⟨Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [gridIdxX]⟩,
      fun b hb ↦ ?_⟩
    simp only [y, Finset.mem_image, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨j, rfl⟩; refine ⟨gridIdxY j, ?_, gridIdxY_le j.2, rfl⟩
    rcases j.1 with _ | _ | _ | j' <;> simp [gridIdxY]
  have hp_mem : ∀ k : Fin (n + 1), p k ∈ x.val ∨ p k ∈ y.val := fun k ↦
    (gridIdxSep_mem hn k.2).elim
      (fun ⟨j, hj⟩ ↦ Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [p, gridPt, hj]⟩))
      fun ⟨j, hj⟩ ↦ Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [p, gridPt, hj]⟩)
  have hp_sep : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ → (2 - θ) * eps ≤ dist (p k₁) (p k₂) := by
    intro k₁ k₂ hne
    have hgap : (2 : ℝ) ≤ |(gridIdxSep k₁ : ℝ) - gridIdxSep k₂| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hg : (gridIdxSep k₁ : ℝ) + 2 ≤ gridIdxSep k₂ := by exact_mod_cast gridIdxSep_gap hlt
        rw [abs_sub_comm]; exact (by linarith : 2 ≤ (gridIdxSep k₂ : ℝ) - gridIdxSep k₁).trans
          (le_abs_self _)
      · have hg : (gridIdxSep k₂ : ℝ) + 2 ≤ gridIdxSep k₁ := by exact_mod_cast gridIdxSep_gap hlt
        exact (by linarith : 2 ≤ (gridIdxSep k₁ : ℝ) - gridIdxSep k₂).trans (le_abs_self _)
    have hl := hlo (gridPt n (gridIdxSep k₁) (gridIdxSep_le k₁.2))
      (gridPt n (gridIdxSep k₂) (gridIdxSep_le k₂.2))
    rw [show |(gridPt n (gridIdxSep k₁) (gridIdxSep_le k₁.2) : ℝ) -
      gridPt n (gridIdxSep k₂) (gridIdxSep_le k₂.2)| =
      |(gridIdxSep k₁ : ℝ) - gridIdxSep k₂| / (5 * (n : ℝ)) by
        simp only [gridPt, ← sub_div, abs_div, abs_of_pos hNpos]] at hl
    refine (?_ : (2 - θ) * eps ≤
      (|(gridIdxSep k₁ : ℝ) - gridIdxSep k₂| / (5 * (n : ℝ)) - θ / (5 * (n : ℝ))) * d).trans hl
    dsimp only [eps]
    rw [show (2 - θ) * (d / (5 * (n : ℝ))) = (2 / (5 * (n : ℝ)) - θ / (5 * (n : ℝ))) * d by ring]
    gcongr
  refine ⟨x, y, p, heps_pos, hxy, h0y, hp_mem, hp_sep, fun z hxz hzy ↦ ?_⟩
  let r : ℝ := (1 - θ / 2) * eps
  have hw_ex : ∀ k : Fin (n + 1), ∃ w ∈ z.val, dist (p k) w < r := fun k ↦
    (hp_mem k).elim
      (fun hx ↦ let ⟨w, hw, hpw⟩ := FiniteSubset.exists_mem_dist_le x z hx
        ⟨w, hw, hpw.trans_lt hxz⟩)
      fun hy ↦ let ⟨w, hw, hpw⟩ := FiniteSubset.exists_mem_dist_le y z hy
        ⟨w, hw, hpw.trans_lt (by simpa only [dist_comm z y] using hzy)⟩
  let w : Fin (n + 1) → z.val := fun k ↦ ⟨(hw_ex k).choose, (hw_ex k).choose_spec.1⟩
  have hw_inj : Function.Injective w := fun k₁ k₂ hwk ↦ by
    by_contra hne
    have h1 : dist (p k₁) (w k₁).1 < (1 - θ / 2) * eps := (hw_ex k₁).choose_spec.2
    have h2 : dist (p k₂) (w k₂).1 < (1 - θ / 2) * eps := (hw_ex k₂).choose_spec.2
    have heq : (w k₁).1 = (w k₂).1 := congrArg Subtype.val hwk
    have htri := (hp_sep k₁ k₂ hne).trans (dist_triangle (p k₁) (w k₁).1 (p k₂))
    rw [heq] at h1 htri; rw [dist_comm (w k₂).1 (p k₂)] at htri; linarith
  have hcard : n + 1 ≤ z.val.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective w hw_inj
  exact absurd (hcard.trans z.card_le) (by omega)
/-- For `3 ≤ n`, every nontrivial geodesic metric space `X` admits a spaced pair `x, y` in
`FiniteSubset X n` at positive distance. -/
theorem exists_isSpacedPair_finiteSubset {X : Type*} [MetricSpace X] [Nontrivial X]
    [TauCeti.IsGeodesicSpace X] {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y : FiniteSubset X n, 0 < dist x y ∧ IsSpacedPair x y := by
  obtain ⟨p₀, p₁, hpne⟩ := exists_pair_ne X
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths p₀ p₁
  let d : ℝ := dist p₀ p₁; have hd : 0 < d := dist_pos.mpr hpne
  have hγ_eq : ∀ s t : I, dist (γ s) (γ t) = d * |(s : ℝ) - t| := fun s t ↦ by
    rw [TauCeti.mem_geodesicPaths_iff.mp hγ s t, hγ0, hγ1, mul_comm]
  obtain ⟨x, y, -, heps_pos, hxy, ⟨h0x, hy1⟩, -, -, hforbid⟩ :=
    finiteSubset_grid_pair_bound (X := X) hn (γ := γ) (d := d) (θ := 0) hd
      (fun s t ↦ (hγ_eq s t).le) (fun s t ↦ by rw [hγ_eq s t]; ring_nf; exact le_rfl)
  have heps_eq : dist x y = d / (5 * (n : ℝ)) := by
    refine le_antisymm hxy ?_
    obtain ⟨b, hb, hdb⟩ := FiniteSubset.exists_mem_dist_le x y h0x
    obtain ⟨m, hm1, hmle, rfl⟩ := hy1 b hb; rw [hγ_eq] at hdb
    have hpos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
    rw [show |(gridPt n 0 (by omega) : ℝ) - gridPt n m hmle| = (m : ℝ) / (5 * (n : ℝ)) by
      simp [gridPt, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]] at hdb
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    calc d / (5 * (n : ℝ)) = d * (1 / (5 * (n : ℝ))) := by ring
      _ ≤ d * ((m : ℝ) / (5 * (n : ℝ))) := by gcongr
      _ ≤ dist x y := hdb
  refine ⟨x, y, heps_eq ▸ heps_pos, isSpacedPair_iff.mpr fun z ↦ ?_⟩
  by_contra hlt; push Not at hlt; rw [max_lt_iff, heps_eq] at hlt
  exact hforbid z (by linarith [hlt.1]) (by linarith [hlt.2])

private lemma half_dist_quasigeodesic_bounds {X : Type*} [PseudoMetricSpace X] {μ : ℝ} {x y : X}
    {η : C(I, X)} (hη0 : η 0 = x) (hη1 : η 1 = y) (hη : IsQuasigeodesicPath μ η) :
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    dist x (η mid) ≤ (μ / 2) * dist x y ∧ dist (η mid) y ≤ (μ / 2) * dist x y := by
  intro mid; refine ⟨?_, ?_⟩
  · have h := hη.dist_le 0 mid; rw [hη0, hη1] at h
    simpa only [mid, Icc.coe_zero, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      show μ * dist x y * (1 / 2) = (μ / 2) * dist x y by ring] using h
  · have h := hη.dist_le mid 1; rw [hη0, hη1] at h
    simpa only [mid, Icc.coe_one, abs_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0), neg_sub,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show μ * dist x y * (1 / 2) = (μ / 2) * dist x y by ring] using h
/-- Lower bound `2 ≤ lam` whenever `FiniteSubset X n` (`3 ≤ n`) is `lam`-quasiconvex for a
nontrivial geodesic metric space `X`. -/
theorem two_le_of_isQuasiconvexSpaceWith_finiteSubset {X : Type*} [MetricSpace X] [Nontrivial X]
    [TauCeti.IsGeodesicSpace X] {n : ℕ} (hn : 3 ≤ n) {lam : ℝ}
    (hfs : IsQuasiconvexSpaceWith lam (FiniteSubset X n)) : 2 ≤ lam := by
  obtain ⟨x, y, hpos, hsp⟩ := exists_isSpacedPair_finiteSubset (X := X) hn
  obtain ⟨η, hη0, hη1, hη⟩ := hfs.exists_isQuasigeodesicPath x y
  obtain ⟨hx, hy⟩ := half_dist_quasigeodesic_bounds hη0 hη1 hη
  have h1 := (isSpacedPair_iff.mp hsp) (η ⟨1 / 2, by norm_num, by norm_num⟩)
  have hmul : 1 * dist x y ≤ (lam / 2) * dist x y := by rw [one_mul]; exact h1.trans (max_le hx hy)
  linarith [le_of_mul_le_mul_right hmul hpos]
/-- For `3 ≤ n` and any nontrivial geodesic metric space `X`,
`2 ≤ quasiconvexConst (FiniteSubset X n)`. -/
theorem two_le_quasiconvexConst_finiteSubset {X : Type*} [MetricSpace X] [Nontrivial X]
    [TauCeti.IsGeodesicSpace X] {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ quasiconvexConst (FiniteSubset X n) := by
  rw [le_quasiconvexConst_iff]; intro lam hfs
  simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using
    ENNReal.ofReal_le_ofReal (two_le_of_isQuasiconvexSpaceWith_finiteSubset hn hfs)
/-- For `3 ≤ n` and any nontrivial geodesic metric space `X`, `FiniteSubset X n` is not geodesic. -/
theorem not_isGeodesicSpace_finiteSubset {X : Type*} [MetricSpace X] [Nontrivial X]
    [TauCeti.IsGeodesicSpace X] {n : ℕ} (hn : 3 ≤ n) :
    ¬ TauCeti.IsGeodesicSpace (FiniteSubset X n) := fun hgeod ↦ by
  linarith [two_le_of_isQuasiconvexSpaceWith_finiteSubset hn
    (isQuasiconvexSpaceWith_one_iff_isGeodesicSpace.mpr hgeod)]
/-- Alternative `QGeodExistFS`-based obstruction proof that for `3 ≤ n` and a nontrivial geodesic
space `X`, the spaced pair witness in `FiniteSubset X n` cannot be joined by a geodesic path. -/
theorem not_exists_geodesicPath_finiteSubset_via_repr {X : Type*} [MetricSpace X] [Nontrivial X]
    [TauCeti.IsGeodesicSpace X] {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y : FiniteSubset X n, ¬ ∃ η : C(I, FiniteSubset X n),
      η 0 = x ∧ η 1 = y ∧ η ∈ TauCeti.geodesicPaths (FiniteSubset X n) := by
  classical
  obtain ⟨p₀, p₁, hpne⟩ := exists_pair_ne X
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths p₀ p₁
  let d : ℝ := dist p₀ p₁; have hd : 0 < d := dist_pos.mpr hpne
  have hγ_eq : ∀ s t : I, dist (γ s) (γ t) = d * |(s : ℝ) - t| := fun s t ↦ by
    rw [TauCeti.mem_geodesicPaths_iff.mp hγ s t, hγ0, hγ1, mul_comm]
  obtain ⟨x, y, p, heps_pos, hxy, -, hp_mem, hp_sep, -⟩ :=
    finiteSubset_grid_pair_bound (X := X) hn (γ := γ) (d := d) (θ := 0) hd
      (fun s t ↦ (hγ_eq s t).le) (fun s t ↦ by rw [hγ_eq s t]; ring_nf; exact le_rfl)
  let eps : ℝ := d / (5 * (n : ℝ)); refine ⟨x, y, fun ⟨η, hη0, hη1, hη⟩ ↦ ?_⟩
  obtain ⟨R, hComp, -, c, hc, hCard⟩ :=
    exists_proximalRelWith_of_isQuasigeodesicPath_finiteSubset hη0 hη1
      (isQuasigeodesicPath_one_iff_mem_geodesicPaths.mpr hη)
  obtain ⟨hRsub, hRleft, hRright⟩ := isCompleteRel_iff.mp hComp
  have hr_ex : ∀ k : Fin (n + 1), ∃ r : R, p k = r.1.1 ∨ p k = r.1.2 := fun k ↦ by
    rcases hp_mem k with hx | hy
    · obtain ⟨b, -, hRmem⟩ := hRleft (p k) hx; exact ⟨⟨(p k, b), hRmem⟩, Or.inl rfl⟩
    · obtain ⟨a, -, hRmem⟩ := hRright (p k) hy; exact ⟨⟨(a, p k), hRmem⟩, Or.inr rfl⟩
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let rs : Fin (n + 1) → R := fun k ↦ (hr_ex k).choose
  have hmid_dist : ∀ k : Fin (n + 1), dist (p k) (c (rs k) mid) ≤ eps / 2 := fun k ↦ by
    have hnn : 0 ≤ 1 * dist x y := mul_nonneg zero_le_one dist_nonneg
    rcases (hr_ex k).choose_spec with hpk | hpk
    · have h := (hc (rs k)).1.dist_le_mul 0 mid
      rw [(hc (rs k)).2.1, ← hpk, Real.coe_toNNReal _ hnn, one_mul, Subtype.dist_eq,
        Real.dist_eq, Icc.coe_zero, show |(0 : ℝ) - mid| = 1 / 2 by simp [mid]] at h
      exact (h.trans (mul_le_mul_of_nonneg_right hxy (by norm_num))).trans_eq (by ring)
    · have h := (hc (rs k)).1.dist_le_mul 1 mid
      rw [(hc (rs k)).2.2, ← hpk, Real.coe_toNNReal _ hnn, one_mul, Subtype.dist_eq,
        Real.dist_eq, Icc.coe_one, show |(1 : ℝ) - mid| = 1 / 2 by simp [mid]; norm_num] at h
      exact (h.trans (mul_le_mul_of_nonneg_right hxy (by norm_num))).trans_eq (by ring)
  have _ : Finite R := ((x.toSet_finite.prod y.toSet_finite).subset hRsub).to_subtype
  have hSfin : ({c r mid | r : R} : Set X).Finite := Set.finite_range (fun r : R ↦ c r mid)
  let pts : Fin (n + 1) → hSfin.toFinset := fun k ↦
    ⟨c (rs k) mid, hSfin.mem_toFinset.mpr ⟨rs k, rfl⟩⟩
  have hpts_inj : Function.Injective pts := fun k₁ k₂ heq ↦ by
    by_contra hne; have h1 := hmid_dist k₁; have h2 := hmid_dist k₂
    have hval : c (rs k₁) mid = c (rs k₂) mid := congrArg Subtype.val heq
    have htri : 2 * eps ≤ dist (p k₁) (c (rs k₁) mid) + dist (c (rs k₁) mid) (p k₂) := by
      simpa only [sub_zero] using (hp_sep k₁ k₂ hne).trans (dist_triangle _ _ _)
    rw [hval] at h1 htri; rw [dist_comm (c (rs k₂) mid) (p k₂)] at htri
    dsimp only [eps] at heps_pos h1 h2 htri; linarith
  have hcard : n + 1 ≤ Set.ncard {c r mid | r : R} := by
    rw [← hSfin.coe_toFinset, Set.ncard_coe_finset]
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective pts hpts_inj
  exact absurd (hcard.trans (hCard mid)) (by omega)
end GeodesicFailureWitness

/-! ### Minimal Proximal Relations and Geodesic Bounds -/
section GeodesicBounds
private lemma card_filter_proj_eq_one {α γ : Type*} [DecidableEq α]
    (R : Finset γ) (s : Finset α) (π : γ → α) :
    (R.filter fun p ↦ π p ∈ s.filter fun a ↦ (R.filter fun q ↦ π q = a).card = 1).card =
      (s.filter fun a ↦ (R.filter fun q ↦ π q = a).card = 1).card := by
  classical
  let s₁ := s.filter fun a ↦ (R.filter fun q ↦ π q = a).card = 1
  let R₁ := R.filter fun p ↦ π p ∈ s₁
  have himg : R₁.image π = s₁ := Finset.ext fun a ↦ by
    simp only [Finset.mem_image, R₁, Finset.mem_filter, s₁]
    refine ⟨fun ⟨p, ⟨_, hpa⟩, hπ⟩ ↦ hπ ▸ hpa, fun ⟨ha, hcard⟩ ↦ ?_⟩
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hpm := Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)
    exact ⟨p, ⟨hpm.1, hpm.2.symm ▸ ha, hpm.2.symm ▸ hcard⟩, hpm.2⟩
  change R₁.card = s₁.card; rw [← himg]
  refine (Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_).symm
  have hp' := Finset.mem_filter.mp hp; have hq' := Finset.mem_filter.mp hq
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hp'.2).2
  have hpr : p ∈ ({r} : Finset γ) := hr ▸ Finset.mem_filter.mpr ⟨hp'.1, rfl⟩
  have hqr : q ∈ ({r} : Finset γ) := hr ▸ Finset.mem_filter.mpr ⟨hq'.1, hpq.symm⟩
  exact (Finset.mem_singleton.mp hpr).trans (Finset.mem_singleton.mp hqr).symm
/-- Any two nonempty finite subsets `x, y : NonemptyFinset X` admit a proximal complete
relation `R` with `R.card ≤ x.1.card + y.1.card`, and `R.card ≤ x.1.card + y.1.card - 2`
whenever `2 ≤ x.1.card` and `2 ≤ y.1.card`. -/
theorem exists_proximalRel_isCompleteRel_ncard_le {X : Type*} [MetricSpace X]
    (x y : NonemptyFinset X) :
    ∃ R : Finset (X × X), IsCompleteRel (R : Set (X × X)) (x.1 : Set X) (y.1 : Set X) ∧
      IsProximalRel (R : Set (X × X)) (x.1 : Set X) (y.1 : Set X) ∧
      R.card ≤ x.1.card + y.1.card ∧
      (2 ≤ x.1.card → 2 ≤ y.1.card → R.card ≤ x.1.card + y.1.card - 2) := by
  classical
  have hfin : Metric.hausdorffEDist (x.1 : Set X) (y.1 : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded x.2 y.2 x.1.finite_toSet.isBounded
      y.1.finite_toSet.isBounded
  let R₀ : Finset (X × X) := (x.1 ×ˢ y.1).filter fun p ↦ dist p.1 p.2 ≤ dist x y
  let valid : Finset (X × X) → Prop :=
    fun R ↦ IsCompleteRel (R : Set (X × X)) (x.1 : Set X) (y.1 : Set X)
  have hR₀ : valid R₀ := by
    dsimp only [valid]; rw [isCompleteRel_iff]
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hp' := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_product.mp hp'.1).1, (Finset.mem_product.mp hp'.1).2⟩
    · obtain ⟨b, hb, hinf⟩ := y.1.finite_toSet.isCompact.exists_infDist_eq_dist y.2 a
      exact ⟨b, hb, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
        hinf ▸ Metric.infDist_le_hausdorffDist_of_mem ha hfin⟩)⟩
    · obtain ⟨a, ha, hinf⟩ := x.1.finite_toSet.isCompact.exists_infDist_eq_dist x.2 b
      have hle : dist a b ≤ dist x y := by
        rw [dist_comm a b, ← hinf, nonemptyFinset_dist_eq, Metric.hausdorffDist_comm]
        exact Metric.infDist_le_hausdorffDist_of_mem hb (by rwa [Metric.hausdorffEDist_comm])
      exact ⟨a, ha, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hle⟩)⟩
  obtain ⟨R, hRmem, hRmin⟩ := (R₀.powerset.filter valid).exists_min_image Finset.card
    ⟨R₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hR₀⟩⟩
  obtain ⟨hRsub, hRcomp⟩ := Finset.mem_filter.mp hRmem
  obtain ⟨hRprod, hRleft, hRright⟩ := isCompleteRel_iff.mp hRcomp
  have hRR₀ : R ⊆ R₀ := Finset.mem_powerset.mp hRsub
  have hRprox : IsProximalRel (R : Set (X × X)) (x.1 : Set X) (y.1 : Set X) :=
    isProximalRel_iff.mpr ⟨hRprod, fun p hp ↦ by
      simpa only [nonemptyFinset_dist_eq] using (Finset.mem_filter.mp (hRR₀ hp)).2⟩
  have hred : IsReducedRel (R : Set (X × X)) (x.1 : Set X) (y.1 : Set X) := by
    rw [isReducedRel_iff]; refine ⟨hRprod, fun a b hab ↦ ?_⟩
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨⟨b', hb', hab', hne_b⟩, ⟨a', ha', ha'b, hne_a⟩⟩
    have hcomp_erase : valid (R.erase (a, b)) := by
      dsimp only [valid]; rw [isCompleteRel_iff]
      refine ⟨(Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hRprod, fun u hu ↦ ?_,
        fun v hv ↦ ?_⟩
      · by_cases hua : u = a
        · subst hua; exact ⟨b', hb', Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨by simp [hne_b], Finset.mem_coe.mp hab'⟩)⟩
        · obtain ⟨v, hv, huv⟩ := hRleft u hu
          exact ⟨v, hv, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp [hua], huv⟩)⟩
      · by_cases hvb : v = b
        · subst hvb; exact ⟨a', ha', Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨by simp [hne_a], Finset.mem_coe.mp ha'b⟩)⟩
        · obtain ⟨u, hu, huv⟩ := hRright v hv
          exact ⟨u, hu, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp [hvb], huv⟩)⟩
    exact absurd (Finset.card_erase_lt_of_mem hab) (not_lt.mpr <| hRmin (R.erase (a, b))
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hRR₀),
        hcomp_erase⟩))
  let x₁ : Finset X := x.1.filter fun a ↦ (R.filter fun p ↦ p.1 = a).card = 1
  let y₁ : Finset X := y.1.filter fun b ↦ (R.filter fun p ↦ p.2 = b).card = 1
  let Rleft : Finset (X × X) := R.filter fun p ↦ p.1 ∈ x₁
  let Rright : Finset (X × X) := R.filter fun p ↦ p.2 ∈ y₁
  have hRleft_card : Rleft.card = x₁.card := card_filter_proj_eq_one R x.1 Prod.fst
  have hRright_card : Rright.card = y₁.card := card_filter_proj_eq_one R y.1 Prod.snd
  have hR_union : R = Rleft ∪ Rright := Finset.ext fun p ↦ ⟨fun hp ↦ by
    have hp_xy := hRprod hp
    rcases (isReducedRel_iff.mp hred).2 p.1 p.2 hp with huniq | huniq
    · have hfilt : R.filter (fun q ↦ q.1 = p.1) = {p} := Finset.ext fun q ↦ by
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hq, hq1⟩ ↦ Prod.ext hq1 (huniq q.2 (hRprod hq).2 (hq1 ▸ hq)),
          by rintro rfl; exact ⟨hp, rfl⟩⟩
      exact Finset.mem_union_left Rright
        (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hp_xy.1, by simp [hfilt]⟩⟩)
    · have hfilt : R.filter (fun q ↦ q.2 = p.2) = {p} := Finset.ext fun q ↦ by
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hq, hq2⟩ ↦ Prod.ext (huniq q.1 (hRprod hq).1 (hq2 ▸ hq)) hq2,
          by rintro rfl; exact ⟨hp, rfl⟩⟩
      exact Finset.mem_union_right Rleft
        (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hp_xy.2, by simp [hfilt]⟩⟩),
    fun hp ↦ (Finset.mem_union.mp hp).elim (fun h ↦ (Finset.mem_filter.mp h).1)
      fun h ↦ (Finset.mem_filter.mp h).1⟩
  have hR_le_union : R.card ≤ x₁.card + y₁.card := by
    rw [hR_union, ← hRleft_card, ← hRright_card]; exact Finset.card_union_le Rleft Rright
  refine ⟨R, hRcomp, hRprox, hR_le_union.trans
    (add_le_add (Finset.card_le_card (Finset.filter_subset _ _))
      (Finset.card_le_card (Finset.filter_subset _ _))), fun hx2 hy2 ↦ ?_⟩
  by_cases hx_eq : x₁ = x.1
  · have hR_eq : R = Rleft := (Finset.filter_true_of_mem fun p hp ↦ hx_eq ▸ (hRprod hp).1).symm
    rw [hR_eq, hRleft_card, hx_eq]; omega
  · by_cases hy_eq : y₁ = y.1
    · have hR_eq : R = Rright := (Finset.filter_true_of_mem fun p hp ↦ hy_eq ▸ (hRprod hp).2).symm
      rw [hR_eq, hRright_card, hy_eq]; omega
    · have hx_lt : x₁.card < x.1.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hx_eq⟩)
      have hy_lt : y₁.card < y.1.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hy_eq⟩)
      omega

/-- Erratum witness (`GeodExistLmm2`, `main.tex:705`): for `x = y = {0, 1}` in `ℝ` and
`R = {(0, 0), (1, 1)}`, `R` is a proximal complete relation attaining
`R.card ≤ x.1.card + y.1.card - 2`, yet deleting `(0, 0)` and `(1, 1)` leaves an incomplete
relation. -/
theorem not_isCompleteRel_erase_pair_two :
    let x : NonemptyFinset ℝ := NonemptyFinset.ofPair (0 : ℝ) 1
    let y : NonemptyFinset ℝ := NonemptyFinset.ofPair (0 : ℝ) 1
    let R : Finset (ℝ × ℝ) := {(0, 0), (1, 1)}
    (x.1.card = 2 ∧ y.1.card = 2) ∧
      IsCompleteRel (R : Set (ℝ × ℝ)) (x.1 : Set ℝ) (y.1 : Set ℝ) ∧
      IsProximalRel (R : Set (ℝ × ℝ)) (x.1 : Set ℝ) (y.1 : Set ℝ) ∧
      R.card ≤ x.1.card + y.1.card - 2 ∧
      ¬ IsCompleteRel (((R.erase (0, 0)).erase (1, 1) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
        (x.1 : Set ℝ) (y.1 : Set ℝ) := by
  classical
  intro x y R
  have hx_val : x.1 = {0, 1} := NonemptyFinset.ofPair_val (0 : ℝ) 1
  have hx_card : x.1.card = 2 := by rw [hx_val, Finset.card_pair (by norm_num)]
  have hy_card : y.1.card = 2 := hx_card
  have hR_sub : (R : Set (ℝ × ℝ)) ⊆ (x.1 : Set ℝ) ×ˢ (y.1 : Set ℝ) := by
    intro p hp
    simp only [R, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      at hp
    rcases hp with rfl | rfl <;> simp [x, y]
  have hR_comp : IsCompleteRel (R : Set (ℝ × ℝ)) (x.1 : Set ℝ) (y.1 : Set ℝ) := by
    rw [isCompleteRel_iff]
    refine ⟨hR_sub, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [x, NonemptyFinset.coe_ofPair, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact ⟨0, by simp [y], by simp [R]⟩
      · exact ⟨1, by simp [y], by simp [R]⟩
    · simp only [y, NonemptyFinset.coe_ofPair, mem_insert_iff, mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact ⟨0, by simp [x], by simp [R]⟩
      · exact ⟨1, by simp [x], by simp [R]⟩
  have hR_prox : IsProximalRel (R : Set (ℝ × ℝ)) (x.1 : Set ℝ) (y.1 : Set ℝ) := by
    rw [isProximalRel_iff]
    refine ⟨hR_sub, fun p hp ↦ ?_⟩
    simp only [R, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      at hp
    rcases hp with rfl | rfl <;> simpa only [dist_self] using Metric.hausdorffDist_nonneg
  have hR_card : R.card ≤ x.1.card + y.1.card - 2 := by
    have hR2 : R.card = 2 := Finset.card_pair (by norm_num)
    omega
  refine ⟨⟨hx_card, hy_card⟩, hR_comp, hR_prox, hR_card, fun hcomp ↦ ?_⟩
  obtain ⟨-, hleft, -⟩ := isCompleteRel_iff.mp hcomp
  obtain ⟨b, -, hb⟩ := hleft 0 (by simp [x])
  simp [R] at hb

private lemma exists_isQuasigeodesicPath_finiteSubset_of_two_mul_sub_two {X : Type*} [MetricSpace X]
    {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) {n m : ℕ} (hn : 2 ≤ n) (hnm : 2 * n - 2 ≤ m)
    (x y : FiniteSubset X n) :
    ∃ γ : C(I, FiniteSubset X m),
      γ 0 = x.castLE (by omega) ∧ γ 1 = y.castLE (by omega) ∧ IsQuasigeodesicPath lam γ := by
  classical
  obtain ⟨R, hComp, hProx, -, hSub⟩ :=
    exists_proximalRel_isCompleteRel_ncard_le x.toNonemptyFinset y.toNonemptyFinset
  rw [FiniteSubset.coe_toNonemptyFinset, FiniteSubset.coe_toNonemptyFinset] at hComp hProx
  rw [FiniteSubset.toNonemptyFinset_val, FiniteSubset.toNonemptyFinset_val] at hSub
  have hprod : R.card ≤ x.val.card * y.val.card :=
    (Finset.card_le_card fun p hp ↦ Finset.mem_product.mpr ((isCompleteRel_iff.mp hComp).1 hp))
      |>.trans_eq (Finset.card_product _ _)
  have hxle : x.val.card ≤ n := x.card_le; have hyle : y.val.card ≤ n := y.card_le
  have hRcard : (R : Set (X × X)).ncard ≤ m := by
    rw [Set.ncard_coe_finset]
    by_cases hx2 : 2 ≤ x.val.card
    · by_cases hy2 : 2 ≤ y.val.card
      · have h1 : R.card ≤ x.val.card + y.val.card - 2 := hSub hx2 hy2; omega
      · have hy1 : y.val.card = 1 := by have : 1 ≤ y.val.card := y.one_le_card; omega
        rw [hy1, mul_one] at hprod; omega
    · have hx1 : x.val.card = 1 := by have : 1 ≤ x.val.card := x.one_le_card; omega
      rw [hx1, one_mul] at hprod; omega
  simpa only [mul_one] using
    exists_isQuasigeodesicPath_finiteSubset_of_proximalRelWith hX (by omega : n ≤ m) hComp hProx
      hRcard
/-- For `2 ≤ n` and `2 * n - 2 ≤ m`, any two subsets in `FiniteSubset X n` are joined by a
geodesic path in `FiniteSubset X m` whenever `X` is a geodesic metric space. -/
theorem exists_geodesicPath_finiteSubset_of_two_mul_sub_two {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {n m : ℕ} (hn : 2 ≤ n) (hnm : 2 * n - 2 ≤ m)
    (x y : FiniteSubset X n) :
    ∃ γ : C(I, FiniteSubset X m), γ ∈ TauCeti.geodesicPaths (FiniteSubset X m) ∧
      γ 0 = x.castLE (by omega) ∧ γ 1 = y.castLE (by omega) := by
  have hX : IsQuasiconvexSpaceWith 1 X := isQuasiconvexSpaceWith_one_iff_isGeodesicSpace.mpr ‹_›
  obtain ⟨γ, h0, h1, hq⟩ := exists_isQuasigeodesicPath_finiteSubset_of_two_mul_sub_two hX hn hnm x y
  exact ⟨γ, isQuasigeodesicPath_one_iff_mem_geodesicPaths.mp hq, h0, h1⟩

private lemma isQuasiconvexSpaceWith_of_finiteSubset {X : Type*} [MetricSpace X] {n : ℕ}
    (hn : 1 ≤ n) {lam : ℝ} (hfs : IsQuasiconvexSpaceWith lam (FiniteSubset X n)) :
    IsQuasiconvexSpaceWith lam X where
  one_le := hfs.one_le
  exists_isQuasigeodesicPath x y := by
    obtain ⟨γ, hγ0, hγ1, hγ⟩ :=
      hfs.exists_isQuasigeodesicPath (FiniteSubset.ofSingleton hn x) (FiniteSubset.ofSingleton hn y)
    let γC : C(I, NonemptyCompacts X) := ⟨fun t ↦ (γ t).toNonemptyCompacts,
      FiniteSubset.isometry_toNonemptyCompacts.continuous.comp γ.continuous⟩
    have hL : 0 ≤ lam * dist x y := mul_nonneg hγ.pos.le dist_nonneg
    have hγC_lip : LipschitzWith (lam * dist x y).toNNReal γC := by
      have hlip := hγ.lipschitzWith; rw [hγ0, hγ1, FiniteSubset.dist_ofSingleton] at hlip
      exact fun s t ↦ (FiniteSubset.isometry_toNonemptyCompacts.edist_eq _ _).trans_le (hlip s t)
    obtain ⟨c, hclip, hc0, hc1, -⟩ := exists_lipschitzPath_mem_of_nonemptyCompacts hL γC hγC_lip
      (show x ∈ (γC 0 : Set X) by
        change x ∈ ((γ 0).toNonemptyCompacts : Set X)
        rw [FiniteSubset.coe_toNonemptyCompacts, hγ0, FiniteSubset.ofSingleton_toSet]
        exact mem_singleton x)
    have hc1_eq : c 1 = y := by
      change c 1 ∈ ((γ 1).toNonemptyCompacts : Set X) at hc1
      rwa [FiniteSubset.coe_toNonemptyCompacts, hγ1, FiniteSubset.ofSingleton_toSet] at hc1
    refine ⟨c, hc0, hc1_eq, hγ.one_le, fun s t ↦ ?_⟩
    have hd := hclip.dist_le_mul s t
    rw [Real.coe_toNNReal _ hL, Subtype.dist_eq, Real.dist_eq] at hd; rwa [hc0, hc1_eq]
/-- A metric space `X` is geodesic if and only if `FiniteSubset X 2` is geodesic. -/
theorem isGeodesicSpace_finiteSubset_two_iff {X : Type*} [MetricSpace X] :
    TauCeti.IsGeodesicSpace X ↔ TauCeti.IsGeodesicSpace (FiniteSubset X 2) := by
  rw [← isQuasiconvexSpaceWith_one_iff_isGeodesicSpace,
    ← isQuasiconvexSpaceWith_one_iff_isGeodesicSpace]
  refine ⟨fun hX ↦ ⟨le_rfl, fun x y ↦ ?_⟩, isQuasiconvexSpaceWith_of_finiteSubset (by decide)⟩
  obtain ⟨γ, h0, h1, hq⟩ :=
    exists_isQuasigeodesicPath_finiteSubset_of_two_mul_sub_two (m := 2) hX le_rfl (by decide) x y
  exact ⟨γ, by simpa using h0, by simpa using h1, hq⟩
/-- If `X` is a geodesic metric space, then `NonemptyFinset X` is a geodesic space. -/
theorem isGeodesicSpace_nonemptyFinset {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] : TauCeti.IsGeodesicSpace (NonemptyFinset X) := by
  rw [TauCeti.isGeodesicSpace_iff_exists_mem_geodesicPaths]; intro x y
  let n : ℕ := max 2 (max x.1.card y.1.card)
  obtain ⟨γ, hγ, h0, h1⟩ := exists_geodesicPath_finiteSubset_of_two_mul_sub_two (le_max_left 2 _)
    le_rfl ⟨x.1, x.2, le_max_of_le_right (le_max_left _ _)⟩
    ⟨y.1, y.2, le_max_of_le_right (le_max_right _ _)⟩
  let ι : C(FiniteSubset X (2 * n - 2), NonemptyFinset X) :=
    ⟨FiniteSubset.toNonemptyFinset, FiniteSubset.isometry_toNonemptyFinset.continuous⟩
  exact ⟨ι.comp γ, isQuasigeodesicPath_one_iff_mem_geodesicPaths.mp
      ((isQuasigeodesicPath_one_iff_mem_geodesicPaths.mpr hγ).comp_isometry
        FiniteSubset.isometry_toNonemptyFinset),
    Subtype.ext (Finset.ext fun a ↦ by
      change a ∈ (γ 0).toNonemptyFinset.1 ↔ a ∈ x.1
      rw [FiniteSubset.toNonemptyFinset_val, h0]; rfl),
    Subtype.ext (Finset.ext fun a ↦ by
      change a ∈ (γ 1).toNonemptyFinset.1 ↔ a ∈ y.1
      rw [FiniteSubset.toNonemptyFinset_val, h1]; rfl)⟩
end GeodesicBounds

/-! ### `l^1` Coordinate Axes and `CoFiniteSubset` Non-Geodesicity Witness -/
section CoordinateAxesWitness
/-- The union of the two coordinate axes in `ℝ × ℝ` equipped with the `l^1` (taxicab) metric. -/
def CoordinateAxes : Type := {p : WithLp 1 (ℝ × ℝ) // p.fst * p.snd = 0}
namespace CoordinateAxes
/-- Subspace metric space structure on `CoordinateAxes` from `WithLp 1 (ℝ × ℝ)`. -/
noncomputable instance instMetricSpace : MetricSpace CoordinateAxes := Subtype.metricSpace
/-- Construct a point `(x, y)` on `CoordinateAxes` from `x * y = 0`. -/
def mk (x y : ℝ) (h : x * y = 0) : CoordinateAxes := ⟨WithLp.toLp 1 (x, y), h⟩
/-- Definitional unfolding of `CoordinateAxes.mk`. -/
theorem mk_def (x y : ℝ) (h : x * y = 0) : mk x y h = ⟨WithLp.toLp 1 (x, y), h⟩ := rfl
/-- First coordinate of a point on `CoordinateAxes`. -/
def fst (p : CoordinateAxes) : ℝ := p.1.fst
/-- Second coordinate of a point on `CoordinateAxes`. -/
def snd (p : CoordinateAxes) : ℝ := p.1.snd
/-- Extensionality for `CoordinateAxes` via coordinates. -/
@[ext] theorem ext {p q : CoordinateAxes} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) :
    p = q := Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext h₁ h₂))
/-- Definitional unfolding of `CoordinateAxes.fst`. -/
theorem fst_def (p : CoordinateAxes) : p.fst = p.1.fst := rfl
/-- Definitional unfolding of `CoordinateAxes.snd`. -/
theorem snd_def (p : CoordinateAxes) : p.snd = p.1.snd := rfl
@[simp, grind =] theorem fst_mk (x y : ℝ) (h : x * y = 0) : (mk x y h).fst = x := rfl
@[simp, grind =] theorem snd_mk (x y : ℝ) (h : x * y = 0) : (mk x y h).snd = y := rfl
/-- Every point on `CoordinateAxes` satisfies `p.fst * p.snd = 0`. -/
theorem fst_mul_snd (p : CoordinateAxes) : p.fst * p.snd = 0 := p.2
/-- The taxicab `l^1` distance formula on `CoordinateAxes`. -/
theorem dist_eq (p q : CoordinateAxes) : dist p q = |p.fst - q.fst| + |p.snd - q.snd| := by
  change dist p.1 q.1 = _; rw [WithLp.prod_dist_eq_add (p := (1 : ℝ≥0∞)) (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero, Real.dist_eq, fst_def,
    snd_def]
/-- Isometric embedding of the `x`-axis (`b = true`) or `y`-axis (`b = false`). -/
def axisInj (b : Bool) (u : ℝ) : CoordinateAxes :=
  cond b (mk u 0 (mul_zero u)) (mk 0 u (zero_mul u))
/-- `CoordinateAxes.axisInj b` is an isometry for each `b : Bool`. -/
theorem isometry_axisInj (b : Bool) : Isometry (axisInj b) := Isometry.of_dist_eq fun u v ↦ by
  cases b <;> simp [axisInj, dist_eq, Real.dist_eq]
end CoordinateAxes

private lemma coordinateAxes_axisPath (b : Bool) {p q : CoordinateAxes}
    (hp : cond b p.snd p.fst = 0) (hq : cond b q.snd q.fst = 0) :
    ∃ γ : Path p q,
      eVariationOn γ univ ≤ ENNReal.ofReal |cond b p.fst p.snd - cond b q.fst q.snd| := by
  let u₀ : ℝ := cond b p.fst p.snd; let u₁ : ℝ := cond b q.fst q.snd
  have hp_eq : p = CoordinateAxes.axisInj b u₀ := by
    cases b <;> [exact CoordinateAxes.ext hp rfl; exact CoordinateAxes.ext rfl hp]
  have hq_eq : q = CoordinateAxes.axisInj b u₁ := by
    cases b <;> [exact CoordinateAxes.ext hq rfl; exact CoordinateAxes.ext rfl hq]
  let seg : Path u₀ u₁ := Path.segment u₀ u₁
  have hseg_lip : LipschitzWith (Real.toNNReal |u₀ - u₁|) seg :=
    LipschitzWith.of_dist_le' fun s t ↦ by
      simp [seg, Path.segment_apply, AffineMap.lineMap_apply_ring, Subtype.dist_eq, Real.dist_eq,
        show (1 - (s : ℝ)) * u₀ + s * u₁ - ((1 - (t : ℝ)) * u₀ + t * u₁) =
          (u₁ - u₀) * ((s : ℝ) - t) by ring, abs_mul, abs_sub_comm u₁ u₀]
  refine ⟨(seg.map (CoordinateAxes.isometry_axisInj b).continuous).cast hp_eq hq_eq, ?_⟩
  rw [Path.cast_coe, seg.eVariationOn_map_isometry (CoordinateAxes.isometry_axisInj b)]
  exact hseg_lip.eVariationOn_path_le
/-- The `l^1` coordinate-axes space `CoordinateAxes` is a geodesic metric space. -/
theorem isGeodesicSpace_coordinateAxes : TauCeti.IsGeodesicSpace CoordinateAxes := by
  rw [← isQuasiconvexSpaceWith_one_iff_isGeodesicSpace,
    isQuasiconvexSpaceWith_iff_exists_eVariationOn_le le_rfl]
  intro p q; let o : CoordinateAxes := CoordinateAxes.mk 0 0 (mul_zero 0)
  rcases mul_eq_zero.mp p.fst_mul_snd with hp1 | hp2 <;>
    rcases mul_eq_zero.mp q.fst_mul_snd with hq1 | hq2
  · obtain ⟨γ, hγ⟩ := coordinateAxes_axisPath false hp1 hq1
    exact ⟨γ, hγ.trans (ENNReal.ofReal_le_ofReal (by simp [CoordinateAxes.dist_eq, hp1, hq1]))⟩
  · obtain ⟨γ₁, h₁⟩ := coordinateAxes_axisPath false hp1 (rfl : o.fst = 0)
    obtain ⟨γ₂, h₂⟩ := coordinateAxes_axisPath true (rfl : o.snd = 0) hq2
    refine ⟨γ₁.trans γ₂, (Path.eVariationOn_trans γ₁ γ₂).trans_le ((add_le_add h₁ h₂).trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    simp [CoordinateAxes.dist_eq, hp1, hq2, o, add_comm]
  · obtain ⟨γ₁, h₁⟩ := coordinateAxes_axisPath true hp2 (rfl : o.snd = 0)
    obtain ⟨γ₂, h₂⟩ := coordinateAxes_axisPath false (rfl : o.fst = 0) hq1
    refine ⟨γ₁.trans γ₂, (Path.eVariationOn_trans γ₁ γ₂).trans_le ((add_le_add h₁ h₂).trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    simp [CoordinateAxes.dist_eq, hp2, hq1, o]
  · obtain ⟨γ, hγ⟩ := coordinateAxes_axisPath true hp2 hq2
    exact ⟨γ, hγ.trans (ENNReal.ofReal_le_ofReal (by simp [CoordinateAxes.dist_eq, hp2, hq2]))⟩

private lemma eq_zero_of_abs_le_one {u : ℝ}
    (ha : u = 0 ∨ |u - 1| ≤ 1) (hb : u = 0 ∨ |u + 1| ≤ 1) : u = 0 := by
  rcases ha with rfl | ha; · rfl
  rcases hb with rfl | hb; · rfl
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
/-- In `CoFiniteSubset CoordinateAxes 2`, the subsets `A = {(1, 0), (0, 1)}` and
`B = {(-1, 0), (0, -1)}` cannot be joined by any geodesic path. -/
theorem not_exists_geodesicPath_coFiniteSubset_coordinateAxes :
    ∃ A B : CoFiniteSubset CoordinateAxes 2,
      (A.1.1 : Set CoordinateAxes) =
        {CoordinateAxes.mk 1 0 (by norm_num), CoordinateAxes.mk 0 1 (by norm_num)} ∧
      (B.1.1 : Set CoordinateAxes) =
        {CoordinateAxes.mk (-1) 0 (by norm_num), CoordinateAxes.mk 0 (-1) (by norm_num)} ∧
      ¬ ∃ γ : C(I, CoFiniteSubset CoordinateAxes 2),
        γ 0 = A ∧ γ 1 = B ∧ γ ∈ TauCeti.geodesicPaths (CoFiniteSubset CoordinateAxes 2) := by
  classical
  let a₁ := CoordinateAxes.mk 1 0 (by norm_num); let a₂ := CoordinateAxes.mk 0 1 (by norm_num)
  let b₁ := CoordinateAxes.mk (-1) 0 (by norm_num); let b₂ := CoordinateAxes.mk 0 (-1) (by norm_num)
  have ha_ne : a₁ ≠ a₂ := fun h ↦ by
    have := congrArg CoordinateAxes.fst h; norm_num [a₁, a₂] at this
  have hb_ne : b₁ ≠ b₂ := fun h ↦ by
    have := congrArg CoordinateAxes.fst h; norm_num [b₁, b₂] at this
  let A₀ := NonemptyFinset.ofPair a₁ a₂; let B₀ := NonemptyFinset.ofPair b₁ b₂
  have hAcard : A₀.1.card = 2 := by
    rw [NonemptyFinset.ofPair_val a₁ a₂, Finset.card_pair ha_ne]
  have hBcard : B₀.1.card = 2 := by
    rw [NonemptyFinset.ofPair_val b₁ b₂, Finset.card_pair hb_ne]
  let A : CoFiniteSubset CoordinateAxes 2 := ⟨A₀, mem_coFiniteSubset.mpr (by omega)⟩
  let B : CoFiniteSubset CoordinateAxes 2 := ⟨B₀, mem_coFiniteSubset.mpr (by omega)⟩
  refine ⟨A, B, NonemptyFinset.coe_ofPair a₁ a₂,
    NonemptyFinset.coe_ofPair b₁ b₂, fun ⟨γ, hγ0, hγ1, hγ⟩ ↦ ?_⟩
  have hdist_pair : ∀ a ∈ A₀.1, ∀ b ∈ B₀.1, dist a b = 2 := fun a ha b hb ↦ by
    simp only [A₀, B₀, NonemptyFinset.mem_ofPair] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [CoordinateAxes.dist_eq, a₁, a₂, b₁, b₂] <;> norm_num
  have hdistAB : dist A B = 2 := by
    change dist A₀ B₀ = 2; refine le_antisymm ?_ ?_
    · rw [nonemptyFinset_dist_eq]
      exact Metric.hausdorffDist_le_of_mem_dist (by norm_num)
        (fun a ha ↦ ⟨b₁, by simp [B₀], (hdist_pair a ha b₁ (by simp [B₀])).le⟩)
        (fun b hb ↦ ⟨a₁, by simp [A₀], by
          rw [dist_comm]; exact (hdist_pair a₁ (by simp [A₀]) b hb).le⟩)
    · have hfinAB : Metric.hausdorffEDist (A₀.1 : Set CoordinateAxes) (B₀.1 : Set CoordinateAxes) ≠
          ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A₀.2 B₀.2
        A₀.1.finite_toSet.isBounded B₀.1.finite_toSet.isBounded
      obtain ⟨b, hb, hinf⟩ := B₀.1.finite_toSet.isCompact.exists_infDist_eq_dist B₀.2 a₁
      rw [← hdist_pair a₁ (by simp [A₀]) b hb, ← hinf, nonemptyFinset_dist_eq]
      exact Metric.infDist_le_hausdorffDist_of_mem (by simp [A₀]) hfinAB
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hmidA', hmidB'⟩ := half_dist_quasigeodesic_bounds hγ0 hγ1
    (isQuasigeodesicPath_one_iff_mem_geodesicPaths.mpr hγ)
  have hmidA : dist (γ mid).1 A₀ ≤ 1 := by
    rw [dist_comm]; change dist A (γ mid) ≤ 1; linarith [hmidA', hdistAB]
  have hmidB : dist (γ mid).1 B₀ ≤ 1 := by
    change dist (γ mid) B ≤ 1; linarith [hmidB', hdistAB]
  have hzero : ∀ z ∈ (γ mid).1.1, z = CoordinateAxes.mk 0 0 (mul_zero 0) := fun z hz ↦ by
    have hfinA : Metric.hausdorffEDist ((γ mid).1.1 : Set CoordinateAxes)
        (A₀.1 : Set CoordinateAxes) ≠ ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (γ mid).1.2 A₀.2 (γ mid).1.1.finite_toSet.isBounded A₀.1.finite_toSet.isBounded
    obtain ⟨a, ha, hinfA⟩ := A₀.1.finite_toSet.isCompact.exists_infDist_eq_dist A₀.2 z
    have hza := (hinfA ▸ Metric.infDist_le_hausdorffDist_of_mem hz hfinA).trans
      (by simpa only [nonemptyFinset_dist_eq] using hmidA)
    have hfinB : Metric.hausdorffEDist ((γ mid).1.1 : Set CoordinateAxes)
        (B₀.1 : Set CoordinateAxes) ≠ ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (γ mid).1.2 B₀.2 (γ mid).1.1.finite_toSet.isBounded B₀.1.finite_toSet.isBounded
    obtain ⟨b, hb, hinfB⟩ := B₀.1.finite_toSet.isCompact.exists_infDist_eq_dist B₀.2 z
    have hzb := (hinfB ▸ Metric.infDist_le_hausdorffDist_of_mem hz hfinB).trans
      (by simpa only [nonemptyFinset_dist_eq] using hmidB)
    simp only [A₀, B₀, Finset.mem_coe, NonemptyFinset.mem_ofPair] at ha hb
    rw [CoordinateAxes.dist_eq] at hza hzb
    rcases mul_eq_zero.mp z.fst_mul_snd with hzf | hzs
    · refine CoordinateAxes.ext hzf (eq_zero_of_abs_le_one ?_ ?_)
      · rcases ha with rfl | rfl
        · exact Or.inl (by dsimp [a₁] at hza; rw [hzf] at hza; norm_num at hza; exact hza)
        · exact Or.inr (by dsimp [a₂] at hza; rw [hzf] at hza; norm_num at hza; exact hza)
      · rcases hb with rfl | rfl
        · exact Or.inl (by dsimp [b₁] at hzb; rw [hzf] at hzb; norm_num at hzb; exact hzb)
        · exact Or.inr (by dsimp [b₂] at hzb; rw [hzf] at hzb; norm_num [sub_neg_eq_add] at hzb
                           exact hzb)
    · refine CoordinateAxes.ext (eq_zero_of_abs_le_one ?_ ?_) hzs
      · rcases ha with rfl | rfl
        · exact Or.inr (by dsimp [a₁] at hza; rw [hzs] at hza; norm_num at hza; exact hza)
        · exact Or.inl (by
            dsimp [a₂] at hza; rw [hzs] at hza; norm_num [add_comm] at hza; exact hza)
      · rcases hb with rfl | rfl
        · exact Or.inr (by dsimp [b₁] at hzb; rw [hzs] at hzb; norm_num [sub_neg_eq_add] at hzb
                           exact hzb)
        · exact Or.inl (by
            dsimp [b₂] at hzb; rw [hzs] at hzb; norm_num [add_comm] at hzb; exact hzb)
  have hle1 : (γ mid).1.1.card ≤ 1 :=
    (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr (hzero z hz)).trans
      (Finset.card_singleton _).le
  have hge2 : 2 ≤ (γ mid).1.1.card := mem_coFiniteSubset.mp (γ mid).2; omega
/-- Even though `CoordinateAxes` is geodesic, `CoFiniteSubset CoordinateAxes 2` is not a geodesic
space. -/
theorem not_isGeodesicSpace_coFiniteSubset_coordinateAxes :
    ¬ TauCeti.IsGeodesicSpace (CoFiniteSubset CoordinateAxes 2) := fun hgeod ↦ by
  obtain ⟨A, B, -, -, hnot⟩ := not_exists_geodesicPath_coFiniteSubset_coordinateAxes
  obtain ⟨γ, hγ, h0, h1⟩ := (TauCeti.isGeodesicSpace_iff_exists_mem_geodesicPaths.mp hgeod) A B
  exact hnot ⟨γ, h0, h1, hγ⟩
end CoordinateAxesWitness

/-! ### Quasiconvexity of `FiniteSubset X n` and Sharp Constants -/
section QuasiconvexityConstants
/-- Isometric equivalence `FiniteSubset X 1 ≃ᵢ X`. -/
noncomputable def finiteSubsetIsometryEquivOne {X : Type*} [MetricSpace X] :
    FiniteSubset X 1 ≃ᵢ X where
  toFun A := A.nonempty.choose
  invFun x := FiniteSubset.ofSingleton le_rfl x
  left_inv A := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm A.card_le A.one_le_card)
    have ha' : A.nonempty.choose = a := Finset.mem_singleton.mp (ha ▸ A.nonempty.choose_spec)
    exact FiniteSubset.ext (by change {A.nonempty.choose} = A.val; rw [ha', ha])
  right_inv x := by
    simpa only [FiniteSubset.ofSingleton_val, Finset.mem_singleton] using
      (FiniteSubset.ofSingleton (X := X) le_rfl x).nonempty.choose_spec
  isometry_toFun := Isometry.of_dist_eq fun A B ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm A.card_le A.one_le_card)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (le_antisymm B.card_le B.one_le_card)
    have ha' : A.nonempty.choose = a := Finset.mem_singleton.mp (ha ▸ A.nonempty.choose_spec)
    have hb' : B.nonempty.choose = b := Finset.mem_singleton.mp (hb ▸ B.nonempty.choose_spec)
    rw [ha', hb', FiniteSubset.dist_def, ha, hb]; simp
@[simp, grind =] theorem finiteSubsetIsometryEquivOne_symm_apply {X : Type*} [MetricSpace X]
    (x : X) : finiteSubsetIsometryEquivOne.symm x = FiniteSubset.ofSingleton le_rfl x := rfl

private lemma exists_lipschitzPath_finiteSubset_of_map {X : Type*} [MetricSpace X] {n : ℕ}
    {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) (x y : FiniteSubset X n)
    (f : X → X) (heq : f '' x.toSet = y.toSet) {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ a ∈ x.val, dist a (f a) ≤ d) :
    ∃ γ : Path x y, LipschitzWith (lam * d).toNNReal γ := by
  classical
  let R : Set (X × X) := {(a, f a) | a ∈ x.toSet}
  have hComp : IsCompleteRel R x.toSet y.toSet := isCompleteRel_iff.mpr
    ⟨by rintro _ ⟨a, ha, rfl⟩; exact ⟨ha, heq ▸ mem_image_of_mem f ha⟩,
     fun a ha ↦ ⟨f a, heq ▸ mem_image_of_mem f ha, a, ha, rfl⟩,
     fun b hb ↦ by
       obtain ⟨a, ha, hfa⟩ := (heq.symm ▸ hb : b ∈ f '' x.toSet)
       exact ⟨a, ha, a, ha, Prod.ext rfl hfa⟩⟩
  have hL : 0 ≤ lam * d := mul_nonneg (zero_le_one.trans hX.one_le) hd
  obtain ⟨c, hc⟩ := exists_lipschitz_component_paths (R := R) hX hL (d := d) rfl fun r ↦ by
    rcases r.2 with ⟨a, ha, hreq⟩; exact hreq ▸ hbound a ha
  have hRimg : R = (fun a ↦ (a, f a)) '' x.toSet := by ext p; simp [R]
  have hRfin : R.Finite := hRimg ▸ x.toSet_finite.image _
  have hRne : R.Nonempty := let ⟨a₀, ha₀⟩ := x.toSet_nonempty; ⟨(a₀, f a₀), a₀, ha₀, rfl⟩
  have hCard : ∀ t : I, Set.ncard {c r t | r : R} ≤ n := fun t ↦
    (ncard_eval_slice_le hRfin hRne c t).trans <| hRimg ▸ (Set.ncard_image_le x.toSet_finite).trans
      (by simpa only [FiniteSubset.toSet_def, Set.ncard_coe_finset] using x.card_le)
  obtain ⟨γ, h0, h1, hlip⟩ :=
    (exists_lipschitzPath_finiteSubset_iff hL x y).mpr ⟨R, hComp, c, hc, hCard⟩
  exact ⟨⟨γ, h0, h1⟩, hlip⟩
/-- If `X` is `lam`-quasiconvex, then `FiniteSubset X n` is `(2 * lam)`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_two_mul_finiteSubset {X : Type*} [MetricSpace X] {lam : ℝ}
    (hX : IsQuasiconvexSpaceWith lam X) (n : ℕ) :
    IsQuasiconvexSpaceWith (2 * lam) (FiniteSubset X n) where
  one_le := by linarith [hX.one_le]
  exists_isQuasigeodesicPath x y := by
    classical
    obtain ⟨f, g, hfg, -, hfbound, hgbound⟩ := FiniteSubset.exists_common_image_maps x y
    let z : FiniteSubset X n :=
      ⟨x.val.image f, x.nonempty.image f, Finset.card_image_le.trans x.card_le⟩
    obtain ⟨γ₁, hγ₁⟩ := exists_lipschitzPath_finiteSubset_of_map hX x z f
      (by simp [z, FiniteSubset.toSet_def]) dist_nonneg fun a ha ↦ by
        rw [dist_comm]; exact hfbound a ha
    obtain ⟨γ₂', hγ₂'⟩ := exists_lipschitzPath_finiteSubset_of_map hX y z g
      (by simp [z, FiniteSubset.toSet_def, hfg]) dist_nonneg fun b hb ↦ by
        rw [dist_comm]; exact hgbound b hb
    let γ₂ : Path z y := γ₂'.symm
    have hL : 0 ≤ lam * dist x y := mul_nonneg (zero_le_one.trans hX.one_le) dist_nonneg
    have hγ₂ : LipschitzWith (lam * dist x y).toNNReal γ₂ :=
      LipschitzWith.of_dist_le' fun s t ↦ by
        have hd := hγ₂'.dist_le_mul (unitInterval.symm s) (unitInterval.symm t)
        have hsymm : dist (unitInterval.symm s) (unitInterval.symm t) = dist s t := by
          simp only [Subtype.dist_eq, Real.dist_eq, unitInterval.coe_symm_eq]
          rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = -((s : ℝ) - t) by ring, abs_neg]
        rwa [hsymm, Real.coe_toNNReal _ hL] at hd
    have htrans := γ₁.lipschitzWith_trans (γ₂ := γ₂) hγ₁ hγ₂; rw [max_self] at htrans
    refine ⟨(γ₁.trans γ₂ : C(I, FiniteSubset X n)), (γ₁.trans γ₂).source, (γ₁.trans γ₂).target,
      by linarith [hX.one_le], fun s t ↦ ?_⟩
    have hd := htrans.dist_le_mul s t
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hL, Subtype.dist_eq, Real.dist_eq]
      at hd
    change dist ((γ₁.trans γ₂) s) ((γ₁.trans γ₂) t) ≤
      2 * lam * dist ((γ₁.trans γ₂) 0) ((γ₁.trans γ₂) 1) * |(s : ℝ) - t|
    rw [(γ₁.trans γ₂).source, (γ₁.trans γ₂).target]; exact hd.trans_eq (by ring)
/-- If `X` is a geodesic metric space, then `FiniteSubset X n` is `2`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_two_finiteSubset {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (n : ℕ) :
    IsQuasiconvexSpaceWith 2 (FiniteSubset X n) := by
  simpa only [mul_one] using isQuasiconvexSpaceWith_two_mul_finiteSubset
    (isQuasiconvexSpaceWith_one_iff_isGeodesicSpace.mpr ‹_›) n
/-- For `3 ≤ n` and any nontrivial `lam`-quasiconvex metric space `X`,
`2 ≤ quasiconvexConst (FiniteSubset X n)`. -/
theorem two_le_quasiconvexConst_finiteSubset_of_isQuasiconvexSpaceWith {X : Type*} [MetricSpace X]
    [Nontrivial X] {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ quasiconvexConst (FiniteSubset X n) := by
  rw [le_quasiconvexConst_iff]; intro μ hfs
  have h2le : 2 ≤ μ := by
    by_contra hlt; push Not at hlt
    let θ : ℝ := (2 - μ) / 4; have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have hθ_half : θ < 1 / 2 := by dsimp [θ]; linarith [hfs.one_le]
    obtain ⟨p₀, p₁, hpne⟩ := exists_pair_ne X
    obtain ⟨η₀, hη₀0, hη₀1, hη₀⟩ := hX.exists_isQuasigeodesicPath p₀ p₁
    let p : Path p₀ p₁ := ⟨η₀, hη₀0, hη₀1⟩
    have hBV : BoundedVariationOn p univ := by
      have hvar := hη₀.eVariationOn_le 0 1
      rw [uIcc_of_le (zero_le_one : (0 : I) ≤ 1), ← unitInterval.univ_eq_Icc] at hvar
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar
    let γ : Path p₀ p₁ := p.constantSpeed hBV; let L : ℝ := (eVariationOn p univ).toReal
    have hL_pos : 0 < L := (dist_pos.mpr hpne).trans_le (p.dist_le_toReal_eVariationOn hBV)
    let δ : ℝ := θ / (5 * (n : ℝ)); have hNpos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
    have hδ_lt1 : δ < 1 := by
      dsimp [δ]; rw [div_lt_one hNpos]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlt_var : ENNReal.ofReal ((1 - δ) * L) < eVariationOn γ univ := by
      rw [p.eVariationOn_constantSpeed hBV, ← ENNReal.ofReal_toReal hBV,
        ENNReal.ofReal_lt_ofReal_iff hL_pos]; nlinarith [div_pos hθ_pos hNpos]
    obtain ⟨pVar, hpVar⟩ := lt_iSup_iff.mp hlt_var
    let k : ℕ := pVar.1; let f : ℕ → I := pVar.2.1; have hf_mono : Monotone f := pVar.2.2.1
    have hf_sum : (1 - δ) * L < ∑ i ∈ Finset.range k, dist (γ (f (i + 1))) (γ (f i)) := by
      have hsum_ed : ∑ i ∈ Finset.range k, edist (γ (f (i + 1))) (γ (f i)) =
          ENNReal.ofReal (∑ i ∈ Finset.range k, dist (γ (f (i + 1))) (γ (f i))) := by
        simp_rw [edist_dist]; rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
      rw [hsum_ed] at hpVar
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (by linarith) hL_pos.le)).mp hpVar
    have htel : ∑ i ∈ Finset.range k, (1 - δ) * L * ((f (i + 1) : ℝ) - f i) ≤ (1 - δ) * L := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ (f i : ℝ)) k]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith) hL_pos.le)
        (by linarith [(f k).2.2, (f 0).2.1])
    obtain ⟨i, -, hi_lt⟩ := Finset.exists_lt_of_sum_lt (htel.trans_lt hf_sum)
    let u : I := f i; let v : I := f (i + 1)
    have huv : (u : ℝ) < v := by
      rcases eq_or_lt_of_le (Subtype.coe_le_coe.mpr (hf_mono (Nat.le_succ i))) with heq | hlt'
      · have heqI : u = v := Subtype.ext heq
        change (1 - δ) * L * ((v : ℝ) - u) < dist (γ v) (γ u) at hi_lt
        rw [heqI, sub_self, mul_zero, dist_self] at hi_lt; exact absurd hi_lt (lt_irrefl 0)
      · exact hlt'
    let d : ℝ := L * ((v : ℝ) - u); have hd_pos : 0 < d := mul_pos hL_pos (sub_pos.mpr huv)
    let w : C(I, X) := ⟨γ ∘ Icc.convexComb u v, γ.continuous.comp (Icc.continuous_convexComb u v)⟩
    have hup : ∀ s t : I, dist (w s) (w t) ≤ d * |(s : ℝ) - t| := fun s t ↦ by
      have hcs : dist (γ (Icc.convexComb u v s)) (γ (Icc.convexComb u v t)) ≤
          L * |(Icc.convexComb u v s : ℝ) - Icc.convexComb u v t| := p.dist_constantSpeed_le hBV _ _
      rw [show (Icc.convexComb u v s : ℝ) - Icc.convexComb u v t = ((v : ℝ) - u) * ((s : ℝ) - t)
        by simp only [Icc.coe_convexComb]; ring, abs_mul, abs_of_pos (sub_pos.mpr huv)] at hcs
      simpa only [w, ContinuousMap.coe_mk, Function.comp_apply, d, mul_assoc] using hcs
    have hlo_ord : ∀ {s t : I}, s ≤ t → (|(s : ℝ) - t| - δ) * d ≤ dist (w s) (w t) := by
      intro s t hst; have htri := dist_triangle4 (γ u) (w s) (w t) (γ v)
      have hus := hup 0 s; have htv := hup t 1
      have hw0 : w 0 = γ u := by simp [w]
      have hw1 : w 1 = γ v := by simp [w]
      rw [hw0, Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg s.2.1, mul_comm d] at hus
      rw [hw1, Icc.coe_one, abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub, mul_comm d] at htv
      have hduv : (1 - δ) * d < dist (γ u) (γ v) := by
        change (1 - δ) * L * ((v : ℝ) - u) < dist (γ v) (γ u) at hi_lt
        rw [dist_comm] at hi_lt; simpa only [d, mul_assoc] using hi_lt
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]; linarith
    have hlo : ∀ s t : I, (|(s : ℝ) - t| - θ / (5 * (n : ℝ))) * d ≤ dist (w s) (w t) := fun s t ↦
      (le_total s t).elim hlo_ord fun hts ↦ by rw [dist_comm, abs_sub_comm]; exact hlo_ord hts
    obtain ⟨x, y, -, heps_pos, hxy, -, -, -, hforbid⟩ :=
      finiteSubset_grid_pair_bound (X := X) hn hd_pos hup hlo
    obtain ⟨η, hη0, hη1, hη⟩ := hfs.exists_isQuasigeodesicPath x y
    obtain ⟨hx_le, hy_le⟩ := half_dist_quasigeodesic_bounds hη0 hη1 hη
    have hμ_lt : μ / 2 < 1 - θ / 2 := by dsimp [θ]; linarith
    have hmu : 0 ≤ μ / 2 := by linarith [hfs.one_le]
    exact hforbid (η ⟨1 / 2, by norm_num, by norm_num⟩)
      ((hx_le.trans (mul_le_mul_of_nonneg_left hxy hmu)).trans_lt
        (mul_lt_mul_of_pos_right hμ_lt heps_pos))
      ((hy_le.trans (mul_le_mul_of_nonneg_left hxy hmu)).trans_lt
        (mul_lt_mul_of_pos_right hμ_lt heps_pos))
  simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using ENNReal.ofReal_le_ofReal h2le
/-- For `3 ≤ n` and any nontrivial geodesic metric space `X`,
`quasiconvexConst (FiniteSubset X n) = 2`. -/
theorem quasiconvexConst_finiteSubset_eq_two {X : Type*} [MetricSpace X] [Nontrivial X]
    [TauCeti.IsGeodesicSpace X] {n : ℕ} (hn : 3 ≤ n) :
    quasiconvexConst (FiniteSubset X n) = 2 := by
  refine le_antisymm ?_ (two_le_quasiconvexConst_finiteSubset hn)
  have h2 := isQuasiconvexSpaceWith_two_finiteSubset (X := X) n
  simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using
    quasiconvexConst_le_of_isQuasiconvexSpaceWith (FiniteSubset X n) (h := h2)
/-- If `X` is `lam`-quasiconvex, then `FiniteSubset X 1` is `lam`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_finiteSubset_one {X : Type*} [MetricSpace X] {lam : ℝ}
    (hX : IsQuasiconvexSpaceWith lam X) : IsQuasiconvexSpaceWith lam (FiniteSubset X 1) :=
  hX.of_isometryEquiv finiteSubsetIsometryEquivOne.symm
/-- If `X` is `lam`-quasiconvex, then `FiniteSubset X 2` is `lam`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_finiteSubset_two {X : Type*} [MetricSpace X] {lam : ℝ}
    (hX : IsQuasiconvexSpaceWith lam X) : IsQuasiconvexSpaceWith lam (FiniteSubset X 2) where
  one_le := hX.one_le
  exists_isQuasigeodesicPath x y := by
    obtain ⟨γ, h0, h1, hq⟩ :=
      exists_isQuasigeodesicPath_finiteSubset_of_two_mul_sub_two (m := 2) hX le_rfl (by decide) x y
    exact ⟨γ, by simpa using h0, by simpa using h1, hq⟩
/-- For any metric space `X` and `1 ≤ n`,
`quasiconvexConst X ≤ quasiconvexConst (FiniteSubset X n)`. -/
theorem quasiconvexConst_le_finiteSubset {X : Type*} [MetricSpace X] {n : ℕ} (hn : 1 ≤ n) :
    quasiconvexConst X ≤ quasiconvexConst (FiniteSubset X n) :=
  le_quasiconvexConst_iff.mpr fun _ hfs ↦ quasiconvexConst_le_of_isQuasiconvexSpaceWith X
    (h := isQuasiconvexSpaceWith_of_finiteSubset hn hfs)
/-- For any metric space `X`, `quasiconvexConst (FiniteSubset X 1) = quasiconvexConst X`. -/
theorem quasiconvexConst_finiteSubset_one {X : Type*} [MetricSpace X] :
    quasiconvexConst (FiniteSubset X 1) = quasiconvexConst X :=
  Metric.IsometryEquiv.quasiconvexConst_eq finiteSubsetIsometryEquivOne
/-- For any metric space `X`, `quasiconvexConst (FiniteSubset X 2) = quasiconvexConst X`. -/
theorem quasiconvexConst_finiteSubset_two {X : Type*} [MetricSpace X] :
    quasiconvexConst (FiniteSubset X 2) = quasiconvexConst X :=
  le_antisymm (le_quasiconvexConst_iff.mpr fun _ hX ↦
    quasiconvexConst_le_of_isQuasiconvexSpaceWith (FiniteSubset X 2)
      (h := isQuasiconvexSpaceWith_finiteSubset_two hX))
    (quasiconvexConst_le_finiteSubset (by decide : 1 ≤ 2))
/-- Sharp bounds on `quasiconvexConst (FiniteSubset X n)` (`3 ≤ n`) for a nontrivial
`lam`-quasiconvex metric space `X`. -/
theorem quasiconvexConst_finiteSubset_bounds {X : Type*} [MetricSpace X] [Nontrivial X]
    {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) {n : ℕ} (hn : 3 ≤ n) :
    max 2 (quasiconvexConst X) ≤ quasiconvexConst (FiniteSubset X n) ∧
      quasiconvexConst (FiniteSubset X n) ≤ ENNReal.ofReal (2 * lam) :=
  ⟨max_le (two_le_quasiconvexConst_finiteSubset_of_isQuasiconvexSpaceWith hX hn)
    (quasiconvexConst_le_finiteSubset (by omega : 1 ≤ n)),
   quasiconvexConst_le_of_isQuasiconvexSpaceWith (FiniteSubset X n)
     (h := isQuasiconvexSpaceWith_two_mul_finiteSubset hX n)⟩
/-- Specialization of `quasiconvexConst_finiteSubset_bounds` when
`quasiconvexConst X = ENNReal.ofReal lam`. -/
theorem quasiconvexConst_finiteSubset_bounds_of_eq {X : Type*} [MetricSpace X] [Nontrivial X]
    {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) (hmin : quasiconvexConst X = ENNReal.ofReal lam)
    {n : ℕ} (hn : 3 ≤ n) :
    max 2 (ENNReal.ofReal lam) ≤ quasiconvexConst (FiniteSubset X n) ∧
      quasiconvexConst (FiniteSubset X n) ≤ ENNReal.ofReal (2 * lam) :=
  hmin ▸ quasiconvexConst_finiteSubset_bounds hX hn
end QuasiconvexityConstants
end Papers.arxiv_2308_07725
