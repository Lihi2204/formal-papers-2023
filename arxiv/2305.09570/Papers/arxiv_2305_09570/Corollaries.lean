module

/- Source paper attribution (adapted work):
   Adapted from: Talat Nazir and Sergei Silvestrov, "Common end points of multivalued mappings
   in ordered metric spaces", arXiv:2305.09570 (v1), https://arxiv.org/abs/2305.09570v1.
   Copyright (c) 2023 Talat Nazir and Sergei Silvestrov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_09570.DistContraction
public import Papers.arxiv_2305_09570.SquareDomain

/-!
# Rational Contraction Corollaries and Non-Degenerate Witnesses

Section 2 rational contraction corollaries (`\label{CorollaryNazSe:4}`–`\label{CorollaryNazSe:6}`)
and non-degenerate joint-hypothesis witnesses for `\label{CorollaryNazSe:1}`–
`\label{CorollaryNazSe:6}` in `main.tex` (`arXiv:2305.09570v1`,
lines 700–819) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rational contractions for two correspondences**:
   `exists_commonEndPt_of_rat_dist_contraction`, `existsUnique_commonEndPt_of_rat_dist_contraction`
   via `isAlteringDistance_id` and $\varphi(t) = t^2 / (t + 1)$.
2. **Rational contractions for a single correspondence**:
   `exists_endPt_of_rat_dist_contraction`, `existsUnique_endPt_of_rat_dist_contraction`.
3. **Common fixed points for dominated self-maps**:
   `subsetSupDist_pair_fg_le`, `exists_commonFixedPt_of_rat_max_contraction`, and
   `existsUnique_commonFixedPt_of_rat_max_contraction` via $T(x) = \{f(x), g(x)\}$.
4. **Non-degenerate joint-hypothesis witnesses (`\label{CorollaryNazSe:1}`–
   `\label{CorollaryNazSe:6}`)**: `witness_corollary1_existsUnique` through
   `witness_corollary6_existsUnique` on `UnitQuarterSquare` and $[0, 1] \subset \mathbb{R}$
   (with `unitIntervalHalf`, `unitIntervalHalf_zero_ne_one`, and
   `isDominatedMap_unitIntervalHalf`).

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2305_09570

/-! ### Rational Contractions -/

section RatDistContraction

private noncomputable def ratPhi (t : ℝ≥0) : ℝ≥0 :=
  t ^ 2 / (t + 1)

private lemma continuous_ratPhi : Continuous ratPhi := by
  have hfun : ratPhi = fun t : ℝ≥0 ↦ Real.toNNReal ((t : ℝ) ^ 2 / ((t : ℝ) + 1)) := by
    ext t
    rw [ratPhi, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (add_nonneg (NNReal.coe_nonneg t) zero_le_one))]
  rw [hfun]
  exact continuous_real_toNNReal.comp
    ((NNReal.continuous_coe.pow 2).div (NNReal.continuous_coe.add continuous_const)
      fun t ↦ (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg t) zero_lt_one).ne')

private lemma ratPhi_eq_zero_iff (t : ℝ≥0) : ratPhi t = 0 ↔ t = 0 := by
  dsimp only [ratPhi]
  have hpos : t + 1 ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hpos, sq_eq_zero_iff]

private lemma sub_ratPhi_eq (t : ℝ≥0) : (t : ℝ) - (ratPhi t : ℝ) = (t : ℝ) / ((t : ℝ) + 1) := by
  have hpos : (t : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [ratPhi]
  push_cast
  field_simp [hpos]
  ring

/-- **Corollary (`\label{CorollaryNazSe:4}`, existence)**: On a complete ordered $L_\downarrow$
metric space $X$, two partially dominated mappings $S, T : X \to B(X)$ satisfying
$\delta(Sx, Ty) \le \frac{d(x, y)}{d(x, y) + 1}$ on comparable pairs admit a common end point
$u \in X$ ($Su = Tu = \{u\}$). -/
theorem exists_commonEndPt_of_rat_dist_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    [Metric.IsOrderedLDownMetricSpace X]
    {S T : X → Set X}
    (hS : Metric.IsBoundedNonemptyValued S)
    (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S)
    (hT_dom : IsPartiallyDominated T)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (S x) (T y) ≤ dist x y / (dist x y + 1)) :
    ∃ u : X, IsCommonEndPt S T u :=
  exists_commonEndPt_of_dist_weakContraction hS hT hS_dom hT_dom
    isAlteringDistance_id continuous_ratPhi.lowerSemicontinuous ratPhi_eq_zero_iff
    fun x y hxy ↦ by
      change Metric.subsetSupDist (S x) (T y) ≤ (nndist x y : ℝ) - (ratPhi (nndist x y) : ℝ)
      rw [sub_ratPhi_eq, coe_nndist]
      exact hcontr hxy

/-- **Corollary (`\label{CorollaryNazSe:4}`, uniqueness)**: Under the hypotheses of
`exists_commonEndPt_of_rat_dist_contraction`, if any two common end points of $S$ and $T$ are
comparable, then $S$ and $T$ admit a unique common end point. -/
theorem existsUnique_commonEndPt_of_rat_dist_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    [Metric.IsOrderedLDownMetricSpace X]
    {S T : X → Set X}
    (hS : Metric.IsBoundedNonemptyValued S)
    (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S)
    (hT_dom : IsPartiallyDominated T)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (S x) (T y) ≤ dist x y / (dist x y + 1))
    (hcomp : ∀ ⦃u v : X⦄, IsCommonEndPt S T u → IsCommonEndPt S T v → IsComparablePair u v) :
    ∃! u : X, IsCommonEndPt S T u :=
  existsUnique_commonEndPt_of_dist_weakContraction hS hT hS_dom hT_dom
    isAlteringDistance_id continuous_ratPhi.lowerSemicontinuous ratPhi_eq_zero_iff
    (fun x y hxy ↦ by
      change Metric.subsetSupDist (S x) (T y) ≤ (nndist x y : ℝ) - (ratPhi (nndist x y) : ℝ)
      rw [sub_ratPhi_eq, coe_nndist]
      exact hcontr hxy)
    hcomp

/-- **Corollary (`\label{CorollaryNazSe:5}`, existence)**: On a complete ordered $L_\downarrow$
metric space $X$, a partially dominated mapping $T : X \to B(X)$ satisfying
$\delta(Tx, Ty) \le \frac{d(x, y)}{d(x, y) + 1}$ on comparable pairs admits an end point $u \in X$
($Tu = \{u\}$). -/
theorem exists_endPt_of_rat_dist_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    [Metric.IsOrderedLDownMetricSpace X]
    {T : X → Set X}
    (hT : Metric.IsBoundedNonemptyValued T)
    (hT_dom : IsPartiallyDominated T)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (T x) (T y) ≤ dist x y / (dist x y + 1)) :
    ∃ u : X, IsMultivaluedEndPt T u := by
  obtain ⟨u, hu⟩ := exists_commonEndPt_of_rat_dist_contraction hT hT hT_dom hT_dom hcontr
  exact ⟨u, hu.left⟩

/-- **Corollary (`\label{CorollaryNazSe:5}`, uniqueness)**: Under the hypotheses of
`exists_endPt_of_rat_dist_contraction`, if any two end points of $T$ are comparable, then $T$
admits a unique end point. -/
theorem existsUnique_endPt_of_rat_dist_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    [Metric.IsOrderedLDownMetricSpace X]
    {T : X → Set X}
    (hT : Metric.IsBoundedNonemptyValued T)
    (hT_dom : IsPartiallyDominated T)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (T x) (T y) ≤ dist x y / (dist x y + 1))
    (hcomp : ∀ ⦃u v : X⦄, IsMultivaluedEndPt T u → IsMultivaluedEndPt T v → IsComparablePair u v) :
    ∃! u : X, IsMultivaluedEndPt T u := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_commonEndPt_of_rat_dist_contraction
    hT hT hT_dom hT_dom hcontr (fun _ _ hu' hv' ↦ hcomp hu'.left hv'.left)
  exact ⟨u, hu.left, fun v hv ↦ hu_uniq v (isCommonEndPt_iff_isMultivaluedEndPt.mpr ⟨hv, hv⟩)⟩

end RatDistContraction

/-! ### Common Fixed Points of Single-Valued Dominated Self-Maps -/

section DominatedSelfMaps

/-- Pair-correspondence bound for `\label{CorollaryNazSe:6}`: if $f, g : X \to X$ satisfy
$\max\{d(fx, gx), d(fx, gy), d(fy, gx), d(fy, gy)\} \le \frac{d(x, y)}{d(x, y) + 1}$ on comparable
pairs of a preordered metric space, then $T(x) = \{f(x), g(x)\}$ satisfies
$\delta(Tx, Ty) \le \frac{d(x, y)}{d(x, y) + 1}$ on comparable pairs. -/
theorem subsetSupDist_pair_fg_le
    {X : Type*} [MetricSpace X] [Preorder X] {f g : X → X}
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      max (max (dist (f x) (g x)) (dist (f x) (g y)))
        (max (dist (f y) (g x)) (dist (f y) (g y))) ≤ dist x y / (dist x y + 1))
    {x y : X} (hxy : IsComparablePair x y) :
    Metric.subsetSupDist ({f x, g x} : Set X) ({f y, g y} : Set X) ≤
      dist x y / (dist x y + 1) := by
  have hfg : ∀ z : X, f z = g z := by
    intro z
    have hz := hcontr (isComparablePair_self z)
    rw [dist_self, zero_div] at hz
    have hd : dist (f z) (g z) ≤ 0 := (le_max_of_le_left (le_max_left _ _)).trans hz
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  rw [subsetSupDist_pair_pair, hfg x, hfg y, max_self, max_self]
  calc dist (g x) (g y)
      = dist (f x) (g y) := by rw [hfg x]
    _ ≤ max (max (dist (f x) (g x)) (dist (f x) (g y)))
          (max (dist (f y) (g x)) (dist (f y) (g y))) := le_max_of_le_left (le_max_right _ _)
    _ ≤ dist x y / (dist x y + 1) := hcontr hxy

/-- **Corollary (`\label{CorollaryNazSe:6}`, existence)**: On a complete ordered $L_\downarrow$
metric space $X$, dominated self-maps $f, g : X \to X$ satisfying
$\max\{d(fx, gx), d(fx, gy), d(fy, gx), d(fy, gy)\} \le \frac{d(x, y)}{d(x, y) + 1}$ on comparable
pairs admit a common fixed point $u \in X$ ($f(u) = u$ and $g(u) = u$). -/
theorem exists_commonFixedPt_of_rat_max_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    [Metric.IsOrderedLDownMetricSpace X]
    {f g : X → X}
    (hf : IsDominatedMap f)
    (hg : IsDominatedMap g)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      max (max (dist (f x) (g x)) (dist (f x) (g y)))
        (max (dist (f y) (g x)) (dist (f y) (g y))) ≤ dist x y / (dist x y + 1)) :
    ∃ u : X, f u = u ∧ g u = u := by
  let T : X → Set X := fun x ↦ ({f x, g x} : Set X)
  obtain ⟨u, hu⟩ := exists_endPt_of_rat_dist_contraction
    (isBoundedNonemptyValued_pair f g) hf.isPartiallyDominated_pair
    (fun x y hxy ↦ subsetSupDist_pair_fg_le hcontr hxy)
  obtain ⟨hfu, hgu⟩ := isMultivaluedEndPt_pair_iff.mp hu
  exact ⟨u, hfu, le_antisymm (isDominatedMap_iff.mp hg u) hgu.ge⟩

/-- **Corollary (`\label{CorollaryNazSe:6}`, uniqueness)**: Under the hypotheses of
`exists_commonFixedPt_of_rat_max_contraction`, if any two common fixed points of $f$ and $g$ are
comparable, then $f$ and $g$ admit a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_rat_max_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    [Metric.IsOrderedLDownMetricSpace X]
    {f g : X → X}
    (hf : IsDominatedMap f)
    (hg : IsDominatedMap g)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      max (max (dist (f x) (g x)) (dist (f x) (g y)))
        (max (dist (f y) (g x)) (dist (f y) (g y))) ≤ dist x y / (dist x y + 1))
    (hcomp : ∀ ⦃u v : X⦄, f u = u ∧ g u = u → f v = v ∧ g v = v → IsComparablePair u v) :
    ∃! u : X, f u = u ∧ g u = u := by
  let T : X → Set X := fun x ↦ ({f x, g x} : Set X)
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_endPt_of_rat_dist_contraction
    (isBoundedNonemptyValued_pair f g) hf.isPartiallyDominated_pair
    (fun x y hxy ↦ subsetSupDist_pair_fg_le hcontr hxy)
    (fun _ _ hu' hv' ↦ hcomp (isMultivaluedEndPt_pair_iff.mp hu')
      (isMultivaluedEndPt_pair_iff.mp hv'))
  obtain ⟨hfu, hgu⟩ := isMultivaluedEndPt_pair_iff.mp hu
  exact ⟨u, ⟨hfu, le_antisymm (isDominatedMap_iff.mp hg u) hgu.ge⟩,
    fun v hv ↦ hu_uniq v (isMultivaluedEndPt_pair_iff.mpr hv)⟩

end DominatedSelfMaps

/-! ### Non-Degenerate Joint-Hypothesis Witnesses (Corollaries 1–6) -/

section Witnesses

private lemma eq_squareOrigin_of_mem_squareExampleS {u : UnitQuarterSquare}
    (hu : IsMultivaluedEndPt squareExampleS u) : u = squareOrigin := by
  have hmem : squareOrigin ∈ ({u} : Set UnitQuarterSquare) :=
    (isMultivaluedEndPt_iff.mp hu) ▸ squareOrigin_mem_squareExampleS u
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- Non-degenerate joint-hypothesis witness for `\label{CorollaryNazSe:1}` on `UnitQuarterSquare`
with distinct correspondences `squareExampleS ≠ squareExampleT`, $k = 1$, $\psi = \mathrm{id}$, and
$\varphi(t) = \frac{3}{4} t$. -/
theorem witness_corollary1_existsUnique :
    ∃! u : UnitQuarterSquare, IsCommonEndPt squareExampleS squareExampleT u := by
  let φ : ℝ≥0 → ℝ≥0 := fun t ↦ (3 / 4 : ℝ≥0) * t
  have hSkT : IsGenWeakContraction (multivaluedIter squareExampleS 1)
      (multivaluedIter squareExampleT 1) id φ := by
    rw [multivaluedIter_one, multivaluedIter_one]
    refine isGenWeakContraction_iff.mpr
      ⟨isBoundedNonemptyValued_squareExampleS, isBoundedNonemptyValued_squareExampleT,
        fun x y hxy ↦ ?_⟩
    change Metric.subsetSupDist (squareExampleS x) (squareExampleT y) ≤
      (genContractionMax squareExampleS squareExampleT x y : ℝ) -
        ((3 / 4 : ℝ≥0) * genContractionMax squareExampleS squareExampleT x y : ℝ≥0)
    push_cast
    linarith [subsetSupDist_squareExample_le hxy]
  have hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0) := by
    intro t ht
    have heq : t = fun n ↦ (4 / 3 : ℝ≥0) * (φ ∘ t) n := by
      ext n
      simp only [φ, Function.comp_apply, ← mul_assoc]
      norm_num
    rw [heq]
    simpa only [mul_zero] using ht.const_mul (4 / 3 : ℝ≥0)
  refine existsUnique_commonEndPt_of_multivaluedIter (k := 1) le_rfl
    isPartiallyDominated_squareExampleS isPartiallyDominated_squareExampleT hSkT
    (mem_upsilon_iff_monotone_and_continuous.mpr ⟨monotone_id, continuous_id⟩) hφ
    fun u v hu hv ↦ ?_
  rw [multivaluedIter_one, multivaluedIter_one] at hu hv
  rw [eq_squareOrigin_of_mem_squareExampleS hu.left, eq_squareOrigin_of_mem_squareExampleS hv.left]
  exact isComparablePair_self squareOrigin

/-- Non-degenerate joint-hypothesis witness for `\label{CorollaryNazSe:2}` on `UnitQuarterSquare`
with distinct correspondences `squareExampleS ≠ squareExampleT` and contraction constant
$\lambda = 1 / 4 \in [0, 1)$. -/
theorem witness_corollary2_existsUnique :
    ∃! u : UnitQuarterSquare, IsCommonEndPt squareExampleS squareExampleT u := by
  refine existsUnique_commonEndPt_of_linear_genContractionMax (r := 1 / 4)
    isBoundedNonemptyValued_squareExampleS isBoundedNonemptyValued_squareExampleT
    isPartiallyDominated_squareExampleS isPartiallyDominated_squareExampleT
    ⟨by norm_num, by norm_num⟩ (fun _ _ hxy ↦ subsetSupDist_squareExample_le hxy)
    fun u v hu hv ↦ ?_
  rw [eq_squareOrigin_of_mem_squareExampleS hu.left, eq_squareOrigin_of_mem_squareExampleS hv.left]
  exact isComparablePair_self squareOrigin

/-- The non-constant dominated contraction $f(x) = x / 2$ on $[0, 1] \subset \mathbb{R}$. -/
@[expose]
noncomputable def unitIntervalHalf (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Definitional unfolding of `unitIntervalHalf`. -/
lemma unitIntervalHalf_def :
    unitIntervalHalf = fun x : Set.Icc (0 : ℝ) 1 ↦
      (⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ : Set.Icc (0 : ℝ) 1) := rfl

/-- Pointwise evaluation of `unitIntervalHalf` in $\mathbb{R}$. -/
@[simp]
lemma coe_unitIntervalHalf (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalHalf x : ℝ) = (x : ℝ) / 2 := rfl

/-- Non-constancy of `unitIntervalHalf`: $f(0) \ne f(1)$. -/
theorem unitIntervalHalf_zero_ne_one :
    unitIntervalHalf ⟨0, by norm_num⟩ ≠ unitIntervalHalf ⟨1, by norm_num⟩ := by
  intro h
  have hval : (unitIntervalHalf ⟨0, by norm_num⟩ : ℝ) =
      (unitIntervalHalf ⟨1, by norm_num⟩ : ℝ) := congrArg Subtype.val h
  simp only [coe_unitIntervalHalf] at hval
  norm_num at hval

/-- `unitIntervalHalf` is a dominated self-map on $[0, 1]$. -/
theorem isDominatedMap_unitIntervalHalf : IsDominatedMap unitIntervalHalf := by
  refine isDominatedMap_iff.mpr fun x ↦ ?_
  change (unitIntervalHalf x : ℝ) ≤ (x : ℝ)
  rw [coe_unitIntervalHalf]
  linarith [x.2.1]

private lemma dist_unitIntervalHalf_le_rat (x y : Set.Icc (0 : ℝ) 1) :
    dist (unitIntervalHalf x) (unitIntervalHalf y) ≤ dist x y / (dist x y + 1) := by
  have hdist : dist (unitIntervalHalf x) (unitIntervalHalf y) = dist x y / 2 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_unitIntervalHalf,
      coe_unitIntervalHalf, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hle1 : dist x y ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have hd0 : 0 ≤ dist x y := dist_nonneg
  rw [hdist, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- Non-degenerate joint-hypothesis witness for `\label{CorollaryNazSe:3}` on $[0, 1] \subset
\mathbb{R}$ with $S(x) = T(x) = \{x / 2\}$, $\psi = \mathrm{id}$, and
$\varphi(t) = t^2 / (t + 1)$. -/
theorem witness_corollary3_existsUnique :
    ∃! u : Set.Icc (0 : ℝ) 1,
      IsCommonEndPt
        (fun x : Set.Icc (0 : ℝ) 1 ↦ ({unitIntervalHalf x} : Set (Set.Icc (0 : ℝ) 1)))
        (fun x : Set.Icc (0 : ℝ) 1 ↦ ({unitIntervalHalf x} : Set (Set.Icc (0 : ℝ) 1))) u := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have := Metric.IsOrderedLDownMetricSpace.of_orderClosedTopology (Set.Icc (0 : ℝ) 1)
  refine existsUnique_commonEndPt_of_dist_weakContraction
    (Metric.isBoundedNonemptyValued_singleton unitIntervalHalf)
    (Metric.isBoundedNonemptyValued_singleton unitIntervalHalf)
    isDominatedMap_unitIntervalHalf.isPartiallyDominated_singleton
    isDominatedMap_unitIntervalHalf.isPartiallyDominated_singleton
    isAlteringDistance_id continuous_ratPhi.lowerSemicontinuous ratPhi_eq_zero_iff
    (fun x y _ ↦ by
      change Metric.subsetSupDist {unitIntervalHalf x} {unitIntervalHalf y} ≤
        (nndist x y : ℝ) - (ratPhi (nndist x y) : ℝ)
      rw [Metric.subsetSupDist_singleton_singleton, sub_ratPhi_eq, coe_nndist]
      exact dist_unitIntervalHalf_le_rat x y)
    (fun u v _ _ ↦ (le_total u v).elim isComparablePair_of_le isComparablePair_of_ge)

/-- Non-degenerate joint-hypothesis witness for `\label{CorollaryNazSe:4}` on $[0, 1] \subset
\mathbb{R}$ with $S(x) = T(x) = \{x / 2\}$. -/
theorem witness_corollary4_existsUnique :
    ∃! u : Set.Icc (0 : ℝ) 1,
      IsCommonEndPt
        (fun x : Set.Icc (0 : ℝ) 1 ↦ ({unitIntervalHalf x} : Set (Set.Icc (0 : ℝ) 1)))
        (fun x : Set.Icc (0 : ℝ) 1 ↦ ({unitIntervalHalf x} : Set (Set.Icc (0 : ℝ) 1))) u := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have := Metric.IsOrderedLDownMetricSpace.of_orderClosedTopology (Set.Icc (0 : ℝ) 1)
  refine existsUnique_commonEndPt_of_rat_dist_contraction
    (Metric.isBoundedNonemptyValued_singleton unitIntervalHalf)
    (Metric.isBoundedNonemptyValued_singleton unitIntervalHalf)
    isDominatedMap_unitIntervalHalf.isPartiallyDominated_singleton
    isDominatedMap_unitIntervalHalf.isPartiallyDominated_singleton
    (fun x y _ ↦ by
      rw [Metric.subsetSupDist_singleton_singleton]
      exact dist_unitIntervalHalf_le_rat x y)
    (fun u v _ _ ↦ (le_total u v).elim isComparablePair_of_le isComparablePair_of_ge)

/-- Non-degenerate joint-hypothesis witness for `\label{CorollaryNazSe:5}` on $[0, 1] \subset
\mathbb{R}$ with $T(x) = \{x / 2\}$. -/
theorem witness_corollary5_existsUnique :
    ∃! u : Set.Icc (0 : ℝ) 1,
      IsMultivaluedEndPt
        (fun x : Set.Icc (0 : ℝ) 1 ↦ ({unitIntervalHalf x} : Set (Set.Icc (0 : ℝ) 1))) u := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have := Metric.IsOrderedLDownMetricSpace.of_orderClosedTopology (Set.Icc (0 : ℝ) 1)
  refine existsUnique_endPt_of_rat_dist_contraction
    (Metric.isBoundedNonemptyValued_singleton unitIntervalHalf)
    isDominatedMap_unitIntervalHalf.isPartiallyDominated_singleton
    (fun x y _ ↦ by
      rw [Metric.subsetSupDist_singleton_singleton]
      exact dist_unitIntervalHalf_le_rat x y)
    (fun u v _ _ ↦ (le_total u v).elim isComparablePair_of_le isComparablePair_of_ge)

/-- Non-degenerate joint-hypothesis witness for `\label{CorollaryNazSe:6}` on $[0, 1] \subset
\mathbb{R}$ with $f(x) = g(x) = x / 2$. -/
theorem witness_corollary6_existsUnique :
    ∃! u : Set.Icc (0 : ℝ) 1, unitIntervalHalf u = u ∧ unitIntervalHalf u = u := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have := Metric.IsOrderedLDownMetricSpace.of_orderClosedTopology (Set.Icc (0 : ℝ) 1)
  refine existsUnique_commonFixedPt_of_rat_max_contraction
    isDominatedMap_unitIntervalHalf isDominatedMap_unitIntervalHalf
    (fun x y _ ↦ ?_)
    (fun u v _ _ ↦ (le_total u v).elim isComparablePair_of_le isComparablePair_of_ge)
  rw [dist_self, dist_self, dist_comm (unitIntervalHalf y) (unitIntervalHalf x),
    max_eq_right dist_nonneg, max_eq_left dist_nonneg, max_self]
  exact dist_unitIntervalHalf_le_rat x y

end Witnesses

end Papers.arxiv_2305_09570
