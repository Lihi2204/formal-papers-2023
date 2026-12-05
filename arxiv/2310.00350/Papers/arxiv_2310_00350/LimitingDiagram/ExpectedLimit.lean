module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.LimitingDiagram.BettiLimits
public import Papers.arxiv_2310_00350.LimitingDiagram.DiagramMeasure

import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Expected Vague Limit of $k$-Cluster Persistence Diagram Measures

Proves the deterministic (expected) half of Theorem 6.5 (`thm:limit_pd`, `main.tex:542–551`): for
every stationary point process $\mathcal{P}$ in $\mathbb{R}^d$ with finite intensity (in particular
with all finite moments) and every $k \in \mathbb{N}$, the rescaled expected diagram measures
$L^{-d} \mathbb{E}[\xi^{(k)}(\mathcal{P} \cap Q_L)]$ converge vaguely in
`LocallyFiniteMeasure PersistenceHalfPlane` as $L \to \infty$ to a canonical deterministic measure
`limitingKClusterDiagramMeasure P k`.

The proof also provides a reusable vague-convergence sandwiching criterion on
`PersistenceHalfPlane` (`exists_tendsto_of_eventually_mass_le_of_tendsto_rects` and
`tendsto_of_eventually_mass_le_of_tendsto_rects_eq`), showing that eventual total-mass boundedness,
vanishing mass on negative birth coordinates, and convergence on rational off-diagonal half-open
rectangles uniquely determine the vague limit.

## Main declarations

- `Papers.arxiv_2310_00350.hpIocRect`, `Papers.arxiv_2310_00350.hpIicIocRect`,
  `Papers.arxiv_2310_00350.hpIccRect`, `Papers.arxiv_2310_00350.hpIooRect`:
  off-diagonal rectangles in `PersistenceHalfPlane`.
- `Papers.arxiv_2310_00350.exists_tendsto_of_eventually_mass_le_of_tendsto_rects`,
  `Papers.arxiv_2310_00350.tendsto_of_eventually_mass_le_of_tendsto_rects_eq`:
  vague compactness and unique-limit criterion via rational off-diagonal rectangles.
- `Papers.arxiv_2310_00350.limitingKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.tendsto_expectedKClusterDiagramMeasure`,
  `Papers.arxiv_2310_00350.tendsto_expectedKClusterDiagramMeasure_of_hasAllFiniteMoments`:
  canonical limiting persistence diagram measure $\mu_k$ and expected vague convergence.

## Source correspondence

- `main.tex` Section 6.2 (lines 542–551), Theorem 6.5 (`thm:limit_pd`), expected vague limit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Pointwise Topology

/-! ### 1. Off-Diagonal Rectangles in `PersistenceHalfPlane` -/

section HalfPlaneRectangles

/-- Half-open rectangle `(a, b] × (c, e]` inside `PersistenceHalfPlane`. -/
def hpIocRect (a b c e : ℝ) : Set PersistenceHalfPlane :=
  {p : PersistenceHalfPlane | a < p.1.1 ∧ p.1.1 ≤ b ∧ c < p.1.2 ∧ p.1.2 ≤ e}

/-- Left-unbounded half-open rectangle `(-∞, b] × (c, e]` inside `PersistenceHalfPlane`. -/
def hpIicIocRect (b c e : ℝ) : Set PersistenceHalfPlane :=
  {p : PersistenceHalfPlane | p.1.1 ≤ b ∧ c < p.1.2 ∧ p.1.2 ≤ e}

/-- Closed rectangle `[a, b] × [c, e]` inside `PersistenceHalfPlane`. -/
def hpIccRect (a b c e : ℝ) : Set PersistenceHalfPlane :=
  {p : PersistenceHalfPlane | a ≤ p.1.1 ∧ p.1.1 ≤ b ∧ c ≤ p.1.2 ∧ p.1.2 ≤ e}

/-- Open rectangle `(a, b) × (c, e)` inside `PersistenceHalfPlane`. -/
def hpIooRect (a b c e : ℝ) : Set PersistenceHalfPlane :=
  {p : PersistenceHalfPlane | a < p.1.1 ∧ p.1.1 < b ∧ c < p.1.2 ∧ p.1.2 < e}

/-- Membership in `hpIocRect`. -/
@[simp, grind =]
theorem mem_hpIocRect {a b c e : ℝ} {p : PersistenceHalfPlane} :
    p ∈ hpIocRect a b c e ↔ a < p.1.1 ∧ p.1.1 ≤ b ∧ c < p.1.2 ∧ p.1.2 ≤ e := by
  rfl

/-- Membership in `hpIicIocRect`. -/
@[simp, grind =]
theorem mem_hpIicIocRect {b c e : ℝ} {p : PersistenceHalfPlane} :
    p ∈ hpIicIocRect b c e ↔ p.1.1 ≤ b ∧ c < p.1.2 ∧ p.1.2 ≤ e := by
  rfl

/-- Membership in `hpIccRect`. -/
@[simp, grind =]
theorem mem_hpIccRect {a b c e : ℝ} {p : PersistenceHalfPlane} :
    p ∈ hpIccRect a b c e ↔ a ≤ p.1.1 ∧ p.1.1 ≤ b ∧ c ≤ p.1.2 ∧ p.1.2 ≤ e := by
  rfl

/-- Membership in `hpIooRect`. -/
@[simp, grind =]
theorem mem_hpIooRect {a b c e : ℝ} {p : PersistenceHalfPlane} :
    p ∈ hpIooRect a b c e ↔ a < p.1.1 ∧ p.1.1 < b ∧ c < p.1.2 ∧ p.1.2 < e := by
  rfl

/-- `hpIocRect a b c e` is Borel measurable. -/
theorem measurableSet_hpIocRect (a b c e : ℝ) : MeasurableSet (hpIocRect a b c e) := by
  have hf1 : Measurable fun p : PersistenceHalfPlane ↦ p.1.1 :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have hf2 : Measurable fun p : PersistenceHalfPlane ↦ p.1.2 :=
    (continuous_snd.comp continuous_subtype_val).measurable
  exact (measurableSet_lt measurable_const hf1).inter
    ((measurableSet_le hf1 measurable_const).inter
      ((measurableSet_lt measurable_const hf2).inter (measurableSet_le hf2 measurable_const)))

/-- `hpIicIocRect b c e` is Borel measurable. -/
theorem measurableSet_hpIicIocRect (b c e : ℝ) : MeasurableSet (hpIicIocRect b c e) := by
  have hf1 : Measurable fun p : PersistenceHalfPlane ↦ p.1.1 :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have hf2 : Measurable fun p : PersistenceHalfPlane ↦ p.1.2 :=
    (continuous_snd.comp continuous_subtype_val).measurable
  exact (measurableSet_le hf1 measurable_const).inter
    ((measurableSet_lt measurable_const hf2).inter (measurableSet_le hf2 measurable_const))

/-- `hpIooRect a b c e` is open in `PersistenceHalfPlane`. -/
theorem isOpen_hpIooRect (a b c e : ℝ) : IsOpen (hpIooRect a b c e) := by
  have hf1 : Continuous fun p : PersistenceHalfPlane ↦ p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hf2 : Continuous fun p : PersistenceHalfPlane ↦ p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact (isOpen_lt continuous_const hf1).inter
    ((isOpen_lt hf1 continuous_const).inter
      ((isOpen_lt continuous_const hf2).inter (isOpen_lt hf2 continuous_const)))

/-- `hpIooRect a b c e` is Borel measurable. -/
theorem measurableSet_hpIooRect (a b c e : ℝ) : MeasurableSet (hpIooRect a b c e) :=
  (isOpen_hpIooRect a b c e).measurableSet

/-- `hpIccRect a b c e` is closed in `PersistenceHalfPlane`. -/
theorem isClosed_hpIccRect (a b c e : ℝ) : IsClosed (hpIccRect a b c e) := by
  have hf1 : Continuous fun p : PersistenceHalfPlane ↦ p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hf2 : Continuous fun p : PersistenceHalfPlane ↦ p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact (isClosed_le continuous_const hf1).inter
    ((isClosed_le hf1 continuous_const).inter
      ((isClosed_le continuous_const hf2).inter (isClosed_le hf2 continuous_const)))

/-- `hpIccRect a b c e` is Borel measurable. -/
theorem measurableSet_hpIccRect (a b c e : ℝ) : MeasurableSet (hpIccRect a b c e) :=
  (isClosed_hpIccRect a b c e).measurableSet

/-- Every strictly off-diagonal closed rectangle `[a, b] × [c, e]` with `b < c` is compact in
`PersistenceHalfPlane`. -/
theorem isCompact_hpIccRect {a b c e : ℝ} (hbc : b < c) : IsCompact (hpIccRect a b c e) := by
  have hcomp_prod : IsCompact (Set.Icc a b ×ˢ Set.Icc c e) := isCompact_Icc.prod isCompact_Icc
  have himg : Subtype.val '' hpIccRect a b c e = Set.Icc a b ×ˢ Set.Icc c e := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_hpIccRect, Subtype.exists, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨x', y'⟩, _, ⟨hx1, hx2, hy1, hy2⟩, h⟩
      cases h
      exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨(x, y), hx2.trans_lt (hbc.trans_le hy1), ⟨hx1, hx2, hy1, hy2⟩, rfl⟩
  have hind : Topology.IsInducing (Subtype.val : PersistenceHalfPlane → ℝ × ℝ) := ⟨rfl⟩
  exact hind.isCompact_iff.mpr (himg.symm ▸ hcomp_prod)

/-- Strictly off-diagonal closed rectangles generate the Borel $\sigma$-algebra of
`PersistenceHalfPlane`. -/
private lemma borel_eq_generateFrom_hpIccRect :
    (inferInstance : MeasurableSpace PersistenceHalfPlane) =
      MeasurableSpace.generateFrom {U | ∃ a b c e : ℝ, b < c ∧ U = hpIccRect a b c e} := by
  rw [BorelSpace.measurable_eq (α := PersistenceHalfPlane)]
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun O hO ↦ ?_
    have hO' : IsOpen O := hO
    let I : Set (ℚ × ℚ × ℚ × ℚ) :=
      {q | q.2.1 < q.2.2.1 ∧ hpIccRect (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) ⊆ O}
    have hO_eq : O = ⋃ q ∈ I, hpIccRect (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) := by
      ext p
      simp only [mem_iUnion, exists_prop]
      constructor
      · intro hpO
        rw [Metric.isOpen_iff] at hO'
        obtain ⟨ε, hε, hball⟩ := hO' p hpO
        let δ : ℝ := min (ε / 2) ((p.1.2 - p.1.1) / 4)
        have hδ : 0 < δ := lt_min (half_pos hε) (by linarith [p.2])
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self p.1.1 hδ)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right p.1.1 hδ)
        obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (sub_lt_self p.1.2 hδ)
        obtain ⟨e, he1, he2⟩ := exists_rat_btwn (lt_add_of_pos_right p.1.2 hδ)
        have hbc_real : (b : ℝ) < (c : ℝ) := by
          have hδ2 : δ ≤ (p.1.2 - p.1.1) / 4 := min_le_right _ _
          linarith
        have hbc : b < c := by exact_mod_cast hbc_real
        refine ⟨(a, b, c, e), ⟨hbc, fun q hq ↦ hball ?_⟩, ha2.le, hb1.le, hc2.le, he1.le⟩
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _
        have hd1 : |q.1.1 - p.1.1| < ε := by
          rw [abs_lt]; constructor <;> linarith [hq.1, hq.2.1]
        have hd2 : |q.1.2 - p.1.2| < ε := by
          rw [abs_lt]; constructor <;> linarith [hq.2.2.1, hq.2.2.2]
        rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hd1 hd2
      · rintro ⟨q, ⟨_, hsub⟩, hpq⟩
        exact hsub hpq
    rw [hO_eq]
    refine MeasurableSet.biUnion (Set.to_countable I) fun q hq ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨(q.1 : ℝ), (q.2.1 : ℝ), (q.2.2.1 : ℝ), (q.2.2.2 : ℝ), by exact_mod_cast hq.1, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro U ⟨a, b, c, e, _, rfl⟩
    rw [← BorelSpace.measurable_eq (α := PersistenceHalfPlane)]
    exact measurableSet_hpIccRect a b c e

/-- Positive rational numbers in `ℝ`. -/
private def posRatSet : Set ℝ :=
  {x : ℝ | 0 < x ∧ ∃ q : ℚ, (q : ℝ) = x}

/-- Between any two reals `0 ≤ u < v`, there is a positive rational in `(u, v)`. -/
private lemma exists_posRat_btwn {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ q : ℚ, 0 < q ∧ u < (q : ℝ) ∧ (q : ℝ) < v := by
  obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huv
  have hq0 : (0 : ℝ) < (q : ℝ) := hu.trans_lt hqu
  exact ⟨q, by exact_mod_cast hq0, hqu, hqv⟩

end HalfPlaneRectangles

/-! ### 2. Unified Vague Compactness and Uniqueness Criterion on `PersistenceHalfPlane` -/

section VagueCriterion

/-- Helper: a `MapClusterPt` yields a refined nontrivial filter `l' ≤ l` along which `μs → ν`. -/
private lemma exists_le_neBot_tendsto_of_mapClusterPt {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure PersistenceHalfPlane}
    {ν : LocallyFiniteMeasure PersistenceHalfPlane} (h : MapClusterPt ν l μs) :
    ∃ l' : Filter ι, l' ≤ l ∧ l'.NeBot ∧ Tendsto μs l' (𝓝 ν) := by
  refine ⟨l ⊓ comap μs (𝓝 ν), inf_le_left, ?_, ?_⟩
  · have hne : (𝓝 ν ⊓ map μs l).NeBot := h
    rw [Filter.neBot_iff]
    intro hbot
    apply hne.ne
    have hmap : map μs (l ⊓ comap μs (𝓝 ν)) = ⊥ := by rw [hbot, map_bot]
    rw [inf_comm, Filter.push_pull'] at hmap
    exact hmap
  · exact (tendsto_comap (f := μs) (x := 𝓝 ν)).mono_left inf_le_right

/-- Under vague convergence along a nontrivial filter, an eventual upper bound on an open set `V`
transfers to every compact `K ⊆ V` and hence to `V` itself by inner regularity. -/
private lemma measure_isOpen_le_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → LocallyFiniteMeasure PersistenceHalfPlane}
    {ν : LocallyFiniteMeasure PersistenceHalfPlane} (hlim : Tendsto μs l (𝓝 ν))
    {V : Set PersistenceHalfPlane} (hV : IsOpen V) {C : ℝ≥0∞}
    (hbound : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane) V ≤ C) :
    (ν : Measure PersistenceHalfPlane) V ≤ C := by
  rw [hV.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKV ↦ iSup_le fun hK ↦ ?_
  exact hK.measure_le_of_tendsto_integral hV hKV hbound
    (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)

/-- Lower bound under vague convergence: if `K` is compact, `V` is open with `K ⊆ V`, and
`(μs i) K` is eventually at least `c` (in fact `Tendsto` to `c` on a subset `R` with `(μs i) R ≤
(μs i) K`), then `ENNReal.ofReal c ≤ ν V`. -/
private lemma ofReal_le_measure_isOpen_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → LocallyFiniteMeasure PersistenceHalfPlane}
    {ν : LocallyFiniteMeasure PersistenceHalfPlane} (hlim : Tendsto μs l (𝓝 ν))
    {K V : Set PersistenceHalfPlane} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {R : Set PersistenceHalfPlane} {c : ℝ}
    (hsub : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane) R ≤
      (μs i : Measure PersistenceHalfPlane) K)
    (hfin : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane) R ≠ ∞)
    (hRlim : Tendsto (fun i ↦ (μs i : Measure PersistenceHalfPlane).real R) l (𝓝 c)) :
    ENNReal.ofReal c ≤ (ν : Measure PersistenceHalfPlane) V := by
  obtain ⟨f, hfK, hfc, hfV, hfr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let g : C_c(PersistenceHalfPlane, ℝ) := ⟨f, hfc⟩
  have hlint : Tendsto (fun i ↦ ENNReal.ofReal (∫ x, g x ∂(μs i : Measure PersistenceHalfPlane)))
      l (𝓝 (ENNReal.ofReal (∫ x, g x ∂(ν : Measure PersistenceHalfPlane)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g)
  have hR_enn : Tendsto (fun i ↦ (μs i : Measure PersistenceHalfPlane) R) l
      (𝓝 (ENNReal.ofReal c)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto c).comp hRlim
    refine h1.congr' ?_
    filter_upwards [hfin] with i hi
    exact ENNReal.ofReal_toReal hi
  have hle_int : ENNReal.ofReal c ≤
      ENNReal.ofReal (∫ x, g x ∂(ν : Measure PersistenceHalfPlane)) := by
    refine le_of_tendsto_of_tendsto hR_enn hlint ?_
    filter_upwards [hsub] with i hi
    refine hi.trans ?_
    have hg_int : Integrable g (μs i : Measure PersistenceHalfPlane) :=
      g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
    exact hg_int.measure_le_integral (ae_of_all _ fun x ↦ (hfr x).1) fun x hx ↦ (hfK hx).ge
  refine hle_int.trans ?_
  refine integral_le_measure (fun x _ ↦ (hfr x).2) fun x hx ↦ ?_
  exact le_of_eq (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfV h))

/-- Upper bound under vague convergence: if `K` is compact, `V` is open with `K ⊆ V`, and
`(μs i) V ≤ (μs i) R` with `(μs i).real R → c`, then `ν K ≤ ENNReal.ofReal c`. -/
private lemma measure_isCompact_le_ofReal_of_tendsto_vague {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → LocallyFiniteMeasure PersistenceHalfPlane}
    {ν : LocallyFiniteMeasure PersistenceHalfPlane} (hlim : Tendsto μs l (𝓝 ν))
    {K V : Set PersistenceHalfPlane} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {R : Set PersistenceHalfPlane} {c : ℝ}
    (hsub : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane) V ≤
      (μs i : Measure PersistenceHalfPlane) R)
    (hfin : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane) R ≠ ∞)
    (hRlim : Tendsto (fun i ↦ (μs i : Measure PersistenceHalfPlane).real R) l (𝓝 c)) :
    (ν : Measure PersistenceHalfPlane) K ≤ ENNReal.ofReal c := by
  have hstep : ∀ ε : ℝ, 0 < ε → (ν : Measure PersistenceHalfPlane) K ≤ ENNReal.ofReal (c + ε) := by
    intro ε hε
    have hbound : ∀ᶠ i in l,
        (μs i : Measure PersistenceHalfPlane) V ≤ ENNReal.ofReal (c + ε) := by
      filter_upwards [hsub, hfin, hRlim.eventually (gt_mem_nhds (lt_add_of_pos_right c hε))] with
        i hi hfi hlt
      calc
        (μs i : Measure PersistenceHalfPlane) V ≤ (μs i : Measure PersistenceHalfPlane) R := hi
        _ = ENNReal.ofReal ((μs i : Measure PersistenceHalfPlane).real R) :=
          (ENNReal.ofReal_toReal hfi).symm
        _ ≤ ENNReal.ofReal (c + ε) := ENNReal.ofReal_le_ofReal hlt.le
    exact hK.measure_le_of_tendsto_integral hV hKV hbound
      (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c + (1 : ℝ) / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal c)) := by
    have h0 : Tendsto (fun n : ℕ ↦ c + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 c) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (ENNReal.continuous_ofReal.tendsto c).comp h0
  exact ge_of_tendsto' htend fun n ↦ hstep _ (by positivity)

/-- One-sided closed-rectangle inequality between two vague limits sharing the same rational
off-diagonal rectangle limits. -/
private lemma hpIccRect_le_of_tendsto_rects
    {ιA ιB : Type*} {lA : Filter ιA} {lB : Filter ιB} [lA.NeBot] [lB.NeBot]
    {μA : ιA → LocallyFiniteMeasure PersistenceHalfPlane}
    {μB : ιB → LocallyFiniteMeasure PersistenceHalfPlane}
    {ρA ρB : LocallyFiniteMeasure PersistenceHalfPlane}
    [IsFiniteMeasure (ρB : Measure PersistenceHalfPlane)]
    (hA : Tendsto μA lA (𝓝 ρA)) (hB : Tendsto μB lB (𝓝 ρB))
    {MA MB : ℝ≥0}
    (hMA : ∀ᶠ i in lA, (μA i : Measure PersistenceHalfPlane) Set.univ ≤ MA)
    (hMB : ∀ᶠ i in lB, (μB i : Measure PersistenceHalfPlane) Set.univ ≤ MB)
    (hnegB : ∀ᶠ i in lB, (μB i : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    (hρA_neg : (ρA : Measure PersistenceHalfPlane) {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    (hρB_neg : (ρB : Measure PersistenceHalfPlane) {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    {L_Ioc : ℚ → ℚ → ℚ → ℚ → ℝ} {L_Iic : ℚ → ℚ → ℚ → ℝ}
    (hIocA : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μA i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) lA (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIocB : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μB i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) lB (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIicA : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μA i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) lA (𝓝 (L_Iic q₂ q₃ q₄)))
    (hIicB : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μB i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) lB (𝓝 (L_Iic q₂ q₃ q₄)))
    (a b c e : ℝ) (hbc : b < c) :
    (ρA : Measure PersistenceHalfPlane) (hpIccRect a b c e) ≤
      (ρB : Measure PersistenceHalfPlane) (hpIccRect a b c e) := by
  by_cases hne_rect : b < a ∨ e < c ∨ b < 0
  · rcases hne_rect with hba | hec | hb0
    · have hempty : hpIccRect a b c e = ∅ := by
        ext p; simp only [mem_hpIccRect, mem_empty_iff_false, iff_false]
        intro hp; linarith
      rw [hempty, measure_empty]; exact bot_le
    · have hempty : hpIccRect a b c e = ∅ := by
        ext p; simp only [mem_hpIccRect, mem_empty_iff_false, iff_false]
        intro hp; linarith
      rw [hempty, measure_empty]; exact bot_le
    · have hzero : (ρA : Measure PersistenceHalfPlane) (hpIccRect a b c e) = 0 :=
        measure_mono_null (fun p hp ↦ hp.2.1.trans_lt hb0) hρA_neg
      rw [hzero]; exact bot_le
  · push Not at hne_rect
    obtain ⟨hab, hce, hb0⟩ := hne_rect
    by_cases ha0 : 0 < a
    · -- Case A: positive left edge `0 < a ≤ b < c ≤ e`.
      let δ₀ : ℝ := min (a / 2) ((c - b) / 4)
      have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by linarith)
      let ε (n : ℕ) : ℝ := δ₀ / ((n : ℝ) + 1)
      have hε_pos (n : ℕ) : 0 < ε n := div_pos hδ₀ (by positivity)
      have hε_le (n : ℕ) : ε n ≤ δ₀ :=
        div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      let U (n : ℕ) : Set PersistenceHalfPlane :=
        hpIooRect (a - ε n) (b + ε n) (c - ε n) (e + ε n)
      have hstep (n : ℕ) :
          (ρA : Measure PersistenceHalfPlane) (hpIccRect a b c e) ≤
            (ρB : Measure PersistenceHalfPlane) (U n) := by
        have haε : 0 < a - ε n := by
          have := (hε_le n).trans (min_le_left _ _)
          linarith
        have hbcε : b + ε n < c - ε n := by
          have := (hε_le n).trans (min_le_right _ _)
          linarith
        obtain ⟨q₁, hq₁0, hq₁lo, hq₁hi⟩ := exists_posRat_btwn haε.le (sub_lt_self a (hε_pos n))
        obtain ⟨q₂, _, hq₂lo, hq₂hi⟩ :=
          exists_posRat_btwn hb0 (lt_add_of_pos_right b (hε_pos n))
        obtain ⟨q₃, _, hq₃lo, hq₃hi⟩ :=
          exists_posRat_btwn (by linarith) (sub_lt_self c (hε_pos n))
        obtain ⟨q₄, _, hq₄lo, hq₄hi⟩ :=
          exists_posRat_btwn (by linarith) (lt_add_of_pos_right e (hε_pos n))
        have hq12 : q₁ < q₂ := by exact_mod_cast (hq₁hi.trans_le hab).trans hq₂lo
        have hq23 : q₂ < q₃ := by exact_mod_cast hq₂hi.trans (hbcε.trans hq₃lo)
        have hq34 : q₃ < q₄ := by exact_mod_cast (hq₃hi.trans_le hce).trans hq₄lo
        have hup : (ρA : Measure PersistenceHalfPlane) (hpIccRect a b c e) ≤
            ENNReal.ofReal (L_Ioc q₁ q₂ q₃ q₄) := by
          refine measure_isCompact_le_ofReal_of_tendsto_vague
            (R := hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            hA (isCompact_hpIccRect hbc)
            (isOpen_hpIooRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            (fun p hp ↦ ⟨hq₁hi.trans_le hp.1, hp.2.1.trans_lt hq₂lo,
              hq₃hi.trans_le hp.2.2.1, hp.2.2.2.trans_lt hq₄lo⟩)
            (Eventually.of_forall fun i ↦ measure_mono fun p hp ↦
              ⟨hp.1, hp.2.1.le, hp.2.2.1, hp.2.2.2.le⟩)
            (hMA.mono fun i hi ↦ ((measure_mono (subset_univ _)).trans hi |>.trans_lt
              ENNReal.coe_lt_top).ne)
            (hIocA hq₁0 hq12 hq23 hq34)
        have hlo : ENNReal.ofReal (L_Ioc q₁ q₂ q₃ q₄) ≤
            (ρB : Measure PersistenceHalfPlane) (U n) := by
          refine ofReal_le_measure_isOpen_of_tendsto_vague
            (K := hpIccRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            (R := hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            hB (isCompact_hpIccRect (by exact_mod_cast hq23))
            (isOpen_hpIooRect _ _ _ _)
            (fun p hp ↦ ⟨hq₁lo.trans_le hp.1, hp.2.1.trans_lt hq₂hi,
              hq₃lo.trans_le hp.2.2.1, hp.2.2.2.trans_lt hq₄hi⟩)
            (Eventually.of_forall fun i ↦ measure_mono fun p hp ↦
              ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩)
            (hMB.mono fun i hi ↦ ((measure_mono (subset_univ _)).trans hi |>.trans_lt
              ENNReal.coe_lt_top).ne)
            (hIocB hq₁0 hq12 hq23 hq34)
        exact hup.trans hlo
      have hanti : Antitone U := by
        intro m n hmn p hp
        have hεle : ε n ≤ ε m :=
          div_le_div_of_nonneg_left hδ₀.le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact ⟨by linarith [hp.1], by linarith [hp.2.1],
          by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      have hinter : (⋂ n : ℕ, U n) = hpIccRect a b c e := by
        ext p
        simp only [mem_iInter, U, mem_hpIooRect, mem_hpIccRect]
        constructor
        · intro hp
          have hε0 : Tendsto ε atTop (𝓝 0) := by
            simpa [ε] using tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact le_of_tendsto (by simpa using tendsto_const_nhds.sub hε0)
              (Eventually.of_forall fun n ↦ (hp n).1.le)
          · exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hε0)
              (Eventually.of_forall fun n ↦ (hp n).2.1.le)
          · exact le_of_tendsto (by simpa using tendsto_const_nhds.sub hε0)
              (Eventually.of_forall fun n ↦ (hp n).2.2.1.le)
          · exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hε0)
              (Eventually.of_forall fun n ↦ (hp n).2.2.2.le)
        · intro hp n
          have hpos := hε_pos n
          exact ⟨by linarith [hp.1], by linarith [hp.2.1],
            by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      have htend := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_hpIooRect _ _ _ _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top (ρB : Measure PersistenceHalfPlane) (U 0)⟩
      rw [hinter] at htend
      exact ge_of_tendsto' htend hstep
    · -- Case B: `a ≤ 0 ≤ b < c ≤ e`. Reduce to `hpIccRect (-1) b c e` using zero negative mass.
      have hzero_diff (ρ : Measure PersistenceHalfPlane)
          (hneg : ρ {p : PersistenceHalfPlane | p.1.1 < 0} = 0) (u : ℝ) (hu : u ≤ 0) :
          ρ (hpIccRect u b c e) = ρ (hpIccRect 0 b c e) := by
        refine le_antisymm ?_ (measure_mono fun p hp ↦ ⟨hu.trans hp.1, hp.2⟩)
        have hsub : hpIccRect u b c e ⊆
            hpIccRect 0 b c e ∪ {p : PersistenceHalfPlane | p.1.1 < 0} := by
          intro p hp
          by_cases hp0 : 0 ≤ p.1.1
          · exact Or.inl ⟨hp0, hp.2⟩
          · exact Or.inr (lt_of_not_ge hp0)
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hneg, add_zero]))
      have ha_le : a ≤ 0 := le_of_not_gt ha0
      rw [hzero_diff _ hρA_neg a ha_le, hzero_diff _ hρB_neg a ha_le,
        ← hzero_diff _ hρA_neg (-1) (by norm_num), ← hzero_diff _ hρB_neg (-2) (by norm_num)]
      let δ₀ : ℝ := (c - b) / 4
      have hδ₀ : 0 < δ₀ := div_pos (sub_pos.mpr hbc) (by norm_num)
      let ε (n : ℕ) : ℝ := δ₀ / ((n : ℝ) + 1)
      have hε_pos (n : ℕ) : 0 < ε n := div_pos hδ₀ (by positivity)
      have hε_le (n : ℕ) : ε n ≤ δ₀ :=
        div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      let U (n : ℕ) : Set PersistenceHalfPlane :=
        hpIooRect (-2 - ε n) (b + ε n) (c - ε n) (e + ε n)
      have hstep (n : ℕ) :
          (ρA : Measure PersistenceHalfPlane) (hpIccRect (-1) b c e) ≤
            (ρB : Measure PersistenceHalfPlane) (U n) := by
        have hbcε : b + ε n < c - ε n := by
          have h1 : ε n ≤ (c - b) / 4 := hε_le n
          linarith
        obtain ⟨q₂, hq₂0, hq₂lo, hq₂hi⟩ :=
          exists_posRat_btwn hb0 (lt_add_of_pos_right b (hε_pos n))
        obtain ⟨q₃, _, hq₃lo, hq₃hi⟩ :=
          exists_posRat_btwn (by linarith) (sub_lt_self c (hε_pos n))
        obtain ⟨q₄, _, hq₄lo, hq₄hi⟩ :=
          exists_posRat_btwn (by linarith) (lt_add_of_pos_right e (hε_pos n))
        have hq23 : q₂ < q₃ := by exact_mod_cast hq₂hi.trans (hbcε.trans hq₃lo)
        have hq34 : q₃ < q₄ := by exact_mod_cast (hq₃hi.trans_le hce).trans hq₄lo
        have hup : (ρA : Measure PersistenceHalfPlane) (hpIccRect (-1) b c e) ≤
            ENNReal.ofReal (L_Iic q₂ q₃ q₄) := by
          refine measure_isCompact_le_ofReal_of_tendsto_vague
            (R := hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            hA (isCompact_hpIccRect hbc)
            (isOpen_hpIooRect (-2) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            (fun p hp ↦ ⟨by linarith [hp.1], hp.2.1.trans_lt hq₂lo,
              hq₃hi.trans_le hp.2.2.1, hp.2.2.2.trans_lt hq₄lo⟩)
            (Eventually.of_forall fun i ↦ measure_mono fun p hp ↦
              ⟨hp.2.1.le, hp.2.2.1, hp.2.2.2.le⟩)
            (hMA.mono fun i hi ↦ ((measure_mono (subset_univ _)).trans hi |>.trans_lt
              ENNReal.coe_lt_top).ne)
            (hIicA hq₂0 hq23 hq34)
        have hlo : ENNReal.ofReal (L_Iic q₂ q₃ q₄) ≤
            (ρB : Measure PersistenceHalfPlane) (U n) := by
          refine ofReal_le_measure_isOpen_of_tendsto_vague
            (K := hpIccRect (-1) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            (R := hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))
            hB (isCompact_hpIccRect (by exact_mod_cast hq23))
            (isOpen_hpIooRect _ _ _ _)
            (fun p hp ↦ ⟨by linarith [hp.1, hε_pos n], hp.2.1.trans_lt hq₂hi,
              hq₃lo.trans_le hp.2.2.1, hp.2.2.2.trans_lt hq₄hi⟩)
            (hnegB.mono fun i hi ↦ by
              have hsub : hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ) ⊆
                  hpIccRect (-1) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ) ∪
                    {p : PersistenceHalfPlane | p.1.1 < 0} := by
                intro p hp
                by_cases hp0 : 0 ≤ p.1.1
                · exact Or.inl ⟨by linarith, hp.1, hp.2.1.le, hp.2.2⟩
                · exact Or.inr (lt_of_not_ge hp0)
              exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hi, add_zero])))
            (hMB.mono fun i hi ↦ ((measure_mono (subset_univ _)).trans hi |>.trans_lt
              ENNReal.coe_lt_top).ne)
            (hIicB hq₂0 hq23 hq34)
        exact hup.trans hlo
      have hanti : Antitone U := by
        intro m n hmn p hp
        have hεle : ε n ≤ ε m :=
          div_le_div_of_nonneg_left hδ₀.le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact ⟨by linarith [hp.1], by linarith [hp.2.1],
          by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      have hinter : (⋂ n : ℕ, U n) = hpIccRect (-2) b c e := by
        ext p
        simp only [mem_iInter, U, mem_hpIooRect, mem_hpIccRect]
        constructor
        · intro hp
          have hε0 : Tendsto ε atTop (𝓝 0) := by
            simpa [ε] using tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact le_of_tendsto (by simpa using tendsto_const_nhds.sub hε0)
              (Eventually.of_forall fun n ↦ (hp n).1.le)
          · exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hε0)
              (Eventually.of_forall fun n ↦ (hp n).2.1.le)
          · exact le_of_tendsto (by simpa using tendsto_const_nhds.sub hε0)
              (Eventually.of_forall fun n ↦ (hp n).2.2.1.le)
          · exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hε0)
              (Eventually.of_forall fun n ↦ (hp n).2.2.2.le)
        · intro hp n
          have hpos := hε_pos n
          exact ⟨by linarith [hp.1], by linarith [hp.2.1],
            by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      have htend := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_hpIooRect _ _ _ _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top (ρB : Measure PersistenceHalfPlane) (U 0)⟩
      rw [hinter] at htend
      exact ge_of_tendsto' htend hstep

/-- Any two vague cluster points of families with eventually bounded total mass, zero negative-birth
mass, and matching rational off-diagonal rectangle limits are equal. -/
theorem eq_of_mapClusterPt_of_tendsto_rects
    {ι₁ ι₂ : Type*} {l₁ : Filter ι₁} {l₂ : Filter ι₂}
    {μs₁ : ι₁ → LocallyFiniteMeasure PersistenceHalfPlane}
    {μs₂ : ι₂ → LocallyFiniteMeasure PersistenceHalfPlane}
    {ν₁ ν₂ : LocallyFiniteMeasure PersistenceHalfPlane}
    (hcl₁ : MapClusterPt ν₁ l₁ μs₁) (hcl₂ : MapClusterPt ν₂ l₂ μs₂)
    {M₁ M₂ : ℝ≥0}
    (hmass₁ : ∀ᶠ i in l₁, (μs₁ i : Measure PersistenceHalfPlane) Set.univ ≤ M₁)
    (hmass₂ : ∀ᶠ i in l₂, (μs₂ i : Measure PersistenceHalfPlane) Set.univ ≤ M₂)
    (hneg₁ : ∀ᶠ i in l₁, (μs₁ i : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    (hneg₂ : ∀ᶠ i in l₂, (μs₂ i : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    {L_Ioc : ℚ → ℚ → ℚ → ℚ → ℝ} {L_Iic : ℚ → ℚ → ℚ → ℝ}
    (hIoc₁ : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₁ i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₁ (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIoc₂ : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₂ i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₂ (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIic₁ : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₁ i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₁ (𝓝 (L_Iic q₂ q₃ q₄)))
    (hIic₂ : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₂ i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₂ (𝓝 (L_Iic q₂ q₃ q₄))) :
    ν₁ = ν₂ := by
  obtain ⟨l₁', hl₁', hne₁, hlim₁⟩ := exists_le_neBot_tendsto_of_mapClusterPt hcl₁
  obtain ⟨l₂', hl₂', hne₂, hlim₂⟩ := exists_le_neBot_tendsto_of_mapClusterPt hcl₂
  have hmass₁' := hmass₁.filter_mono hl₁'
  have hmass₂' := hmass₂.filter_mono hl₂'
  have hneg₁' := hneg₁.filter_mono hl₁'
  have hneg₂' := hneg₂.filter_mono hl₂'
  have hopen_neg : IsOpen {p : PersistenceHalfPlane | p.1.1 < 0} :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hν₁_univ : (ν₁ : Measure PersistenceHalfPlane) Set.univ ≤ M₁ :=
    measure_isOpen_le_of_tendsto_vague hlim₁ isOpen_univ hmass₁'
  have hν₂_univ : (ν₂ : Measure PersistenceHalfPlane) Set.univ ≤ M₂ :=
    measure_isOpen_le_of_tendsto_vague hlim₂ isOpen_univ hmass₂'
  have : IsFiniteMeasure (ν₁ : Measure PersistenceHalfPlane) :=
    ⟨hν₁_univ.trans_lt ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (ν₂ : Measure PersistenceHalfPlane) :=
    ⟨hν₂_univ.trans_lt ENNReal.coe_lt_top⟩
  have hν₁_neg : (ν₁ : Measure PersistenceHalfPlane) {p : PersistenceHalfPlane | p.1.1 < 0} = 0 :=
    le_antisymm (measure_isOpen_le_of_tendsto_vague hlim₁ hopen_neg
      (hneg₁'.mono fun _ h ↦ h.le)) bot_le
  have hν₂_neg : (ν₂ : Measure PersistenceHalfPlane) {p : PersistenceHalfPlane | p.1.1 < 0} = 0 :=
    le_antisymm (measure_isOpen_le_of_tendsto_vague hlim₂ hopen_neg
      (hneg₂'.mono fun _ h ↦ h.le)) bot_le
  have heq_rect : ∀ a b c e : ℝ, b < c →
      (ν₁ : Measure PersistenceHalfPlane) (hpIccRect a b c e) =
        (ν₂ : Measure PersistenceHalfPlane) (hpIccRect a b c e) := fun a b c e hbc ↦
    le_antisymm
      (hpIccRect_le_of_tendsto_rects hlim₁ hlim₂ hmass₁' hmass₂' hneg₂' hν₁_neg hν₂_neg
        (fun h1 h2 h3 h4 ↦ (hIoc₁ h1 h2 h3 h4).mono_left hl₁')
        (fun h1 h2 h3 h4 ↦ (hIoc₂ h1 h2 h3 h4).mono_left hl₂')
        (fun h1 h2 h3 ↦ (hIic₁ h1 h2 h3).mono_left hl₁')
        (fun h1 h2 h3 ↦ (hIic₂ h1 h2 h3).mono_left hl₂') a b c e hbc)
      (hpIccRect_le_of_tendsto_rects hlim₂ hlim₁ hmass₂' hmass₁' hneg₁' hν₂_neg hν₁_neg
        (fun h1 h2 h3 h4 ↦ (hIoc₂ h1 h2 h3 h4).mono_left hl₂')
        (fun h1 h2 h3 h4 ↦ (hIoc₁ h1 h2 h3 h4).mono_left hl₁')
        (fun h1 h2 h3 ↦ (hIic₂ h1 h2 h3).mono_left hl₂')
        (fun h1 h2 h3 ↦ (hIic₁ h1 h2 h3).mono_left hl₁') a b c e hbc)
  apply LocallyFiniteMeasure.toMeasure_injective
  let S : Set (Set PersistenceHalfPlane) :=
    {U | ∃ a b c e : ℝ, b < c ∧ U = hpIccRect a b c e}
  let T : Set (Set PersistenceHalfPlane) :=
    Set.range fun q : {q : ℚ × ℚ × ℚ × ℚ // q.2.1 < q.2.2.1} ↦
      hpIccRect (q.1.1 : ℝ) (q.1.2.1 : ℝ) (q.1.2.2.1 : ℝ) (q.1.2.2.2 : ℝ)
  have hS_pi : IsPiSystem S := by
    rintro U₁ ⟨a₁, b₁, c₁, e₁, hbc₁, rfl⟩ U₂ ⟨a₂, b₂, c₂, e₂, hbc₂, rfl⟩ _
    refine ⟨max a₁ a₂, min b₁ b₂, max c₁ c₂, min e₁ e₂,
      (min_le_left b₁ b₂).trans_lt (hbc₁.trans_le (le_max_left c₁ c₂)), ?_⟩
    ext p
    simp only [mem_inter_iff, mem_hpIccRect, max_le_iff, le_min_iff]
    tauto
  have hT_sub : T ⊆ S := by
    rintro U ⟨⟨⟨q₁, q₂, q₃, q₄⟩, hq⟩, rfl⟩
    exact ⟨(q₁ : ℝ), (q₂ : ℝ), (q₃ : ℝ), (q₄ : ℝ), by exact_mod_cast hq, rfl⟩
  have hT_cover : ⋃₀ T = Set.univ := by
    ext p
    simp only [mem_sUnion, mem_univ, iff_true]
    let δ : ℝ := (p.1.2 - p.1.1) / 4
    have hδ : 0 < δ := div_pos (sub_pos.mpr p.2) (by norm_num)
    obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (sub_lt_self p.1.1 hδ)
    obtain ⟨q₂, hq₂lo, hq₂hi⟩ := exists_rat_btwn (lt_add_of_pos_right p.1.1 hδ)
    obtain ⟨q₃, hq₃lo, hq₃hi⟩ := exists_rat_btwn (sub_lt_self p.1.2 hδ)
    obtain ⟨q₄, hq₄, _⟩ := exists_rat_btwn (lt_add_of_pos_right p.1.2 hδ)
    have hq23 : q₂ < q₃ := by
      have hδ_eq : δ = (p.1.2 - p.1.1) / 4 := rfl
      have : (q₂ : ℝ) < (q₃ : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hpIccRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ),
      ⟨⟨(q₁, q₂, q₃, q₄), hq23⟩, rfl⟩, hq₁.le, hq₂lo.le, hq₃hi.le, hq₄.le⟩
  exact Measure.ext_of_generateFrom_of_cover_subset borel_eq_generateFrom_hpIccRect hS_pi hT_sub
    (Set.countable_range _) hT_cover (fun s _ ↦ measure_ne_top _ s)
    (by rintro s ⟨a, b, c, e, hbc, rfl⟩; exact heq_rect a b c e hbc)

/-- Topological helper: a net eventually in a compact set `C` with a unique cluster point `μ ∈ C`
converges to `μ`. -/
private lemma tendsto_of_isCompact_of_unique_mapClusterPt
    {ι X : Type*} [TopologicalSpace X] {l : Filter ι}
    {f : ι → X} {C : Set X} (hC : IsCompact C) (hfC : ∀ᶠ i in l, f i ∈ C)
    {μ : X} (huniq : ∀ ν ∈ C, MapClusterPt ν l f → ν = μ) :
    Tendsto f l (𝓝 μ) := by
  by_contra hnot
  rw [_root_.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hUopen, hμU, hnot_ev⟩ := hnot
  have hfreq : ∃ᶠ i in l, f i ∈ C \ U := by
    have hfreqU : ∃ᶠ i in l, f i ∉ U := Filter.not_eventually.mp hnot_ev
    exact (hfreqU.and_eventually hfC).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hCU : IsCompact (C \ U) := hC.diff hUopen
  have hfreq_map : ∃ᶠ x in map f l, x ∈ C \ U := Filter.frequently_map.mpr hfreq
  obtain ⟨ν, hνCU, hcl⟩ := hCU.exists_clusterPt_of_frequently hfreq_map
  have hνeq : ν = μ := huniq ν hνCU.1 hcl
  exact hνCU.2 (hνeq ▸ hμU)

/-- **Unified vague convergence existence criterion on `PersistenceHalfPlane`**: if a family `μs`
along a nontrivial filter `l` has eventually bounded total mass, eventually vanishes on negative
birth coordinates, and converges on all positive-rational off-diagonal rectangles, then `μs`
converges vaguely to a unique `LocallyFiniteMeasure PersistenceHalfPlane`. -/
theorem exists_tendsto_of_eventually_mass_le_of_tendsto_rects
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → LocallyFiniteMeasure PersistenceHalfPlane} {M : ℝ≥0}
    (hmass : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane) Set.univ ≤ M)
    (hneg : ∀ᶠ i in l, (μs i : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    {L_Ioc : ℚ → ℚ → ℚ → ℚ → ℝ} {L_Iic : ℚ → ℚ → ℚ → ℝ}
    (hIoc : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIic : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l (𝓝 (L_Iic q₂ q₃ q₄))) :
    ∃ μ : LocallyFiniteMeasure PersistenceHalfPlane, Tendsto μs l (𝓝 μ) := by
  let K : CompactExhaustion PersistenceHalfPlane := CompactExhaustion.choice PersistenceHalfPlane
  let S : Set (LocallyFiniteMeasure PersistenceHalfPlane) :=
    {ν | ∀ m, (ν : Measure PersistenceHalfPlane) (K m) ≤ M}
  have hcomp : IsCompact (closure S) :=
    LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le K (fun _ ↦ M)
  have hmem : ∀ᶠ i in l, μs i ∈ closure S :=
    hmass.mono fun i hi ↦ subset_closure fun m ↦ (measure_mono (subset_univ _)).trans hi
  have hmap_le : map μs l ≤ 𝓟 (closure S) := Filter.le_principal_iff.mpr hmem
  obtain ⟨μ, _, hclμ⟩ := hcomp.exists_clusterPt hmap_le
  refine ⟨μ, tendsto_of_isCompact_of_unique_mapClusterPt hcomp hmem fun ν _ hclν ↦ ?_⟩
  exact eq_of_mapClusterPt_of_tendsto_rects hclν hclμ hmass hmass hneg hneg
    hIoc hIoc hIic hIic

/-- **Unified vague limit identification criterion on `PersistenceHalfPlane`**: if `μ` is already
the vague limit of `(l₁, μs₁)` with positive-rational rectangle limits `L_Ioc`, `L_Iic`, then any
other family `(l₂, μs₂)` with eventually bounded total mass, zero negative-birth mass, and the
same rectangle limits also converges vaguely to `μ`. -/
theorem tendsto_of_eventually_mass_le_of_tendsto_rects_eq
    {ι₁ ι₂ : Type*} {l₁ : Filter ι₁} {l₂ : Filter ι₂} [l₁.NeBot] [l₂.NeBot]
    {μs₁ : ι₁ → LocallyFiniteMeasure PersistenceHalfPlane}
    {μs₂ : ι₂ → LocallyFiniteMeasure PersistenceHalfPlane}
    {μ : LocallyFiniteMeasure PersistenceHalfPlane}
    (hlim₁ : Tendsto μs₁ l₁ (𝓝 μ))
    {M₁ M₂ : ℝ≥0}
    (hmass₁ : ∀ᶠ i in l₁, (μs₁ i : Measure PersistenceHalfPlane) Set.univ ≤ M₁)
    (hmass₂ : ∀ᶠ i in l₂, (μs₂ i : Measure PersistenceHalfPlane) Set.univ ≤ M₂)
    (hneg₁ : ∀ᶠ i in l₁, (μs₁ i : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    (hneg₂ : ∀ᶠ i in l₂, (μs₂ i : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0)
    {L_Ioc : ℚ → ℚ → ℚ → ℚ → ℝ} {L_Iic : ℚ → ℚ → ℚ → ℝ}
    (hIoc₁ : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₁ i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₁ (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIoc₂ : ∀ {q₁ q₂ q₃ q₄ : ℚ}, 0 < q₁ → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₂ i : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₂ (𝓝 (L_Ioc q₁ q₂ q₃ q₄)))
    (hIic₁ : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₁ i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₁ (𝓝 (L_Iic q₂ q₃ q₄)))
    (hIic₂ : ∀ {q₂ q₃ q₄ : ℚ}, 0 < q₂ → q₂ < q₃ → q₃ < q₄ →
      Tendsto (fun i ↦ (μs₂ i : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ))) l₂ (𝓝 (L_Iic q₂ q₃ q₄))) :
    Tendsto μs₂ l₂ (𝓝 μ) := by
  obtain ⟨ν, hlim₂⟩ :=
    exists_tendsto_of_eventually_mass_le_of_tendsto_rects hmass₂ hneg₂ hIoc₂ hIic₂
  have hEq : ν = μ := eq_of_mapClusterPt_of_tendsto_rects hlim₂.mapClusterPt hlim₁.mapClusterPt
    hmass₂ hmass₁ hneg₂ hneg₁ hIoc₂ hIoc₁ hIic₂ hIic₁
  exact hEq ▸ hlim₂

end VagueCriterion

/-! ### 3. Expected Vague Limit (`thm:limit_pd`, Part 1) -/

section ExpectedDiagramLimit

/-- `expectedKClusterDiagramMeasure P k L` assigns zero mass to `{p | p.1.1 < 0}` for `0 < L`. -/
theorem expectedKClusterDiagramMeasure_neg_birth_eq_zero {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
  have hm : MeasurableSet {p : PersistenceHalfPlane | p.1.1 < 0} :=
    measurableSet_lt (continuous_fst.comp continuous_subtype_val).measurable measurable_const
  rw [toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL,
    expectedKClusterDiagramRawMeasure_apply P k L hm]
  simp_rw [kClusterWindowDiagramMeasure_neg_birth_eq_zero]
  simp

/-- Real-valued measure of a Borel set `R` under `expectedKClusterDiagramMeasure P k L` equals
`L^{-d} * E[ξ_L(R)]`. -/
theorem expectedKClusterDiagramMeasure_real_apply {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) {R : Set PersistenceHalfPlane} (hR : MeasurableSet R) :
    (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real R =
      (L ^ d)⁻¹ * ∫ ω, (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane).real R ∂P := by
  rw [Measure.real_def, toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL,
    expectedKClusterDiagramRawMeasure_apply P k L hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hL.le d))]
  congr 1
  have hmeas := measurable_kClusterWindowDiagramMeasure_apply (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k hR
  exact (integral_toReal hmeas.aemeasurable
    (Eventually.of_forall fun ω ↦ measure_lt_top _ R)).symm

/-- Exact expected off-diagonal rectangle formula for `hpIocRect r₁ r₂ s₁ s₂`. -/
theorem expectedKClusterDiagramMeasure_real_hpIocRect {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L)
    {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hmid : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
    (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real
        (hpIocRect (r₁ : ℝ) (r₂ : ℝ) (s₁ : ℝ) (s₂ : ℝ)) =
      ((L ^ d)⁻¹ * expectedWindowKClusterBetti P k r₂ s₁ hmid L -
        (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r₁ s₁ (hr.trans hmid) L) -
      ((L ^ d)⁻¹ * expectedWindowKClusterBetti P k r₂ s₂ (hmid.trans hs) L -
        (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r₁ s₂ ((hr.trans hmid).trans hs) L) := by
  rw [expectedKClusterDiagramMeasure_real_apply hstat hfin k hL (measurableSet_hpIocRect _ _ _ _)]
  have hpt : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane).real (hpIocRect (r₁ : ℝ) (r₂ : ℝ) (s₁ : ℝ) (s₂ : ℝ)) =
      ((windowKClusterBetti (isBounded_centeredBox d L) k r₂ s₁ hmid ω : ℝ) -
        (windowKClusterBetti (isBounded_centeredBox d L) k r₁ s₁ (hr.trans hmid) ω : ℝ)) -
      ((windowKClusterBetti (isBounded_centeredBox d L) k r₂ s₂ (hmid.trans hs) ω : ℝ) -
        (windowKClusterBetti (isBounded_centeredBox d L) k r₁ s₂
          ((hr.trans hmid).trans hs) ω : ℝ)) :=
    fun ω ↦ kClusterWindowDiagramMeasure_Ioc_Ioc (isBounded_centeredBox d L) k ω hr hmid hs
  simp_rw [hpt]
  have hi1 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k hmid
  have hi2 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k (hr.trans hmid)
  have hi3 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k (hmid.trans hs)
  have hi4 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k ((hr.trans hmid).trans hs)
  have hsub12 : Integrable (fun ω ↦
      (windowKClusterBetti (isBounded_centeredBox d L) k r₂ s₁ hmid ω : ℝ) -
        (windowKClusterBetti (isBounded_centeredBox d L) k r₁ s₁ (hr.trans hmid) ω : ℝ)) P :=
    hi1.sub hi2
  have hsub34 : Integrable (fun ω ↦
      (windowKClusterBetti (isBounded_centeredBox d L) k r₂ s₂ (hmid.trans hs) ω : ℝ) -
        (windowKClusterBetti (isBounded_centeredBox d L) k r₁ s₂
          ((hr.trans hmid).trans hs) ω : ℝ)) P :=
    hi3.sub hi4
  rw [integral_sub hsub12 hsub34, integral_sub hi1 hi2, integral_sub hi3 hi4,
    ← expectedWindowKClusterBetti_def, ← expectedWindowKClusterBetti_def,
    ← expectedWindowKClusterBetti_def, ← expectedWindowKClusterBetti_def]
  ring

/-- Exact expected left-unbounded rectangle formula for `hpIicIocRect r s₁ s₂`. -/
theorem expectedKClusterDiagramMeasure_real_hpIicIocRect {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L)
    {r s₁ s₂ : ℝ≥0} (hmid : r ≤ s₁) (hs : s₁ ≤ s₂) :
    (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real
        (hpIicIocRect (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)) =
      (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s₁ hmid L -
        (L ^ d)⁻¹ * expectedWindowKClusterBetti P k r s₂ (hmid.trans hs) L := by
  rw [expectedKClusterDiagramMeasure_real_apply hstat hfin k hL (measurableSet_hpIicIocRect _ _ _)]
  have hpt : ∀ ω : PointConfig (EuclideanSpace ℝ (Fin d)),
      (kClusterWindowDiagramMeasure (isBounded_centeredBox d L) k ω :
        Measure PersistenceHalfPlane).real (hpIicIocRect (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)) =
      (windowKClusterBetti (isBounded_centeredBox d L) k r s₁ hmid ω : ℝ) -
        (windowKClusterBetti (isBounded_centeredBox d L) k r s₂ (hmid.trans hs) ω : ℝ) :=
    fun ω ↦ kClusterWindowDiagramMeasure_Iic_Ioc (isBounded_centeredBox d L) k ω hmid hs
  simp_rw [hpt]
  have hi1 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k hmid
  have hi2 := integrable_windowKClusterBetti hstat hfin (isBounded_centeredBox d L)
    (measurableSet_centeredBox d L) k (hmid.trans hs)
  rw [integral_sub hi1 hi2, ← expectedWindowKClusterBetti_def, ← expectedWindowKClusterBetti_def]
  ring

/-- Convergence of expected diagram measure on `hpIocRect r₁ r₂ s₁ s₂`. -/
theorem tendsto_expectedKClusterDiagramMeasure_real_hpIocRect {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r₁ r₂ s₁ s₂ : ℝ≥0} (hr : r₁ ≤ r₂) (hmid : r₂ ≤ s₁) (hs : s₁ ≤ s₂) :
    Tendsto (fun L : ℝ ↦ (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real
        (hpIocRect (r₁ : ℝ) (r₂ : ℝ) (s₁ : ℝ) (s₂ : ℝ)))
      atTop (𝓝 ((limitingKClusterBetti P k r₂ s₁ hmid -
          limitingKClusterBetti P k r₁ s₁ (hr.trans hmid)) -
        (limitingKClusterBetti P k r₂ s₂ (hmid.trans hs) -
          limitingKClusterBetti P k r₁ s₂ ((hr.trans hmid).trans hs)))) := by
  have h1 := tendsto_expectedWindowKClusterBetti_div hstat hfin k hmid
  have h2 := tendsto_expectedWindowKClusterBetti_div hstat hfin k (hr.trans hmid)
  have h3 := tendsto_expectedWindowKClusterBetti_div hstat hfin k (hmid.trans hs)
  have h4 := tendsto_expectedWindowKClusterBetti_div hstat hfin k ((hr.trans hmid).trans hs)
  refine ((h1.sub h2).sub (h3.sub h4)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (expectedKClusterDiagramMeasure_real_hpIocRect hstat hfin k hL hr hmid hs).symm

/-- Convergence of expected diagram measure on `hpIicIocRect r s₁ s₂`. -/
theorem tendsto_expectedKClusterDiagramMeasure_real_hpIicIocRect {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {r s₁ s₂ : ℝ≥0} (hmid : r ≤ s₁) (hs : s₁ ≤ s₂) :
    Tendsto (fun L : ℝ ↦ (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real
        (hpIicIocRect (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)))
      atTop (𝓝 (limitingKClusterBetti P k r s₁ hmid -
        limitingKClusterBetti P k r s₂ (hmid.trans hs))) := by
  have h1 := tendsto_expectedWindowKClusterBetti_div hstat hfin k hmid
  have h2 := tendsto_expectedWindowKClusterBetti_div hstat hfin k (hmid.trans hs)
  refine (h1.sub h2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (expectedKClusterDiagramMeasure_real_hpIicIocRect hstat hfin k hL hmid hs).symm

/-- Rational-indexed limiting rectangle measure `L_Ioc` expressed via `limitingKClusterBetti`. -/
noncomputable def limitingRectIocValue {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (q₁ q₂ q₃ q₄ : ℚ) : ℝ :=
  if h : (0 : ℚ) < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ then
    let r₁ : ℝ≥0 := ⟨(q₁ : ℝ), by exact_mod_cast h.1.le⟩
    let r₂ : ℝ≥0 := ⟨(q₂ : ℝ), by exact_mod_cast (h.1.trans h.2.1).le⟩
    let s₁ : ℝ≥0 := ⟨(q₃ : ℝ), by exact_mod_cast ((h.1.trans h.2.1).trans h.2.2.1).le⟩
    let s₂ : ℝ≥0 :=
      ⟨(q₄ : ℝ), by exact_mod_cast (((h.1.trans h.2.1).trans h.2.2.1).trans h.2.2.2).le⟩
    have hr : r₁ ≤ r₂ := NNReal.coe_le_coe.mp (Rat.cast_le.mpr h.2.1.le)
    have hmid : r₂ ≤ s₁ := NNReal.coe_le_coe.mp (Rat.cast_le.mpr h.2.2.1.le)
    have hs : s₁ ≤ s₂ := NNReal.coe_le_coe.mp (Rat.cast_le.mpr h.2.2.2.le)
    (limitingKClusterBetti P k r₂ s₁ hmid -
      limitingKClusterBetti P k r₁ s₁ (hr.trans hmid)) -
    (limitingKClusterBetti P k r₂ s₂ (hmid.trans hs) -
      limitingKClusterBetti P k r₁ s₂ ((hr.trans hmid).trans hs))
  else 0

/-- Rational-indexed limiting left-unbounded rectangle measure `L_Iic` expressed via
`limitingKClusterBetti`. -/
noncomputable def limitingRectIicValue {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (q₂ q₃ q₄ : ℚ) : ℝ :=
  if h : (0 : ℚ) < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ then
    let r : ℝ≥0 := ⟨(q₂ : ℝ), by exact_mod_cast h.1.le⟩
    let s₁ : ℝ≥0 := ⟨(q₃ : ℝ), by exact_mod_cast (h.1.trans h.2.1).le⟩
    let s₂ : ℝ≥0 := ⟨(q₄ : ℝ), by exact_mod_cast ((h.1.trans h.2.1).trans h.2.2).le⟩
    have hmid : r ≤ s₁ := NNReal.coe_le_coe.mp (Rat.cast_le.mpr h.2.1.le)
    have hs : s₁ ≤ s₂ := NNReal.coe_le_coe.mp (Rat.cast_le.mpr h.2.2.le)
    limitingKClusterBetti P k r s₁ hmid - limitingKClusterBetti P k r s₂ (hmid.trans hs)
  else 0

/-- Evaluation of `limitingRectIocValue` on ordered positive rationals. -/
theorem tendsto_expectedKClusterDiagramMeasure_real_hpIocRect_rat {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {q₁ q₂ q₃ q₄ : ℚ} (hq₁ : 0 < q₁) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) :
    Tendsto (fun L : ℝ ↦ (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real
        (hpIocRect (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ)))
      atTop (𝓝 (limitingRectIocValue P k q₁ q₂ q₃ q₄)) := by
  have hcond : (0 : ℚ) < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := ⟨hq₁, h12, h23, h34⟩
  simp only [limitingRectIocValue, hcond]
  exact tendsto_expectedKClusterDiagramMeasure_real_hpIocRect hstat hfin k
    (NNReal.coe_le_coe.mp (Rat.cast_le.mpr h12.le))
    (NNReal.coe_le_coe.mp (Rat.cast_le.mpr h23.le))
    (NNReal.coe_le_coe.mp (Rat.cast_le.mpr h34.le))

/-- Evaluation of `limitingRectIicValue` on ordered positive rationals. -/
theorem tendsto_expectedKClusterDiagramMeasure_real_hpIicIocRect_rat {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {q₂ q₃ q₄ : ℚ} (hq₂ : 0 < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) :
    Tendsto (fun L : ℝ ↦ (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane).real
        (hpIicIocRect (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ)))
      atTop (𝓝 (limitingRectIicValue P k q₂ q₃ q₄)) := by
  have hcond : (0 : ℚ) < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ := ⟨hq₂, h23, h34⟩
  simp only [limitingRectIicValue, hcond]
  exact tendsto_expectedKClusterDiagramMeasure_real_hpIicIocRect hstat hfin k
    (NNReal.coe_le_coe.mp (Rat.cast_le.mpr h23.le))
    (NNReal.coe_le_coe.mp (Rat.cast_le.mpr h34.le))

/-- The canonical deterministic limiting $k$-cluster persistence diagram measure $\mu_k$ on
`PersistenceHalfPlane` (`main.tex:543–546`). -/
noncomputable def limitingKClusterDiagramMeasure {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    LocallyFiniteMeasure PersistenceHalfPlane :=
  limUnder atTop (expectedKClusterDiagramMeasure P k)

/-- Definitional equality for `limitingKClusterDiagramMeasure`. -/
theorem limitingKClusterDiagramMeasure_def {d : ℕ}
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    limitingKClusterDiagramMeasure P k = limUnder atTop (expectedKClusterDiagramMeasure P k) := by
  rfl

/-- **Theorem 6.5 (`thm:limit_pd`), expected vague convergence (sharp finite-intensity form)**:
for every stationary point process `P` in `ℝ^d` with finite intensity and every `k : ℕ`,
`L^{-d} E[ξ^{(k)}(P ∩ Q_L)] → limitingKClusterDiagramMeasure P k` vaguely as `L → ∞`. -/
theorem tendsto_expectedKClusterDiagramMeasure {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) :
    Tendsto (fun L : ℝ ↦ expectedKClusterDiagramMeasure P k L) atTop
      (𝓝 (limitingKClusterDiagramMeasure P k)) := by
  let M : ℝ≥0 := (∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P).toNNReal
  have hM_eq : (M : ℝ≥0∞) = ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P :=
    ENNReal.coe_toNNReal hfin
  have hmass : ∀ᶠ L : ℝ in atTop,
      (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane) Set.univ ≤ M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL, hM_eq]
    exact expectedKClusterDiagramRawMeasure_univ_le hstat hfin k hL
  have hneg : ∀ᶠ L : ℝ in atTop,
      (expectedKClusterDiagramMeasure P k L : Measure PersistenceHalfPlane)
        {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact expectedKClusterDiagramMeasure_neg_birth_eq_zero hstat hfin k hL
  obtain ⟨μ, hμ⟩ := exists_tendsto_of_eventually_mass_le_of_tendsto_rects hmass hneg
    (fun h1 h2 h3 h4 ↦ tendsto_expectedKClusterDiagramMeasure_real_hpIocRect_rat hstat hfin k
      h1 h2 h3 h4)
    (fun h1 h2 h3 ↦ tendsto_expectedKClusterDiagramMeasure_real_hpIicIocRect_rat hstat hfin k
      h1 h2 h3)
  rwa [limitingKClusterDiagramMeasure_def, hμ.limUnder_eq]

/-- **Theorem 6.5 (`thm:limit_pd`), expected vague convergence under `HasAllFiniteMoments P`**. -/
theorem tendsto_expectedKClusterDiagramMeasure_of_hasAllFiniteMoments {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P) (hmom : HasAllFiniteMoments P) (k : ℕ) :
    Tendsto (fun L : ℝ ↦ expectedKClusterDiagramMeasure P k L) atTop
      (𝓝 (limitingKClusterDiagramMeasure P k)) :=
  tendsto_expectedKClusterDiagramMeasure hstat hmom.lintegral_halfOpenUnitCube_ne_top k

/-- Total mass of `limitingKClusterDiagramMeasure P k` is bounded by the process intensity. -/
theorem limitingKClusterDiagramMeasure_univ_le {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) :
    (limitingKClusterDiagramMeasure P k : Measure PersistenceHalfPlane) Set.univ ≤
      ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P := by
  refine measure_isOpen_le_of_tendsto_vague (tendsto_expectedKClusterDiagramMeasure hstat hfin k)
    isOpen_univ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL]
  exact expectedKClusterDiagramRawMeasure_univ_le hstat hfin k hL

/-- `limitingKClusterDiagramMeasure P k` assigns zero mass to negative birth coordinates. -/
theorem limitingKClusterDiagramMeasure_neg_birth_eq_zero {d : ℕ}
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube d).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) :
    (limitingKClusterDiagramMeasure P k : Measure PersistenceHalfPlane)
      {p : PersistenceHalfPlane | p.1.1 < 0} = 0 := by
  have hopen : IsOpen {p : PersistenceHalfPlane | p.1.1 < 0} :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  refine le_antisymm (measure_isOpen_le_of_tendsto_vague
    (tendsto_expectedKClusterDiagramMeasure hstat hfin k) hopen ?_) bot_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (expectedKClusterDiagramMeasure_neg_birth_eq_zero hstat hfin k hL).le

/-- In dimension `d = 0`, `expectedKClusterDiagramMeasure P k L = 0` for all `0 < L`. -/
theorem expectedKClusterDiagramMeasure_dim_zero
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin 0)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube 0).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    expectedKClusterDiagramMeasure P k L = 0 := by
  apply LocallyFiniteMeasure.ext
  rw [toMeasure_expectedKClusterDiagramMeasure hstat hfin k hL]
  intro s hs
  rw [expectedKClusterDiagramRawMeasure_apply P k L hs]
  simp [kClusterWindowDiagramMeasure_dim_zero]

/-- In dimension `d = 0`, `limitingKClusterDiagramMeasure P k = 0`. -/
theorem limitingKClusterDiagramMeasure_dim_zero
    {P : Measure (PointConfig (EuclideanSpace ℝ (Fin 0)))} [IsProbabilityMeasure P]
    (hstat : IsStationaryConfigLaw P)
    (hfin : ∫⁻ ω, ((ω.pts ∩ halfOpenUnitCube 0).encard : ℝ≥0∞) ∂P ≠ ∞)
    (k : ℕ) :
    limitingKClusterDiagramMeasure P k = 0 := by
  rw [limitingKClusterDiagramMeasure_def]
  have hzero : Tendsto (expectedKClusterDiagramMeasure P k) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact (expectedKClusterDiagramMeasure_dim_zero hstat hfin k hL).symm
  exact hzero.limUnder_eq

end ExpectedDiagramLimit

end Papers.arxiv_2310_00350
