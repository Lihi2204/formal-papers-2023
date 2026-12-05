module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.BallRecurrence
public import Papers.arxiv_2310_09286.GreedyExplosion

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Non-Explosion for $\beta > 2$, Critical $\beta = 2$ Ball Expectation, and Theorem 2

Formalization of Proposition 3 (`\label{prop:noexplosion}`, lines 445--653), the phase transition
Theorem 2 (`\label{thm:explosion}`, lines 131--137), and the critical $\beta = 2$ infinite
expected ball remark (`subsec:open`, lines 742--747) of Guillaume Blanc, *Percolation with
invariant Poisson processes of lines in the $3$-regular tree* (`arXiv:2310.09286v1`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.09286».φVal_succ_le_recurrence`: inductive recurrence
  `\eqref{eq:recurrence}` for $\varphi_{n+1}(v)$ when $v \ge 1/t$.
- `Papers.«arxiv-2310.09286».prop_3_no_explosion`: Proposition 3 (`\label{prop:noexplosion}`),
  existence of $t > 0$ with $\mathbb{E}[\#\{x \in \mathbb{T} : T(\varnothing, x) \le t\}] \le 2$
  for $\beta > 2$.
- `Papers.«arxiv-2310.09286».ae_finite_drivingBall_of_two_lt`,
  `Papers.«arxiv-2310.09286».ae_not_exists_explosive_ray_of_two_lt`: almost-sure finiteness of the
  driving-distance ball and almost-sure non-explosion for $\beta > 2$.
- `Papers.«arxiv-2310.09286».theorem_2_explosion`: Theorem 2 (`\label{thm:explosion}`), complete
  explosion / non-explosion phase transition at $\beta = 2$.
- `Papers.«arxiv-2310.09286».lintegral_drivingBall_eq_top_at_two`: critical $\beta = 2$ remark
  giving infinite expected driving-distance ball size for all $t > 0$.

## Source correspondence

- `3_1.tex`, Introduction Theorem 2 (`\label{thm:explosion}`,
  lines 131--137), Section 3.2.1 (`\label{subsubsec:noexplosion}`, lines 445--653), and
  Section 3.3 (`\label{subsec:open}`, lines 742--747).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_09286

section PropositionThree

/-- Inductive recurrence `\eqref{eq:recurrence}` (`3_1.tex:501-503`): for $\beta > 1$, $t > 0$,
$n \in \mathbb{N}$, and $v \ge 1/t$,
$$\varphi_{n+1}(v) \le 1 + \varphi_n^* + 2 t v \left(\varphi_n^* +
  \int_{\langle \varnothing \rangle \times (v, \infty)}
    \varphi_n(v')\,\mathrm{d}\nu(\ell', v')\right).$$ -/
theorem φVal_succ_le_recurrence
    {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) (n : ℕ) {v : SpeedPos} (hv : 1 / t ≤ v.1) :
    φVal β t (n + 1) v ≤ 1 + φStar β t n +
      2 * ENNReal.ofReal (t * v.1) *
        (φStar β t n +
          ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) := by
  let ℓ₀ := defaultLineAt root3
  have hℓ₀ : root3 ∈ lineVerts ℓ₀ := mem_linePasses_iff.mp (defaultLineAt_mem_linePasses root3)
  obtain ⟨γ, hgeo, hrange, hzero⟩ := exists_line_geodesic_through_root3 hℓ₀
  let k := ⌊t * v.1⌋₊
  have hk_le : (k : ℝ) ≤ t * v.1 := Nat.floor_le (mul_nonneg ht.le v.2.le)
  have hcard_Icc : ((Finset.Icc 1 k).card : ℝ≥0∞) ≤ ENNReal.ofReal (t * v.1) := by
    rw [Nat.card_Icc]
    simp only [add_tsub_cancel_right]
    exact (ENNReal.ofReal_natCast k).symm.trans_le (ENNReal.ofReal_le_ofReal hk_le)
  have hm_root_lt :
      MeasurableSet {π : Measure Road3 | fastestSpeedAt π root3 < ENNReal.ofReal v.1} :=
    measurableSet_lt (measurable_fastestSpeedAt root3) measurable_const
  let B (π : Measure Road3) := drivingBallIn (π + Measure.dirac (ℓ₀, v)) root3 t
    (isTree_tree3.ballFinset root3 (n + 1))
  have hpt_cover (π : Measure Road3) :
      ((B π).encard : ℝ≥0∞) ≤
        1 + ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) +
        ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) +
        ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞) := by
    have huniv : B π ⊆ {root3} ∪ (B π ∩ lineTail γ 1) ∪
        (B π ∩ isTree_tree3.sector root3 (γ (-1))) ∪
        (B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)) := by
      intro y hy
      have hyu : y ∈ (Set.univ : Set Tree3) := trivial
      rw [three_neighbors_cover_univ hgeo hzero] at hyu
      rcases hyu with ((rfl | h1) | h2) | h3
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr ⟨hy, h1⟩))
      · exact Or.inl (Or.inr ⟨hy, h2⟩)
      · exact Or.inr ⟨hy, h3⟩
    calc ((B π).encard : ℝ≥0∞)
      _ ≤ ((({root3} ∪ (B π ∩ lineTail γ 1) ∪ (B π ∩ isTree_tree3.sector root3 (γ (-1)))) ∪
            (B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0))).encard : ℝ≥0∞) :=
          ENat.toENNReal_mono (Set.encard_mono huniv)
      _ ≤ ((({root3} ∪ (B π ∩ lineTail γ 1) ∪
            (B π ∩ isTree_tree3.sector root3 (γ (-1)))).encard : ℝ≥0∞)) +
            ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞) :=
          (ENat.toENNReal_mono (Set.encard_union_le _ _)).trans_eq (ENat.toENNReal_add _ _)
      _ ≤ (({root3} ∪ (B π ∩ lineTail γ 1)).encard : ℝ≥0∞) +
            ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) +
            ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞) :=
          add_le_add ((ENat.toENNReal_mono (Set.encard_union_le _ _)).trans_eq
            (ENat.toENNReal_add _ _)) le_rfl
      _ ≤ 1 + ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) +
            ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) +
            ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞) := by
          refine add_le_add (add_le_add ?_ le_rfl) le_rfl
          have h1 :=
            (ENat.toENNReal_mono (Set.encard_union_le {root3} (B π ∩ lineTail γ 1))).trans_eq
              (ENat.toENNReal_add _ _)
          rw [Set.encard_singleton, ENat.toENNReal_one] at h1
          exact h1
  have hm_sec (S : Set Tree3) : Measurable (fun π : Measure Road3 ↦ ((B π ∩ S).encard : ℝ≥0∞)) := by
    classical
    have hfin (π : Measure Road3) : (B π ∩ S).Finite :=
      (isTree_tree3.ballFinset root3 (n + 1)).finite_toSet.subset fun _ hy ↦ hy.1.1
    have heq : (fun π : Measure Road3 ↦ ((B π ∩ S).encard : ℝ≥0∞)) =
        fun π ↦ ∑ y ∈ isTree_tree3.ballFinset root3 (n + 1),
          {μ : Measure Road3 | y ∈ S ∧
            drivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y ≤ t ∧
            edrivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y < ⊤}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) π := by
      ext π
      rw [(hfin π).encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      have htoF : (hfin π).toFinset = (isTree_tree3.ballFinset root3 (n + 1)).filter
          (fun y ↦ y ∈ S ∧ drivingDist (π + Measure.dirac (ℓ₀, v)) root3 y ≤ t ∧
            edrivingDist (π + Measure.dirac (ℓ₀, v)) root3 y < ⊤) := by
        ext y
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, B, mem_drivingBallIn_iff,
          Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h4, h2, h3⟩,
          fun ⟨h1, h4, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩
      rw [htoF, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ S ∧ drivingDist (π + Measure.dirac (ℓ₀, v)) root3 y ≤ t ∧
        edrivingDist (π + Measure.dirac (ℓ₀, v)) root3 y < ⊤
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy), Set.indicator_of_mem hy, Nat.cast_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h), Set.indicator_of_notMem hy,
          Nat.cast_zero]
    rw [heq]
    refine Finset.measurable_sum _ fun y _ ↦ (measurable_const.indicator ?_)
    by_cases hyS : y ∈ S
    · have : {μ : Measure Road3 | y ∈ S ∧
          drivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y ≤ t ∧
          edrivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y < ⊤} =
          {μ | drivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y ≤ t} ∩
          {μ | edrivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y < ⊤} := by
        ext μ; simp [hyS]
      rw [this]
      exact (measurableSet_le ((measurable_drivingDist root3 y).comp
        (measurable_id.add measurable_const)) measurable_const).inter
        (measurableSet_lt ((measurable_edrivingDist root3 y).comp
          (measurable_id.add measurable_const)) measurable_const)
    · have : {μ : Measure Road3 | y ∈ S ∧
          drivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y ≤ t ∧
          edrivingDist (μ + Measure.dirac (ℓ₀, v)) root3 y < ⊤} = ∅ := by
        ext μ; simp [hyS]
      rw [this]; exact MeasurableSet.empty
  have hS3 : ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
      ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞)
      ∂roadPoissonLaw β ≤ φStar β t n := by
    calc ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
          ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞) ∂roadPoissonLaw β
      _ ≤ ∫⁻ π, ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞)
            ∂roadPoissonLaw β :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ π, ((drivingBallIn π (lineOffVert hgeo 0) t
            (isTree_tree3.ballFinset (lineOffVert hgeo 0) n)).encard : ℝ≥0∞) ∂roadPoissonLaw β :=
          lintegral_mono fun π ↦ ENat.toENNReal_mono
            (Set.encard_mono (drivingBallIn_sector_offVert_sub hgeo hrange hzero π v t n))
      _ = φStar β t n := φStar_eq_any_vertex β t n (lineOffVert hgeo 0)
  have hS2_eq_S1 : ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
      ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) ∂roadPoissonLaw β =
      ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
        ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β := by
    have hu1 : lineVert γ 1 ∈ lineVerts ℓ₀ := lineVert_mem_lineVerts hrange 1
    have hu2 : γ (-1) ∈ lineVerts ℓ₀ := by rw [← hrange]; exact ⟨-1, rfl⟩
    have hadj1 : tree3.Adj root3 (lineVert γ 1) := by
      have hx0 : lineVert γ 0 = root3 := hzero; rw [← hx0]; exact adj_lineVert hgeo 0
    have hadj2 : tree3.Adj root3 (γ (-1)) := by
      have hx0 : lineVert γ 0 = root3 := hzero
      have h01 : (0 : ℤ) - 1 = -1 := by ring
      rw [← hx0, ← h01]; exact adj_prev_lineVert hgeo 0
    have hu12 : lineVert γ 1 ≠ γ (-1) := by
      intro h; have hd : tree3.dist (lineVert γ 1) (γ (-1)) = 0 := by rw [h, SimpleGraph.dist_self]
      rw [lineVert_def, hgeo] at hd; omega
    obtain ⟨φ, hφr, hφl, hφu⟩ := exists_aut_flip_line hℓ₀ hu1 hu2 hadj1 hadj2 hu12
    have hsec_img : φ '' lineTail γ 1 = isTree_tree3.sector root3 (γ (-1)) := by
      ext z
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        rw [lineTail_eq_sector] at hy
        change isTree_tree3.IsAncestor root3 (lineVert γ 1) y at hy
        change isTree_tree3.IsAncestor root3 (γ (-1)) (φ y)
        rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq] at hy ⊢
        rw [← hφr, ← hφu, φ.dist_eq, φ.dist_eq, φ.dist_eq]
        exact hy
      · intro hz
        refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
        change isTree_tree3.IsAncestor root3 (γ (-1)) z at hz
        rw [lineTail_eq_sector]
        change isTree_tree3.IsAncestor root3 (lineVert γ 1) (φ.symm z)
        rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq] at hz ⊢
        rw [← hφr, ← hφu, ← φ.apply_symm_apply z, φ.dist_eq, φ.dist_eq, φ.dist_eq] at hz
        exact hz
    have hlhs : ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
        ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) ∂roadPoissonLaw β =
        ∫⁻ π in {π | fastestSpeedAt π (φ root3) < ENNReal.ofReal v.1},
          ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞)
          ∂((roadPoissonLaw β).map (fun μ ↦ Measure.map (autRoad φ) μ)) := by
      rw [map_autRoad_roadPoissonLaw β φ, hφr]
    rw [hlhs, setLIntegral_map (by rw [hφr]; exact hm_root_lt)
      (hm_sec (isTree_tree3.sector root3 (γ (-1)))) (measurable_map_autRoad φ),
      preimage_autRoad_fastestSpeedAt_lt]
    refine setLIntegral_congr_fun hm_root_lt fun π _ ↦ ?_
    have hmap_add : Measure.map (autRoad φ) (π + Measure.dirac (ℓ₀, v)) =
        Measure.map (autRoad φ) π + Measure.dirac (ℓ₀, v) := by
      rw [Measure.map_add _ _ (measurable_autRoad φ), Measure.map_dirac' (measurable_autRoad φ)]
      change Measure.map (autRoad φ) π + Measure.dirac (autLine φ ℓ₀, v) = _
      rw [hφl]
    have himgB : φ '' (B π ∩ lineTail γ 1) =
        B (Measure.map (autRoad φ) π) ∩ isTree_tree3.sector root3 (γ (-1)) := by
      ext z
      simp only [Set.mem_image, Set.mem_inter_iff, B, mem_drivingBallIn_iff,
        isTree_tree3.mem_ballFinset_iff, tree3.vertexLength_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨⟨hyb, hyd, hyf⟩, hyt⟩, rfl⟩
        refine ⟨⟨?_, ?_, ?_⟩, hsec_img ▸ Set.mem_image_of_mem φ hyt⟩
        · rw [← hφr, φ.dist_eq]; exact hyb
        · rw [← hφr, ← hmap_add, drivingDist_map_autRoad]; exact hyd
        · rw [← hφr, ← hmap_add, edrivingDist_map_autRoad]; exact hyf
      · rintro ⟨⟨hzb, hzd, hzf⟩, hzs⟩
        refine ⟨φ.symm z, ⟨⟨?_, ?_, ?_⟩, ?_⟩, φ.apply_symm_apply z⟩
        · have h1 := hzb; rw [← hφr, ← φ.apply_symm_apply z, φ.dist_eq] at h1; exact h1
        · have h1 := hzd
          rw [← hφr, ← φ.apply_symm_apply z, ← hmap_add, drivingDist_map_autRoad] at h1; exact h1
        · have h1 := hzf
          rw [← hφr, ← φ.apply_symm_apply z, ← hmap_add, edrivingDist_map_autRoad] at h1; exact h1
        · rw [← hsec_img] at hzs
          obtain ⟨y, hy, rfl⟩ := hzs
          rw [φ.symm_apply_apply]
          exact hy
    rw [← himgB, φ.injective.encard_image]
  have hS1 : ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
      ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β ≤
      ENNReal.ofReal (t * v.1) *
        (φStar β t n + ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) := by
    let E_span : ℕ → Set Road3 := spanningSets (roadIntensity β)
    let Ψ_sub : Road3 × Measure Road3 → Measure Road3 := fun p ↦
      {q : Road3 × Measure Road3 | ∀ m, q.2 (E_span m) < ∞}.indicator
        (fun q ↦ q.2 - Measure.dirac q.1) p
    have hΨ_sub : Measurable Ψ_sub := Measure.measurable_indicator_forall_lt_top_sub_dirac
      (measurableSet_spanningSets (roadIntensity β)) (iUnion_spanningSets (roadIntensity β))
    have hae_fin : ∀ᵐ π ∂roadPoissonLaw β, ∀ m, π (E_span m) < ∞ :=
      ae_all_iff.mpr fun m ↦ (isPoissonRandomMeasure_roadPoissonLaw β).ae_lt_top
        (measurableSet_spanningSets (roadIntensity β) m)
        (measure_spanningSets_lt_top (roadIntensity β) m)
    have hae_spec : ∀ᵐ π ∂roadPoissonLaw β, ∀ j ∈ Finset.Icc 1 k,
        π {fastestRoadAt π (lineVert γ j)} = 1 ∧
        (fastestRoadAt π (lineVert γ j)).1 ∈ linePasses (lineVert γ j) ∧
        ENNReal.ofReal (fastestRoadAt π (lineVert γ j)).2.1 = fastestSpeedAt π (lineVert γ j) := by
      have hall : ∀ᵐ π ∂roadPoissonLaw β, ∀ j : ℕ,
          π {fastestRoadAt π (lineVert γ j)} = 1 ∧
          (fastestRoadAt π (lineVert γ j)).1 ∈ linePasses (lineVert γ j) ∧
          ENNReal.ofReal (fastestRoadAt π (lineVert γ j)).2.1 = fastestSpeedAt π (lineVert γ j) :=
        ae_all_iff.mpr fun j ↦ ae_fastestRoadAt_spec hβ (lineVert γ j)
      exact hall.mono fun π hπ j _ ↦ hπ j
    let palmFn (j : ℕ) (π : Measure Road3) : ℝ≥0∞ :=
      {π' : Measure Road3 | ENNReal.ofReal v.1 < fastestSpeedAt π' (lineVert γ j)}.indicator
        (fun π' ↦ ((drivingBallIn
          (Ψ_sub (fastestRoadAt π' (lineVert γ j), π') +
            Measure.dirac (ℓ₀, (fastestRoadAt π' (lineVert γ j)).2))
          (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞)) π
    have hm_palm (j : ℕ) : Measurable (palmFn j) := by
      let Ψ : Measure Road3 → Measure Road3 := fun π ↦
        Ψ_sub (fastestRoadAt π (lineVert γ j), π) +
          Measure.dirac (ℓ₀, (fastestRoadAt π (lineVert γ j)).2)
      have hΨ : Measurable Ψ :=
        (hΨ_sub.comp ((measurable_fastestRoadAt _).prodMk measurable_id)).add
          (Measure.measurable_dirac.comp (measurable_const.prodMk
            (measurable_snd.comp (measurable_fastestRoadAt _))))
      exact (measurable_encard_drivingBallIn hΨ (lineVert γ j) t _).indicator
        (measurableSet_lt measurable_const (measurable_fastestSpeedAt _))
    have hterm_palm (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
        ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1}, palmFn j π ∂roadPoissonLaw β ≤
          ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β := by
      let G : Road3 × Measure Road3 → ℝ≥0∞ := fun p ↦
        {q : Road3 | v.1 < q.2.1}.indicator (fun q ↦ ((drivingBallIn
          (p.2 + Measure.dirac (ℓ₀, q.2)) (lineVert γ j) t
          (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞)) p.1
      have hG : Measurable G :=
        ((measurable_encard_drivingBallIn (measurable_snd.add (Measure.measurable_dirac.comp
          (measurable_const.prodMk (measurable_snd.comp measurable_fst))))
          (lineVert γ j) t _).indicator (measurableSet_lt measurable_const
          (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)))).comp
          (measurable_fst.prodMk measurable_snd)
      have hstep1 : ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
          palmFn j π ∂roadPoissonLaw β ≤
          ∫⁻ π, G (fastestRoadAt π (lineVert γ j),
            π - Measure.dirac (fastestRoadAt π (lineVert γ j))) ∂roadPoissonLaw β := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae ?_)
        filter_upwards [ae_fastestRoadAt_spec hβ (lineVert γ j), hae_fin] with
          π ⟨_, _, hspd_eq⟩ hfin_π
        have hψ : Ψ_sub (fastestRoadAt π (lineVert γ j), π) =
            π - Measure.dirac (fastestRoadAt π (lineVert γ j)) :=
          Set.indicator_of_mem hfin_π _
        dsimp only [palmFn, G]
        by_cases hgt : v.1 < (fastestRoadAt π (lineVert γ j)).2.1
        · have hgt' : ENNReal.ofReal v.1 < fastestSpeedAt π (lineVert γ j) := by
            rw [← hspd_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff (fastestRoadAt π (lineVert γ j)).2.2).mpr hgt
          simp only [Set.mem_ofPred_eq, hgt', hgt, Set.indicator_of_mem, hψ]
          exact le_rfl
        · have hgt' : ¬ ENNReal.ofReal v.1 < fastestSpeedAt π (lineVert γ j) := by
            rw [← hspd_eq]
            exact fun h ↦ hgt ((ENNReal.ofReal_lt_ofReal_iff
              (fastestRoadAt π (lineVert γ j)).2.2).mp h)
          simp only [Set.mem_ofPred_eq, hgt', hgt, not_false_eq_true, Set.indicator_of_notMem]
          exact le_rfl
      rw [lintegral_fastestRoadAt_sub_dirac hβ (lineVert γ j) hG] at hstep1
      have hinner : ∫⁻ r in linePasses (lineVert γ j) ×ˢ Set.univ,
          ∫⁻ π in {π | fastestSpeedAt π (lineVert γ j) < ENNReal.ofReal r.2.1},
            G (r, π) ∂roadPoissonLaw β ∂roadIntensity β =
          ∫⁻ r in linePasses (lineVert γ j) ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β := by
        have hm1 : MeasurableSet (linePasses (lineVert γ j) ×ˢ (Set.univ : Set SpeedPos)) :=
          (measurableSet_linePasses _).prod MeasurableSet.univ
        have hm2 : MeasurableSet (linePasses (lineVert γ j) ×ˢ Set.Ioi v) :=
          (measurableSet_linePasses _).prod measurableSet_Ioi
        rw [← lintegral_indicator hm1, ← lintegral_indicator hm2]
        refine lintegral_congr fun r ↦ ?_
        by_cases hrx : r.1 ∈ linePasses (lineVert γ j)
        · by_cases hrv : v.1 < r.2.1
          · have hmem1 : r ∈ linePasses (lineVert γ j) ×ˢ (Set.univ : Set SpeedPos) :=
              ⟨hrx, trivial⟩
            have hmem2 : r ∈ linePasses (lineVert γ j) ×ˢ Set.Ioi v := ⟨hrx, hrv⟩
            simp only [hmem1, hmem2, Set.indicator_of_mem, G, Set.mem_ofPred_eq, hrv]
            exact φVal_eq_any_line_vertex β t n r.2 (lineVert_mem_lineVerts hrange j)
          · have hnot2 : r ∉ linePasses (lineVert γ j) ×ˢ Set.Ioi v := fun h ↦ hrv h.2
            simp only [hnot2, not_false_eq_true, Set.indicator_of_notMem, G, Set.mem_ofPred_eq, hrv,
              lintegral_zero, Set.indicator_apply_eq_zero, imp_true_iff]
        · have hnot1 : r ∉ linePasses (lineVert γ j) ×ˢ (Set.univ : Set SpeedPos) :=
            fun h ↦ hrx h.1
          have hnot2 : r ∉ linePasses (lineVert γ j) ×ˢ Set.Ioi v := fun h ↦ hrx h.1
          simp [hnot1, hnot2]
      have hprod_eq :
          ∫⁻ r in linePasses (lineVert γ j) ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β =
          ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β := by
        let Ψ : SpeedPos × Measure Road3 → Measure Road3 :=
          fun p ↦ p.2 + Measure.dirac (defaultLineAt root3, p.1)
        have hΨ : Measurable Ψ :=
          measurable_snd.add (Measure.measurable_dirac.comp
            (measurable_const.prodMk measurable_fst))
        let S_ev : Set (SpeedPos × Measure Road3) :=
          {p | fastestSpeedAt p.2 root3 < ENNReal.ofReal p.1.1}
        have hm_ev : MeasurableSet S_ev :=
          measurableSet_lt ((measurable_fastestSpeedAt root3).comp measurable_snd)
            (ENNReal.measurable_ofReal.comp
              (continuous_subtype_val.measurable.comp measurable_fst))
        have hrew : φVal β t n = fun w ↦
            ∫⁻ π, S_ev.indicator (fun p ↦ ((drivingBallIn (Ψ p) root3 t
              (isTree_tree3.ballFinset root3 n)).encard : ℝ≥0∞)) (w, π) ∂roadPoissonLaw β := by
          ext w; dsimp only [S_ev, Ψ]
          rw [φVal_def, ← lintegral_indicator (measurableSet_lt (measurable_fastestSpeedAt root3)
            measurable_const)]
          refine lintegral_congr fun π ↦ ?_
          by_cases hw : fastestSpeedAt π root3 < ENNReal.ofReal w.1
          · simp only [Set.mem_ofPred_eq, hw, Set.indicator_of_mem]; rfl
          · simp only [Set.mem_ofPred_eq, hw, not_false_eq_true, Set.indicator_of_notMem]
        have hm_val : Measurable (φVal β t n) := by
          rw [hrew]
          exact Measurable.lintegral_prod_right
            ((measurable_encard_drivingBallIn hΨ root3 t _).indicator hm_ev)
        rw [roadIntensity_def, ← Measure.prod_restrict, ← Measure.prod_restrict,
          lintegral_prod_symm (fun r : Road3 ↦ φVal β t n r.2)
            (hm_val.comp measurable_snd).aemeasurable,
          lintegral_prod_symm (fun r : Road3 ↦ φVal β t n r.2)
            (hm_val.comp measurable_snd).aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply_univ, lineMeasure_linePasses]
      exact hstep1.trans (hinner.trans hprod_eq).le
    have hsum_lint : ∀ (s : Finset ℕ) (g : ℕ → Measure Road3 → ℝ≥0∞)
        (_ : ∀ i ∈ s, Measurable (g i)) (μ : Measure (Measure Road3)),
        ∫⁻ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _ _; simp
      | @insert a s ha ih =>
        intro g hg μ
        simp only [Finset.sum_insert ha]
        rw [lintegral_add_right _
            (Finset.measurable_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
          ih g (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) μ]
    calc ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
          ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β
      _ ≤ ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            ((∑ i ∈ Finset.Icc 1 k, ((drivingBallIn π (lineVert γ i) t
              (isTree_tree3.ballFinset (lineVert γ i) n)).encard : ℝ≥0∞)) +
            ∑ j ∈ Finset.Icc 1 k, palmFn j π)
            ∂roadPoissonLaw β := by
          refine setLIntegral_mono_ae' hm_root_lt ?_
          filter_upwards [hae_spec, hae_fin] with π hπ hfin_π hroot
          have hpt := pointwise_lineTail_bound hgeo hrange hzero ht hv n π hroot hπ
          have hpalm_eq : ∑ j ∈ Finset.Icc 1 k,
              {π' : Measure Road3 |
                ENNReal.ofReal v.1 < fastestSpeedAt π' (lineVert γ j)}.indicator
                (fun π' ↦ ((drivingBallIn
                  ((π' - Measure.dirac (fastestRoadAt π' (lineVert γ j))) +
                    Measure.dirac (ℓ₀, (fastestRoadAt π' (lineVert γ j)).2))
                  (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞)) π =
              ∑ j ∈ Finset.Icc 1 k, palmFn j π := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hψ : Ψ_sub (fastestRoadAt π (lineVert γ j), π) =
                π - Measure.dirac (fastestRoadAt π (lineVert γ j)) :=
              Set.indicator_of_mem hfin_π _
            by_cases hgt : ENNReal.ofReal v.1 < fastestSpeedAt π (lineVert γ j)
            · simp only [palmFn, Set.mem_ofPred_eq, hgt, Set.indicator_of_mem, hψ]
            · simp only [palmFn, Set.mem_ofPred_eq, hgt, not_false_eq_true, Set.indicator_of_notMem]
          rw [← hpalm_eq]
          exact hpt
      _ = (∑ i ∈ Finset.Icc 1 k, ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            ((drivingBallIn π (lineVert γ i) t
              (isTree_tree3.ballFinset (lineVert γ i) n)).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
          (∑ j ∈ Finset.Icc 1 k, ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            palmFn j π ∂roadPoissonLaw β) := by
          rw [lintegral_add_right _ (Finset.measurable_sum _ fun j _ ↦ hm_palm j),
            hsum_lint (Finset.Icc 1 k) (fun i (π : Measure Road3) ↦
              ((drivingBallIn π (lineVert γ i) t
                (isTree_tree3.ballFinset (lineVert γ i) n)).encard : ℝ≥0∞))
              (fun i _ ↦ measurable_encard_drivingBallIn measurable_id (lineVert γ i) t _) _,
            hsum_lint (Finset.Icc 1 k) palmFn (fun j _ ↦ hm_palm j) _]
      _ ≤ (∑ _ ∈ Finset.Icc 1 k, φStar β t n) +
          (∑ _ ∈ Finset.Icc 1 k,
            ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
            (Finset.sum_le_sum fun j hj ↦ hterm_palm j hj)
          exact (setLIntegral_le_lintegral _ _).trans (φStar_eq_any_vertex β t n (lineVert γ i)).le
      _ = ((Finset.Icc 1 k).card : ℝ≥0∞) *
            (φStar β t n +
              ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_add]
      _ ≤ ENNReal.ofReal (t * v.1) *
            (φStar β t n +
              ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) :=
          mul_le_mul_left hcard_Icc _
  calc φVal β t (n + 1) v
    _ ≤ ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
          (1 + ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) +
          ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) +
          ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞))
          ∂roadPoissonLaw β :=
        setLIntegral_mono ((((hm_sec _).const_add 1).add (hm_sec _)).add (hm_sec _))
          fun π _ ↦ hpt_cover π
    _ = (∫⁻ _ in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1}, (1 : ℝ≥0∞) ∂roadPoissonLaw β) +
          (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
          (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            ((B π ∩ isTree_tree3.sector root3 (γ (-1))).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
          (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞)
            ∂roadPoissonLaw β) := by
        rw [lintegral_add_right _ (hm_sec _), lintegral_add_right _ (hm_sec _),
          lintegral_add_right _ (hm_sec _)]
    _ ≤ 1 + φStar β t n +
          2 * ENNReal.ofReal (t * v.1) *
            (φStar β t n +
              ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) := by
        have hprob1 : (∫⁻ _ in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            (1 : ℝ≥0∞) ∂roadPoissonLaw β) ≤ 1 := by
          rw [setLIntegral_one]; exact prob_le_one
        rw [hS2_eq_S1]
        have h2 : (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
              ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
            (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
              ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β) ≤
            2 * ENNReal.ofReal (t * v.1) *
              (φStar β t n +
                ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) := by
          rw [← two_mul, mul_assoc]
          exact mul_le_mul_right hS1 2
        calc (∫⁻ _ in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                (1 : ℝ≥0∞) ∂roadPoissonLaw β) +
              (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
              (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
              (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞)
                ∂roadPoissonLaw β)
          _ = (∫⁻ _ in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                (1 : ℝ≥0∞) ∂roadPoissonLaw β) +
              (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                ((B π ∩ isTree_tree3.sector root3 (lineOffVert hgeo 0)).encard : ℝ≥0∞)
                ∂roadPoissonLaw β) +
              ((∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                  ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β) +
                (∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                  ((B π ∩ lineTail γ 1).encard : ℝ≥0∞) ∂roadPoissonLaw β)) := by ring
          _ ≤ (1 + φStar β t n) +
              2 * ENNReal.ofReal (t * v.1) *
                (φStar β t n +
                  ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v, φVal β t n r.2 ∂roadIntensity β) :=
              add_le_add (add_le_add hprob1 hS3) h2

private lemma lintegral_Ioi_rpow_tail_aux {β' a : ℝ} (hβ' : 1 < β') (ha : 0 < a) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal ((β' - 1) * x ^ (-β')) ∂volume =
      ENNReal.ofReal (a ^ (-(β' - 1))) := by
  have hβ1 : 0 < β' - 1 := sub_pos.mpr hβ'
  have hIoc (n : ℕ) :
      ∫⁻ x in Set.Ioc a (a + (n : ℝ)), ENNReal.ofReal ((β' - 1) * x ^ (-β')) ∂volume =
      ENNReal.ofReal (a ^ (-(β' - 1)) - (a + (n : ℝ)) ^ (-(β' - 1))) := by
    have hab : a ≤ a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint : IntervalIntegrable (fun x : ℝ ↦ (β' - 1) * x ^ (-β')) volume a (a + (n : ℝ)) :=
      (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id
        fun x hx ↦ Or.inl (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hx).1).ne')).intervalIntegrable
    have hval : ∫ x in a..(a + (n : ℝ)), (β' - 1) * x ^ (-β') =
        a ^ (-(β' - 1)) - (a + (n : ℝ)) ^ (-(β' - 1)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
        convert (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ hx).1).ne') (p := -(β' - 1))).neg
          using 1
        rw [show -(β' - 1) - 1 = -β' by ring]; ring) hint]; simp only [Pi.neg_apply]; ring
    rw [← hval, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hint.1 (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx ↦ mul_nonneg hβ1.le (Real.rpow_nonneg (lt_trans ha hx.1).le _))]
  have hunion : Set.Ioi a = ⋃ n : ℕ, Set.Ioc a (a + (n : ℝ)) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge (x - a); ⟨n, hx, by linarith⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((β' - 1) * x ^ (-β'))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-β')))
  have hind_eq : (Set.Ioi a).indicator f = ⨆ n : ℕ, (Set.Ioc a (a + (n : ℝ))).indicator f := by
    ext x; rw [iSup_apply]; by_cases hx : x ∈ Set.Ioi a
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hunion ▸ hx); rw [Set.indicator_of_mem hx]
      exact le_antisymm ((Set.indicator_of_mem hn f).symm.trans_le
        (@le_iSup ℝ≥0∞ ℕ _ (fun k : ℕ ↦ (Set.Ioc a (a + (k : ℝ))).indicator f x) n))
        (iSup_le fun _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl)
    · have hnot : ∀ n : ℕ, x ∉ Set.Ioc a (a + (n : ℝ)) :=
        fun n hxn ↦ hx (hunion ▸ Set.mem_iUnion.mpr ⟨n, hxn⟩); simp [hx, hnot]
  rw [← lintegral_indicator measurableSet_Ioi, hind_eq]; simp only [iSup_apply]
  rw [lintegral_iSup (fun _ ↦ hf_meas.indicator measurableSet_Ioc)
      (fun m n hmn x ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_right (by gcongr)) (fun _ ↦ zero_le) x),
    show (fun n : ℕ ↦ ∫⁻ x, (Set.Ioc a (a + (n : ℝ))).indicator f x ∂volume) =
      fun n : ℕ ↦ ENNReal.ofReal (a ^ (-(β' - 1)) - (a + (n : ℝ)) ^ (-(β' - 1))) by
      ext n; rw [lintegral_indicator measurableSet_Ioc]; exact hIoc n]
  have hsub : Tendsto (fun n : ℕ ↦ a ^ (-(β' - 1)) - (a + (n : ℝ)) ^ (-(β' - 1))) atTop
      (𝓝 (a ^ (-(β' - 1)))) := by
    simpa using tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop hβ1).comp
      (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop))
  exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal
    (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (neg_nonpos.mpr hβ1.le)) _)) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub)

private lemma setLIntegral_speedMeasure_Ioi_real {β : ℝ} (v₀ : SpeedPos) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w in Set.Ioi v₀, f w.1 ∂speedMeasure β =
      ∫⁻ x in Set.Ioi v₀.1, f x * ENNReal.ofReal ((β - 1) * x ^ (-β)) ∂volume := by
  have hmeas_emb : MeasurableEmbedding (Subtype.val : SpeedPos → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  let indW : SpeedPos → ℝ≥0∞ := (Set.Ioi v₀).indicator (fun w ↦ f w.1)
  have hindW : Measurable indW :=
    (hf.comp continuous_subtype_val.measurable).indicator measurableSet_Ioi
  rw [speedMeasure_def, ← lintegral_indicator measurableSet_Ioi]
  change ∫⁻ w, indW w ∂speedBaseMeasure.withDensity (speedDensity β) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_speedDensity β) hindW,
    ← lintegral_indicator measurableSet_Ioi]
  let g_real : ℝ → ℝ≥0∞ := fun x ↦ f x * ENNReal.ofReal ((β - 1) * x ^ (-β))
  have hg_meas : Measurable g_real := hf.mul (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_id.pow_const (-β))))
  have hmap := lintegral_map (hg_meas.indicator (measurableSet_Ioi (a := v₀.1)))
    continuous_subtype_val.measurable (μ := speedBaseMeasure)
  have hcomap : speedBaseMeasure.map (Subtype.val : SpeedPos → ℝ) =
      volume.restrict (Set.Ioi (0 : ℝ)) := by
    rw [speedBaseMeasure_def, hmeas_emb.map_comap, Subtype.range_val]
  rw [hcomap, ← lintegral_indicator measurableSet_Ioi] at hmap
  have hsub_ind : (Set.Ioi (0 : ℝ)).indicator
      ((Set.Ioi v₀.1).indicator g_real) = (Set.Ioi v₀.1).indicator g_real := by
    ext x
    by_cases hx : x ∈ Set.Ioi v₀.1
    · simp [hx, lt_trans v₀.2 hx]
    · simp [hx]
  rw [hsub_ind] at hmap
  rw [hmap]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ Set.Ioi v₀
  · have hw' : w.1 ∈ Set.Ioi v₀.1 := hw
    change speedDensity β w * indW w = (Set.Ioi v₀.1).indicator g_real w.1
    dsimp only [indW, g_real]
    rw [speedDensity_def, Set.indicator_of_mem hw', Set.indicator_of_mem hw]
    ring
  · have hw' : w.1 ∉ Set.Ioi v₀.1 := hw
    change speedDensity β w * indW w = (Set.Ioi v₀.1).indicator g_real w.1
    simp only [indW, hw, hw', not_false_eq_true, Set.indicator_of_notMem, mul_zero]

private lemma exists_small_t_tail_bound {β : ℝ} (hβ : 2 < β) :
    ∃ (t : ℝ) (ht : 0 < t), t ≤ 1 / 9 ∧
      ∫⁻ r in linePasses root3 ×ˢ Set.Ioi (⟨1 / t, one_div_pos.mpr ht⟩ : SpeedPos),
        ENNReal.ofReal r.2.1 ∂roadIntensity β ≤ 1 := by
  have hβ2 : 0 < β - 2 := sub_pos.mpr hβ
  have hβ1 : 0 < β - 1 := by linarith
  let C : ℝ := (3 / 4 : ℝ) * ((β - 1) / (β - 2))
  have hC : 0 < C := by dsimp only [C]; positivity
  let t : ℝ := min (1 / 9 : ℝ) ((1 / C) ^ (1 / (β - 2)))
  have ht : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (one_div_pos.mpr hC) _)
  refine ⟨t, ht, min_le_left _ _, ?_⟩
  let v₀ : SpeedPos := ⟨1 / t, one_div_pos.mpr ht⟩
  have hprod : ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v₀, ENNReal.ofReal r.2.1 ∂roadIntensity β =
      ENNReal.ofReal (3 / 4 : ℝ) * ∫⁻ w in Set.Ioi v₀, ENNReal.ofReal w.1 ∂speedMeasure β := by
    have hm_f : Measurable (fun w : SpeedPos ↦ ENNReal.ofReal w.1) :=
      ENNReal.measurable_ofReal.comp continuous_subtype_val.measurable
    rw [roadIntensity_def, ← Measure.prod_restrict,
      lintegral_prod_symm (fun r : Road3 ↦ ENNReal.ofReal r.2.1)
        (hm_f.comp measurable_snd).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, lineMeasure_linePasses]
    rw [lintegral_mul_const _ hm_f, mul_comm]
  rw [hprod, setLIntegral_speedMeasure_Ioi_real v₀ ENNReal.measurable_ofReal]
  let ψ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (((β - 1) - 1) * x ^ (-(β - 1)))
  have hψ : Measurable ψ := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_id.pow_const (-(β - 1))))
  have hcongr : ∫⁻ x in Set.Ioi v₀.1,
      ENNReal.ofReal x * ENNReal.ofReal ((β - 1) * x ^ (-β)) ∂volume =
      ∫⁻ x in Set.Ioi (1 / t), ENNReal.ofReal ((β - 1) / (β - 2)) * ψ x ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans (one_div_pos.mpr ht) hx
    dsimp only [ψ]
    rw [← ENNReal.ofReal_mul hx_pos.le, ← ENNReal.ofReal_mul (div_nonneg hβ1.le hβ2.le)]
    congr 1
    have hrpow : x * x ^ (-β) = x ^ (-(β - 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    calc x * ((β - 1) * x ^ (-β))
      _ = (β - 1) * (x * x ^ (-β)) := by ring
      _ = (β - 1) * x ^ (-(β - 1)) := by rw [hrpow]
      _ = (β - 1) / (β - 2) * ((β - 1 - 1) * x ^ (-(β - 1))) := by
          have hne : β - 2 ≠ 0 := hβ2.ne'
          field_simp [hne]; ring
  rw [hcongr, lintegral_const_mul _ hψ,
    lintegral_Ioi_rpow_tail_aux (by linarith : 1 < β - 1) (one_div_pos.mpr ht)]
  rw [← ENNReal.ofReal_mul (div_nonneg hβ1.le hβ2.le),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  refine ENNReal.ofReal_le_one.mpr ?_
  have hrpow_t : (1 / t) ^ (-((β - 1) - 1)) = t ^ (β - 2) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul ht.le]
    congr 1; ring
  rw [hrpow_t]
  have hCt : t ^ (β - 2) ≤ 1 / C := by
    calc t ^ (β - 2) ≤ ((1 / C) ^ (1 / (β - 2))) ^ (β - 2) :=
          Real.rpow_le_rpow ht.le (min_le_right _ _) hβ2.le
      _ = (1 / C) ^ ((1 / (β - 2)) * (β - 2)) :=
          (Real.rpow_mul (one_div_nonneg.mpr hC.le) _ _).symm
      _ = 1 / C := by rw [one_div_mul_cancel hβ2.ne', Real.rpow_one]
  calc (3 / 4 : ℝ) * ((β - 1) / (β - 2) * t ^ (β - 2))
    _ = C * t ^ (β - 2) := by dsimp only [C]; ring
    _ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left hCt hC.le
    _ = 1 := mul_one_div_cancel hC.ne'

private lemma φVal_le_self_and_φStar_le_two {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) (ht9 : t ≤ 1 / 9)
    (htail : ∫⁻ r in linePasses root3 ×ˢ Set.Ioi (⟨1 / t, one_div_pos.mpr ht⟩ : SpeedPos),
      ENNReal.ofReal r.2.1 ∂roadIntensity β ≤ 1) (n : ℕ) :
    (∀ v : SpeedPos, 1 / t ≤ v.1 → φVal β t n v ≤ ENNReal.ofReal v.1) ∧ φStar β t n ≤ 2 := by
  let v₀ : SpeedPos := ⟨1 / t, one_div_pos.mpr ht⟩
  have h9_le : (9 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  induction n with
  | zero =>
    have hball0 (π : Measure Road3) :
        (({x ∈ (isTree_tree3.ballFinset root3 0 : Set Tree3) |
          drivingDist π root3 x ≤ t ∧ edrivingDist π root3 x < ⊤}.encard : ℝ≥0∞)) ≤ 1 := by
      have hsub : {x ∈ (isTree_tree3.ballFinset root3 0 : Set Tree3) |
          drivingDist π root3 x ≤ t ∧ edrivingDist π root3 x < ⊤} ⊆ {root3} := by
        intro x hx
        have hb := hx.1
        rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, tree3.vertexLength_def] at hb
        exact Set.mem_singleton_iff.mpr ((isTree_tree3.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp hb)).symm)
      exact (ENat.toENNReal_mono (Set.encard_mono hsub)).trans_eq
        (by rw [Set.encard_singleton, ENat.toENNReal_one])
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · calc φVal β t 0 v
        _ ≤ ∫⁻ _ in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
              (1 : ℝ≥0∞) ∂roadPoissonLaw β :=
            setLIntegral_mono measurable_const fun π _ ↦ hball0 _
        _ ≤ 1 := by rw [setLIntegral_one]; exact prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal v.1 := ENNReal.ofReal_le_ofReal (by linarith)
    · calc φStar β t 0
        _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂roadPoissonLaw β := lintegral_mono hball0
        _ = 1 := by simp
        _ ≤ 2 := by norm_num
  | succ n ih =>
    have hval_succ : ∀ v : SpeedPos, 1 / t ≤ v.1 → φVal β t (n + 1) v ≤ ENNReal.ofReal v.1 := by
      intro v hv
      have hv_ge9 : (9 : ℝ) ≤ v.1 := le_trans h9_le hv
      have htail_v : ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v,
          φVal β t n r.2 ∂roadIntensity β ≤ 1 := by
        refine (setLIntegral_mono_ae' ((measurableSet_linePasses root3).prod measurableSet_Ioi)
          (Eventually.of_forall fun r hr ↦ ih.1 r.2 (le_trans hv hr.2.le))).trans ?_
        exact (lintegral_mono_set (Set.prod_mono_right fun _ hw ↦ lt_of_le_of_lt hv hw)).trans
          htail
      calc φVal β t (n + 1) v
        _ ≤ 1 + φStar β t n + 2 * ENNReal.ofReal (t * v.1) *
              (φStar β t n + ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v,
                φVal β t n r.2 ∂roadIntensity β) :=
            φVal_succ_le_recurrence hβ ht n hv
        _ ≤ 1 + 2 + 2 * ENNReal.ofReal (t * v.1) * (2 + 1) :=
            add_le_add (add_le_add le_rfl ih.2)
              (mul_le_mul_right (add_le_add ih.2 htail_v) _)
        _ = ENNReal.ofReal (3 + 6 * (t * v.1)) := by
            have h3 : (1 : ℝ≥0∞) + 2 = ENNReal.ofReal 3 := by norm_num
            have h6 : (2 : ℝ≥0∞) * ENNReal.ofReal (t * v.1) * (2 + 1) =
                ENNReal.ofReal (6 * (t * v.1)) := by
              have hmul6 : (2 : ℝ≥0∞) * (2 + 1) = ENNReal.ofReal 6 := by norm_num
              calc (2 : ℝ≥0∞) * ENNReal.ofReal (t * v.1) * (2 + 1)
                _ = ((2 : ℝ≥0∞) * (2 + 1)) * ENNReal.ofReal (t * v.1) := by ring
                _ = ENNReal.ofReal 6 * ENNReal.ofReal (t * v.1) := by rw [hmul6]
                _ = ENNReal.ofReal (6 * (t * v.1)) :=
                    (ENNReal.ofReal_mul (by norm_num)).symm
            rw [ENNReal.ofReal_add (by norm_num)
              (mul_nonneg (by norm_num) (mul_nonneg ht.le v.2.le)), ← h3, ← h6]
        _ ≤ ENNReal.ofReal v.1 := by
            refine ENNReal.ofReal_le_ofReal ?_
            have htv : t * v.1 ≤ (1 / 9 : ℝ) * v.1 := mul_le_mul_of_nonneg_right ht9 v.2.le
            linarith
    refine ⟨hval_succ, ?_⟩
    rw [φStar_eq_lintegral_φVal hβ t (n + 1)]
    have huniv_eq : linePasses root3 ×ˢ (Set.univ : Set SpeedPos) =
        (linePasses root3 ×ˢ Set.Iio v₀) ∪ (linePasses root3 ×ˢ Set.Ici v₀) := by
      ext r; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Iio,
        Set.mem_Ici]; exact ⟨fun h ↦ (lt_or_ge r.2 v₀).imp (fun hlt ↦ ⟨h, hlt⟩)
          (fun hge ↦ ⟨h, hge⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (linePasses root3 ×ˢ Set.Iio v₀) (linePasses root3 ×ˢ Set.Ici v₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2
    rw [huniv_eq, lintegral_union
      ((measurableSet_linePasses root3).prod measurableSet_Ici) hdisj]
    have hlow : ∫⁻ r in linePasses root3 ×ˢ Set.Iio v₀,
        φVal β t (n + 1) r.2 ∂roadIntensity β ≤ 1 := by
      calc ∫⁻ r in linePasses root3 ×ˢ Set.Iio v₀, φVal β t (n + 1) r.2 ∂roadIntensity β
        _ = ∫⁻ r in linePasses root3 ×ˢ Set.Iio v₀,
              roadPoissonLaw β {π | fastestSpeedAt π root3 < ENNReal.ofReal r.2.1}
              ∂roadIntensity β :=
            setLIntegral_congr_fun ((measurableSet_linePasses root3).prod measurableSet_Iio)
              fun r hr ↦ φVal_eq_prob_of_lt_inv β ht (n + 1) hr.2
        _ ≤ ∫⁻ r in linePasses root3 ×ˢ Set.univ,
              roadPoissonLaw β {π | fastestSpeedAt π root3 < ENNReal.ofReal r.2.1}
              ∂roadIntensity β :=
            lintegral_mono_set (Set.prod_mono_right fun _ _ ↦ trivial)
        _ = 1 := lintegral_roadIntensity_prob_fastestSpeedAt_lt hβ
    have hhigh : ∫⁻ r in linePasses root3 ×ˢ Set.Ici v₀,
        φVal β t (n + 1) r.2 ∂roadIntensity β ≤ 1 := by
      have hIci_eq : linePasses root3 ×ˢ Set.Ici v₀ =
          (linePasses root3 ×ˢ {v₀}) ∪ (linePasses root3 ×ˢ Set.Ioi v₀) := by
        ext r; simp only [Set.mem_prod, Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_Ioi, le_iff_eq_or_lt, eq_comm]; tauto
      have hnull : roadIntensity β (linePasses root3 ×ˢ {v₀}) = 0 := by
        rw [roadIntensity_def, Measure.prod_prod, speedMeasure_singleton, mul_zero]
      have hdisj2 : Disjoint (linePasses root3 ×ˢ {v₀}) (linePasses root3 ×ˢ Set.Ioi v₀) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          ne_of_lt (Subtype.coe_lt_coe.mpr h2.2)
            (congrArg Subtype.val (Set.mem_singleton_iff.mp h1.2)).symm
      calc ∫⁻ r in linePasses root3 ×ˢ Set.Ici v₀, φVal β t (n + 1) r.2 ∂roadIntensity β
        _ ≤ ∫⁻ r in linePasses root3 ×ˢ Set.Ici v₀, ENNReal.ofReal r.2.1 ∂roadIntensity β :=
            setLIntegral_mono_ae' ((measurableSet_linePasses root3).prod measurableSet_Ici)
              (Eventually.of_forall fun r hr ↦ hval_succ r.2 hr.2)
        _ = ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v₀, ENNReal.ofReal r.2.1 ∂roadIntensity β := by
            rw [hIci_eq, lintegral_union
              ((measurableSet_linePasses root3).prod measurableSet_Ioi) hdisj2,
              setLIntegral_measure_zero (linePasses root3 ×ˢ {v₀}) _ hnull, zero_add]
        _ ≤ 1 := htail
    calc (∫⁻ r in linePasses root3 ×ˢ Set.Iio v₀, φVal β t (n + 1) r.2 ∂roadIntensity β) +
          (∫⁻ r in linePasses root3 ×ˢ Set.Ici v₀, φVal β t (n + 1) r.2 ∂roadIntensity β)
      _ ≤ 1 + 1 := add_le_add hlow hhigh
      _ = 2 := by norm_num

/-- **Proposition 3** (`\label{prop:noexplosion}`, `3_1.tex:445-448`): for every $\beta > 2$,
there exists $t > 0$ such that
$$\mathbb{E}\bigl[\#\{x \in \mathbb{T} : T(\varnothing, x) \le t\}\bigr] \le 2.$$ -/
theorem prop_3_no_explosion {β : ℝ} (hβ : 2 < β) :
    ∃ t > 0,
      (∫⁻ π, ({x : Tree3 | drivingDist π root3 x ≤ t ∧
        edrivingDist π root3 x < ⊤}.encard : ℝ≥0∞) ∂roadPoissonLaw β) ≤ 2 := by
  obtain ⟨t, ht, ht9, htail⟩ := exists_small_t_tail_bound hβ
  refine ⟨t, ht, ?_⟩
  have heq : (fun π : Measure Road3 ↦ ({x : Tree3 | drivingDist π root3 x ≤ t ∧
      edrivingDist π root3 x < ⊤}.encard : ℝ≥0∞)) =
      fun π ↦ ⨆ n : ℕ, ((drivingBallIn π root3 t
        (isTree_tree3.ballFinset root3 n)).encard : ℝ≥0∞) := by
    ext π
    exact encard_drivingBall_eq_iSup π root3 t
  have hm_ball (n : ℕ) : Measurable (fun π : Measure Road3 ↦
      ((drivingBallIn π root3 t (isTree_tree3.ballFinset root3 n)).encard : ℝ≥0∞)) :=
    measurable_encard_drivingBallIn measurable_id root3 t (isTree_tree3.ballFinset root3 n)
  have hmono : Monotone (fun n : ℕ ↦ fun π : Measure Road3 ↦
      ((drivingBallIn π root3 t (isTree_tree3.ballFinset root3 n)).encard : ℝ≥0∞)) := by
    intro m n hmn π
    refine ENat.toENNReal_mono (Set.encard_mono fun y hy ↦ ⟨?_, hy.2⟩)
    have hy' := hy.1
    rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff] at hy' ⊢
    exact hy'.trans hmn
  rw [heq, lintegral_iSup hm_ball hmono]
  exact iSup_le fun n ↦ (φVal_le_self_and_φStar_le_two (by linarith) ht ht9 htail n).2

/-- Corollary of Proposition 3: for $\beta > 2$, there exists $t > 0$ such that the driving-distance
ball $\{x \in \mathbb{T} : T(\varnothing, x) \le t\}$ is almost surely finite. -/
theorem ae_finite_drivingBall_of_two_lt {β : ℝ} (hβ : 2 < β) :
    ∃ t > 0, ∀ᵐ π ∂roadPoissonLaw β,
      {x : Tree3 | drivingDist π root3 x ≤ t ∧ edrivingDist π root3 x < ⊤}.Finite := by
  obtain ⟨t, ht, hle⟩ := prop_3_no_explosion hβ
  refine ⟨t, ht, ?_⟩
  have hm : Measurable (fun π : Measure Road3 ↦ ((drivingBall π root3 t).encard : ℝ≥0∞)) :=
    measurable_encard_drivingBall measurable_id root3 t
  have hae := ae_lt_top hm (lt_of_le_of_lt hle (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  refine hae.mono fun π hπ ↦ ?_
  rw [← Set.encard_lt_top_iff]
  exact ENat.toENNReal_lt.mp hπ

/-- Non-explosion for $\beta > 2$ (`\label{prop:noexplosion}`): almost surely there is no ray
$(\varnothing = x_0, x_1, \dots)$ with $\sum_{n \ge 1} T(x_{n-1}, x_n) < \infty$. -/
theorem ae_not_exists_explosive_ray_of_two_lt {β : ℝ} (hβ : 2 < β) :
    ∀ᵐ π ∂roadPoissonLaw β,
      ¬ ∃ ξ : Boundary3, Summable (fun n ↦ drivingDist π (ξ n) (ξ (n + 1))) :=
  no_explosion_of_ae_finite_drivingBall (by linarith) (ae_finite_drivingBall_of_two_lt hβ)


/-- **Theorem 2 (`\label{thm:explosion}`, `3_1.tex:131-137`)**: the explosion phenomenon for the
Poisson process of roads on $\mathbb{T}$ undergoes a phase transition at $\beta = 2$:
- for $1 < \beta < 2$, almost surely there exists an infinite geodesic ray
  $(\varnothing = x_0, x_1, \dots)$ with $\sum_{n \ge 0} T(x_n, x_{n+1}) < \infty$;
- for $\beta > 2$, almost surely every infinite geodesic ray $(\varnothing = x_0, x_1, \dots)$
  has $\sum_{n \ge 0} T(x_n, x_{n+1}) = \infty$. -/
theorem theorem_2_explosion {β : ℝ} (hβ : 1 < β) :
    (β < 2 → ∀ᵐ π ∂roadPoissonLaw β,
      ∃ ξ : Boundary3, Summable (fun n ↦ drivingDist π (ξ n) (ξ (n + 1)))) ∧
    (2 < β → ∀ᵐ π ∂roadPoissonLaw β,
      ¬ ∃ ξ : Boundary3, Summable (fun n ↦ drivingDist π (ξ n) (ξ (n + 1)))) :=
  ⟨fun hβ2 ↦ ae_exists_explosive_ray_of_lt_two hβ hβ2,
   fun hβ2 ↦ ae_not_exists_explosive_ray_of_two_lt hβ2⟩

end PropositionThree

/-! ### 4. Critical Case $\beta = 2$: Infinite Expected Ball (`3_1.tex:742-747`) -/

section CriticalTwo

private lemma edrivingDist_add_dirac_line_int_le {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) (m : ℤ) :
    edrivingDist (π + Measure.dirac (ℓ, v)) root3 (γ m) ≤
      ENNReal.ofReal ((m.natAbs : ℝ) / v.1) := by
  let π' := π + Measure.dirac (ℓ, v)
  suffices h : ∀ (k : ℕ) (z : ℤ), z.natAbs = k →
      edrivingDist π' root3 (γ z) ≤ ENNReal.ofReal ((k : ℝ) / v.1) from
    h m.natAbs m rfl
  intro k
  induction k with
  | zero =>
    intro z hz
    have hz0 : z = 0 := Int.natAbs_eq_zero.mp hz
    rw [hz0, hzero, edrivingDist_self]; simp
  | succ k ih =>
    intro z hz
    let z' : ℤ := if 0 ≤ z then z - 1 else z + 1
    have hz'_abs : z'.natAbs = k := by
      dsimp only [z']; split_ifs <;> omega
    have hadj : tree3.Adj (γ z') (γ z) := by
      rw [← tree3.dist_eq_one_iff_adj, hgeo]
      dsimp only [z']; split_ifs <;> omega
    have hmem_supp : γ z' ∈ (isTree_tree3.uniquePath root3 (γ z)).support := by
      rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq,
        ← hzero, hgeo, hgeo, hgeo]
      dsimp only [z']; split_ifs <;> omega
    have hspd : ENNReal.ofReal v.1 ≤ fastestSpeedBetween π' (γ z') (γ z) := by
      refine ofReal_le_fastestSpeedIn_of_mem
        (E := linePassesBoth (γ z') (γ z) ×ˢ Set.univ) (r := (ℓ, v))
        ⟨⟨mem_linePasses_iff.mpr (hrange ▸ ⟨z', rfl⟩),
          mem_linePasses_iff.mpr (hrange ▸ ⟨z, rfl⟩)⟩, trivial⟩ ?_
      rw [add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
      exact lt_of_lt_of_le zero_lt_one le_add_self
    have hinv : (fastestSpeedBetween π' (γ z') (γ z))⁻¹ ≤ ENNReal.ofReal (v.1)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos v.2]
      exact ENNReal.inv_le_inv.mpr hspd
    rw [edrivingDist_add_of_mem_uniquePath π' hmem_supp, edrivingDist_of_adj π' hadj]
    calc edrivingDist π' root3 (γ z') + (fastestSpeedBetween π' (γ z') (γ z))⁻¹
      _ ≤ ENNReal.ofReal ((k : ℝ) / v.1) + ENNReal.ofReal (v.1)⁻¹ :=
          add_le_add (ih z' hz'_abs) hinv
      _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / v.1) := by
          rw [← ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg k) v.2.le)
            (inv_nonneg.mpr v.2.le)]
          congr 1; push_cast; ring

private lemma lintegral_Ioi_inv_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ioi a, ENNReal.ofReal x⁻¹ ∂volume = ⊤ := by
  let I (n : ℕ) : Set ℝ := Set.Ioc (a + (n : ℝ)) (a + ((n + 1 : ℕ) : ℝ))
  have hsub : (⋃ n : ℕ, I n) ⊆ Set.Ioi a := by
    refine Set.iUnion_subset fun n x hx ↦ ?_
    rcases hx with ⟨hx1, _⟩
    exact lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg n)) hx1
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    rcases hxm with ⟨_, hm2⟩
    rcases hxn with ⟨hn1, _⟩
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
    linarith
  have hge_tsum : ∑' n : ℕ, ENNReal.ofReal ((a + ((n + 1 : ℕ) : ℝ))⁻¹) ≤
      ∫⁻ x in Set.Ioi a, ENNReal.ofReal x⁻¹ ∂volume := by
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
    refine tsum_le_tsum (Pi.le_def.mpr fun n ↦ ?_)
    have hmono : ∫⁻ _ in I n, ENNReal.ofReal ((a + ((n + 1 : ℕ) : ℝ))⁻¹) ∂volume ≤
        ∫⁻ x in I n, ENNReal.ofReal x⁻¹ ∂volume := by
      refine setLIntegral_mono (ENNReal.measurable_ofReal.comp measurable_id.inv) fun x hx ↦ ?_
      rcases hx with ⟨hx1, hx2⟩
      have hx_pos : 0 < x :=
        lt_trans ha (lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg n)) hx1)
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hx_pos hx2)
    rw [setLIntegral_const, Real.volume_Ioc] at hmono
    have hvol1 : ENNReal.ofReal ((a + ((n + 1 : ℕ) : ℝ)) - (a + (n : ℝ))) = 1 := by
      rw [show (a + ((n + 1 : ℕ) : ℝ)) - (a + (n : ℝ)) = 1 by push_cast; ring, ENNReal.ofReal_one]
    rwa [hvol1, mul_one] at hmono
  refine eq_top_iff.mpr (le_trans ?_ hge_tsum)
  by_contra hlt_top
  push Not at hlt_top
  have hsum_real : Summable (fun n : ℕ ↦ (a + ((n + 1 : ℕ) : ℝ))⁻¹) :=
    ENNReal.summable_toReal hlt_top.ne |> fun h ↦ by
      refine h.congr fun n ↦ ?_
      exact ENNReal.toReal_ofReal (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have hsum_nat : Summable (fun n : ℕ ↦ (((N + 1 + n : ℕ) : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_real
    refine inv_anti₀ (by positivity) ?_
    push_cast; linarith
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N + 1)).mp
    (by simpa [add_comm, add_left_comm, add_assoc] using hsum_nat))

/-- Critical $\beta = 2$ remark (`subsec:open`, `3_1.tex:742-747`): at $\beta = 2$,
$$\mathbb{E}\bigl[\#\{x \in \mathbb{T} : T(\varnothing, x) \le t\}\bigr] = \infty$$
for every $t > 0$. -/
theorem lintegral_drivingBall_eq_top_at_two {t : ℝ} (ht : 0 < t) :
    ∫⁻ π, ({x : Tree3 | drivingDist π root3 x ≤ t ∧
      edrivingDist π root3 x < ⊤}.encard : ℝ≥0∞) ∂roadPoissonLaw 2 = ⊤ := by
  let v₀ : SpeedPos := ⟨1 / t, one_div_pos.mpr ht⟩
  let c : ℝ := Real.exp (-((3 / 4 : ℝ) * t))
  have hc_pos : 0 < c := Real.exp_pos _
  have hmecke := lintegral_fastestRoadAt (by norm_num : (1 : ℝ) < 2) root3
    (measurable_encard_drivingBall measurable_snd root3 t)
  simp_rw [← drivingBall_def]
  rw [hmecke]
  refine eq_top_iff.mpr ?_
  have hrestrict : ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v₀,
      ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal r.2.1},
        ((drivingBall (π + Measure.dirac r) root3 t).encard : ℝ≥0∞)
        ∂roadPoissonLaw 2 ∂roadIntensity 2 ≤
      ∫⁻ r in linePasses root3 ×ˢ Set.univ,
        ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal r.2.1},
          ((drivingBall (π + Measure.dirac r) root3 t).encard : ℝ≥0∞)
          ∂roadPoissonLaw 2 ∂roadIntensity 2 :=
    lintegral_mono_set (Set.prod_mono_right fun _ _ ↦ trivial)
  refine le_trans ?_ hrestrict
  have hlower_r : ∀ r ∈ linePasses root3 ×ˢ Set.Ioi v₀,
      ENNReal.ofReal (c * t) * ENNReal.ofReal r.2.1 ≤
        ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal r.2.1},
          ((drivingBall (π + Measure.dirac r) root3 t).encard : ℝ≥0∞)
          ∂roadPoissonLaw 2 := by
    rintro ⟨ℓ, v⟩ ⟨hℓ, hv⟩
    have hv_gt : 1 / t < v.1 := hv
    obtain ⟨γ, hgeo, hrange, hzero⟩ := exists_line_geodesic_through_root3 (mem_linePasses_iff.mp hℓ)
    let k := ⌊t * v.1⌋₊
    have hpt (π : Measure Road3) :
        ENNReal.ofReal (t * v.1) ≤
          ((drivingBall (π + Measure.dirac (ℓ, v)) root3 t).encard : ℝ≥0∞) := by
      let S_int : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
      have himg_sub : (S_int.image γ : Set Tree3) ⊆
          drivingBall (π + Measure.dirac (ℓ, v)) root3 t := by
        intro y hy
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hm_abs : (m.natAbs : ℝ) ≤ (k : ℝ) := by
          simp only [S_int, Finset.mem_Icc] at hm
          exact_mod_cast (show m.natAbs ≤ k by omega)
        have hed := edrivingDist_add_dirac_line_int_le hgeo hrange hzero π v m
        have hle_t : edrivingDist (π + Measure.dirac (ℓ, v)) root3 (γ m) ≤ ENNReal.ofReal t := by
          refine hed.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [div_le_iff₀ v.2]
          exact hm_abs.trans (Nat.floor_le (mul_nonneg ht.le v.2.le))
        exact ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_t).trans_eq
          (ENNReal.toReal_ofReal ht.le), hle_t.trans_lt ENNReal.ofReal_lt_top⟩
      have hcard_img : (S_int.image γ).card = 2 * k + 1 := by
        rw [Finset.card_image_of_injective _ (fun m n hmn ↦ by
          have hd : tree3.dist (γ m) (γ n) = 0 := by rw [hmn, SimpleGraph.dist_self]
          rw [hgeo] at hd; omega), Int.card_Icc]
        omega
      have hlt_2k1 : t * v.1 ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (t * v.1)
        push_cast at hlt ⊢; linarith
      calc ENNReal.ofReal (t * v.1)
        _ ≤ ENNReal.ofReal ((2 * k + 1 : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hlt_2k1
        _ = ((S_int.image γ).card : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast, hcard_img]
        _ ≤ ((drivingBall (π + Measure.dirac (ℓ, v)) root3 t).encard : ℝ≥0∞) := by
            have h1 := Set.encard_mono himg_sub
            rw [Set.encard_coe_eq_coe_finsetCard] at h1
            exact ENat.toENNReal_mono h1
    have hprob_ge : ENNReal.ofReal c ≤
        roadPoissonLaw 2 {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1} := by
      have hreal := roadPoissonLaw_real_fastestSpeedAt_lt (by norm_num : (1 : ℝ) < 2) root3 v
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change c ≤ (roadPoissonLaw 2).real {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1}
      rw [hreal]
      refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      rw [show -(2 - 1 : ℝ) = -1 by ring, Real.rpow_neg_one]
      have hinv_lt : v.1⁻¹ < t := (inv_lt_comm₀ ht v.2).mp (by simpa [one_div] using hv_gt)
      exact hinv_lt.le
    calc ENNReal.ofReal (c * t) * ENNReal.ofReal v.1
      _ = ENNReal.ofReal (t * v.1) * ENNReal.ofReal c := by
          rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_mul ht.le]; ring
      _ ≤ ENNReal.ofReal (t * v.1) *
            roadPoissonLaw 2 {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1} :=
          mul_le_mul_right hprob_ge _
      _ ≤ ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
            ((drivingBall (π + Measure.dirac (ℓ, v)) root3 t).encard : ℝ≥0∞)
            ∂roadPoissonLaw 2 := by
          calc ENNReal.ofReal (t * v.1) *
                roadPoissonLaw 2 {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1}
            _ = ∫⁻ _ in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                  ENNReal.ofReal (t * v.1) ∂roadPoissonLaw 2 := by
                rw [setLIntegral_const, mul_comm]
            _ ≤ ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
                  ((drivingBall (π + Measure.dirac (ℓ, v)) root3 t).encard : ℝ≥0∞)
                  ∂roadPoissonLaw 2 :=
                setLIntegral_mono (measurable_encard_drivingBall
                  (measurable_id.add measurable_const) root3 t) fun π _ ↦ hpt π
  refine le_trans ?_ (setLIntegral_mono_ae'
    ((measurableSet_linePasses root3).prod measurableSet_Ioi) (Eventually.of_forall hlower_r))
  have hprod : ∫⁻ r in linePasses root3 ×ˢ Set.Ioi v₀,
      ENNReal.ofReal (c * t) * ENNReal.ofReal r.2.1 ∂roadIntensity 2 =
      ENNReal.ofReal (3 / 4 : ℝ) * (ENNReal.ofReal (c * t) *
        ∫⁻ w in Set.Ioi v₀, ENNReal.ofReal w.1 ∂speedMeasure 2) := by
    have hm_val : Measurable (fun w : SpeedPos ↦ ENNReal.ofReal w.1) :=
      ENNReal.measurable_ofReal.comp continuous_subtype_val.measurable
    have hm_f : Measurable (fun w : SpeedPos ↦ ENNReal.ofReal (c * t) * ENNReal.ofReal w.1) :=
      measurable_const.mul hm_val
    rw [roadIntensity_def, ← Measure.prod_restrict,
      lintegral_prod_symm (fun r : Road3 ↦ ENNReal.ofReal (c * t) * ENNReal.ofReal r.2.1)
        (hm_f.comp measurable_snd).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, lineMeasure_linePasses]
    rw [lintegral_mul_const _ hm_f, lintegral_const_mul _ hm_val]
    ring
  rw [hprod, setLIntegral_speedMeasure_Ioi_real v₀ ENNReal.measurable_ofReal]
  have hcongr : ∫⁻ x in Set.Ioi v₀.1,
      ENNReal.ofReal x * ENNReal.ofReal ((2 - 1) * x ^ (-(2 : ℝ))) ∂volume =
      ∫⁻ x in Set.Ioi (1 / t), ENNReal.ofReal x⁻¹ ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans (one_div_pos.mpr ht) hx
    rw [← ENNReal.ofReal_mul hx_pos.le]
    congr 1
    have hrpow : x ^ (-(2 : ℝ)) = (x ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hrpow, sq]
    norm_num
    field_simp [hx_pos.ne']
  rw [hcongr, lintegral_Ioi_inv_eq_top (one_div_pos.mpr ht),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hc_pos ht)).ne',
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']

end CriticalTwo


end Papers.arxiv_2310_09286
