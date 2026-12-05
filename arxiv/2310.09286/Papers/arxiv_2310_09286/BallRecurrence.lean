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

public import Papers.arxiv_2310_09286.RoadPalmCalculus

/-!
# Truncated Driving-Distance Ball Expectations and Branch Decompositions

Preliminary recurrence infrastructure for Proposition 3 (`\label{prop:noexplosion}`,
`3_1.tex:445-645`) of Guillaume Blanc, *Percolation with invariant Poisson processes of lines
in the $3$-regular tree* (`arXiv:2310.09286v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.09286».drivingBall`, `Papers.«arxiv-2310.09286».drivingBallIn`:
  driving-distance balls $\{y \in \mathbb{T} : T(x, y) \le t\}$ and finite restrictions.
- `Papers.«arxiv-2310.09286».φStar`, `Papers.«arxiv-2310.09286».φVal`: truncated ball
  expectation $\varphi_n^*$ and Palm-conditioned expectation $\varphi_n(v)$.
- `Papers.«arxiv-2310.09286».φStar_eq_any_vertex`,
  `Papers.«arxiv-2310.09286».φVal_eq_any_line_vertex`: automorphism invariance of $\varphi_n^*$
  and $\varphi_n(v)$ across vertices and pointed lines $(\ell, x)$.
- `Papers.«arxiv-2310.09286».lintegral_roadIntensity_prob_fastestSpeedAt_lt`,
  `Papers.«arxiv-2310.09286».φStar_eq_lintegral_φVal`,
  `Papers.«arxiv-2310.09286».φVal_eq_prob_of_lt_inv`: Slivnyak--Mecke normalization, the
  representation $\varphi_n^* = \int \varphi_n(v)\,\mathrm{d}\nu(\ell, v)$, and the
  small-speed evaluation $\varphi_n(v) = \mathbb{P}(V_\varnothing < v)$ for $v < 1/t$.
- `Papers.«arxiv-2310.09286».pointwise_lineTail_bound`: pointwise branch-decomposition and
  rewiring bound along a geodesic ray of a line $\ell$ through `root3`.

## Source correspondence

- `3_1.tex`, Section 3.2.1 (`\label{subsubsec:noexplosion}`,
  lines 445--645).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_09286


/-! ### 1. Truncated Ball Expectations $\varphi_n^*, \varphi_n(v)$ and Automorphism Invariance -/

section BallExpectations

private lemma linePasses_nonempty (x : Tree3) : (linePasses x).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have h0 := lineMeasure_linePasses x
  rw [hemp, measure_empty] at h0
  exact lt_irrefl _ (h0 ▸ (ENNReal.ofReal_pos.mpr (by norm_num) :
    (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 4 : ℝ)))

/-- The canonical default line `defaultLineAt x` indeed passes through `x`. -/
theorem defaultLineAt_mem_linePasses (x : Tree3) : defaultLineAt x ∈ linePasses x :=
  (linePasses_nonempty x).choose_spec

/-- Extended driving distance across a single edge equals the inverse fastest edge speed. -/
theorem edrivingDist_of_adj (π : Measure Road3) {u w : Tree3} (hadj : tree3.Adj u w) :
    edrivingDist π u w = (fastestSpeedBetween π u w)⁻¹ := by
  have hpath : (Walk.cons hadj Walk.nil : tree3.Walk u w).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by rw [Walk.support_nil, List.mem_singleton]; exact hadj.ne)
  rw [edrivingDist_def, ← isTree_tree3.uniquePath_eq_of_isPath hpath,
    walkEdrivingDist_cons, walkEdrivingDist_nil, add_zero]

/-- The driving-distance ball $\{y \in \mathbb{T} : T(x, y) \le t\}$ of radius `t` around `x`. -/
def drivingBall (π : Measure Road3) (x : Tree3) (t : ℝ) : Set Tree3 :=
  {y : Tree3 | drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤}

/-- Definitional characterization of `drivingBall`. -/
theorem drivingBall_def (π : Measure Road3) (x : Tree3) (t : ℝ) :
    drivingBall π x t = {y : Tree3 | drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤} := rfl

/-- Restriction of the driving-distance ball of radius `t` around `x` to a finite vertex set `S`. -/
def drivingBallIn (π : Measure Road3) (x : Tree3) (t : ℝ) (S : Finset Tree3) : Set Tree3 :=
  {y ∈ (S : Set Tree3) | drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤}

/-- Membership characterization for `drivingBallIn`. -/
@[simp] theorem mem_drivingBallIn_iff {π : Measure Road3} {x : Tree3} {t : ℝ}
    {S : Finset Tree3} {y : Tree3} :
    y ∈ drivingBallIn π x t S ↔ y ∈ S ∧ drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤ := Iff.rfl

private lemma encard_drivingBallIn_eq_sum (π : Measure Road3) (x : Tree3) (t : ℝ)
    (S : Finset Tree3) :
    ((drivingBallIn π x t S).encard : ℝ≥0∞) =
      ∑ y ∈ S, {μ : Measure Road3 | drivingDist μ x y ≤ t ∧ edrivingDist μ x y < ⊤}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) π := by
  classical
  have hfin : (drivingBallIn π x t S).Finite := S.finite_toSet.subset fun _ hy ↦ hy.1
  have htoFin : hfin.toFinset =
      S.filter (fun y ↦ drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤) := by
    ext y; simp [drivingBallIn]
  rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, htoFin, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤ <;> simp [hy]

/-- Measurability of the cardinality of a finitely restricted driving-distance ball. -/
theorem measurable_encard_drivingBallIn {α : Type*} [MeasurableSpace α]
    {Ψ : α → Measure Road3} (hΨ : Measurable Ψ) (x : Tree3) (t : ℝ) (S : Finset Tree3) :
    Measurable (fun a : α ↦ ((drivingBallIn (Ψ a) x t S).encard : ℝ≥0∞)) := by
  have heq : (fun a : α ↦ ((drivingBallIn (Ψ a) x t S).encard : ℝ≥0∞)) =
      fun a ↦ ∑ y ∈ S,
        {μ : Measure Road3 | drivingDist μ x y ≤ t ∧ edrivingDist μ x y < ⊤}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (Ψ a) := by
    ext a; exact encard_drivingBallIn_eq_sum (Ψ a) x t S
  rw [heq]
  refine Finset.measurable_sum S fun y _ ↦ (measurable_const.indicator ?_).comp hΨ
  exact (measurableSet_le (measurable_drivingDist x y) measurable_const).inter
    (measurableSet_lt (measurable_edrivingDist x y) measurable_const)

private lemma finset_subset_of_monotone {α : Type*} {A : ℕ → Set α} (hmono : Monotone A)
    (s : Finset α) (hsub : (s : Set α) ⊆ ⋃ n : ℕ, A n) : ∃ N : ℕ, (s : Set α) ⊆ A N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx))
    obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp (hsub (Finset.mem_insert_self a s))
    refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hmono (le_max_right N₁ N₂) hN₂
    · exact hmono (le_max_left N₁ N₂) (hN₁ hxs)

private lemma encard_iUnion_monotone_eq_iSup {α : Type*} {A : ℕ → Set α} (hmono : Monotone A) :
    ((⋃ n : ℕ, A n).encard : ℝ≥0∞) = ⨆ n : ℕ, ((A n).encard : ℝ≥0∞) := by
  classical
  refine le_antisymm ?_
    (iSup_le fun n ↦ ENat.toENNReal_mono (Set.encard_mono (Set.subset_iUnion A n)))
  by_cases htop : (⨆ n : ℕ, ((A n).encard : ℝ≥0∞)) = ⊤
  · rw [htop]; exact le_top
  · let M := ⌊(⨆ n : ℕ, ((A n).encard : ℝ≥0∞)).toReal⌋₊
    have hfin_union : (⋃ n : ℕ, A n).Finite := by
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
      obtain ⟨N, hN⟩ := finset_subset_of_monotone hmono s hs_sub
      have hcard_le : ((M + 1 : ℕ) : ℝ≥0∞) ≤ ((A N).encard : ℝ≥0∞) := by
        have h1 : (s.card : ℕ∞) ≤ (A N).encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard]; exact Set.encard_mono hN
        have h2 := ENat.toENNReal_mono h1
        rwa [ENat.toENNReal_coe, hs_card] at h2
      have hreal := ENNReal.toReal_mono htop
        (hcard_le.trans (le_iSup (fun n : ℕ ↦ ((A n).encard : ℝ≥0∞)) N))
      rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at hreal
      have hlt : (⨆ n : ℕ, ((A n).encard : ℝ≥0∞)).toReal < (M : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith
    rw [hfin_union.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    obtain ⟨N, hN⟩ := finset_subset_of_monotone hmono hfin_union.toFinset (by simp)
    have h1 : (hfin_union.toFinset.card : ℕ∞) ≤ (A N).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; exact Set.encard_mono hN
    exact (ENat.toENNReal_mono h1).trans (le_iSup (fun n : ℕ ↦ ((A n).encard : ℝ≥0∞)) N)

/-- Exhaustion of the driving-distance ball cardinality by graph balls of increasing radius. -/
theorem encard_drivingBall_eq_iSup (π : Measure Road3) (x : Tree3) (t : ℝ) :
    ((drivingBall π x t).encard : ℝ≥0∞) =
      ⨆ n : ℕ, ((drivingBallIn π x t (isTree_tree3.ballFinset x n)).encard : ℝ≥0∞) := by
  have hunion : drivingBall π x t =
      ⋃ n : ℕ, drivingBallIn π x t (isTree_tree3.ballFinset x n) := by
    ext y
    simp only [drivingBall, drivingBallIn, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
      isTree_tree3.mem_ballFinset_iff, tree3.vertexLength_def]
    exact ⟨fun hy ↦ ⟨tree3.dist x y, le_rfl, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
  have hmono : Monotone (fun n : ℕ ↦ drivingBallIn π x t (isTree_tree3.ballFinset x n)) := by
    intro m n hmn y hy
    have hy' := hy.1
    rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff] at hy'
    exact ⟨Finset.mem_coe.mpr (isTree_tree3.mem_ballFinset_iff.mpr (hy'.trans hmn)), hy.2⟩
  rw [hunion]; exact encard_iUnion_monotone_eq_iSup hmono

/-- Measurability of the driving-distance ball cardinality. -/
theorem measurable_encard_drivingBall {α : Type*} [MeasurableSpace α]
    {Ψ : α → Measure Road3} (hΨ : Measurable Ψ) (x : Tree3) (t : ℝ) :
    Measurable (fun a : α ↦ ((drivingBall (Ψ a) x t).encard : ℝ≥0∞)) := by
  have heq : (fun a : α ↦ ((drivingBall (Ψ a) x t).encard : ℝ≥0∞)) =
      fun a ↦ ⨆ n : ℕ, ((drivingBallIn (Ψ a) x t (isTree_tree3.ballFinset x n)).encard : ℝ≥0∞) := by
    ext a; exact encard_drivingBall_eq_iSup (Ψ a) x t
  rw [heq]; exact Measurable.iSup fun n ↦ measurable_encard_drivingBallIn hΨ x t _

/-- Expected number $\varphi_n^* = \mathbb{E}[\#\{x \in [\mathbb{T}, \varnothing]_n :
T(\varnothing, x) \le t\}]$ of vertices in the graph ball of radius $n$ reachable within
driving time $t$. -/
noncomputable def φStar (β t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ π, ({x ∈ (isTree_tree3.ballFinset root3 n : Set Tree3) |
    drivingDist π root3 x ≤ t ∧ edrivingDist π root3 x < ⊤}.encard : ℝ≥0∞)
    ∂roadPoissonLaw β

/-- Definitional unfolding of `φVal`. -/
theorem φStar_def (β t : ℝ) (n : ℕ) :
    φStar β t n = ∫⁻ π, ({x ∈ (isTree_tree3.ballFinset root3 n : Set Tree3) |
      drivingDist π root3 x ≤ t ∧ edrivingDist π root3 x < ⊤}.encard : ℝ≥0∞)
      ∂roadPoissonLaw β := rfl

/-- Palm-conditioned expected ball size $\varphi_n(v) = \mathbb{E}[\#\{y \in
[\mathbb{T}, \varnothing]_n : T((\ell, v) \oplus \Pi; \varnothing, y) \le t\}
\mathbf{1}_{V_\varnothing < v}]$ for $v \in \mathbb{R}_+^*$. -/
noncomputable def φVal (β t : ℝ) (n : ℕ) (v : SpeedPos) : ℝ≥0∞ :=
  ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
    ({x ∈ (isTree_tree3.ballFinset root3 n : Set Tree3) |
      drivingDist (π + Measure.dirac (defaultLineAt root3, v)) root3 x ≤ t ∧
      edrivingDist (π + Measure.dirac (defaultLineAt root3, v)) root3 x < ⊤}.encard : ℝ≥0∞)
    ∂roadPoissonLaw β

/-- Definitional unfolding of `φVal`. -/
theorem φVal_def (β t : ℝ) (n : ℕ) (v : SpeedPos) :
    φVal β t n v = ∫⁻ π in {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1},
      ({x ∈ (isTree_tree3.ballFinset root3 n : Set Tree3) |
        drivingDist (π + Measure.dirac (defaultLineAt root3, v)) root3 x ≤ t ∧
        edrivingDist (π + Measure.dirac (defaultLineAt root3, v)) root3 x < ⊤}.encard : ℝ≥0∞)
      ∂roadPoissonLaw β := rfl

/-- Measurability of pushing forward a road measure by a tree automorphism. -/
theorem measurable_map_autRoad (φ : tree3 ≃g tree3) :
    Measurable (fun π : Measure Road3 ↦ Measure.map (autRoad φ) π) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simpa only [Measure.map_apply (measurable_autRoad φ) hs] using
      Measure.measurable_coe ((measurable_autRoad φ) hs)

/-- Preimage of the fastest-speed sublevel event under a tree automorphism. -/
theorem preimage_autRoad_fastestSpeedAt_lt (φ : tree3 ≃g tree3) (x : Tree3) (v : SpeedPos) :
    (fun π : Measure Road3 ↦ Measure.map (autRoad φ) π) ⁻¹'
      {π | fastestSpeedAt π (φ x) < ENNReal.ofReal v.1} =
      {π | fastestSpeedAt π x < ENNReal.ofReal v.1} := by
  ext π
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, fastestSpeedAt_def]
  have h1 := fastestSpeedBetween_map_autRoad π φ x x
  have h2 : linePassesBoth (φ x) (φ x) = linePasses (φ x) := Set.inter_self _
  have h3 : linePassesBoth x x = linePasses x := Set.inter_self _
  rw [fastestSpeedBetween_def, fastestSpeedBetween_def, h2, h3] at h1
  rw [h1]

private lemma encard_drivingBallIn_map_autRoad (π : Measure Road3) (φ : tree3 ≃g tree3)
    (x : Tree3) (t : ℝ) (n : ℕ) :
    (drivingBallIn (π.map (autRoad φ)) (φ x) t (isTree_tree3.ballFinset (φ x) n)).encard =
      (drivingBallIn π x t (isTree_tree3.ballFinset x n)).encard := by
  have himg : φ '' drivingBallIn π x t (isTree_tree3.ballFinset x n) =
      drivingBallIn (π.map (autRoad φ)) (φ x) t (isTree_tree3.ballFinset (φ x) n) := by
    ext z
    simp only [Set.mem_image, drivingBallIn, Set.mem_ofPred_eq, Finset.mem_coe,
      isTree_tree3.mem_ballFinset_iff, tree3.vertexLength_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy_ball, hy_dist, hy_fin⟩, rfl⟩
      rw [φ.dist_eq, drivingDist_map_autRoad, edrivingDist_map_autRoad]
      exact ⟨hy_ball, hy_dist, hy_fin⟩
    · rintro ⟨hz_ball, hz_dist, hz_fin⟩
      refine ⟨φ.symm z, ⟨?_, ?_, ?_⟩, φ.apply_symm_apply z⟩
      · have h1 := hz_ball; rw [← φ.apply_symm_apply z, φ.dist_eq] at h1; exact h1
      · have h1 := hz_dist
        rw [← φ.apply_symm_apply z, drivingDist_map_autRoad] at h1; exact h1
      · have h1 := hz_fin
        rw [← φ.apply_symm_apply z, edrivingDist_map_autRoad] at h1; exact h1
  rw [← himg]; exact φ.injective.encard_image _

/-- By graph-automorphism invariance of $\Pi$, $\varphi_n^*$ is independent of the choice of
reference vertex $x \in \mathbb{T}$. -/
theorem φStar_eq_any_vertex (β t : ℝ) (n : ℕ) (x : Tree3) :
    ∫⁻ π, ({y ∈ (isTree_tree3.ballFinset x n : Set Tree3) |
      drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤}.encard : ℝ≥0∞) ∂roadPoissonLaw β =
      φStar β t n := by
  obtain ⟨φ, hφr, _⟩ := exists_aut_pair_of_dist_eq
    (x := root3) (y := root3) (x' := x) (y' := x) (by simp only [SimpleGraph.dist_self])
  have hlhs : ∫⁻ π, ({y ∈ (isTree_tree3.ballFinset x n : Set Tree3) |
      drivingDist π x y ≤ t ∧ edrivingDist π x y < ⊤}.encard : ℝ≥0∞) ∂roadPoissonLaw β =
      ∫⁻ π, ((drivingBallIn π (φ root3) t (isTree_tree3.ballFinset (φ root3) n)).encard : ℝ≥0∞)
        ∂((roadPoissonLaw β).map (fun μ ↦ Measure.map (autRoad φ) μ)) := by
    rw [map_autRoad_roadPoissonLaw β φ, hφr]; rfl
  rw [hlhs, lintegral_map (f := fun π ↦ ((drivingBallIn π (φ root3) t
      (isTree_tree3.ballFinset (φ root3) n)).encard : ℝ≥0∞))
    (measurable_encard_drivingBallIn measurable_id (φ root3) t _)
    (measurable_map_autRoad φ)]
  refine lintegral_congr fun π ↦ ?_
  rw [encard_drivingBallIn_map_autRoad]; rfl

/-- By automorphism invariance and transitive action on pointed lines $(\ell, x)$ with
$x \in \ell$, $\varphi_n(v)$ is independent of the choice of $x \in \mathbb{T}$ and
$\ell \in \langle x \rangle$. -/
theorem φVal_eq_any_line_vertex (β t : ℝ) (n : ℕ) (v : SpeedPos) {x : Tree3} {ℓ : Line3}
    (hx : x ∈ lineVerts ℓ) :
    ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal v.1},
      ({y ∈ (isTree_tree3.ballFinset x n : Set Tree3) |
        drivingDist (π + Measure.dirac (ℓ, v)) x y ≤ t ∧
        edrivingDist (π + Measure.dirac (ℓ, v)) x y < ⊤}.encard : ℝ≥0∞)
      ∂roadPoissonLaw β = φVal β t n v := by
  obtain ⟨φ, hφr, hφl⟩ := exists_aut_line_vertex
    (mem_linePasses_iff.mp (defaultLineAt_mem_linePasses root3)) hx
  have hm_set : MeasurableSet
      {π : Measure Road3 | fastestSpeedAt π (φ root3) < ENNReal.ofReal v.1} :=
    measurableSet_lt (measurable_fastestSpeedAt (φ root3)) measurable_const
  have hm_fun : Measurable (fun π : Measure Road3 ↦
      ((drivingBallIn (π + Measure.dirac (autLine φ (defaultLineAt root3), v))
        (φ root3) t (isTree_tree3.ballFinset (φ root3) n)).encard : ℝ≥0∞)) :=
    measurable_encard_drivingBallIn (measurable_id.add measurable_const) (φ root3) t _
  have hlhs : ∫⁻ π in {π | fastestSpeedAt π x < ENNReal.ofReal v.1},
      ({y ∈ (isTree_tree3.ballFinset x n : Set Tree3) |
        drivingDist (π + Measure.dirac (ℓ, v)) x y ≤ t ∧
        edrivingDist (π + Measure.dirac (ℓ, v)) x y < ⊤}.encard : ℝ≥0∞)
      ∂roadPoissonLaw β =
      ∫⁻ π in {π | fastestSpeedAt π (φ root3) < ENNReal.ofReal v.1},
        ((drivingBallIn (π + Measure.dirac (autLine φ (defaultLineAt root3), v))
          (φ root3) t (isTree_tree3.ballFinset (φ root3) n)).encard : ℝ≥0∞)
        ∂((roadPoissonLaw β).map (fun μ ↦ Measure.map (autRoad φ) μ)) := by
    rw [map_autRoad_roadPoissonLaw β φ, hφr, hφl]; rfl
  rw [hlhs, setLIntegral_map hm_set hm_fun (measurable_map_autRoad φ),
    preimage_autRoad_fastestSpeedAt_lt]
  refine setLIntegral_congr_fun
    (measurableSet_lt (measurable_fastestSpeedAt root3) measurable_const) fun π _ ↦ ?_
  have hmap_add : Measure.map (autRoad φ) (π + Measure.dirac (defaultLineAt root3, v)) =
      Measure.map (autRoad φ) π + Measure.dirac (autLine φ (defaultLineAt root3), v) := by
    rw [Measure.map_add _ _ (measurable_autRoad φ), Measure.map_dirac' (measurable_autRoad φ)]
    rfl
  rw [← hmap_add, encard_drivingBallIn_map_autRoad]; rfl

/-- Normalization identity (`3_1.tex:511`):
$\int_{\langle \varnothing \rangle \times \mathbb{R}_+^*}
\mathbb{P}(V_\varnothing < v)\,\mathrm{d}\nu(\ell, v) = 1$. -/
theorem lintegral_roadIntensity_prob_fastestSpeedAt_lt {β : ℝ} (hβ : 1 < β) :
    ∫⁻ r in linePasses root3 ×ˢ Set.univ,
      roadPoissonLaw β {π | fastestSpeedAt π root3 < ENNReal.ofReal r.2.1}
      ∂roadIntensity β = 1 := by
  have h := lintegral_fastestRoadAt hβ root3 (F := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, measure_univ, one_mul, Measure.restrict_apply_univ] at h
  exact h.symm

/-- Mecke decomposition (`3_1.tex:490`):
$\varphi_n^* = \int_{\langle \varnothing \rangle \times \mathbb{R}_+^*}
\varphi_n(v)\,\mathrm{d}\nu(\ell, v)$. -/
theorem φStar_eq_lintegral_φVal {β : ℝ} (hβ : 1 < β) (t : ℝ) (n : ℕ) :
    φStar β t n = ∫⁻ r in linePasses root3 ×ˢ Set.univ, φVal β t n r.2 ∂roadIntensity β := by
  have h := lintegral_fastestRoadAt hβ root3
    (measurable_encard_drivingBallIn measurable_snd root3 t (isTree_tree3.ballFinset root3 n))
  change φStar β t n = _ at h
  rw [h]
  exact setLIntegral_congr_fun ((measurableSet_linePasses root3).prod MeasurableSet.univ)
    fun r hr ↦ φVal_eq_any_line_vertex β t n r.2 (mem_linePasses_iff.mp hr.1)

/-- Small-speed identity (`3_1.tex:499`): for $t > 0$ and $v < 1/t$, every edge incident to
$\varnothing$ has speed at most $v < 1/t$, so no vertex other than $\varnothing$ can be reached in
time $t$, and $\varphi_n(v) = \mathbb{P}(V_\varnothing < v)$. -/
theorem φVal_eq_prob_of_lt_inv (β : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) {v : SpeedPos}
    (hv : v.1 < 1 / t) :
    φVal β t n v = roadPoissonLaw β {π | fastestSpeedAt π root3 < ENNReal.ofReal v.1} := by
  have htv : t < (v.1)⁻¹ := (lt_inv_comm₀ v.2 ht).mp (by rwa [one_div] at hv)
  have hset_eq : ∀ π : Measure Road3, fastestSpeedAt π root3 < ENNReal.ofReal v.1 →
      {x ∈ (isTree_tree3.ballFinset root3 n : Set Tree3) |
        drivingDist (π + Measure.dirac (defaultLineAt root3, v)) root3 x ≤ t ∧
        edrivingDist (π + Measure.dirac (defaultLineAt root3, v)) root3 x < ⊤} = {root3} := by
    intro π hπ
    let π' := π + Measure.dirac (defaultLineAt root3, v)
    have hzero_above : π (linePasses root3 ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici v)) = 0 :=
      measure_eq_zero_of_fastestSpeedIn_lt hπ
    have hfast_le : fastestSpeedAt π' root3 ≤ ENNReal.ofReal v.1 := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let w : SpeedPos := ⟨v.1 + (ε : ℝ), add_pos v.2 (NNReal.coe_pos.mpr hε)⟩
      have hvw : v.1 < w.1 := lt_add_of_pos_right v.1 (NNReal.coe_pos.mpr hε)
      have hle_w : fastestSpeedAt π' root3 ≤ ENNReal.ofReal w.1 := by
        refine fastestSpeedIn_le_of_measure_eq_zero ?_
        have hmeas : MeasurableSet (linePasses root3 ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici w)) :=
          ((measurableSet_linePasses root3).prod MeasurableSet.univ).inter
            (MeasurableSet.univ.prod (measurableSet_Ici_speedPos w))
        have hzero_w : π (linePasses root3 ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici w)) = 0 :=
          nonpos_iff_eq_zero.mp (hzero_above ▸ measure_mono
            (Set.inter_subset_inter_right _ (Set.prod_mono_right fun _ hz ↦ le_trans hvw.le hz)))
        dsimp only [π']
        rw [add_apply, hzero_w, zero_add, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
        rintro ⟨_, _, hww⟩; exact not_lt_of_ge (show w.1 ≤ v.1 from hww) hvw
      exact hle_w.trans_eq (by
        rw [ENNReal.ofReal_add v.2.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hx0
      let p := isTree_tree3.uniquePath root3 x
      have hp_not_nil : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hx0)
      have he_le : edrivingDist π' root3 p.snd ≤ edrivingDist π' root3 x := by
        rw [edrivingDist_add_of_mem_uniquePath π' (p.getVert_mem_support 1)]; exact le_self_add
      have hspeed_w : fastestSpeedBetween π' root3 p.snd ≤ ENNReal.ofReal v.1 :=
        (fastestSpeedBetween_le_fastestSpeedAt π' root3 p.snd).trans hfast_le
      have hinv_ge : (ENNReal.ofReal v.1)⁻¹ ≤ edrivingDist π' root3 x := by
        rw [edrivingDist_of_adj π' (p.adj_snd hp_not_nil)] at he_le
        exact (ENNReal.inv_le_inv.mpr hspeed_w).trans he_le
      rw [← ENNReal.ofReal_inv_of_pos v.2] at hinv_ge
      have hgt : ENNReal.ofReal t < edrivingDist π' root3 x :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr v.2)).mpr htv) hinv_ge
      have hle_t : edrivingDist π' root3 x ≤ ENNReal.ofReal t :=
        (ENNReal.ofReal_toReal hx.2.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hx.2.1)
      exact not_lt_of_ge hle_t hgt
    · rintro rfl
      exact ⟨Finset.mem_coe.mpr (isTree_tree3.mem_ballFinset_iff.mpr
        (by rw [vertexLength_self]; exact Nat.zero_le n)),
        by rw [drivingDist_self]; exact ht.le, by rw [edrivingDist_self]; exact ENNReal.zero_lt_top⟩
  rw [φVal, setLIntegral_congr_fun
    (measurableSet_lt (measurable_fastestSpeedAt root3) measurable_const)
    (fun π hπ ↦ by rw [hset_eq π hπ, Set.encard_singleton, ENat.toENNReal_one]),
    setLIntegral_one]

end BallExpectations

/-! ### 2. Tree Branch Decompositions and Path-Metric Bounds Along a Line -/

section BranchDecomposition

/-- Given two distinct neighbors `v ≠ w` of `u` in `tree3`, there exists a unique third neighbor
`z` of `u`. -/
theorem exists_third_neighbor {u v w : Tree3}
    (huv : tree3.Adj u v) (huw : tree3.Adj u w) (hvw : v ≠ w) :
    ∃ z : Tree3, tree3.Adj u z ∧ z ≠ v ∧ z ≠ w ∧
      ∀ c : Tree3, tree3.Adj u c → c = v ∨ c = w ∨ c = z := by
  have hcard : (tree3.neighborFinset u).card = 3 := by
    rw [tree3.card_neighborFinset_eq_degree]; exact isRegularOfDegree_tree3 u
  let S := (tree3.neighborFinset u).erase v
  have hS_card : S.card = 2 := by
    rw [Finset.card_erase_of_mem ((tree3.mem_neighborFinset u v).mpr huv), hcard]
  let S' := S.erase w
  have hS'_card : S'.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hvw.symm, (tree3.mem_neighborFinset u w).mpr huw⟩), hS_card]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hS'_card
  have hz_mem : z ∈ S' := hz_eq ▸ Finset.mem_singleton_self z
  simp only [S', S, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz_mem
  refine ⟨z, hz_mem.2.2, hz_mem.2.1, hz_mem.1, fun c hc ↦ ?_⟩
  by_cases hcv : c = v
  · exact Or.inl hcv
  · by_cases hcw : c = w
    · exact Or.inr (Or.inl hcw)
    · have hc_S' : c ∈ S' := by
        simp only [S', S, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hcw, hcv, hc⟩
      rw [hz_eq, Finset.mem_singleton] at hc_S'; exact Or.inr (Or.inr hc_S')

/-- Existence of a bi-infinite geodesic parametrization of $\ell$ centered at `root3`. -/
theorem exists_line_geodesic_through_root3 {ℓ : Line3} (hℓ : root3 ∈ lineVerts ℓ) :
    ∃ γ : ℤ → Tree3, IsBiInfiniteGeodesic γ ∧ Set.range γ = lineVerts ℓ ∧ γ 0 = root3 := by
  obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  obtain ⟨m₀, hm₀⟩ := ha_range ▸ hℓ
  refine ⟨fun k ↦ a (m₀ + k), fun m n ↦ ?_, ?_, by simp only [add_zero, hm₀]⟩
  · rw [ha_geo]; congr 1; omega
  · rw [ha_range]; ext v
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨m₀ + k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - m₀, by dsimp only; rwa [add_sub_cancel]⟩⟩

/-- The $i$-th forward vertex $x_i = \gamma(i)$ along a geodesic $\gamma$ ($i \in \mathbb{N}$). -/
def lineVert (γ : ℤ → Tree3) (i : ℕ) : Tree3 := γ (i : ℤ)

/-- Definitional characterization of `lineVert`. -/
theorem lineVert_def (γ : ℤ → Tree3) (i : ℕ) : lineVert γ i = γ (i : ℤ) := rfl

private lemma dist_root3_lineVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) (i : ℕ) : tree3.dist root3 (lineVert γ i) = i := by
  rw [← hzero, lineVert, hgeo]; omega

/-- Each forward vertex `lineVert γ i` lies on the line parametrized by `γ`. -/
theorem lineVert_mem_lineVerts {ℓ : Line3} {γ : ℤ → Tree3}
    (hrange : Set.range γ = lineVerts ℓ) (i : ℕ) : lineVert γ i ∈ lineVerts ℓ :=
  hrange ▸ ⟨(i : ℤ), rfl⟩

/-- Consecutive forward vertices `lineVert γ i` and `lineVert γ (i + 1)` are adjacent. -/
theorem adj_lineVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ) (i : ℕ) :
    tree3.Adj (lineVert γ i) (lineVert γ (i + 1)) := by
  rw [← tree3.dist_eq_one_iff_adj, lineVert, lineVert, hgeo]; omega

private lemma isChild_lineVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) (i : ℕ) :
    isTree_tree3.IsChild root3 (lineVert γ i) (lineVert γ (i + 1)) :=
  isTree_tree3.isChild_iff_adj_and_dist_eq.mpr
    ⟨adj_lineVert hgeo i, by rw [dist_root3_lineVert hgeo hzero (i + 1),
      dist_root3_lineVert hgeo hzero i]⟩

private lemma isAncestor_lineVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) {i j : ℕ} (hij : i ≤ j) :
    isTree_tree3.IsAncestor root3 (lineVert γ i) (lineVert γ j) := by
  rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq, dist_root3_lineVert hgeo hzero i,
    dist_root3_lineVert hgeo hzero j, lineVert, lineVert, hgeo]; omega

/-- `lineVert γ i` is adjacent to its predecessor `γ ((i : ℤ) - 1)`. -/
theorem adj_prev_lineVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ) (i : ℕ) :
    tree3.Adj (lineVert γ i) (γ ((i : ℤ) - 1)) := by
  rw [← tree3.dist_eq_one_iff_adj, lineVert, hgeo]; omega

/-- The previous and next vertices along `γ` at step `i` are distinct. -/
theorem prev_ne_next_lineVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ) (i : ℕ) :
    γ ((i : ℤ) - 1) ≠ lineVert γ (i + 1) := by
  intro h; have hd : tree3.dist (γ ((i : ℤ) - 1)) (lineVert γ (i + 1)) = 0 := by
    rw [h, SimpleGraph.dist_self]
  rw [lineVert, hgeo] at hd; omega

/-- The off-line neighbor $x'_i$ of $x_i$ not lying on the line $\ell$. -/
noncomputable def lineOffVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (i : ℕ) : Tree3 :=
  (exists_third_neighbor (adj_prev_lineVert hgeo i) (adj_lineVert hgeo i)
    (prev_ne_next_lineVert hgeo i)).choose

private lemma lineOffVert_spec {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ) (i : ℕ) :
    tree3.Adj (lineVert γ i) (lineOffVert hgeo i) ∧
      lineOffVert hgeo i ≠ γ ((i : ℤ) - 1) ∧
      lineOffVert hgeo i ≠ lineVert γ (i + 1) ∧
      ∀ c : Tree3, tree3.Adj (lineVert γ i) c →
        c = γ ((i : ℤ) - 1) ∨ c = lineVert γ (i + 1) ∨ c = lineOffVert hgeo i :=
  (exists_third_neighbor (adj_prev_lineVert hgeo i) (adj_lineVert hgeo i)
    (prev_ne_next_lineVert hgeo i)).choose_spec

private lemma lineOffVert_notMem_lineVerts {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (i : ℕ) :
    lineOffVert hgeo i ∉ lineVerts ℓ := by
  intro hmem; obtain ⟨m, hm⟩ := hrange ▸ hmem
  have hd : tree3.dist (lineVert γ i) (lineOffVert hgeo i) = 1 :=
    tree3.dist_eq_one_iff_adj.mpr (lineOffVert_spec hgeo i).1
  rw [← hm, lineVert, hgeo] at hd
  rcases (by omega : m = (i : ℤ) - 1 ∨ m = ((i + 1 : ℕ) : ℤ)) with rfl | rfl
  · exact (lineOffVert_spec hgeo i).2.1 hm.symm
  · exact (lineOffVert_spec hgeo i).2.2.1 hm.symm

private lemma isChild_lineOffVert {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) {i : ℕ} (hi : 1 ≤ i) :
    isTree_tree3.IsChild root3 (lineVert γ i) (lineOffVert hgeo i) := by
  rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := root3)).mp
      (lineOffVert_spec hgeo i).1 with hc | hp
  · exact hc
  · exfalso
    have hpar_prev : isTree_tree3.IsChild root3 (γ ((i : ℤ) - 1)) (lineVert γ i) :=
      isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨(adj_prev_lineVert hgeo i).symm, by
        rw [dist_root3_lineVert hgeo hzero i, ← hzero, hgeo]; omega⟩
    exact (lineOffVert_spec hgeo i).2.1 (hp.unique_parent hpar_prev)

/-- Off-line branch $S'_i = \{x_i\} \cup \{y \in \mathbb{T} : y \succeq x'_i\}$ ($i \ge 1$). -/
private noncomputable def lineBranch {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (i : ℕ) : Set Tree3 :=
  insert (lineVert γ i) (isTree_tree3.sector root3 (lineOffVert hgeo i))

/-- Forward subtree $S''_i = \{y \in \mathbb{T} : y \succeq x_i\}$. -/
def lineTail (γ : ℤ → Tree3) (i : ℕ) : Set Tree3 :=
  isTree_tree3.sector root3 (lineVert γ i)

/-- Characterization of membership in `lineTail`. -/
theorem lineTail_eq_sector (γ : ℤ → Tree3) (i : ℕ) :
    lineTail γ i = isTree_tree3.sector root3 (lineVert γ i) := rfl

private lemma lineBranch_subset_lineTail {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) {i : ℕ} (hi : 1 ≤ i) : lineBranch hgeo i ⊆ lineTail γ i := by
  rintro y (rfl | hy)
  · exact isTree_tree3.self_mem_sector root3 (lineVert γ i)
  · exact isTree_tree3.isAncestor_trans (isChild_lineOffVert hgeo hzero hi).isAncestor hy

private lemma lineTail_succ_subset_lineTail {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) (i : ℕ) : lineTail γ (i + 1) ⊆ lineTail γ i :=
  fun _ hy ↦ isTree_tree3.isAncestor_trans (isChild_lineVert hgeo hzero i).isAncestor hy

private lemma lineTail_eq_branch_union_succ {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) {i : ℕ} (hi : 1 ≤ i) :
    lineTail γ i = lineBranch hgeo i ∪ lineTail γ (i + 1) := by
  refine le_antisymm ?_ (Set.union_subset (lineBranch_subset_lineTail hgeo hzero hi)
    (lineTail_succ_subset_lineTail hgeo hzero i))
  intro y hy
  rw [lineTail, isTree_tree3.sector_eq_insert_biUnion_children root3 (lineVert γ i),
    Set.mem_insert_iff, Set.mem_iUnion] at hy
  rcases hy with rfl | ⟨c, hc⟩
  · exact Or.inl (Or.inl rfl)
  · obtain ⟨hc_child, hyc⟩ := Set.mem_iUnion.mp hc
    rcases (lineOffVert_spec hgeo i).2.2.2 c hc_child.adj with rfl | rfl | rfl
    · exfalso; have hlen := hc_child.vertexLength_eq
      rw [vertexLength_root3, vertexLength_root3, dist_root3_lineVert hgeo hzero i,
        ← hzero, hgeo] at hlen; omega
    · exact Or.inr hyc
    · exact Or.inl (Or.inr hyc)

private lemma lineTail_eq_biUnion_branch_union_tail {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hzero : γ 0 = root3) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    lineTail γ j = (⋃ i ∈ Finset.Icc j m, lineBranch hgeo i) ∪ lineTail γ (m + 1) := by
  induction m, hjm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.set_biUnion_singleton]
    exact lineTail_eq_branch_union_succ hgeo hzero hj
  | succ m _ ih =>
    have hIcc : Finset.Icc j (m + 1) = insert (m + 1) (Finset.Icc j m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [ih, lineTail_eq_branch_union_succ hgeo hzero (by omega : 1 ≤ m + 1), hIcc,
      Finset.set_biUnion_insert]
    ext y; simp only [Set.mem_union]; tauto

private lemma ballFinset_of_mem_sector {c y : Tree3} {n : ℕ}
    (hc_adj : tree3.Adj root3 c) (hy_sec : y ∈ isTree_tree3.sector root3 c)
    (hy_ball : y ∈ isTree_tree3.ballFinset root3 (n + 1)) :
    y ∈ isTree_tree3.ballFinset c n := by
  rw [isTree_tree3.mem_ballFinset_iff, tree3.vertexLength_def] at hy_ball ⊢
  have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hy_sec
  rw [tree3.dist_eq_one_iff_adj.mpr hc_adj] at hadd; omega

private lemma ballFinset_of_mem_lineTail {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) {j n : ℕ} {y : Tree3}
    (hy_tail : y ∈ lineTail γ j) (hy_ball : y ∈ isTree_tree3.ballFinset root3 (n + 1))
    (hj : 1 ≤ j) :
    y ∈ isTree_tree3.ballFinset (lineVert γ j) n := by
  rw [isTree_tree3.mem_ballFinset_iff, tree3.vertexLength_def] at hy_ball ⊢
  have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hy_tail
  rw [dist_root3_lineVert hgeo hzero j] at hadd; omega

private lemma edrivingDist_le_of_mem_sector {c y : Tree3} (π : Measure Road3)
    (hy_sec : y ∈ isTree_tree3.sector root3 c) : edrivingDist π c y ≤ edrivingDist π root3 y := by
  rw [edrivingDist_add_of_mem_uniquePath π hy_sec]; exact le_add_self

private lemma isAncestor_of_mem_uniquePath {u y z : Tree3}
    (hu : isTree_tree3.IsAncestor root3 u y)
    (hz : z ∈ (isTree_tree3.uniquePath u y).support) : isTree_tree3.IsAncestor root3 u z := by
  have htot : ((isTree_tree3.uniquePath root3 u).append (isTree_tree3.uniquePath u z)).append
      (isTree_tree3.uniquePath z y) = isTree_tree3.uniquePath root3 y := by
    rw [← Walk.append_assoc, isTree_tree3.uniquePath_append_of_mem_support hz,
      isTree_tree3.uniquePath_append_of_mem_support hu]
  have hpath : ((isTree_tree3.uniquePath root3 u).append (isTree_tree3.uniquePath u z)).IsPath :=
    (htot ▸ isTree_tree3.uniquePath_isPath root3 y).of_append_left
  rw [IsTree.isAncestor_def, ← isTree_tree3.uniquePath_eq_of_isPath hpath, Walk.support_append,
    List.mem_append]
  exact Or.inl (isTree_tree3.uniquePath root3 u).end_mem_support

private lemma exists_ge_of_isAncestor_lineVert {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    {j : ℕ} (hj : 1 ≤ j) {z : Tree3} (hz_anc : isTree_tree3.IsAncestor root3 (lineVert γ j) z)
    (hz_ℓ : z ∈ lineVerts ℓ) : ∃ q : ℕ, j ≤ q ∧ z = lineVert γ q := by
  obtain ⟨m, rfl⟩ := hrange ▸ hz_ℓ
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hlen := isTree_tree3.vertexLength_le_of_isAncestor hz_anc
    rw [vertexLength_root3, vertexLength_root3, dist_root3_lineVert hgeo hzero j,
      ← hzero, hgeo] at hlen
    exact ⟨q, by omega, rfl⟩
  · exfalso
    have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz_anc
    rw [dist_root3_lineVert hgeo hzero j, ← hzero, lineVert, hgeo, hgeo] at hadd
    have h1_nat : ((j : ℤ) - m).natAbs = j + (-m).natAbs := Nat.cast_injective (by
      rw [Int.natAbs_of_nonneg (by omega), Nat.cast_add, Int.natAbs_of_nonneg (by omega)]; omega)
    have h2_nat : ((0 : ℤ) - m).natAbs = (-m).natAbs := by rw [zero_sub]
    rw [h1_nat, h2_nat] at hadd
    omega

private lemma edrivingDist_add_dirac_line_eq_of_le {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) (k : ℕ)
    (hroot : fastestSpeedAt π root3 ≤ ENNReal.ofReal v.1)
    (hk : ∀ r ∈ Finset.Icc 1 k, fastestSpeedAt π (lineVert γ r) ≤ ENNReal.ofReal v.1) :
    edrivingDist (π + Measure.dirac (ℓ, v)) root3 (lineVert γ (k + 1)) =
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / v.1) := by
  let π' := π + Measure.dirac (ℓ, v)
  have hstep (r : ℕ) (hr : r ≤ k) :
      fastestSpeedBetween π' (lineVert γ r) (lineVert γ (r + 1)) = ENNReal.ofReal v.1 := by
    refine le_antisymm ?_ (ofReal_le_fastestSpeedIn_of_mem
      (E := linePassesBoth (lineVert γ r) (lineVert γ (r + 1)) ×ˢ Set.univ) (r := (ℓ, v))
      ⟨⟨lineVert_mem_lineVerts hrange r, lineVert_mem_lineVerts hrange (r + 1)⟩, trivial⟩ (by
        dsimp only [π']; rw [add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
        exact lt_of_lt_of_le zero_lt_one le_add_self))
    have hπ_r : fastestSpeedAt π (lineVert γ r) ≤ ENNReal.ofReal v.1 := by
      rcases eq_or_ne r 0 with rfl | hr0
      · have hx0 : lineVert γ 0 = root3 := hzero; rwa [hx0]
      · exact hk r (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hr0, hr⟩)
    refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
    let B : Set Road3 := linePassesBoth (lineVert γ r) (lineVert γ (r + 1)) ×ˢ Set.univ ∩
      (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
    have hmB : MeasurableSet B :=
      (((isClopen_linePassesBoth (adj_lineVert hgeo r).ne).isOpen.measurableSet).prod
        MeasurableSet.univ).inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
    change 0 < π' B at hpos; dsimp only [π'] at hpos
    rw [add_apply, Measure.dirac_apply' _ hmB] at hpos
    by_cases hdir : (ℓ, v) ∈ B
    · exact ENNReal.ofReal_le_ofReal hdir.2.2
    · rw [Set.indicator_of_notMem hdir, add_zero] at hpos
      exact (le_iSup₂_of_le q hq (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ))
        (lt_of_lt_of_le hpos (measure_mono (Set.inter_subset_inter_left _
          (Set.prod_mono_left Set.inter_subset_left)))))).trans hπ_r
  have hprefix (m : ℕ) (hm : m ≤ k + 1) :
      edrivingDist π' root3 (lineVert γ m) = ENNReal.ofReal ((m : ℝ) / v.1) := by
    induction m with
    | zero => have hx0 : lineVert γ 0 = root3 := hzero; rw [hx0, edrivingDist_self]; simp
    | succ m ih =>
      have hmem : lineVert γ m ∈ (isTree_tree3.uniquePath root3 (lineVert γ (m + 1))).support := by
        rw [← IsTree.isAncestor_def]; exact isAncestor_lineVert hgeo hzero (Nat.le_succ m)
      rw [edrivingDist_add_of_mem_uniquePath π' hmem, ih (by omega),
        edrivingDist_of_adj π' (adj_lineVert hgeo m), hstep m (by omega),
        ← ENNReal.ofReal_inv_of_pos v.2,
        ← ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg m) v.2.le) (inv_nonneg.mpr v.2.le)]
      congr 1; push_cast; ring
  exact hprefix (k + 1) le_rfl

private lemma walkEdrivingDist_congr {π₁ π₂ : Measure Road3} {u w : Tree3} (p : tree3.Walk u w)
    (h : ∀ a b, a ∈ p.support → b ∈ p.support → tree3.Adj a b →
      fastestSpeedBetween π₁ a b = fastestSpeedBetween π₂ a b) :
    walkEdrivingDist π₁ p = walkEdrivingDist π₂ p := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    simp only [walkEdrivingDist_cons]
    rw [h a b (Walk.start_mem_support _)
      (List.mem_cons_of_mem a (Walk.start_mem_support q)) hadj,
      ih fun u' w' hu' hw' hadj' ↦ h u' w' (List.mem_cons_of_mem a hu')
        (List.mem_cons_of_mem a hw') hadj']

private lemma walkEdrivingDist_mono {π₁ π₂ : Measure Road3} {u w : Tree3} (p : tree3.Walk u w)
    (h : ∀ a b, a ∈ p.support → b ∈ p.support → tree3.Adj a b →
      fastestSpeedBetween π₂ a b ≤ fastestSpeedBetween π₁ a b) :
    walkEdrivingDist π₁ p ≤ walkEdrivingDist π₂ p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c hadj q ih =>
    simp only [walkEdrivingDist_cons]
    exact add_le_add (ENNReal.inv_le_inv.mpr (h a b (Walk.start_mem_support _)
      (List.mem_cons_of_mem a (Walk.start_mem_support q)) hadj))
      (ih fun u' w' hu' hw' hadj' ↦ h u' w' (List.mem_cons_of_mem a hu')
        (List.mem_cons_of_mem a hw') hadj')

private lemma fastestSpeedBetween_add_dirac_of_notMem {π : Measure Road3} {r : Road3}
    {u w : Tree3} (hr : r.1 ∉ linePassesBoth u w) :
    fastestSpeedBetween (π + Measure.dirac r) u w = fastestSpeedBetween π u w := by
  simp only [fastestSpeedBetween_def, fastestSpeedIn_def]
  refine iSup_congr fun q ↦ iSup_congr fun hq ↦ ?_
  let B : Set Road3 := linePassesBoth u w ×ˢ Set.univ ∩
    (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
  have hmB : MeasurableSet B := by
    dsimp only [B]
    by_cases huw : u = w
    · subst huw; rw [show linePassesBoth u u = linePasses u from Set.inter_self _]
      exact ((measurableSet_linePasses u).prod MeasurableSet.univ).inter
        (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
    · exact (((isClopen_linePassesBoth huw).isOpen.measurableSet).prod
        MeasurableSet.univ).inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
  rw [add_apply, Measure.dirac_apply' _ hmB,
    Set.indicator_of_notMem (fun h : r ∈ B ↦ hr h.1.1), add_zero]

private lemma fastestSpeedBetween_add_dirac_eq_of_dom {π : Measure Road3} {ℓ : Line3}
    {v : SpeedPos} {r₀ : Road3} {a b : Tree3} (hadj : tree3.Adj a b)
    (hr₀_pos : 0 < π {r₀}) (hr₀_spd : v.1 < r₀.2.1)
    (hdom : ℓ ∈ linePassesBoth a b → r₀.1 ∈ linePassesBoth a b) :
    fastestSpeedBetween (π + Measure.dirac (ℓ, v)) a b = fastestSpeedBetween π a b := by
  by_cases hℓ_ab : ℓ ∈ linePassesBoth a b
  · have hge_r₀ : ENNReal.ofReal r₀.2.1 ≤ fastestSpeedBetween π a b :=
      ofReal_le_fastestSpeedIn_of_mem (E := linePassesBoth a b ×ˢ Set.univ) (r := r₀)
        ⟨hdom hℓ_ab, trivial⟩ hr₀_pos
    refine le_antisymm ?_ (iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ le_iSup₂_of_le q hq
      (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ))
        (lt_of_lt_of_le hpos (Measure.le_add_right le_rfl _))))
    refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
    let B : Set Road3 := linePassesBoth a b ×ˢ Set.univ ∩
      (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
    have hmB : MeasurableSet B :=
      (((isClopen_linePassesBoth hadj.ne).isOpen.measurableSet).prod
        MeasurableSet.univ).inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
    change 0 < (π + Measure.dirac (ℓ, v)) B at hpos
    rw [add_apply, Measure.dirac_apply' _ hmB] at hpos
    by_cases hdir : (ℓ, v) ∈ B
    · exact (ENNReal.ofReal_le_ofReal (le_trans hdir.2.2 hr₀_spd.le)).trans hge_r₀
    · rw [Set.indicator_of_notMem hdir, add_zero] at hpos
      exact le_iSup₂_of_le q hq (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) hpos)
  · exact fastestSpeedBetween_add_dirac_of_notMem hℓ_ab

private lemma edrivingDist_add_dirac_eq_on_lineBranch {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) {i : ℕ} (hi : 1 ≤ i) {y : Tree3}
    (hy : y ∈ lineBranch hgeo i) :
    edrivingDist (π + Measure.dirac (ℓ, v)) (lineVert γ i) y =
      edrivingDist π (lineVert γ i) y := by
  rcases hy with rfl | hy_sec
  · simp [edrivingDist_self]
  · rw [edrivingDist_def, edrivingDist_def]
    refine walkEdrivingDist_congr _ fun a b ha hb hadj ↦
      fastestSpeedBetween_add_dirac_of_notMem fun hℓ_ab ↦ ?_
    have hanc_xi : isTree_tree3.IsAncestor root3 (lineVert γ i) y :=
      isTree_tree3.isAncestor_trans (isChild_lineOffVert hgeo hzero hi).isAncestor hy_sec
    have hex_ne : ∃ z : Tree3, z ∈ lineVerts ℓ ∧
        isTree_tree3.IsAncestor root3 (lineVert γ i) z ∧
        z ≠ lineVert γ i ∧ z ∈ (isTree_tree3.uniquePath (lineVert γ i) y).support := by
      by_cases hai : a = lineVert γ i
      · exact ⟨b, hℓ_ab.2, isAncestor_of_mem_uniquePath hanc_xi hb,
          fun hbi ↦ hadj.ne (hai.trans hbi.symm), hb⟩
      · exact ⟨a, hℓ_ab.1, isAncestor_of_mem_uniquePath hanc_xi ha, hai, ha⟩
    obtain ⟨z, hz_ℓ, hz_anc_xi, hzi, hz_on_path⟩ := hex_ne
    have hxi_anc_x' : isTree_tree3.IsAncestor root3 (lineVert γ i) (lineOffVert hgeo i) :=
      (isChild_lineOffVert hgeo hzero hi).isAncestor
    have hz_sec_x' : z ∈ isTree_tree3.sector root3 (lineOffVert hgeo i) := by
      obtain ⟨c, ⟨hc_child, hzc⟩, _⟩ :=
        (isTree_tree3.mem_sector_ne_iff_existsUnique_child
          (o := root3) (u := lineVert γ i) (v := z)).mp ⟨hz_anc_xi, hzi⟩
      have hcat2 : isTree_tree3.uniquePath (lineVert γ i) y =
          (isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i)).append
            (isTree_tree3.uniquePath (lineOffVert hgeo i) y) := by
        have h12 : (isTree_tree3.uniquePath root3 (lineVert γ i)).append
            (isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i)) =
            isTree_tree3.uniquePath root3 (lineOffVert hgeo i) :=
          isTree_tree3.uniquePath_append_of_mem_support hxi_anc_x'
        have htot : (isTree_tree3.uniquePath root3 (lineVert γ i)).append
            ((isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i)).append
              (isTree_tree3.uniquePath (lineOffVert hgeo i) y)) =
            isTree_tree3.uniquePath root3 y := by
          have hassoc := Walk.append_assoc (isTree_tree3.uniquePath root3 (lineVert γ i))
            (isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i))
            (isTree_tree3.uniquePath (lineOffVert hgeo i) y)
          calc (isTree_tree3.uniquePath root3 (lineVert γ i)).append
                ((isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i)).append
                  (isTree_tree3.uniquePath (lineOffVert hgeo i) y))
            _ = ((isTree_tree3.uniquePath root3 (lineVert γ i)).append
                  (isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i))).append
                  (isTree_tree3.uniquePath (lineOffVert hgeo i) y) := hassoc
            _ = (isTree_tree3.uniquePath root3 (lineOffVert hgeo i)).append
                  (isTree_tree3.uniquePath (lineOffVert hgeo i) y) := by rw [h12]
            _ = isTree_tree3.uniquePath root3 y :=
                  isTree_tree3.uniquePath_append_of_mem_support hy_sec
        exact (isTree_tree3.uniquePath_eq_of_isPath
          ((htot ▸ isTree_tree3.uniquePath_isPath root3 y).of_append_right)).symm
      rw [hcat2, Walk.support_append, List.mem_append] at hz_on_path
      rcases hz_on_path with h1 | h2
      · have h1' : z ∈ (isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i)).support := h1
        have hsub1 : (isTree_tree3.uniquePath (lineVert γ i) (lineOffVert hgeo i)).support =
            [lineVert γ i, lineOffVert hgeo i] := by
          have hadj_x' := (isChild_lineOffVert hgeo hzero hi).adj
          rw [← isTree_tree3.uniquePath_eq_of_isPath
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [Walk.support, hadj_x'.ne]) (h := hadj_x'))]
          rfl
        rw [hsub1, List.mem_cons, List.mem_singleton] at h1'
        rcases h1' with rfl | rfl
        · exact False.elim (hzi rfl)
        · exact isTree_tree3.self_mem_sector root3 (lineOffVert hgeo i)
      · exact isAncestor_of_mem_uniquePath hy_sec (List.mem_of_mem_tail h2)
    have hx'_on_xiz : lineOffVert hgeo i ∈
        (isTree_tree3.uniquePath (lineVert γ i) z).support := by
      rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
      have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hxi_anc_x'
      have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz_sec_x'
      have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz_anc_xi
      omega
    exact lineOffVert_notMem_lineVerts hgeo hrange i
      (mem_lineVerts_of_mem_uniquePath (lineVert_mem_lineVerts hrange i) hz_ℓ hx'_on_xiz)

private lemma edrivingDist_add_dirac_eq_on_lineTail_of_all_mem {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) {j : ℕ} (hj : 1 ≤ j) {r₀ : Road3}
    (hr₀_pos : 0 < π {r₀}) (hr₀_spd : v.1 < r₀.2.1)
    (hall_r₀ : ∀ m ≥ j, lineVert γ m ∈ lineVerts r₀.1)
    {y : Tree3} (hy : y ∈ lineTail γ j) :
    edrivingDist (π + Measure.dirac (ℓ, v)) (lineVert γ j) y =
      edrivingDist π (lineVert γ j) y := by
  rw [edrivingDist_def, edrivingDist_def]
  refine walkEdrivingDist_congr _ fun a b ha hb hadj ↦
    fastestSpeedBetween_add_dirac_eq_of_dom hadj hr₀_pos hr₀_spd fun hℓ_ab ↦ ?_
  have ha_ℓ : a ∈ lineVerts ℓ := hℓ_ab.1
  have hb_ℓ : b ∈ lineVerts ℓ := hℓ_ab.2
  have ha_anc : isTree_tree3.IsAncestor root3 (lineVert γ j) a :=
    isAncestor_of_mem_uniquePath hy ha
  have hb_anc : isTree_tree3.IsAncestor root3 (lineVert γ j) b :=
    isAncestor_of_mem_uniquePath hy hb
  obtain ⟨qa, hqa, rfl⟩ := exists_ge_of_isAncestor_lineVert hgeo hrange hzero hj ha_anc ha_ℓ
  obtain ⟨qb, hqb, rfl⟩ := exists_ge_of_isAncestor_lineVert hgeo hrange hzero hj hb_anc hb_ℓ
  exact mem_linePassesBoth_iff.mpr ⟨hall_r₀ qa hqa, hall_r₀ qb hqb⟩

private lemma edrivingDist_rewire_le_on_lineTail {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) {j l : ℕ} (hjl : j ≤ l) {r₀ : Road3}
    (hr₀_atom : π {r₀} = 1) (hr₀_xj : lineVert γ j ∈ lineVerts r₀.1)
    (hr₀_spd : v.1 < r₀.2.1) (hr₀_not_l1 : lineVert γ (l + 1) ∉ lineVerts r₀.1)
    {y : Tree3} (hy : y ∈ lineTail γ (l + 1)) :
    edrivingDist ((π - Measure.dirac r₀) + Measure.dirac (ℓ, r₀.2)) (lineVert γ j) y ≤
      edrivingDist (π + Measure.dirac (ℓ, v)) (lineVert γ j) y := by
  let π' := π + Measure.dirac (ℓ, v)
  let π'' := (π - Measure.dirac r₀) + Measure.dirac (ℓ, r₀.2)
  have hdirac_le : Measure.dirac r₀ ≤ π := Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.dirac_apply' _ hs]
    by_cases hr : r₀ ∈ s
    · simp only [hr, Set.indicator_of_mem, Pi.one_apply]
      rw [← hr₀_atom]; exact measure_mono (Set.singleton_subset_iff.mpr hr)
    · simp [hr]
  rw [edrivingDist_def, edrivingDist_def]
  refine walkEdrivingDist_mono _ fun a b ha hb hadj ↦ ?_
  by_cases hℓ_ab : ℓ ∈ linePassesBoth a b
  · have hge_r₀ : ENNReal.ofReal r₀.2.1 ≤ fastestSpeedBetween π'' a b :=
      ofReal_le_fastestSpeedIn_of_mem (E := linePassesBoth a b ×ˢ Set.univ) (r := (ℓ, r₀.2))
        ⟨hℓ_ab, trivial⟩ (by
          dsimp only [π'']
          rw [add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
          exact lt_of_lt_of_le zero_lt_one le_add_self)
    refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
    let B : Set Road3 := linePassesBoth a b ×ˢ Set.univ ∩
      (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
    have hmB : MeasurableSet B :=
      (((isClopen_linePassesBoth hadj.ne).isOpen.measurableSet).prod
        MeasurableSet.univ).inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
    by_cases hq_le : (q : ℝ) ≤ r₀.2.1
    · exact (ENNReal.ofReal_le_ofReal hq_le).trans hge_r₀
    · push Not at hq_le
      have hdir_not : (ℓ, v) ∉ B := fun h ↦ not_lt_of_ge h.2.2 (lt_trans hr₀_spd hq_le)
      have hr₀_not : r₀ ∉ B := fun h ↦ not_lt_of_ge h.2.2 hq_le
      change 0 < π' B at hpos; dsimp only [π'] at hpos
      rw [add_apply, Measure.dirac_apply' _ hmB, Set.indicator_of_notMem hdir_not, add_zero] at hpos
      have hpos'' : 0 < π'' B := by
        dsimp only [π'']
        rw [add_apply, Measure.sub_apply hmB hdirac_le, Measure.dirac_apply' _ hmB,
          Set.indicator_of_notMem hr₀_not, tsub_zero]
        exact lt_of_lt_of_le hpos le_self_add
      exact le_iSup₂_of_le q hq (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) hpos'')
  · have hr₀_not : r₀.1 ∉ linePassesBoth a b := by
      intro hr₀_ab
      have hxl1_mem : lineVert γ (l + 1) ∈
          (isTree_tree3.uniquePath (lineVert γ j) y).support := by
        rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
        have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (isAncestor_lineVert hgeo hzero (by omega : j ≤ l + 1))
        have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hy
        have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (isTree_tree3.isAncestor_trans (isAncestor_lineVert hgeo hzero (by omega : j ≤ l + 1)) hy)
        omega
      have hp_split : isTree_tree3.uniquePath (lineVert γ j) y =
          (isTree_tree3.uniquePath (lineVert γ j) (lineVert γ (l + 1))).append
            (isTree_tree3.uniquePath (lineVert γ (l + 1)) y) :=
        (isTree_tree3.uniquePath_append_of_mem_support hxl1_mem).symm
      have ha_split := ha; have hb_split := hb
      rw [hp_split, Walk.support_append, List.mem_append] at ha_split hb_split
      have ha_not_prefix :
          a ∉ (isTree_tree3.uniquePath (lineVert γ j) (lineVert γ (l + 1))).support ∨
          b ∉ (isTree_tree3.uniquePath (lineVert γ j) (lineVert γ (l + 1))).support := by
        by_contra hboth; push Not at hboth
        exact hℓ_ab ⟨mem_lineVerts_of_mem_uniquePath (lineVert_mem_lineVerts hrange j)
          (lineVert_mem_lineVerts hrange (l + 1)) hboth.1,
          mem_lineVerts_of_mem_uniquePath (lineVert_mem_lineVerts hrange j)
          (lineVert_mem_lineVerts hrange (l + 1)) hboth.2⟩
      have hex_suffix : ∃ z : Tree3, z ∈ lineVerts r₀.1 ∧
          z ∈ (isTree_tree3.uniquePath (lineVert γ (l + 1)) y).support := by
        rcases ha_not_prefix with ha_np | hb_np
        · exact ⟨a, hr₀_ab.1, List.mem_of_mem_tail (ha_split.resolve_left ha_np)⟩
        · exact ⟨b, hr₀_ab.2, List.mem_of_mem_tail (hb_split.resolve_left hb_np)⟩
      obtain ⟨z, hz_r₀, hz_suf⟩ := hex_suffix
      have hxl1_on_xjz : lineVert γ (l + 1) ∈
          (isTree_tree3.uniquePath (lineVert γ j) z).support := by
        rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
        have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (isAncestor_lineVert hgeo hzero (by omega : j ≤ l + 1))
        have h2 := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hz_suf
        have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hy
        have h4 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
          (isTree_tree3.isAncestor_trans (isAncestor_lineVert hgeo hzero (by omega : j ≤ l + 1)) hy)
        have htri := isTree_tree3.connected.dist_triangle (u := lineVert γ j) (v := z) (w := y)
        have htri2 := isTree_tree3.connected.dist_triangle
          (u := lineVert γ j) (v := lineVert γ (l + 1)) (w := z)
        omega
      exact hr₀_not_l1 (mem_lineVerts_of_mem_uniquePath hr₀_xj hz_r₀ hxl1_on_xjz)
    refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
    let B : Set Road3 := linePassesBoth a b ×ˢ Set.univ ∩
      (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
    have hmB : MeasurableSet B :=
      (((isClopen_linePassesBoth hadj.ne).isOpen.measurableSet).prod
        MeasurableSet.univ).inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
    change 0 < π' B at hpos; dsimp only [π'] at hpos
    rw [add_apply, Measure.dirac_apply' _ hmB,
      Set.indicator_of_notMem (fun h : (ℓ, v) ∈ B ↦ hℓ_ab h.1.1), add_zero] at hpos
    have hpos'' : 0 < π'' B := by
      dsimp only [π'']
      rw [add_apply, Measure.sub_apply hmB hdirac_le, Measure.dirac_apply' _ hmB,
        Set.indicator_of_notMem (fun h : r₀ ∈ B ↦ hr₀_not h.1.1), tsub_zero]
      exact lt_of_lt_of_le hpos le_self_add
    exact le_iSup₂_of_le q hq (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) hpos'')

end BranchDecomposition

/-! ### 3. Inductive Recurrence and Proof of Proposition 3 ($\beta > 2$) -/

section PropositionThree

/-- Partition of $\mathbb{T}$ into $\{\varnothing\}$ and the three neighbor sectors around
$\varnothing$. -/
theorem three_neighbors_cover_univ {γ : ℤ → Tree3} (hgeo : IsBiInfiniteGeodesic γ)
    (hzero : γ 0 = root3) :
    (Set.univ : Set Tree3) =
      {root3} ∪ lineTail γ 1 ∪ isTree_tree3.sector root3 (γ (-1)) ∪
        isTree_tree3.sector root3 (lineOffVert hgeo 0) := by
  ext y
  simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
  have hy : y ∈ isTree_tree3.sector root3 root3 :=
    isTree_tree3.isAncestor_iff_dist_add_dist_eq.mpr
      (by simp only [SimpleGraph.dist_self, zero_add])
  rw [isTree_tree3.sector_eq_insert_biUnion_children root3 root3,
    Set.mem_insert_iff, Set.mem_iUnion] at hy
  rcases hy with rfl | ⟨c, hc⟩
  · exact Or.inl (Or.inl (Or.inl rfl))
  · obtain ⟨hc_child, hyc⟩ := Set.mem_iUnion.mp hc
    have hadj0 : tree3.Adj (lineVert γ 0) c := by
      have hx0 : lineVert γ 0 = root3 := hzero
      rw [hx0]; exact hc_child.adj
    rcases (lineOffVert_spec hgeo 0).2.2.2 c hadj0 with rfl | rfl | rfl
    · have h01 : ((0 : ℕ) : ℤ) - 1 = -1 := by ring
      rw [h01] at hyc
      exact Or.inl (Or.inr hyc)
    · exact Or.inl (Or.inl (Or.inr hyc))
    · exact Or.inr hyc

/-- Restricting the added-road ball to the off-line root sector removes dependence on
$(\ell, v)$. -/
theorem drivingBallIn_sector_offVert_sub {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) (t : ℝ) (n : ℕ) :
    drivingBallIn (π + Measure.dirac (ℓ, v)) root3 t (isTree_tree3.ballFinset root3 (n + 1)) ∩
        isTree_tree3.sector root3 (lineOffVert hgeo 0) ⊆
      drivingBallIn π (lineOffVert hgeo 0) t
        (isTree_tree3.ballFinset (lineOffVert hgeo 0) n) := by
  intro y ⟨hy_ball, hy_sec⟩
  have hadj0 : tree3.Adj root3 (lineOffVert hgeo 0) := by
    have hx0 : lineVert γ 0 = root3 := hzero
    rw [← hx0]; exact (lineOffVert_spec hgeo 0).1
  have he_eq : edrivingDist (π + Measure.dirac (ℓ, v)) (lineOffVert hgeo 0) y =
      edrivingDist π (lineOffVert hgeo 0) y := by
    rw [edrivingDist_def, edrivingDist_def]
    refine walkEdrivingDist_congr _ fun a b ha hb hadj ↦
      fastestSpeedBetween_add_dirac_of_notMem fun hℓ_ab ↦ ?_
    have hx'_anc_a : isTree_tree3.IsAncestor root3 (lineOffVert hgeo 0) a :=
      isAncestor_of_mem_uniquePath hy_sec ha
    have hx'_on_ra : lineOffVert hgeo 0 ∈ (isTree_tree3.uniquePath root3 a).support := hx'_anc_a
    exact lineOffVert_notMem_lineVerts hgeo hrange 0
      (mem_lineVerts_of_mem_uniquePath (hzero ▸ lineVert_mem_lineVerts hrange 0) hℓ_ab.1 hx'_on_ra)
  have hle : edrivingDist π (lineOffVert hgeo 0) y ≤
      edrivingDist (π + Measure.dirac (ℓ, v)) root3 y := by
    rw [← he_eq]
    exact edrivingDist_le_of_mem_sector (π + Measure.dirac (ℓ, v)) hy_sec
  exact ⟨Finset.mem_coe.mpr (ballFinset_of_mem_sector hadj0 hy_sec hy_ball.1),
    (ENNReal.toReal_mono hy_ball.2.2.ne hle).trans hy_ball.2.1,
    lt_of_le_of_lt hle hy_ball.2.2⟩

private lemma drivingBallIn_lineBranch_sub {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    (π : Measure Road3) (v : SpeedPos) (t : ℝ) (n i : ℕ) (hi : 1 ≤ i) :
    drivingBallIn (π + Measure.dirac (ℓ, v)) root3 t (isTree_tree3.ballFinset root3 (n + 1)) ∩
        lineBranch hgeo i ⊆
      drivingBallIn π (lineVert γ i) t (isTree_tree3.ballFinset (lineVert γ i) n) := by
  intro y ⟨hy_ball, hy_br⟩
  have hy_tail : y ∈ lineTail γ i := lineBranch_subset_lineTail hgeo hzero hi hy_br
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mem_coe]
    exact ballFinset_of_mem_lineTail hgeo hzero hy_tail hy_ball.1 hi
  · have he_eq := edrivingDist_add_dirac_eq_on_lineBranch hgeo hrange hzero π v hi hy_br
    have hle : edrivingDist π (lineVert γ i) y ≤
        edrivingDist (π + Measure.dirac (ℓ, v)) root3 y := by
      rw [← he_eq]
      exact edrivingDist_le_of_mem_sector (π + Measure.dirac (ℓ, v)) hy_tail
    exact (ENNReal.toReal_mono hy_ball.2.2.ne hle).trans hy_ball.2.1
  · have he_eq := edrivingDist_add_dirac_eq_on_lineBranch hgeo hrange hzero π v hi hy_br
    have hle : edrivingDist π (lineVert γ i) y ≤
        edrivingDist (π + Measure.dirac (ℓ, v)) root3 y := by
      rw [← he_eq]
      exact edrivingDist_le_of_mem_sector (π + Measure.dirac (ℓ, v)) hy_tail
    exact lt_of_le_of_lt hle hy_ball.2.2

private lemma encard_biUnion_finset_le {α : Type*} (s : Finset ℕ) (f : ℕ → Set α) :
    (((⋃ i ∈ s, f i).encard : ℝ≥0∞)) ≤ ∑ i ∈ s, ((f i).encard : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    calc (((f a ∪ ⋃ i ∈ s, f i).encard : ℝ≥0∞))
      _ ≤ ((f a).encard + (⋃ i ∈ s, f i).encard : ℕ∞).toENNReal :=
          ENat.toENNReal_mono (Set.encard_union_le _ _)
      _ = ((f a).encard : ℝ≥0∞) + ((⋃ i ∈ s, f i).encard : ℝ≥0∞) :=
          ENat.toENNReal_add _ _
      _ ≤ ((f a).encard : ℝ≥0∞) + ∑ i ∈ s, ((f i).encard : ℝ≥0∞) :=
          add_le_add le_rfl ih

/-- Pointwise branch-decomposition and rewiring upper bound on $B \cap S''_1$
(`3_1.tex:570-628`). -/
theorem pointwise_lineTail_bound {ℓ : Line3} {γ : ℤ → Tree3}
    (hgeo : IsBiInfiniteGeodesic γ) (hrange : Set.range γ = lineVerts ℓ) (hzero : γ 0 = root3)
    {t : ℝ} (ht : 0 < t) {v : SpeedPos} (hv : 1 / t ≤ v.1) (n : ℕ) (π : Measure Road3)
    (hroot : fastestSpeedAt π root3 < ENNReal.ofReal v.1)
    (hspec : ∀ j ∈ Finset.Icc 1 ⌊t * v.1⌋₊,
      π {fastestRoadAt π (lineVert γ j)} = 1 ∧
      (fastestRoadAt π (lineVert γ j)).1 ∈ linePasses (lineVert γ j) ∧
      ENNReal.ofReal (fastestRoadAt π (lineVert γ j)).2.1 = fastestSpeedAt π (lineVert γ j)) :
    ((drivingBallIn (π + Measure.dirac (ℓ, v)) root3 t
        (isTree_tree3.ballFinset root3 (n + 1)) ∩ lineTail γ 1).encard : ℝ≥0∞) ≤
      (∑ i ∈ Finset.Icc 1 ⌊t * v.1⌋₊,
        ((drivingBallIn π (lineVert γ i) t
          (isTree_tree3.ballFinset (lineVert γ i) n)).encard : ℝ≥0∞)) +
      (∑ j ∈ Finset.Icc 1 ⌊t * v.1⌋₊,
        {π' : Measure Road3 | ENNReal.ofReal v.1 < fastestSpeedAt π' (lineVert γ j)}.indicator
          (fun π' ↦ ((drivingBallIn
            ((π' - Measure.dirac (fastestRoadAt π' (lineVert γ j))) +
              Measure.dirac (ℓ, (fastestRoadAt π' (lineVert γ j)).2))
            (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞)) π) := by
  classical
  let k := ⌊t * v.1⌋₊
  have htv1 : 1 ≤ t * v.1 := by rw [mul_comm]; exact (div_le_iff₀ ht).mp hv
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast htv1)
  have ht_lt_k1 : t < ((k + 1 : ℕ) : ℝ) / v.1 := by
    rw [lt_div_iff₀ v.2]
    have hlt := Nat.lt_floor_add_one (t * v.1)
    push_cast at hlt ⊢
    linarith
  let B := drivingBallIn (π + Measure.dirac (ℓ, v)) root3 t
    (isTree_tree3.ballFinset root3 (n + 1))
  let F_star (i : ℕ) : ℝ≥0∞ :=
    ((drivingBallIn π (lineVert γ i) t (isTree_tree3.ballFinset (lineVert γ i) n)).encard : ℝ≥0∞)
  let F_palm (j : ℕ) : ℝ≥0∞ :=
    {π' : Measure Road3 | ENNReal.ofReal v.1 < fastestSpeedAt π' (lineVert γ j)}.indicator
      (fun π' ↦ ((drivingBallIn
        ((π' - Measure.dirac (fastestRoadAt π' (lineVert γ j))) +
          Measure.dirac (ℓ, (fastestRoadAt π' (lineVert γ j)).2))
        (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞)) π
  by_cases hall_le : ∀ i ∈ Finset.Icc 1 k, fastestSpeedAt π (lineVert γ i) ≤ ENNReal.ofReal v.1
  · have hno_tail : B ∩ lineTail γ (k + 1) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyB hy_tail
      have hxk1_mem : lineVert γ (k + 1) ∈ (isTree_tree3.uniquePath root3 y).support := hy_tail
      have hdist_xk1 := edrivingDist_add_dirac_line_eq_of_le hgeo hrange hzero π v k
        hroot.le hall_le
      have hle_y : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / v.1) ≤
          edrivingDist (π + Measure.dirac (ℓ, v)) root3 y := by
        rw [← hdist_xk1, edrivingDist_add_of_mem_uniquePath _ hxk1_mem]
        exact le_self_add
      have hle_t : edrivingDist (π + Measure.dirac (ℓ, v)) root3 y ≤ ENNReal.ofReal t :=
        (ENNReal.ofReal_toReal hyB.2.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hyB.2.1)
      have hgt := lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) v.2)).mpr ht_lt_k1) hle_y
      exact not_lt_of_ge hle_t hgt
    have hsub : B ∩ lineTail γ 1 ⊆ ⋃ i ∈ Finset.Icc 1 k,
        drivingBallIn π (lineVert γ i) t (isTree_tree3.ballFinset (lineVert γ i) n) := by
      intro y ⟨hyB, hy_tail⟩
      rw [lineTail_eq_biUnion_branch_union_tail hgeo hzero le_rfl hk1, Set.mem_union] at hy_tail
      rcases hy_tail with hy_brs | hy_tl
      · obtain ⟨i, hi_mem, hy_br⟩ := Set.mem_iUnion₂.mp hy_brs
        refine Set.mem_iUnion₂.mpr ⟨i, hi_mem, ?_⟩
        exact drivingBallIn_lineBranch_sub hgeo hrange hzero π v t n i
          (Finset.mem_Icc.mp hi_mem).1 ⟨hyB, hy_br⟩
      · exfalso
        have : y ∈ B ∩ lineTail γ (k + 1) := ⟨hyB, hy_tl⟩
        rw [hno_tail] at this
        exact this
    exact ((ENat.toENNReal_mono (Set.encard_mono hsub)).trans
      (encard_biUnion_finset_le (Finset.Icc 1 k) _)).trans le_self_add
  · push Not at hall_le
    let Sgt := (Finset.Icc 1 k).filter
      (fun i ↦ ENNReal.ofReal v.1 < fastestSpeedAt π (lineVert γ i))
    have hSgt_ne : Sgt.Nonempty := by
      obtain ⟨i, hi, hgt⟩ := hall_le
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgt⟩⟩
    let j := Sgt.min' hSgt_ne
    have hj_mem_Sgt : j ∈ Sgt := Finset.min'_mem Sgt hSgt_ne
    have hj_Icc : j ∈ Finset.Icc 1 k := (Finset.mem_filter.mp hj_mem_Sgt).1
    have hj_gt : ENNReal.ofReal v.1 < fastestSpeedAt π (lineVert γ j) :=
      (Finset.mem_filter.mp hj_mem_Sgt).2
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj_Icc).2
    have hprefix_sub : B ∩ lineTail γ 1 ⊆
        (⋃ i ∈ Finset.Icc 1 (j - 1),
          drivingBallIn π (lineVert γ i) t (isTree_tree3.ballFinset (lineVert γ i) n)) ∪
        (B ∩ lineTail γ j) := by
      rcases eq_or_lt_of_le hj1 with hj_eq | hj_gt1
      · rw [← hj_eq]
        exact Set.subset_union_right
      · intro y ⟨hyB, hy_tail⟩
        rw [lineTail_eq_biUnion_branch_union_tail hgeo hzero le_rfl (by omega : 1 ≤ j - 1),
          show j - 1 + 1 = j by omega, Set.mem_union] at hy_tail
        rcases hy_tail with hy_brs | hy_tl
        · obtain ⟨i, hi_mem, hy_br⟩ := Set.mem_iUnion₂.mp hy_brs
          exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi_mem,
            drivingBallIn_lineBranch_sub hgeo hrange hzero π v t n i
              (Finset.mem_Icc.mp hi_mem).1 ⟨hyB, hy_br⟩⟩)
        · exact Or.inr ⟨hyB, hy_tl⟩
    let r₀ := fastestRoadAt π (lineVert γ j)
    obtain ⟨hr₀_atom, hr₀_pass, hr₀_spd_eq⟩ := hspec j hj_Icc
    have hr₀_xj : lineVert γ j ∈ lineVerts r₀.1 := mem_linePasses_iff.mp hr₀_pass
    have hr₀_spd : v.1 < r₀.2.1 := by
      rw [← hr₀_spd_eq] at hj_gt
      exact (ENNReal.ofReal_lt_ofReal_iff r₀.2.2).mp hj_gt
    have htail_j_bound : ((B ∩ lineTail γ j).encard : ℝ≥0∞) ≤ F_star j + F_palm j := by
      by_cases hall_r₀ : ∀ m ≥ j, lineVert γ m ∈ lineVerts r₀.1
      · have hsub_j : B ∩ lineTail γ j ⊆
            drivingBallIn π (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n) := by
          intro y ⟨hyB, hy_tl⟩
          have hr₀_pos : 0 < π {r₀} := by rw [hr₀_atom]; exact zero_lt_one
          have heq := edrivingDist_add_dirac_eq_on_lineTail_of_all_mem hgeo hrange hzero π v hj1
            hr₀_pos hr₀_spd hall_r₀ hy_tl
          have hle : edrivingDist π (lineVert γ j) y ≤
              edrivingDist (π + Measure.dirac (ℓ, v)) root3 y := by
            rw [← heq]
            exact edrivingDist_le_of_mem_sector (π + Measure.dirac (ℓ, v)) hy_tl
          refine ⟨Finset.mem_coe.mpr (ballFinset_of_mem_lineTail hgeo hzero hy_tl hyB.1 hj1),
            (ENNReal.toReal_mono hyB.2.2.ne hle).trans hyB.2.1, lt_of_le_of_lt hle hyB.2.2⟩
        exact (ENat.toENNReal_mono (Set.encard_mono hsub_j)).trans le_self_add
      · have hex_not : ∃ m : ℕ, j ≤ m ∧ lineVert γ m ∉ lineVerts r₀.1 := by
          push Not at hall_r₀
          exact hall_r₀
        let m₀ := Nat.find hex_not
        have hm₀_spec : j ≤ m₀ ∧ lineVert γ m₀ ∉ lineVerts r₀.1 := Nat.find_spec hex_not
        have hm₀_ne : m₀ ≠ j := fun h ↦ hm₀_spec.2 (h ▸ hr₀_xj)
        let l := m₀ - 1
        have hjl : j ≤ l := by omega
        have hl1 : l + 1 = m₀ := by omega
        have hr₀_not_l1 : lineVert γ (l + 1) ∉ lineVerts r₀.1 := hl1 ▸ hm₀_spec.2
        have hsub_j : B ∩ lineTail γ j ⊆
            drivingBallIn π (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n) ∪
            drivingBallIn ((π - Measure.dirac r₀) + Measure.dirac (ℓ, r₀.2)) (lineVert γ j) t
              (isTree_tree3.ballFinset (lineVert γ j) n) := by
          intro y ⟨hyB, hy_tl⟩
          have hy_ball_j : y ∈ isTree_tree3.ballFinset (lineVert γ j) n :=
            ballFinset_of_mem_lineTail hgeo hzero hy_tl hyB.1 hj1
          have hy_tl_orig : y ∈ lineTail γ j := hy_tl
          rw [lineTail_eq_biUnion_branch_union_tail hgeo hzero hj1 hjl, Set.mem_union] at hy_tl
          rcases hy_tl with hy_brs | hy_tl1
          · left
            obtain ⟨i, hi_mem, hy_br⟩ := Set.mem_iUnion₂.mp hy_brs
            have hji : j ≤ i := (Finset.mem_Icc.mp hi_mem).1
            have hil : i ≤ l := (Finset.mem_Icc.mp hi_mem).2
            have hi1 : 1 ≤ i := le_trans hj1 hji
            have hxi_mem_path : lineVert γ i ∈
                (isTree_tree3.uniquePath (lineVert γ j) y).support := by
              rw [← IsTree.isAncestor_def, isTree_tree3.isAncestor_iff_dist_add_dist_eq]
              have h1 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
                (isAncestor_lineVert hgeo hzero hji)
              have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
                (lineBranch_subset_lineTail hgeo hzero hi1 hy_br)
              have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hy_tl_orig
              omega
            have he_eq : edrivingDist (π + Measure.dirac (ℓ, v)) (lineVert γ j) y =
                edrivingDist π (lineVert γ j) y := by
              rw [edrivingDist_add_of_mem_uniquePath _ hxi_mem_path,
                edrivingDist_add_of_mem_uniquePath _ hxi_mem_path,
                edrivingDist_add_dirac_eq_on_lineBranch hgeo hrange hzero π v hi1 hy_br]
              congr 1
              rw [edrivingDist_def, edrivingDist_def]
              refine walkEdrivingDist_congr _ fun a b ha hb hadj ↦ ?_
              by_cases hℓ_ab : ℓ ∈ linePassesBoth a b
              · have hmem_r₀ :
                    ∀ z ∈ (isTree_tree3.uniquePath (lineVert γ j) (lineVert γ i)).support,
                    z ∈ lineVerts ℓ → z ∈ lineVerts r₀.1 := by
                  intro z hz hz_ℓ
                  have hz_anc_j : isTree_tree3.IsAncestor root3 (lineVert γ j) z :=
                    isAncestor_of_mem_uniquePath (isAncestor_lineVert hgeo hzero hji) hz
                  have hz_anc_i : isTree_tree3.IsAncestor root3 z (lineVert γ i) := by
                    rw [isTree_tree3.isAncestor_iff_dist_add_dist_eq]
                    have h1 := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hz
                    have h2 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp
                      (isAncestor_lineVert hgeo hzero hji)
                    have h3 := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz_anc_j
                    omega
                  rw [← hrange] at hz_ℓ
                  obtain ⟨m, rfl⟩ := hz_ℓ
                  rcases le_or_gt 0 m with hm | hm
                  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
                    have hlen1 := isTree_tree3.vertexLength_le_of_isAncestor hz_anc_j
                    have hlen2 := isTree_tree3.vertexLength_le_of_isAncestor hz_anc_i
                    rw [vertexLength_root3, vertexLength_root3,
                      dist_root3_lineVert hgeo hzero j, ← hzero, hgeo] at hlen1
                    rw [vertexLength_root3, vertexLength_root3,
                      dist_root3_lineVert hgeo hzero i, ← hzero, hgeo] at hlen2
                    have hq_lt_m₀ : q < m₀ := by omega
                    by_contra hnot_r₀
                    exact Nat.find_min hex_not hq_lt_m₀ ⟨by omega, hnot_r₀⟩
                  · exfalso
                    have hadd := isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz_anc_j
                    rw [dist_root3_lineVert hgeo hzero j, ← hzero, lineVert, hgeo, hgeo] at hadd
                    have h1_eq : (((j : ℤ) - m).natAbs : ℤ) = (j + (-m).natAbs : ℕ) := by
                      rw [Int.natAbs_of_nonneg (by omega), Nat.cast_add,
                        Int.natAbs_of_nonneg (by omega)]
                      omega
                    have h1_nat : ((j : ℤ) - m).natAbs = j + (-m).natAbs :=
                      Nat.cast_injective h1_eq
                    rw [h1_nat] at hadd
                    simp only [zero_sub] at hadd
                    omega
                have hr₀_ab : r₀ ∈ linePassesBoth a b ×ˢ Set.univ :=
                  ⟨⟨hmem_r₀ a ha hℓ_ab.1, hmem_r₀ b hb hℓ_ab.2⟩, trivial⟩
                have hr₀_pos : 0 < π {r₀} := by rw [hr₀_atom]; exact zero_lt_one
                have hge_r₀ : ENNReal.ofReal r₀.2.1 ≤ fastestSpeedBetween π a b :=
                  ofReal_le_fastestSpeedIn_of_mem
                    (E := linePassesBoth a b ×ˢ Set.univ) (r := r₀) hr₀_ab hr₀_pos
                refine le_antisymm ?_ (iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ le_iSup₂_of_le q hq
                  (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ))
                    (lt_of_lt_of_le hpos (Measure.le_add_right le_rfl _))))
                refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
                let B_ab : Set Road3 := linePassesBoth a b ×ˢ Set.univ ∩
                  (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))
                have hmB : MeasurableSet B_ab :=
                  (((isClopen_linePassesBoth hadj.ne).isOpen.measurableSet).prod
                    MeasurableSet.univ).inter
                    (MeasurableSet.univ.prod (measurableSet_Ici_speedPos _))
                change 0 < (π + Measure.dirac (ℓ, v)) B_ab at hpos
                rw [add_apply, Measure.dirac_apply' _ hmB] at hpos
                by_cases hdir : (ℓ, v) ∈ B_ab
                · exact (ENNReal.ofReal_le_ofReal (le_trans hdir.2.2 hr₀_spd.le)).trans hge_r₀
                · rw [Set.indicator_of_notMem hdir, add_zero] at hpos
                  exact le_iSup₂_of_le q hq (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) hpos)
              · exact fastestSpeedBetween_add_dirac_of_notMem hℓ_ab
            have hmono_ed : edrivingDist π (lineVert γ j) y ≤
                edrivingDist (π + Measure.dirac (ℓ, v)) root3 y := by
              rw [← he_eq]
              exact edrivingDist_le_of_mem_sector (π + Measure.dirac (ℓ, v)) hy_tl_orig
            exact ⟨Finset.mem_coe.mpr hy_ball_j,
              (ENNReal.toReal_mono hyB.2.2.ne hmono_ed).trans hyB.2.1,
              lt_of_le_of_lt hmono_ed hyB.2.2⟩
          · right
            have hrew : edrivingDist ((π - Measure.dirac r₀) + Measure.dirac (ℓ, r₀.2))
                (lineVert γ j) y ≤ edrivingDist (π + Measure.dirac (ℓ, v)) root3 y :=
              (edrivingDist_rewire_le_on_lineTail hgeo hrange hzero π v hjl hr₀_atom hr₀_xj
                hr₀_spd hr₀_not_l1 hy_tl1).trans
                (edrivingDist_le_of_mem_sector (π + Measure.dirac (ℓ, v)) hy_tl_orig)
            exact ⟨Finset.mem_coe.mpr hy_ball_j,
              (ENNReal.toReal_mono hyB.2.2.ne hrew).trans hyB.2.1,
              lt_of_le_of_lt hrew hyB.2.2⟩
        have hF_palm : F_palm j = ((drivingBallIn ((π - Measure.dirac r₀) +
            Measure.dirac (ℓ, r₀.2)) (lineVert γ j) t
            (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞) := by
          dsimp only [F_palm]
          rw [Set.indicator_of_mem hj_gt]
        rw [hF_palm]
        calc ((B ∩ lineTail γ j).encard : ℝ≥0∞)
          _ ≤ ((drivingBallIn π (lineVert γ j) t
                (isTree_tree3.ballFinset (lineVert γ j) n)).encard +
                (drivingBallIn ((π - Measure.dirac r₀) + Measure.dirac (ℓ, r₀.2))
                  (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n)).encard :
                ℕ∞).toENNReal :=
              ENat.toENNReal_mono ((Set.encard_mono hsub_j).trans (Set.encard_union_le _ _))
          _ = F_star j + ((drivingBallIn ((π - Measure.dirac r₀) + Measure.dirac (ℓ, r₀.2))
                (lineVert γ j) t (isTree_tree3.ballFinset (lineVert γ j) n)).encard : ℝ≥0∞) :=
              ENat.toENNReal_add _ _
    have hsum_Icc : (∑ i ∈ Finset.Icc 1 (j - 1), F_star i) + F_star j ≤
        ∑ i ∈ Finset.Icc 1 k, F_star i := by
      have hunion_eq : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_mem : j ∉ Finset.Icc 1 (j - 1) := by simp only [Finset.mem_Icc]; omega
      calc (∑ i ∈ Finset.Icc 1 (j - 1), F_star i) + F_star j
        _ = ∑ i ∈ Finset.Icc 1 j, F_star i := by
            rw [hunion_eq, Finset.sum_insert hnot_mem, add_comm]
        _ ≤ ∑ i ∈ Finset.Icc 1 k, F_star i :=
            Finset.sum_le_sum_of_subset fun i hi ↦ by
              simp only [Finset.mem_Icc] at hi ⊢; omega
    have hpalm_le : F_palm j ≤ ∑ m ∈ Finset.Icc 1 k, F_palm m :=
      Finset.single_le_sum (fun _ _ ↦ bot_le) hj_Icc
    calc ((B ∩ lineTail γ 1).encard : ℝ≥0∞)
      _ ≤ (((⋃ i ∈ Finset.Icc 1 (j - 1),
              drivingBallIn π (lineVert γ i) t (isTree_tree3.ballFinset (lineVert γ i) n)) ∪
            (B ∩ lineTail γ j)).encard : ℝ≥0∞) :=
          ENat.toENNReal_mono (Set.encard_mono hprefix_sub)
      _ ≤ ((⋃ i ∈ Finset.Icc 1 (j - 1),
              drivingBallIn π (lineVert γ i) t
                (isTree_tree3.ballFinset (lineVert γ i) n)).encard : ℝ≥0∞) +
            ((B ∩ lineTail γ j).encard : ℝ≥0∞) :=
          (ENat.toENNReal_mono (Set.encard_union_le _ _)).trans_eq (ENat.toENNReal_add _ _)
      _ ≤ (∑ i ∈ Finset.Icc 1 (j - 1), F_star i) + (F_star j + F_palm j) :=
          add_le_add (encard_biUnion_finset_le _ _) htail_j_bound
      _ = ((∑ i ∈ Finset.Icc 1 (j - 1), F_star i) + F_star j) + F_palm j := by ring
      _ ≤ (∑ i ∈ Finset.Icc 1 k, F_star i) + ∑ m ∈ Finset.Icc 1 k, F_palm m :=
          add_le_add hsum_Icc hpalm_le


end PropositionThree

end Papers.arxiv_2310_09286
