module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Levine, Vittoria Silvestri,
   "Universality Conjectures for Activated Random Walk", arXiv:2306.01698,
   https://arxiv.org/abs/2306.01698, DOI: https://doi.org/10.1214/24-ps25. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.WiredNonFixation
public import PaperLib.Probability.MixingCutoff.Basic
public import Papers.arxiv_2306_01698.StationaryErgodic

/-!
# The Wired Markov Chain for Activated Random Walk

Formalization of Section 5 (`\label{s:wiredchain}`, lines 379–533) of Lionel Levine and Vittoria
Silvestri, *Universality Conjectures for Activated Random Walk* (`arXiv:2306.01698v1`,
`universality-conjectures-ARW_arxiv_v1.tex`), on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers. Commutation of single-site driving operators, the Exact Sampling Proposition (stationarity
and Doeblin uniqueness), Følner box exhaustions, uniqueness and `[0, 1]`-bounds for stationary
densities, Kolmogorov projective extension for the infinite-volume wired limit, the full Markov
contradiction proof of Proposition `\label{p:hockey}`, mixing-time cut-off asymptotics, and the
`d = 2` non-vacuity witness are proved under standard Lean axioms together with the registered
`PaperLib` pillars cited below (`rolla_tournier_wiredThreshold_ge_critical`,
`wiredThresholdDensity_eq_arwCriticalDensity_of_hockeyStick`, and
`exists_d2_wiredMarkovChain_witness` use `rolla_tournier_criticalDensity_le_wiredThresholdDensity`,
and `exists_d2_wiredMarkovChain_witness` also uses `rolla_sidoravicius_zindy_criticalDensity_bounds`
through positivity/threshold bounds; all other results depend solely on standard Lean axioms).

## Main declarations

- **Section 5.1 (Stationary distribution & Følner densities)**:
  `hasEscapePaths_finset_latticeNeighbors`, `wiredLatticeSingleSite_comm`,
  `wiredLattice_exactSampling_stationary`, `wiredLattice_exactSampling_unique_singleSite`,
  `wiredLattice_exactSampling_unique_uniform`, `existsUnique_wiredLattice_stationary_singleSite`,
  `existsUnique_wiredLattice_stationary_uniform`, `wiredExactSampleLaw_real_singleton`,
  `IsLatticeExhaustion`, `isLatticeExhaustion_latticeBox`, `IsFolnerExhaustion`,
  `isFolnerExhaustion_latticeBox`, `wiredConfigCount_terminalBoolConfig`,
  `wiredExactSampleLaw_real_density_eq`, `IsWiredStationaryDensity`,
  `isWiredStationaryDensity_iff_totalSleepingCount`, `IsWiredStationaryDensity.bounds`,
  `IsWiredStationaryDensity.unique`, `WiredStationaryDensityProp`,
  `CriticalDensitiesCoincideProp`.
- **Section 5.2 (Infinite-volume limit)**: `wiredMarginal`, `isProbabilityMeasure_wiredMarginal`,
  `map_restrict₂_wiredMarginal`, `WiredInfiniteVolumeLimitProp`, `IsWiredInfiniteVolumeLimit`,
  `IsWiredInfiniteVolumeLimit.unique`, `existsUnique_wiredInfiniteVolumeLimit`,
  `LimitingMeasuresCoincideProp`, `WiredBulkDensityProp`.
- **Section 5.3 (Hockey stick conjecture & Proposition `\label{p:hockey}`)**:
  `rolla_tournier_wiredThreshold_ge_critical`, `WiredHockeyStickProp`,
  `wiredHockeyStickProp_iff_piecewise`,
  `wiredThresholdDensity_eq_arwCriticalDensity_of_hockeyStick`.
- **Sections 5.4 & 5.5 (Fast mixing, incompressibility & witness)**:
  `discreteEuclideanBall`, `mem_discreteEuclideanBall_iff`, `WiredBallCutoffProp`,
  `WiredBallCutoffProp.tendsto_mixingTime_div`, `cubeParticleCount`, `cubeParticleCount_le`,
  `WiredIncompressibilityProp`, `exists_d2_wiredMarkovChain_witness`.

## Source correspondence

- **Section 5**:
  - Section 5.1 (lines 386–423): commutation (line 387), Exact sampling Proposition (lines
    392–395), `\label{c.stationary}` (Conjecture 10, lines 415–419), and `\label{c.densities}`
    (Conjecture 11, lines 420–423).
  - Section 5.2 (`\label{s:defpi}`, lines 425–452): `\label{c.infinitevolume}` (Conjecture 12,
    lines 429–431), Kolmogorov extension `\label{eq:infinitevolume}` (lines 435–439),
    `\label{q.measures}` (Question 13, lines 441–444), and `\label{c.bulkdensity}` (Conjecture 14,
    lines 449–452).
  - Section 5.3 (lines 454–506): `\label{th:RT}` (Theorem 15, lines 463–465), `\label{c:hockey}`
    (Conjecture 16, lines 469–474), and Proposition `\label{p:hockey}` (lines 485–506).
  - Section 5.4 (`\label{s.mixing}`, lines 509–521): `\label{c.cutoff}` (Conjecture 18, lines
    514–517).
  - Section 5.5 (lines 522–532): `\label{c.compress}` (Conjecture 19, lines 527–530).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_01698

open ProbabilityTheory PaperLib.ProbabilityTheory MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal Matrix

/-! ### Local private utilities -/

private lemma measure_eq_of_forall_singleton_finite {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {μ ν : Measure X} (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  ext S _
  have hS : S = ⋃ x ∈ S.toFinite.toFinset, ({x} : Set X) := by ext x; simp
  rw [hS,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measureReal_sum_univ_eq_one {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (∑ x : X, μ.real {x}) = 1 := by
  have huniv : (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) := by
    ext x; simp
  have hmeas : μ Set.univ = ∑ x ∈ (Finset.univ : Finset X), μ {x} := by
    rw [huniv, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [measure_univ] at hmeas
  simp_rw [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), ← hmeas, ENNReal.toReal_one]

private lemma tendsto_sum_finset {ι κ : Type*} {l : Filter κ} (s : Finset ι)
    {f : ι → κ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (m : ι → Measure X) (A : Set X) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measureReal_univ_le_add_of_union {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {A B : Set X} (hcov : Set.univ ⊆ A ∪ B) :
    1 ≤ μ.real A + μ.real B := by
  have hle : (1 : ℝ≥0∞) ≤ μ A + μ B := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (A ∪ B) := measure_mono hcov
      _ ≤ μ A + μ B := measure_union_le A B
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A,
    measure_ne_top μ B⟩) hle
  rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)] at hreal

/-! ### 1. Section 5.1: Commutation, exact sampling, and Følner stationary density -/

section Section5_1

/-- Every finite lattice subset `V ⊂ ℤ^d` (`d ≥ 1`) admits escape paths under
`latticeNeighbors d`. -/
theorem hasEscapePaths_finset_latticeNeighbors (d : ℕ) [NeZero d] (V : Finset (Fin d → ℤ)) :
    HasEscapePaths (latticeNeighbors d) V := by
  let M : ℕ := V.sup siteInfNorm
  refine hasEscapePaths_iff_exists_dist.mpr
    ⟨fun x ↦ ((M : ℤ) + 1 - x 0).toNat, fun x hx ↦ ?_⟩
  refine ⟨x + PaperLib.ProbabilityTheory.latticeSignedBasis d (0, true),
    add_latticeSignedBasis_mem_latticeNeighbors x (0, true), ?_⟩
  by_cases hy : x + PaperLib.ProbabilityTheory.latticeSignedBasis d (0, true) ∈ V
  · right
    refine ⟨hy, ?_⟩
    have hx_le : (x 0).natAbs ≤ M :=
      (natAbs_le_siteInfNorm x 0).trans (Finset.le_sup (f := siteInfNorm) hx)
    have hy0 : (x + PaperLib.ProbabilityTheory.latticeSignedBasis d (0, true)) 0 = x 0 + 1 := by
      simp
    have hy_le : (x 0 + 1).natAbs ≤ M :=
      hy0 ▸ (natAbs_le_siteInfNorm _ 0).trans (Finset.le_sup (f := siteInfNorm) hy)
    dsimp only
    rw [hy0]
    omega
  · exact Or.inl hy

/-- **Commutation of single-site wired transition operators** (Section 5.1, line 387): on any
finite subset `V ⊂ ℤ^d` (`d ≥ 1`) and `u, v ∈ V`, `P_u * P_v = P_v * P_u`. -/
theorem wiredLatticeSingleSite_comm (d : ℕ) [NeZero d] (V : Finset (Fin d → ℤ)) (lam : ℝ)
    {u v : Fin d → ℤ} (hu : u ∈ V) (hv : v ∈ V) :
    wiredSingleSiteMatrix V (latticeNeighbors d) lam u *
        wiredSingleSiteMatrix V (latticeNeighbors d) lam v =
      wiredSingleSiteMatrix V (latticeNeighbors d) lam v *
        wiredSingleSiteMatrix V (latticeNeighbors d) lam u :=
  wiredSingleSiteMatrix_mul_comm (latticeNeighbors_nonempty d)
    (hasEscapePaths_finset_latticeNeighbors d V) lam hu hv

/-- **Exact Sampling Proposition — stationarity** (Proposition 9, lines 392–395): on any finite
`V ⊂ ℤ^d` (`d ≥ 1`), the exact-sampling distribution
`wiredExactSampleVec V (latticeNeighbors d) lam` is stationary for every single-site wired chain
`P_v` (`v ∈ V`) and for the uniformly driven wired chain `wiredUniformMatrix`. -/
theorem wiredLattice_exactSampling_stationary (d : ℕ) [NeZero d] (V : Finset (Fin d → ℤ))
    (lam : ℝ) :
    (∀ v ∈ V, IsStationaryMeasure (wiredSingleSiteMatrix V (latticeNeighbors d) lam v)
      (wiredExactSampleVec V (latticeNeighbors d) lam)) ∧
      IsStationaryMeasure (wiredUniformMatrix V (latticeNeighbors d) lam)
        (wiredExactSampleVec V (latticeNeighbors d) lam) :=
  ⟨fun _ hv ↦ isStationaryMeasure_wiredSingleSite (latticeNeighbors_nonempty d)
      (hasEscapePaths_finset_latticeNeighbors d V) lam hv,
    isStationaryMeasure_wiredUniform (latticeNeighbors_nonempty d)
      (hasEscapePaths_finset_latticeNeighbors d V) lam⟩

/-- **Exact Sampling Proposition — single-site uniqueness** (Proposition 9, lines 392–395): if
`v ∈ V` can reach every site of `V` within `V`, then `wiredExactSampleVec` is the unique stationary
probability distribution of `wiredSingleSiteMatrix V (latticeNeighbors d) lam v`. -/
theorem wiredLattice_exactSampling_unique_singleSite (d : ℕ) [NeZero d]
    (V : Finset (Fin d → ℤ)) (lam : ℝ) {v : Fin d → ℤ} (hv : v ∈ V)
    (hreach : IsReachableIn (latticeNeighbors d) V v) {π : (V → Bool) → ℝ}
    (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (wiredSingleSiteMatrix V (latticeNeighbors d) lam v) π) :
    π = wiredExactSampleVec V (latticeNeighbors d) lam :=
  eq_wiredExactSampleVec_of_isStationary_singleSite (latticeNeighbors_nonempty d)
    (hasEscapePaths_finset_latticeNeighbors d V) lam hv hreach hπ hstat

/-- Existential uniqueness form of single-site exact sampling on `V ⊂ ℤ^d` (`d ≥ 1`). -/
theorem existsUnique_wiredLattice_stationary_singleSite (d : ℕ) [NeZero d]
    (V : Finset (Fin d → ℤ)) (lam : ℝ) {v : Fin d → ℤ} (hv : v ∈ V)
    (hreach : IsReachableIn (latticeNeighbors d) V v) :
    ∃! π : (V → Bool) → ℝ,
      IsProbDist π ∧
        IsStationaryMeasure (wiredSingleSiteMatrix V (latticeNeighbors d) lam v) π :=
  ⟨wiredExactSampleVec V (latticeNeighbors d) lam,
    ⟨isProbDist_wiredExactSampleVec V (latticeNeighbors_nonempty d) lam,
      (wiredLattice_exactSampling_stationary d V lam).1 v hv⟩,
    fun _ ⟨hπ, hstat⟩ ↦
      wiredLattice_exactSampling_unique_singleSite d V lam hv hreach hπ hstat⟩

/-- **Exact Sampling Proposition — uniform uniqueness** (Proposition 9, lines 392–395): for any
nonempty finite `V ⊂ ℤ^d` (`d ≥ 1`), `wiredExactSampleVec` is the unique stationary probability
distribution of `wiredUniformMatrix V (latticeNeighbors d) lam`. -/
theorem wiredLattice_exactSampling_unique_uniform (d : ℕ) [NeZero d] {V : Finset (Fin d → ℤ)}
    (hV : V.Nonempty) (lam : ℝ) {π : (V → Bool) → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (wiredUniformMatrix V (latticeNeighbors d) lam) π) :
    π = wiredExactSampleVec V (latticeNeighbors d) lam :=
  eq_wiredExactSampleVec_of_isStationary_uniform hV (latticeNeighbors_nonempty d)
    (hasEscapePaths_finset_latticeNeighbors d V) lam hπ hstat

/-- Existential uniqueness form of uniformly driven exact sampling on nonempty `V ⊂ ℤ^d`. -/
theorem existsUnique_wiredLattice_stationary_uniform (d : ℕ) [NeZero d]
    {V : Finset (Fin d → ℤ)} (hV : V.Nonempty) (lam : ℝ) :
    ∃! π : (V → Bool) → ℝ,
      IsProbDist π ∧ IsStationaryMeasure (wiredUniformMatrix V (latticeNeighbors d) lam) π :=
  ⟨wiredExactSampleVec V (latticeNeighbors d) lam,
    ⟨isProbDist_wiredExactSampleVec V (latticeNeighbors_nonempty d) lam,
      (wiredLattice_exactSampling_stationary d V lam).2⟩,
    fun _ ⟨hπ, hstat⟩ ↦
      wiredLattice_exactSampling_unique_uniform d hV lam hπ hstat⟩

/-- Singleton mass of `wiredExactSampleLaw` equals `wiredExactSampleVec`. -/
@[simp]
theorem wiredExactSampleLaw_real_singleton (d : ℕ) [NeZero d] (V : Finset (Fin d → ℤ))
    (lam : ℝ) (w : V → Bool) :
    (wiredExactSampleLaw V (latticeNeighbors d) lam).real {w} =
      wiredExactSampleVec V (latticeNeighbors d) lam w := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  rw [wiredExactSampleLaw_def, Measure.real_def,
    Measure.map_apply (measurable_terminalBoolConfig V _) (measurableSet_singleton w),
    wiredExactSampleVec_apply, Measure.real_def]
  rfl

/-- An increasing exhaustion `V₁ ⊆ V₂ ⊆ ⋯` of `ℤ^d` (`Fin d → ℤ`). -/
def IsLatticeExhaustion (d : ℕ) (V : ℕ → Finset (Fin d → ℤ)) : Prop :=
  Monotone V ∧ ∀ x : Fin d → ℤ, ∃ n : ℕ, x ∈ V n

/-- Definitional expansion of `IsLatticeExhaustion`. -/
theorem isLatticeExhaustion_def (d : ℕ) (V : ℕ → Finset (Fin d → ℤ)) :
    IsLatticeExhaustion d V = (Monotone V ∧ ∀ x : Fin d → ℤ, ∃ n : ℕ, x ∈ V n) := by rfl

/-- Logical characterization of `IsLatticeExhaustion`. -/
@[simp]
theorem isLatticeExhaustion_iff (d : ℕ) (V : ℕ → Finset (Fin d → ℤ)) :
    IsLatticeExhaustion d V ↔ Monotone V ∧ ∀ x : Fin d → ℤ, ∃ n : ℕ, x ∈ V n := Iff.rfl

/-- Every `IsLatticeExhaustion d V` is eventually nonempty. -/
theorem IsLatticeExhaustion.eventually_nonempty {d : ℕ} {V : ℕ → Finset (Fin d → ℤ)}
    (hV : IsLatticeExhaustion d V) : ∀ᶠ n in atTop, (V n).Nonempty := by
  rcases hV.2 0 with ⟨n₀, hn₀⟩
  exact eventually_atTop.mpr ⟨n₀, fun n hn ↦ ⟨0, hV.1 hn hn₀⟩⟩

/-- The `ℓ^∞` boxes `n ↦ latticeBox d n` form a lattice exhaustion of `ℤ^d`. -/
theorem isLatticeExhaustion_latticeBox (d : ℕ) : IsLatticeExhaustion d (latticeBox d) :=
  ⟨fun _ _ h ↦ latticeBox_mono h, fun x ↦ ⟨siteInfNorm x, mem_latticeBox_iff.mpr le_rfl⟩⟩

/-- A Følner exhaustion of `ℤ^d`: an increasing exhaustion `V_n` satisfying
`#(∂V_n) / #V_n → 0` as `n → ∞`. -/
def IsFolnerExhaustion (d : ℕ) (V : ℕ → Finset (Fin d → ℤ)) : Prop :=
  IsLatticeExhaustion d V ∧
    Tendsto (fun n : ℕ ↦
      ((outerBoundary (latticeNeighbors d) (V n)).card : ℝ) / ((V n).card : ℝ))
      atTop (𝓝 0)

/-- Definitional expansion of `IsFolnerExhaustion`. -/
theorem isFolnerExhaustion_def (d : ℕ) (V : ℕ → Finset (Fin d → ℤ)) :
    IsFolnerExhaustion d V =
      (IsLatticeExhaustion d V ∧
        Tendsto (fun n : ℕ ↦
          ((outerBoundary (latticeNeighbors d) (V n)).card : ℝ) / ((V n).card : ℝ))
          atTop (𝓝 0)) := by rfl

/-- Logical characterization of `IsFolnerExhaustion`. -/
@[simp]
theorem isFolnerExhaustion_iff (d : ℕ) (V : ℕ → Finset (Fin d → ℤ)) :
    IsFolnerExhaustion d V ↔
      IsLatticeExhaustion d V ∧
        Tendsto (fun n : ℕ ↦
          ((outerBoundary (latticeNeighbors d) (V n)).card : ℝ) / ((V n).card : ℝ))
          atTop (𝓝 0) := Iff.rfl

/-- The `ℓ^∞` boxes `n ↦ latticeBox d n` form a Følner exhaustion in every dimension `d ≥ 1`. -/
theorem isFolnerExhaustion_latticeBox (d : ℕ) [NeZero d] :
    IsFolnerExhaustion d (latticeBox d) := by
  refine ⟨isLatticeExhaustion_latticeBox d, ?_⟩
  have houter : ∀ n : ℕ, outerBoundary (latticeNeighbors d) (latticeBox d n) =
      latticeBoxBoundary d n := fun _ ↦ rfl
  have hd_sub : (d - 1) + 1 = d := Nat.sub_add_cancel (NeZero.pos d)
  have hratio : (fun n : ℕ ↦
      ((outerBoundary (latticeNeighbors d) (latticeBox d n)).card : ℝ) /
        ((latticeBox d n).card : ℝ)) =
      fun n : ℕ ↦ (2 * (d : ℝ)) / (2 * (n : ℝ) + 1) := by
    ext n
    rw [houter n, card_latticeBoxBoundary, card_latticeBox]
    have hm_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    push_cast
    have hpow_d : (2 * (n : ℝ) + 1) ^ d =
        (2 * (n : ℝ) + 1) ^ (d - 1) * (2 * (n : ℝ) + 1) := by
      conv_lhs => rw [← hd_sub, pow_succ]
    rw [hpow_d]
    have hpow_ne : (2 * (n : ℝ) + 1) ^ (d - 1) ≠ 0 := pow_ne_zero _ hm_pos.ne'
    calc (2 * (d : ℝ) * (2 * (n : ℝ) + 1) ^ (d - 1)) /
          ((2 * (n : ℝ) + 1) ^ (d - 1) * (2 * (n : ℝ) + 1))
        = (2 * (d : ℝ) * (2 * (n : ℝ) + 1) ^ (d - 1)) /
          ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (d - 1)) := by
          rw [mul_comm ((2 * (n : ℝ) + 1) ^ _)]
      _ = (2 * (d : ℝ)) / (2 * (n : ℝ) + 1) := mul_div_mul_right _ _ hpow_ne
  rw [hratio]
  have hdenom : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hdenom

/-- Pointwise identity identifying the sleeping particle count of `terminalBoolConfig` starting
from `1_V` with `totalSleepingCount V (fun x ↦ if x ∈ V then 1 else 0) ω`. -/
theorem wiredConfigCount_terminalBoolConfig {V : Type*} [DecidableEq V] (Λ : Finset V)
    (η₀ : V → ℕ) (ω : ARWStack V) :
    wiredConfigCount (terminalBoolConfig Λ (initConfig η₀) ω) =
      totalSleepingCount Λ η₀ ω := by
  rw [wiredConfigCount_def, Finset.card_filter, totalSleepingCount_def, ← Finset.sum_attach Λ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [terminalBoolConfig_apply, terminalStateConfig_initConfig]
  have hle : sleepField Λ η₀ ω x.1 ≤ 1 := sleepField_le_one Λ η₀ ω x.1
  change (if decide (sleepField Λ η₀ ω x.1 = 1) = true then 1 else 0) = sleepField Λ η₀ ω x.1
  by_cases h1 : sleepField Λ η₀ ω x.1 = 1
  · simp [h1]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- The empirical sleeping density event under `wiredExactSampleLaw` coincides in probability with
the `totalSleepingCount` event under `arwStackMeasure`. -/
theorem wiredExactSampleLaw_real_density_eq (d : ℕ) [NeZero d] (V : Finset (Fin d → ℤ))
    (lam ζ_s ε : ℝ) :
    (wiredExactSampleLaw V (latticeNeighbors d) lam).real
        {w : V → Bool | ε ≤ |(wiredConfigCount w : ℝ) / (V.card : ℝ) - ζ_s|} =
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | ε ≤ |(totalSleepingCount V (fun x ↦ if x ∈ V then 1 else 0) ω : ℝ) /
          (V.card : ℝ) - ζ_s|} := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  rw [wiredExactSampleLaw_def, Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_terminalBoolConfig V _) MeasurableSet.of_discrete]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, wiredConfigCount_terminalBoolConfig]

/-- Predicate asserting that `ζ_s` is the stationary density of the wired ARW chain on `ℤ^d` at
sleep rate `lam`: `|Stab_{V_n}(1_{V_n})| / #V_n → ζ_s` in probability
along every Følner exhaustion `V_n`. -/
def IsWiredStationaryDensity (d : ℕ) (lam ζ_s : ℝ) : Prop :=
  ∀ V : ℕ → Finset (Fin d → ℤ), IsFolnerExhaustion d V → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (wiredExactSampleLaw (V n) (latticeNeighbors d) lam).real
      {w : V n → Bool | ε ≤ |(wiredConfigCount w : ℝ) / ((V n).card : ℝ) - ζ_s|})
      atTop (𝓝 0)

/-- Definitional expansion of `IsWiredStationaryDensity`. -/
theorem isWiredStationaryDensity_def (d : ℕ) (lam ζ_s : ℝ) :
    IsWiredStationaryDensity d lam ζ_s =
      (∀ V : ℕ → Finset (Fin d → ℤ), IsFolnerExhaustion d V → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ (wiredExactSampleLaw (V n) (latticeNeighbors d) lam).real
          {w : V n → Bool | ε ≤ |(wiredConfigCount w : ℝ) / ((V n).card : ℝ) - ζ_s|})
          atTop (𝓝 0)) := by rfl

/-- Equivalent `totalSleepingCount` formulation of `IsWiredStationaryDensity` matching
`\label{c.stationary}` directly in terms of `Stab_{V_n}(1_{V_n})`. -/
theorem isWiredStationaryDensity_iff_totalSleepingCount (d : ℕ) [NeZero d] (lam ζ_s : ℝ) :
    IsWiredStationaryDensity d lam ζ_s ↔
      ∀ V : ℕ → Finset (Fin d → ℤ), IsFolnerExhaustion d V → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ (arwStackMeasure (latticeNeighbors d) lam).real
          {ω | ε ≤ |(totalSleepingCount (V n)
            (fun x ↦ if x ∈ V n then 1 else 0) ω : ℝ) / ((V n).card : ℝ) - ζ_s|})
          atTop (𝓝 0) := by
  simp_rw [isWiredStationaryDensity_def, wiredExactSampleLaw_real_density_eq]

/-- Every wired stationary density `ζ_s` (`d ≥ 1`) satisfies `0 ≤ ζ_s ∧ ζ_s ≤ 1`. -/
theorem IsWiredStationaryDensity.bounds {d : ℕ} [NeZero d] {lam ζ_s : ℝ}
    (hζ : IsWiredStationaryDensity d lam ζ_s) : 0 ≤ ζ_s ∧ ζ_s ≤ 1 := by
  have hF := isFolnerExhaustion_latticeBox d
  have hprob : ∀ n, IsProbabilityMeasure
      (wiredExactSampleLaw (latticeBox d n) (latticeNeighbors d) lam) :=
    fun n ↦ isProbabilityMeasure_wiredExactSampleLaw (latticeBox d n)
      (latticeNeighbors_nonempty d) lam
  constructor
  · by_contra hlt; rw [not_le] at hlt
    have hε : 0 < -ζ_s := neg_pos.mpr hlt
    have ht := hζ (latticeBox d) hF (-ζ_s) hε
    have heq : (fun n : ℕ ↦ (wiredExactSampleLaw (latticeBox d n) (latticeNeighbors d) lam).real
        {w | -ζ_s ≤ |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ_s|}) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      have hset : {w : latticeBox d n → Bool |
          -ζ_s ≤ |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ_s|} = Set.univ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hr_nn : 0 ≤ (wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) := by positivity
        have hle : -ζ_s ≤ (wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ_s := by
          linarith
        exact hle.trans (le_abs_self _)
      have _ := hprob n
      rw [hset, probReal_univ]
    rw [heq] at ht
    linarith [tendsto_nhds_unique ht tendsto_const_nhds]
  · by_contra hgt; rw [not_le] at hgt
    have hε : 0 < ζ_s - 1 := sub_pos.mpr hgt
    have ht := hζ (latticeBox d) hF (ζ_s - 1) hε
    have heq : (fun n : ℕ ↦ (wiredExactSampleLaw (latticeBox d n) (latticeNeighbors d) lam).real
        {w | ζ_s - 1 ≤ |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ_s|}) =
        fun _ ↦ (1 : ℝ) := by
      ext n
      have hset : {w : latticeBox d n → Bool |
          ζ_s - 1 ≤ |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ_s|} =
          Set.univ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hcard_pos : (0 : ℝ) < ((latticeBox d n).card : ℝ) :=
          Nat.cast_pos.mpr (latticeBox_nonempty d n).card_pos
        have hr_le : (wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) ≤ 1 :=
          (div_le_one hcard_pos).mpr (Nat.cast_le.mpr (wiredConfigCount_le_card w))
        exact (by linarith : ζ_s - 1 ≤
          -((wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ_s)).trans
          (neg_le_abs _)
      have _ := hprob n
      rw [hset, probReal_univ]
    rw [heq] at ht
    linarith [tendsto_nhds_unique ht tendsto_const_nhds]

/-- Uniqueness of the wired stationary density `ζ_s` in dimension `d ≥ 1`. -/
theorem IsWiredStationaryDensity.unique {d : ℕ} [NeZero d] {lam ζ₁ ζ₂ : ℝ}
    (h₁ : IsWiredStationaryDensity d lam ζ₁) (h₂ : IsWiredStationaryDensity d lam ζ₂) :
    ζ₁ = ζ₂ := by
  by_contra hne
  have hε : 0 < |ζ₁ - ζ₂| / 2 := half_pos (abs_sub_pos.mpr hne)
  have hF := isFolnerExhaustion_latticeBox d
  have ht := (h₁ (latticeBox d) hF (|ζ₁ - ζ₂| / 2) hε).add
    (h₂ (latticeBox d) hF (|ζ₁ - ζ₂| / 2) hε)
  simp only [add_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds one_pos)).exists
  have _ := isProbabilityMeasure_wiredExactSampleLaw (latticeBox d n)
    (latticeNeighbors_nonempty d) lam
  have hcov : Set.univ ⊆
      {w : latticeBox d n → Bool |
        |ζ₁ - ζ₂| / 2 ≤ |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ₁|} ∪
      {w : latticeBox d n → Bool |
        |ζ₁ - ζ₂| / 2 ≤ |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ₂|} := by
    intro w _
    have htri : |ζ₁ - ζ₂| ≤
        |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ₁| +
        |(wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ) - ζ₂| := by
      have h1 := abs_sub_le ζ₁ ((wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ)) ζ₂
      rwa [abs_sub_comm ζ₁ ((wiredConfigCount w : ℝ) / ((latticeBox d n).card : ℝ))] at h1
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    linarith
  have h1 := measureReal_univ_le_add_of_union
    (wiredExactSampleLaw (latticeBox d n) (latticeNeighbors d) lam) hcov
  linarith

/-- Existence of a wired stationary density `ζ_s` (`\label{c.stationary}`, Conjecture 10). -/
def WiredStationaryDensityProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ ζ_s : ℝ, IsWiredStationaryDensity d lam ζ_s

/-- Definitional expansion of `WiredStationaryDensityProp`. -/
theorem wiredStationaryDensityProp_def (d : ℕ) (lam : ℝ) :
    WiredStationaryDensityProp d lam = ∃ ζ_s : ℝ, IsWiredStationaryDensity d lam ζ_s := by rfl

/-- Logical characterization of `WiredStationaryDensityProp`. -/
@[simp]
theorem wiredStationaryDensityProp_iff (d : ℕ) (lam : ℝ) :
    WiredStationaryDensityProp d lam ↔ ∃ ζ_s : ℝ, IsWiredStationaryDensity d lam ζ_s := Iff.rfl

/-- Coincidence of the three ARW critical densities `\label{c.densities}` (Conjecture 11, lines
420–423): `ζ_a = ζ_c = ζ_s`. -/
def CriticalDensitiesCoincideProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ ζ_a ζ_s : ℝ, IsAggregateDensity d lam ζ_a ∧ IsWiredStationaryDensity d lam ζ_s ∧
    ζ_a = arwCriticalDensity d lam ∧ arwCriticalDensity d lam = ζ_s

/-- Definitional expansion of `CriticalDensitiesCoincideProp`. -/
theorem criticalDensitiesCoincideProp_def (d : ℕ) (lam : ℝ) :
    CriticalDensitiesCoincideProp d lam =
      ∃ ζ_a ζ_s : ℝ, IsAggregateDensity d lam ζ_a ∧ IsWiredStationaryDensity d lam ζ_s ∧
        ζ_a = arwCriticalDensity d lam ∧ arwCriticalDensity d lam = ζ_s := by rfl

/-- Logical characterization of `CriticalDensitiesCoincideProp`. -/
@[simp]
theorem criticalDensitiesCoincideProp_iff (d : ℕ) (lam : ℝ) :
    CriticalDensitiesCoincideProp d lam ↔
      ∃ ζ_a ζ_s : ℝ, IsAggregateDensity d lam ζ_a ∧ IsWiredStationaryDensity d lam ζ_s ∧
        ζ_a = arwCriticalDensity d lam ∧ arwCriticalDensity d lam = ζ_s := Iff.rfl

end Section5_1

/-! ### 2. Section 5.2: Infinite-volume limit `\label{c.infinitevolume}` and Kolmogorov extension -/

section Section5_2

/-- Finite-window marginal `π_V |_W` on `W → Bool` of the wired stationary law `π_V` (padding
coordinates outside `V` with `false`). -/
noncomputable def wiredMarginal (d : ℕ) (lam : ℝ) (V W : Finset (Fin d → ℤ)) :
    Measure (W → Bool) :=
  (wiredExactSampleLaw V (latticeNeighbors d) lam).map
    (fun (w : V → Bool) (x : W) ↦ if hx : x.1 ∈ V then w ⟨x.1, hx⟩ else false)

/-- Definitional expansion of `wiredMarginal`. -/
theorem wiredMarginal_def (d : ℕ) (lam : ℝ) (V W : Finset (Fin d → ℤ)) :
    wiredMarginal d lam V W =
      (wiredExactSampleLaw V (latticeNeighbors d) lam).map
        (fun (w : V → Bool) (x : W) ↦ if hx : x.1 ∈ V then w ⟨x.1, hx⟩ else false) := by rfl

/-- Every finite-window marginal `wiredMarginal d lam V W` is a probability measure (`d ≥ 1`). -/
instance instIsProbabilityMeasureWiredMarginal (d : ℕ) [NeZero d] (lam : ℝ)
    (V W : Finset (Fin d → ℤ)) : IsProbabilityMeasure (wiredMarginal d lam V W) := by
  have _ := isProbabilityMeasure_wiredExactSampleLaw V (latticeNeighbors_nonempty d) lam
  rw [wiredMarginal_def]
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr
    inferInstance

/-- Explicit theorem form of `instIsProbabilityMeasureWiredMarginal`. -/
theorem isProbabilityMeasure_wiredMarginal (d : ℕ) [NeZero d] (lam : ℝ)
    (V W : Finset (Fin d → ℤ)) : IsProbabilityMeasure (wiredMarginal d lam V W) := inferInstance

/-- Compatibility of `wiredMarginal` under subset restriction `Finset.restrict₂`. -/
theorem map_restrict₂_wiredMarginal (d : ℕ) (lam : ℝ) (V : Finset (Fin d → ℤ))
    {W₁ W₂ : Finset (Fin d → ℤ)} (hW : W₁ ⊆ W₂) :
    (wiredMarginal d lam V W₂).map
        (Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hW) =
      wiredMarginal d lam V W₁ := by
  rw [wiredMarginal_def, wiredMarginal_def,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : Fin d → ℤ ↦ Bool) hW)
      Measurable.of_discrete]
  rfl

/-- Exhaustion-independent cylinderwise convergence `\label{c.infinitevolume}` (Conjecture 12,
lines 429–431): for every finite `W ⊂ ℤ^d`, `π_{V_n} |_W` has a limit independent of the
exhaustion `V_n ↑ ℤ^d`. -/
def WiredInfiniteVolumeLimitProp (d : ℕ) (lam : ℝ) : Prop :=
  ∀ (W : Finset (Fin d → ℤ)) (ξ : W → Bool), ∃ p : ℝ,
    ∀ V : ℕ → Finset (Fin d → ℤ), IsLatticeExhaustion d V →
      Tendsto (fun n : ℕ ↦ (wiredMarginal d lam (V n) W).real {ξ}) atTop (𝓝 p)

/-- Definitional expansion of `WiredInfiniteVolumeLimitProp`. -/
theorem wiredInfiniteVolumeLimitProp_def (d : ℕ) (lam : ℝ) :
    WiredInfiniteVolumeLimitProp d lam =
      (∀ (W : Finset (Fin d → ℤ)) (ξ : W → Bool), ∃ p : ℝ,
        ∀ V : ℕ → Finset (Fin d → ℤ), IsLatticeExhaustion d V →
          Tendsto (fun n : ℕ ↦ (wiredMarginal d lam (V n) W).real {ξ}) atTop (𝓝 p)) := by rfl

/-- Logical characterization of `WiredInfiniteVolumeLimitProp`. -/
@[simp]
theorem wiredInfiniteVolumeLimitProp_iff (d : ℕ) (lam : ℝ) :
    WiredInfiniteVolumeLimitProp d lam ↔
      ∀ (W : Finset (Fin d → ℤ)) (ξ : W → Bool), ∃ p : ℝ,
        ∀ V : ℕ → Finset (Fin d → ℤ), IsLatticeExhaustion d V →
          Tendsto (fun n : ℕ ↦ (wiredMarginal d lam (V n) W).real {ξ}) atTop (𝓝 p) := Iff.rfl

/-- Predicate stating that `π` is the infinite-volume wired limiting probability measure
`\label{eq:infinitevolume}` on `(Fin d → ℤ) → Bool`. -/
def IsWiredInfiniteVolumeLimit (d : ℕ) (lam : ℝ)
    (π : Measure ((Fin d → ℤ) → Bool)) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ (W : Finset (Fin d → ℤ)) (V : ℕ → Finset (Fin d → ℤ)),
      IsLatticeExhaustion d V → ∀ ξ : W → Bool,
        Tendsto (fun n : ℕ ↦ (wiredMarginal d lam (V n) W).real {ξ}) atTop
          (𝓝 ((configMarginal π W).real {ξ}))

/-- Definitional expansion of `IsWiredInfiniteVolumeLimit`. -/
theorem isWiredInfiniteVolumeLimit_def (d : ℕ) (lam : ℝ)
    (π : Measure ((Fin d → ℤ) → Bool)) :
    IsWiredInfiniteVolumeLimit d lam π =
      (IsProbabilityMeasure π ∧
        ∀ (W : Finset (Fin d → ℤ)) (V : ℕ → Finset (Fin d → ℤ)),
          IsLatticeExhaustion d V → ∀ ξ : W → Bool,
            Tendsto (fun n : ℕ ↦ (wiredMarginal d lam (V n) W).real {ξ}) atTop
              (𝓝 ((configMarginal π W).real {ξ}))) := by rfl

/-- Uniqueness of the infinite-volume wired limit measure on `(Fin d → ℤ) → Bool`. -/
theorem IsWiredInfiniteVolumeLimit.unique {d : ℕ} {lam : ℝ}
    {π₁ π₂ : Measure ((Fin d → ℤ) → Bool)}
    (h₁ : IsWiredInfiniteVolumeLimit d lam π₁) (h₂ : IsWiredInfiniteVolumeLimit d lam π₂) :
    π₁ = π₂ := by
  have _ : IsProbabilityMeasure π₁ := h₁.1
  have _ : IsProbabilityMeasure π₂ := h₂.1
  let P : ∀ W : Finset (Fin d → ℤ), Measure (∀ _ : W, Bool) := fun W ↦ configMarginal π₁ W
  have hP_lim₁ : IsProjectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) π₁ P :=
    fun W ↦ (configMarginal_def π₁ W).symm
  have hP_lim₂ : IsProjectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) π₂ P := by
    intro W
    rw [← configMarginal_def]
    refine measure_eq_of_forall_singleton_finite fun ξ ↦ ?_
    have hreal := tendsto_nhds_unique
      (h₂.2 W (latticeBox d) (isLatticeExhaustion_latticeBox d) ξ)
      (h₁.2 W (latticeBox d) (isLatticeExhaustion_latticeBox d) ξ)
    change configMarginal π₂ W {ξ} = configMarginal π₁ W {ξ}
    rw [← ENNReal.ofReal_toReal (measure_ne_top (configMarginal π₂ W) {ξ}),
      ← ENNReal.ofReal_toReal (measure_ne_top (configMarginal π₁ W) {ξ})]
    exact congrArg ENNReal.ofReal hreal
  exact hP_lim₁.unique hP_lim₂

/-- **Kolmogorov extension theorem for the infinite-volume wired limit**
(`\label{eq:infinitevolume}`, lines 435–439): in dimension `d ≥ 1`,
`WiredInfiniteVolumeLimitProp d lam` holds if and only if there exists a unique probability
measure `π` on `(Fin d → ℤ) → Bool` satisfying `IsWiredInfiniteVolumeLimit d lam π`. -/
theorem existsUnique_wiredInfiniteVolumeLimit (d : ℕ) [NeZero d] (lam : ℝ) :
    WiredInfiniteVolumeLimitProp d lam ↔
      ∃! π : Measure ((Fin d → ℤ) → Bool), IsWiredInfiniteVolumeLimit d lam π := by
  constructor
  · intro hlim
    choose p hp using hlim
    have hBox := isLatticeExhaustion_latticeBox d
    have hprob_n : ∀ n W, IsProbabilityMeasure (wiredMarginal d lam (latticeBox d n) W) :=
      fun n W ↦ isProbabilityMeasure_wiredMarginal d lam (latticeBox d n) W
    have hp_nonneg : ∀ W ξ, 0 ≤ p W ξ := fun W ξ ↦
      ge_of_tendsto' (hp W ξ (latticeBox d) hBox) fun _ ↦ measureReal_nonneg
    have hp_sum : ∀ W : Finset (Fin d → ℤ), (∑ ξ : W → Bool, p W ξ) = 1 := by
      intro W
      have hsum_tend := tendsto_sum_finset (Finset.univ : Finset (W → Bool))
        fun ξ _ ↦ hp W ξ (latticeBox d) hBox
      have hconst : (fun n : ℕ ↦ ∑ ξ : W → Bool,
          (wiredMarginal d lam (latticeBox d n) W).real {ξ}) = fun _ ↦ (1 : ℝ) := by
        ext n; have _ := hprob_n n W
        exact measureReal_sum_univ_eq_one (wiredMarginal d lam (latticeBox d n) W)
      rw [hconst] at hsum_tend
      exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
    let P : ∀ W : Finset (Fin d → ℤ), Measure (∀ _ : W, Bool) :=
      fun W ↦ ∑ ξ : W → Bool, ENNReal.ofReal (p W ξ) • Measure.dirac ξ
    have hP_apply : ∀ (W : Finset (Fin d → ℤ)) (ξ : W → Bool),
        P W {ξ} = ENNReal.ofReal (p W ξ) := by
      intro W ξ
      change (∑ η : W → Bool, ENNReal.ofReal (p W η) • Measure.dirac η) {ξ} = _
      rw [finset_sum_measure_apply, Finset.sum_eq_single ξ]
      · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
      · intro η _ hηξ
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (by simpa using hηξ), mul_zero]
      · intro hξ; exact (hξ (Finset.mem_univ ξ)).elim
    have hP_prob : ∀ W : Finset (Fin d → ℤ), IsProbabilityMeasure (P W) := by
      intro W; refine ⟨?_⟩
      change (∑ η : W → Bool, ENNReal.ofReal (p W η) • Measure.dirac η) Set.univ = 1
      rw [finset_sum_measure_apply]
      have hterm : ∀ η : W → Bool,
          (ENNReal.ofReal (p W η) • Measure.dirac η) Set.univ = ENNReal.ofReal (p W η) := fun η ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ ↦ hp_nonneg W ξ), hp_sum W, ENNReal.ofReal_one]
    have hP_proj : IsProjectiveMeasureFamily (α := fun _ : Fin d → ℤ ↦ Bool) P := by
      intro I J hJI
      refine (measure_eq_of_forall_singleton_finite fun ξ ↦ ?_).symm
      change ((P I).map (Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI)) {ξ} = P J {ξ}
      rw [hP_apply J ξ, Measure.map_apply
        (Finset.measurable_restrict₂ (X := fun _ : Fin d → ℤ ↦ Bool) hJI)
        MeasurableSet.of_discrete]
      have hpre : (Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI ⁻¹'
          ({ξ} : Set (J → Bool))) =
          ⋃ η ∈ (Finset.univ.filter fun η : I → Bool ↦
            Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI η = ξ),
            ({η} : Set (I → Bool)) := by ext η; simp
      rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      simp_rw [hP_apply I, ← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ hp_nonneg I η)]
      congr 1
      have hmarg_n : ∀ n : ℕ,
          (wiredMarginal d lam (latticeBox d n) J).real {ξ} =
            ∑ η ∈ Finset.univ.filter (fun η : I → Bool ↦
              Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI η = ξ),
              (wiredMarginal d lam (latticeBox d n) I).real {η} := by
        intro n; have _ := hprob_n n I
        rw [← map_restrict₂_wiredMarginal d lam (latticeBox d n) hJI, Measure.real_def,
          Measure.map_apply
            (Finset.measurable_restrict₂ (X := fun _ : Fin d → ℤ ↦ Bool) hJI)
            MeasurableSet.of_discrete,
          hpre, measure_biUnion_finset
            (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun _ _ ↦ MeasurableSet.of_discrete),
          ENNReal.toReal_sum (fun η _ ↦ measure_ne_top _ {η})]
        rfl
      have hsum_tend := tendsto_sum_finset
        (Finset.univ.filter fun η : I → Bool ↦
          Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI η = ξ)
        fun η _ ↦ hp I η (latticeBox d) hBox
      rw [← funext hmarg_n] at hsum_tend
      exact (tendsto_nhds_unique (hp J ξ (latticeBox d) hBox) hsum_tend).symm
    let π : Measure ((Fin d → ℤ) → Bool) :=
      MeasureTheory.projectiveLimitExtension (α := fun _ : Fin d → ℤ ↦ Bool) P hP_proj
    have hπ_prob : IsProbabilityMeasure π :=
      MeasureTheory.instIsProbabilityMeasureProjectiveLimit
        (α := fun _ : Fin d → ℤ ↦ Bool) P hP_proj
    have hπ_lim : IsWiredInfiniteVolumeLimit d lam π := by
      refine ⟨hπ_prob, fun W V hV ξ ↦ ?_⟩
      have hmarg : (configMarginal π W).real {ξ} = p W ξ := by
        rw [configMarginal_def,
          MeasureTheory.map_restrict_projectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) P hP_proj W,
          Measure.real_def, hP_apply W ξ, ENNReal.toReal_ofReal (hp_nonneg W ξ)]
      rw [hmarg]; exact hp W ξ V hV
    exact ⟨π, hπ_lim, fun π' hπ' ↦ hπ'.unique hπ_lim⟩
  · rintro ⟨π, hπ, _⟩ W ξ
    exact ⟨(configMarginal π W).real {ξ}, fun V hV ↦ hπ.2 W V hV ξ⟩

/-- Coincidence of the three infinite-volume ARW limiting measures `\label{q.measures}` (Question
13, lines 441–444): `π = μ = α`. -/
def LimitingMeasuresCoincideProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ π μ α : Measure ((Fin d → ℤ) → Bool),
    IsWiredInfiniteVolumeLimit d lam π ∧
    IsSubcriticalUniversalLimit d lam μ ∧
    IsPointSourceMicroscopicLimit d lam α ∧
    π = μ ∧ μ = α

/-- Definitional expansion of `LimitingMeasuresCoincideProp`. -/
theorem limitingMeasuresCoincideProp_def (d : ℕ) (lam : ℝ) :
    LimitingMeasuresCoincideProp d lam =
      ∃ π μ α : Measure ((Fin d → ℤ) → Bool),
        IsWiredInfiniteVolumeLimit d lam π ∧
        IsSubcriticalUniversalLimit d lam μ ∧
        IsPointSourceMicroscopicLimit d lam α ∧
        π = μ ∧ μ = α := by rfl

/-- Bulk site density of the infinite-volume wired limit `\label{c.bulkdensity}` (Conjecture 14,
lines 449–452): `π {w | w 0 = s} = ζ_s`. -/
def WiredBulkDensityProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ (π : Measure ((Fin d → ℤ) → Bool)) (ζ_s : ℝ),
    IsWiredInfiniteVolumeLimit d lam π ∧ IsWiredStationaryDensity d lam ζ_s ∧
      π.real {w | w 0 = true} = ζ_s

/-- Definitional expansion of `WiredBulkDensityProp`. -/
theorem wiredBulkDensityProp_def (d : ℕ) (lam : ℝ) :
    WiredBulkDensityProp d lam =
      ∃ (π : Measure ((Fin d → ℤ) → Bool)) (ζ_s : ℝ),
        IsWiredInfiniteVolumeLimit d lam π ∧ IsWiredStationaryDensity d lam ζ_s ∧
          π.real {w | w 0 = true} = ζ_s := by rfl

end Section5_2

/-! ### 3. Section 5.3: Hockey stick conjecture and Proposition `\label{p:hockey}` -/

section Section5_3

/-- **Theorem 15** (`\label{th:RT}`, Rolla–Tournier): `ζ_c ≤ ζ_w` for `d ≥ 1` and `lam > 0`. -/
theorem rolla_tournier_wiredThreshold_ge_critical (d : ℕ) [NeZero d] {lam : ℝ}
    (hlam : 0 < lam) :
    arwCriticalDensity d lam ≤ wiredThresholdDensity d lam :=
  rolla_tournier_criticalDensity_le_wiredThresholdDensity d hlam

/-- **Hockey stick conjecture** (`\label{c:hockey}`, Conjecture 16, lines 469–474). -/
def WiredHockeyStickProp (d : ℕ) (lam : ℝ) : Prop :=
  ARWHockeyStickConjecture d lam

/-- Definitional expansion of `WiredHockeyStickProp`. -/
theorem wiredHockeyStickProp_def (d : ℕ) (lam : ℝ) :
    WiredHockeyStickProp d lam = ARWHockeyStickConjecture d lam := by rfl

/-- Logical characterization of `WiredHockeyStickProp`. -/
@[simp]
theorem wiredHockeyStickProp_iff (d : ℕ) (lam : ℝ) :
    WiredHockeyStickProp d lam ↔ ARWHockeyStickConjecture d lam := Iff.rfl

/-- Explicit piecewise-linear formulation of `WiredHockeyStickProp`. -/
theorem wiredHockeyStickProp_iff_piecewise (d : ℕ) (lam : ℝ) :
    WiredHockeyStickProp d lam ↔
      ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
        Tendsto
          (fun L : ℕ ↦ (wiredUniformChainLaw d lam L ⌊t * (L ^ d : ℝ)⌋₊).real
            {w : posLatticeBox d L → Bool |
              ε ≤ |(wiredConfigCount w : ℝ) / (L ^ d : ℝ) -
                if t ≤ arwCriticalDensity d lam then t else arwCriticalDensity d lam|})
          atTop (𝓝 0) := by
  simp only [wiredHockeyStickProp_iff, arwHockeyStickConjecture_iff, min_def]

private lemma wiredUniformChain_markov_bound (d : ℕ) [NeZero d] (lam : ℝ) {ζ ε : ℝ}
    (hζ0 : 0 ≤ ζ) (hε : 0 < ε) {L : ℕ} (hL : L ≠ 0) :
    (wiredUniformChainLaw d lam L ⌊ζ * (L ^ d : ℝ)⌋₊).real
        {w : posLatticeBox d L → Bool | ε ≤ |(wiredConfigCount w : ℝ) / (L ^ d : ℝ) - ζ|} ≤
      (1 / ε) * (ζ - wiredDensityRatio d lam ζ L) := by
  let μ := wiredUniformChainLaw d lam L ⌊ζ * (L ^ d : ℝ)⌋₊
  have _ := isProbabilityMeasure_wiredUniformChainLaw d lam L ⌊ζ * (L ^ d : ℝ)⌋₊
  let X : (posLatticeBox d L → Bool) → ℝ := fun w ↦ (wiredConfigCount w : ℝ) / (L ^ d : ℝ)
  let g : (posLatticeBox d L → Bool) → ℝ :=
    fun w ↦ if wiredConfigCount w ≤ ⌊ζ * (L ^ d : ℝ)⌋₊ then ζ - X w else 0
  have hLd_pos : (0 : ℝ) < (L ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)) d
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ by
    dsimp only [g]
    split_ifs with hw
    · have hle : (wiredConfigCount w : ℝ) ≤ ζ * (L ^ d : ℝ) :=
        (Nat.cast_le.mpr hw).trans (Nat.floor_le (mul_nonneg hζ0 hLd_pos.le))
      have hX_le : X w ≤ ζ := (div_le_iff₀ hLd_pos).mpr hle
      linarith
    · exact le_rfl
  let E_bad : Set (posLatticeBox d L → Bool) := {w | ⌊ζ * (L ^ d : ℝ)⌋₊ < wiredConfigCount w}
  have hbad_zero : μ E_bad = 0 := wiredUniformChainLaw_count_le d lam L ⌊ζ * (L ^ d : ℝ)⌋₊
  have hg_ae : g =ᵐ[μ] fun w ↦ ζ - X w := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) hbad_zero
    change ¬ (g w = ζ - X w) at hw
    by_contra hnbad
    have hle : wiredConfigCount w ≤ ⌊ζ * (L ^ d : ℝ)⌋₊ := not_lt.mp hnbad
    exact hw (ite_eq_left hle)
  let S : Set (posLatticeBox d L → Bool) := {w | ε ≤ g w}
  have hsub : {w : posLatticeBox d L → Bool | ε ≤ |X w - ζ|} ⊆ S ∪ E_bad := by
    intro w hw
    by_cases hbad : w ∈ E_bad
    · exact Or.inr hbad
    · left
      have hle : wiredConfigCount w ≤ ⌊ζ * (L ^ d : ℝ)⌋₊ := not_lt.mp hbad
      have hw0 : 0 ≤ ζ - X w := by
        have h1 : (wiredConfigCount w : ℝ) ≤ ζ * (L ^ d : ℝ) :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg hζ0 hLd_pos.le))
        linarith [(div_le_iff₀ hLd_pos).mpr h1]
      change ε ≤ if wiredConfigCount w ≤ ⌊ζ * (L ^ d : ℝ)⌋₊ then ζ - X w else 0
      rw [ite_eq_left hle]
      change ε ≤ |X w - ζ| at hw
      rwa [abs_sub_comm, abs_of_nonneg hw0] at hw
  have hmeas_le : μ.real {w : posLatticeBox d L → Bool | ε ≤ |X w - ζ|} ≤ μ.real S := by
    have h1 : μ {w | ε ≤ |X w - ζ|} ≤ μ S := by
      calc μ {w | ε ≤ |X w - ζ|} ≤ μ (S ∪ E_bad) := measure_mono hsub
        _ ≤ μ S + μ E_bad := measure_union_le S E_bad
        _ = μ S := by rw [hbad_zero, add_zero]
    exact ENNReal.toReal_mono (measure_ne_top μ S) h1
  have hg_int : Integrable g μ := integrable_wiredUniformChainLaw d lam L _ g
  have hmarkov : ε * μ.real S ≤ ∫ w, g w ∂μ := by
    have hset : ε * μ.real S = ∫ _ in S, ε ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hmono : ∫ _ in S, ε ∂μ ≤ ∫ w in S, g w ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ S)) hg_int.integrableOn
        MeasurableSet.of_discrete fun _ hw ↦ hw
    have hle_tot : ∫ w in S, g w ∂μ ≤ ∫ w, g w ∂μ :=
      setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg)
    exact hset.trans_le (hmono.trans hle_tot)
  have hint_g : ∫ w, g w ∂μ = ζ - wiredDensityRatio d lam ζ L := by
    rw [integral_congr_ae hg_ae, integral_sub (integrable_const ζ)
      (integrable_wiredUniformChainLaw d lam L _ X),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_density_wiredUniformChainLaw d lam ζ hL]
  rw [hint_g] at hmarkov
  have hS_le : μ.real S ≤ (1 / ε) * (ζ - wiredDensityRatio d lam ζ L) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hε]
    exact hmarkov
  exact hmeas_le.trans hS_le

/-- **Proposition `\label{p:hockey}`** (lines 485–506): if the Hockey Stick Conjecture
(`WiredHockeyStickProp d lam`) holds for `d ≥ 1` and `lam > 0`, then
`wiredThresholdDensity d lam = arwCriticalDensity d lam` (`ζ_w = ζ_c`).

Follows the paper's exact contradiction proof: assuming `ζ_c < ζ_w` and setting
`ζ = (ζ_c + ζ_w) / 2`, sub-threshold retention
(`limsup_wiredDensityRatio_eq_of_lt_wiredThresholdDensity`) yields a diverging sequence `L_k → ∞`
along which `wiredDensityRatio d lam ζ (L_k) → ζ`, so Markov's inequality forces the empirical
density at time `⌊ζ L_k^d⌋` to converge in probability to `ζ`, contradicting convergence to
`ζ_c` under `WiredHockeyStickProp`. -/
theorem wiredThresholdDensity_eq_arwCriticalDensity_of_hockeyStick (d : ℕ) [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) (hhockey : WiredHockeyStickProp d lam) :
    wiredThresholdDensity d lam = arwCriticalDensity d lam := by
  have hrt : arwCriticalDensity d lam ≤ wiredThresholdDensity d lam :=
    rolla_tournier_wiredThreshold_ge_critical d hlam
  by_contra hne
  have hc_lt_w : arwCriticalDensity d lam < wiredThresholdDensity d lam :=
    lt_of_le_of_ne hrt (Ne.symm hne)
  let ζ : ℝ := (arwCriticalDensity d lam + wiredThresholdDensity d lam) / 2
  have hc_lt_ζ : arwCriticalDensity d lam < ζ := by dsimp [ζ]; linarith
  have hζ_lt_w : ζ < wiredThresholdDensity d lam := by dsimp [ζ]; linarith
  have hc_nn : 0 ≤ arwCriticalDensity d lam := arwCriticalDensity_nonneg d lam
  have hζ0 : 0 ≤ ζ := by linarith
  have hlimsup : Filter.limsup (wiredDensityRatio d lam ζ) atTop = ζ :=
    limsup_wiredDensityRatio_eq_of_lt_wiredThresholdDensity d lam hζ0 hζ_lt_w
  have hfreq : ∀ k : ℕ, ∃ᶠ L in atTop, ζ - 1 / (k + 1 : ℝ) < wiredDensityRatio d lam ζ L :=
    fun k ↦ by
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle : Filter.limsup (wiredDensityRatio d lam ζ) atTop ≤ ζ - 1 / (k + 1 : ℝ) :=
        Filter.limsup_le_of_le (isCoboundedUnder_wiredDensityRatio d lam ζ)
          (hnot.mono fun _ hL ↦ not_lt.mp hL)
      rw [hlimsup] at hle
      linarith
  let nextL (k N : ℕ) : ℕ :=
    Classical.choose ((Filter.frequently_atTop.mp (hfreq k)) N)
  have hnextL_spec (k N : ℕ) :
      N ≤ nextL k N ∧ ζ - 1 / (k + 1 : ℝ) < wiredDensityRatio d lam ζ (nextL k N) :=
    Classical.choose_spec ((Filter.frequently_atTop.mp (hfreq k)) N)
  let L_seq : ℕ → ℕ := Nat.rec (nextL 0 1) (fun k prev ↦ nextL (k + 1) (prev + 1))
  have hL_strict : StrictMono L_seq := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hnextL_spec (k + 1) (L_seq k + 1)).1
  have hL_pos : ∀ k : ℕ, 1 ≤ L_seq k := by
    intro k; induction k with
    | zero => exact (hnextL_spec 0 1).1
    | succ k ih => exact (ih.trans (Nat.le_succ _)).trans (hnextL_spec (k + 1) (L_seq k + 1)).1
  have hL_lb : ∀ k : ℕ, ζ - 1 / (k + 1 : ℝ) < wiredDensityRatio d lam ζ (L_seq k) := by
    intro k; cases k with
    | zero => exact (hnextL_spec 0 1).2
    | succ k => exact (hnextL_spec (k + 1) (L_seq k + 1)).2
  have hL_ratio_tend : Tendsto (fun k : ℕ ↦ wiredDensityRatio d lam ζ (L_seq k)) atTop (𝓝 ζ) := by
    have hlow : Tendsto (fun k : ℕ ↦ ζ - 1 / (k + 1 : ℝ)) atTop (𝓝 ζ) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ (hL_lb k).le) (fun k ↦ wiredDensityRatio_le_self d lam hζ0 (L_seq k))
  let ε : ℝ := (ζ - arwCriticalDensity d lam) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hmarkov_tend : Tendsto (fun k : ℕ ↦
      (wiredUniformChainLaw d lam (L_seq k) ⌊ζ * ((L_seq k ^ d : ℕ) : ℝ)⌋₊).real
        {w : posLatticeBox d (L_seq k) → Bool |
          ε ≤ |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) - ζ|}) atTop (𝓝 0) := by
    have hupp : Tendsto (fun k : ℕ ↦ (1 / ε) * (ζ - wiredDensityRatio d lam ζ (L_seq k)))
        atTop (𝓝 0) := by
      have ht1 : Tendsto (fun k : ℕ ↦ (1 / ε) * (ζ - wiredDensityRatio d lam ζ (L_seq k)))
          atTop (𝓝 ((1 / ε) * (ζ - ζ))) :=
        (tendsto_const_nhds (x := 1 / ε)).mul ((tendsto_const_nhds (x := ζ)).sub hL_ratio_tend)
      simpa only [sub_self, mul_zero] using ht1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
    simpa only [Nat.cast_pow] using
      wiredUniformChain_markov_bound d lam hζ0 hε (Nat.pos_iff_ne_zero.mp (hL_pos k))
  have hhock_tend : Tendsto (fun k : ℕ ↦
      (wiredUniformChainLaw d lam (L_seq k) ⌊ζ * ((L_seq k ^ d : ℕ) : ℝ)⌋₊).real
        {w : posLatticeBox d (L_seq k) → Bool |
          ε ≤ |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) -
            arwCriticalDensity d lam|}) atTop (𝓝 0) := by
    have h1 := ((arwHockeyStickConjecture_iff d lam).mp
      ((wiredHockeyStickProp_iff d lam).mp hhockey) ζ hζ0 ε hε).comp hL_strict.tendsto_atTop
    simpa only [Function.comp_def, min_eq_right hc_lt_ζ.le, Nat.cast_pow] using h1
  have hsum := hmarkov_tend.add hhock_tend
  simp only [add_zero] at hsum
  obtain ⟨k, hk⟩ := (hsum.eventually (Iio_mem_nhds one_pos)).exists
  have _ := isProbabilityMeasure_wiredUniformChainLaw d lam (L_seq k)
    ⌊ζ * ((L_seq k ^ d : ℕ) : ℝ)⌋₊
  have hcov : Set.univ ⊆
      {w : posLatticeBox d (L_seq k) → Bool |
        ε ≤ |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) - ζ|} ∪
      {w : posLatticeBox d (L_seq k) → Bool |
        ε ≤ |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) -
          arwCriticalDensity d lam|} := by
    intro w _
    have htri : ζ - arwCriticalDensity d lam ≤
        |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) - ζ| +
        |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) - arwCriticalDensity d lam| := by
      have hdiff : ζ - arwCriticalDensity d lam ≤ |ζ - arwCriticalDensity d lam| := le_abs_self _
      have habs : |ζ - arwCriticalDensity d lam| ≤
          |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) - ζ| +
          |(wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ) - arwCriticalDensity d lam| := by
        have h1 := abs_sub_le ζ ((wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ))
          (arwCriticalDensity d lam)
        rwa [abs_sub_comm ζ ((wiredConfigCount w : ℝ) / ((L_seq k ^ d : ℕ) : ℝ))] at h1
      exact hdiff.trans habs
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    dsimp [ε] at hnot
    linarith
  have h1 := measureReal_univ_le_add_of_union
    (wiredUniformChainLaw d lam (L_seq k) ⌊ζ * ((L_seq k ^ d : ℕ) : ℝ)⌋₊) hcov
  linarith

end Section5_3

/-! ### 4. Sections 5.4 & 5.5: Fast mixing, incompressibility, and non-vacuity witness -/

section Section5_4_5_5

/-- Discrete Euclidean ball `{x ∈ ℤ^d : ∑ i, x_i^2 < L^2}` (`Section 5.4`). -/
def discreteEuclideanBall (d L : ℕ) : Finset (Fin d → ℤ) :=
  (latticeBox d L).filter fun x ↦ ∑ i : Fin d, (x i) ^ 2 < (L : ℤ) ^ 2

/-- Definitional expansion of `discreteEuclideanBall`. -/
theorem discreteEuclideanBall_def (d L : ℕ) :
    discreteEuclideanBall d L =
      (latticeBox d L).filter fun x ↦ ∑ i : Fin d, (x i) ^ 2 < (L : ℤ) ^ 2 := by rfl

/-- Membership characterization for `discreteEuclideanBall`. -/
@[simp]
theorem mem_discreteEuclideanBall_iff {d L : ℕ} {x : Fin d → ℤ} :
    x ∈ discreteEuclideanBall d L ↔ ∑ i : Fin d, (x i) ^ 2 < (L : ℤ) ^ 2 := by
  rw [discreteEuclideanBall_def, Finset.mem_filter, mem_latticeBox_iff_forall_abs]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hsq : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have hlt : |x i| ^ 2 < (L : ℤ) ^ 2 := by simpa only [sq_abs] using lt_of_le_of_lt hsq h
  by_contra hnot
  rw [not_le] at hnot
  have hge : (L : ℤ) ^ 2 ≤ |x i| ^ 2 :=
    pow_le_pow_left₀ (Int.natCast_nonneg L) hnot.le 2
  linarith

/-- The origin belongs to `discreteEuclideanBall d L` whenever `1 ≤ L`. -/
theorem zero_mem_discreteEuclideanBall {d L : ℕ} (hL : 1 ≤ L) :
    (0 : Fin d → ℤ) ∈ discreteEuclideanBall d L := by
  rw [mem_discreteEuclideanBall_iff]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact pow_pos (by omega : (0 : ℤ) < (L : ℤ)) 2

/-- **Cut-off for the uniformly driven wired chain on discrete Euclidean balls**
(`\label{c.cutoff}`, Conjecture 18, lines 514–517): total-variation cut-off at
`t_mix(L) = ζ_s * #B_L`. -/
def WiredBallCutoffProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ ζ_s : ℝ, IsWiredStationaryDensity d lam ζ_s ∧
    HasCutoff
      (fun L k ↦
        (wiredUniformMatrix (discreteEuclideanBall d L) (latticeNeighbors d) lam).maxTvDist
          (wiredExactSampleVec (discreteEuclideanBall d L) (latticeNeighbors d) lam) k)
      (fun L ↦ ζ_s * ((discreteEuclideanBall d L).card : ℝ))

/-- Definitional expansion of `WiredBallCutoffProp`. -/
theorem wiredBallCutoffProp_def (d : ℕ) (lam : ℝ) :
    WiredBallCutoffProp d lam =
      ∃ ζ_s : ℝ, IsWiredStationaryDensity d lam ζ_s ∧
        HasCutoff
          (fun L k ↦
            (wiredUniformMatrix (discreteEuclideanBall d L) (latticeNeighbors d) lam).maxTvDist
              (wiredExactSampleVec (discreteEuclideanBall d L) (latticeNeighbors d) lam) k)
          (fun L ↦ ζ_s * ((discreteEuclideanBall d L).card : ℝ)) := by rfl

/-- Asymptotic equivalence of `ε`-mixing times under `WiredBallCutoffProp`: for every
`0 < ε < 1`, `mixingTime(L, ε) / (ζ_s * #B_L) → 1` as `L → ∞`. -/
theorem WiredBallCutoffProp.tendsto_mixingTime_div {d : ℕ} [NeZero d] {lam : ℝ}
    (h : WiredBallCutoffProp d lam) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ζ_s : ℝ, IsWiredStationaryDensity d lam ζ_s ∧
      Tendsto (fun L : ℕ ↦
        ((wiredUniformMatrix (discreteEuclideanBall d L) (latticeNeighbors d) lam).mixingTime
          (wiredExactSampleVec (discreteEuclideanBall d L) (latticeNeighbors d) lam) ε : ℝ) /
          (ζ_s * ((discreteEuclideanBall d L).card : ℝ)))
        atTop (𝓝 1) := by
  rcases h with ⟨ζ_s, hζ, hc⟩
  refine ⟨ζ_s, hζ, ?_⟩
  have hant : ∀ L : ℕ,
      Antitone
        ((wiredUniformMatrix (discreteEuclideanBall d L) (latticeNeighbors d) lam).maxTvDist
          (wiredExactSampleVec (discreteEuclideanBall d L) (latticeNeighbors d) lam)) :=
    fun L ↦ Matrix.maxTvDist_antitone
      (isStochasticMatrix_wiredUniformMatrix (discreteEuclideanBall d L)
        (latticeNeighbors_nonempty d) lam)
      (wiredLattice_exactSampling_stationary d (discreteEuclideanBall d L) lam).2
  have ht := hc.tendsto_profileMixingTime_div hant hε0 hε1
  simpa only [Matrix.mixingTime_def, profileMixingTime_def] using ht

/-- Number of sleeping particles `|w|_L` in the positive cube `[1, L]^d` (`Section 5.5`). -/
def cubeParticleCount (d L : ℕ) (w : (Fin d → ℤ) → Bool) : ℕ :=
  ((posLatticeBox d L).filter fun x ↦ w x = true).card

/-- Definitional expansion of `cubeParticleCount`. -/
theorem cubeParticleCount_def (d L : ℕ) (w : (Fin d → ℤ) → Bool) :
    cubeParticleCount d L w = ((posLatticeBox d L).filter fun x ↦ w x = true).card := by rfl

/-- The all-empty configuration has `cubeParticleCount = 0`. -/
@[simp]
theorem cubeParticleCount_false (d L : ℕ) :
    cubeParticleCount d L (fun _ ↦ false) = 0 := by simp [cubeParticleCount_def]

/-- `cubeParticleCount d L w` is bounded above by the cube volume `L ^ d`. -/
theorem cubeParticleCount_le (d L : ℕ) (w : (Fin d → ℤ) → Bool) :
    cubeParticleCount d L w ≤ L ^ d :=
  (Finset.card_filter_le _ _).trans_eq (card_posLatticeBox d L)

/-- **Incompressibility conjecture** (`\label{c.compress}`, Conjecture 19, lines 527–530): in the
infinite-volume wired stationary state `π`, upward density deviations `|w|_L ≥ ζ L^d` for
`ζ > ζ_s` have exponentially small probability `≤ exp (-c L^d)`. -/
def WiredIncompressibilityProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ (π : Measure ((Fin d → ℤ) → Bool)) (ζ_s : ℝ),
    IsWiredInfiniteVolumeLimit d lam π ∧ IsWiredStationaryDensity d lam ζ_s ∧
      ∀ ζ : ℝ, ζ_s < ζ → ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ,
        π.real {w | ζ * ((L : ℝ) ^ d) ≤ (cubeParticleCount d L w : ℝ)} ≤
          Real.exp (-c * ((L : ℝ) ^ d))

/-- Definitional expansion of `WiredIncompressibilityProp`. -/
theorem wiredIncompressibilityProp_def (d : ℕ) (lam : ℝ) :
    WiredIncompressibilityProp d lam =
      ∃ (π : Measure ((Fin d → ℤ) → Bool)) (ζ_s : ℝ),
        IsWiredInfiniteVolumeLimit d lam π ∧ IsWiredStationaryDensity d lam ζ_s ∧
          ∀ ζ : ℝ, ζ_s < ζ → ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ,
            π.real {w | ζ * ((L : ℝ) ^ d) ≤ (cubeParticleCount d L w : ℝ)} ≤
              Real.exp (-c * ((L : ℝ) ^ d)) := by rfl

/-- **Non-vacuity witness** on `ℤ^2` at sleep rate `lam = 1`, on the discrete Euclidean ball
`discreteEuclideanBall 2 2` and positive cube `posLatticeBox 2 2`: escape paths, stochasticity,
stationarity and exact sampling law, Følner exhaustion of `latticeBox 2`, Rolla–Tournier
threshold bounds, and particle conservation on `posLatticeBox 2 2`. -/
theorem exists_d2_wiredMarkovChain_witness :
    let B := discreteEuclideanBall 2 2
    (![(1 : ℤ), 1] ∈ B ∧ ![(2 : ℤ), 0] ∉ B) ∧
      HasEscapePaths (latticeNeighbors 2) B ∧
      IsStochasticMatrix (wiredUniformMatrix B (latticeNeighbors 2) 1) ∧
      IsStationaryMeasure (wiredUniformMatrix B (latticeNeighbors 2) 1)
        (wiredExactSampleVec B (latticeNeighbors 2) 1) ∧
      IsProbabilityMeasure (wiredExactSampleLaw B (latticeNeighbors 2) 1) ∧
      IsFolnerExhaustion 2 (latticeBox 2) ∧
      (0 < arwCriticalDensity 2 1 ∧ arwCriticalDensity 2 1 ≤ wiredThresholdDensity 2 1 ∧
        wiredThresholdDensity 2 1 ≤ 1) ∧
      IsProbabilityMeasure (wiredUniformChainLaw 2 1 2 3) ∧
      wiredUniformChainLaw 2 1 2 3 {w | 3 < wiredConfigCount w} = 0 ∧
      (posLatticeBox 2 2).card = 4 ∧
      cubeParticleCount 2 2 (fun _ ↦ true) = 4 := by
  let B := discreteEuclideanBall 2 2
  have hmem : ![(1 : ℤ), 1] ∈ B := by
    rw [mem_discreteEuclideanBall_iff]
    norm_num [Fin.sum_univ_two]
  have hnot : ![(2 : ℤ), 0] ∉ B := by
    rw [mem_discreteEuclideanBall_iff]
    norm_num [Fin.sum_univ_two]
  refine ⟨⟨hmem, hnot⟩,
    hasEscapePaths_finset_latticeNeighbors 2 B,
    isStochasticMatrix_wiredUniformMatrix B (latticeNeighbors_nonempty 2) 1,
    (wiredLattice_exactSampling_stationary 2 B 1).2,
    isProbabilityMeasure_wiredExactSampleLaw B (latticeNeighbors_nonempty 2) 1,
    isFolnerExhaustion_latticeBox 2,
    ⟨(rolla_sidoravicius_zindy_criticalDensity_bounds 2 one_pos).1,
      rolla_tournier_wiredThreshold_ge_critical 2 one_pos,
      wiredThresholdDensity_le_one 2 1⟩,
    isProbabilityMeasure_wiredUniformChainLaw 2 1 2 3,
    wiredUniformChainLaw_count_le 2 1 2 3,
    by simp,
    by simp [cubeParticleCount_def]⟩

end Section5_4_5_5

end Papers.arxiv_2306_01698
