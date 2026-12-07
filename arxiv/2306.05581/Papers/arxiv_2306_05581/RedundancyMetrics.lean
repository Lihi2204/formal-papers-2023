module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v2), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.MILPReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Redundancy Metrics and End-to-End Case Study Witnesses

Formalization of the three quantitative Urban Air Mobility (UAM) network redundancy metrics from
Section 5.3 of Wei, Gao, Clarke, and Topcu (`arXiv:2306.05581v2`)—total
and expected throughput enhancement (`\delta` and `\overline{\delta}`), travel alternative
diversity, and maximum landing distance—together with end-to-end non-vacuity and separation
witnesses across the full network-design pipeline.

## Main declarations

- **Throughput enhancement metrics (`\delta`, `\overline{\delta}`)**:
  `Papers.arxiv_2306_05581.totalThroughputEnhancement`,
  `Papers.arxiv_2306_05581.expectedThroughputEnhancement`,
  `Papers.arxiv_2306_05581.totalThroughputEnhancement_nonneg`,
  `Papers.arxiv_2306_05581.expectedThroughputEnhancement_nonneg`,
  `Papers.arxiv_2306_05581.expectedThroughputEnhancement_eq_sub`,
  `Papers.arxiv_2306_05581.expectedThroughputEnhancement_zero`,
  `Papers.arxiv_2306_05581.totalThroughputEnhancement_eq_of_uniform_disProb`,
  `Papers.arxiv_2306_05581.totalThroughputEnhancement_eq_of_unit_uniform_disProb`.
- **Travel alternative diversity**:
  `Papers.arxiv_2306_05581.travelAlternativeDiversity`,
  `Papers.arxiv_2306_05581.one_le_travelAlternativeDiversity`,
  `Papers.arxiv_2306_05581.travelAlternativeDiversity_zero`,
  `Papers.arxiv_2306_05581.travelAlternativeDiversity_mono`.
- **Emergency landing coverage (maximum landing distance)**:
  `Papers.arxiv_2306_05581.activeVertiports`, `Papers.arxiv_2306_05581.minLandingDist`,
  `Papers.arxiv_2306_05581.minLandingDist_nonneg`,
  `Papers.arxiv_2306_05581.minLandingDist_le_dist`,
  `Papers.arxiv_2306_05581.minLandingDist_anti`,
  `Papers.arxiv_2306_05581.maxLandingDist`,
  `Papers.arxiv_2306_05581.bddAbove_minLandingDist_image`,
  `Papers.arxiv_2306_05581.maxLandingDist_nonneg`,
  `Papers.arxiv_2306_05581.maxLandingDist_anti`.
- **End-to-end non-vacuity and separation witnesses**:
  `Papers.arxiv_2306_05581.twoNodeOptionsCapAll`, `Papers.arxiv_2306_05581.twoNodeOptionsF`,
  `Papers.arxiv_2306_05581.isValidVertiportOptions_twoNode`,
  `Papers.arxiv_2306_05581.twoNodeDesignZero`, `Papers.arxiv_2306_05581.twoNodeDesignOne`,
  `Papers.arxiv_2306_05581.twoNode_strict_enhancement_and_diversity`,
  `Papers.arxiv_2306_05581.twoNode_end_to_end_optimal_milp`,
  `Papers.arxiv_2306_05581.not_isBudgetFeasible_twoNodeDesignOne_of_lt`,
  `Papers.arxiv_2306_05581.not_isValidDesignMatrix_allOnes`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 5.3, Quantitative Metric
Comparisons):

- Throughput enhancement (`\delta` and `\overline{\delta}`, lines 1522–1534):
  `totalThroughputEnhancement`, `expectedThroughputEnhancement`,
  `expectedThroughputEnhancement_eq_sub`, `totalThroughputEnhancement_eq_of_uniform_disProb`,
  `totalThroughputEnhancement_eq_of_unit_uniform_disProb`. Note that lines 1524–1525 write
  `-\mathcal{N}(e_i,k)` / `-\mathcal{N}(v_j,k)` as shorthand for `-S^*(\mathcal{N}(e_i,k))` /
  `-S^*(\mathcal{N}(v_j,k))` and write `p_{v_i,k}/P^{v_i}_{dis}` for `p_{v_j,k}/P^{v_j}_{dis}`
  in the node sum.
- Travel alternative diversity (line 1558): `travelAlternativeDiversity`,
  `one_le_travelAlternativeDiversity`, `travelAlternativeDiversity_zero`,
  `travelAlternativeDiversity_mono`.
- Maximum landing distance `\max_{x \in e} \min_{v \in \mathcal{V}^t} d(x, v)` (line 1562):
  `activeVertiports`, `minLandingDist`, `maxLandingDist`, `maxLandingDist_anti`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Throughput enhancement metrics (`\delta` and `\overline{\delta}`) -/

section ThroughputEnhancement

/-- Total network throughput enhancement `\delta` across all single-element disruption
scenarios, weighted by conditional disruption probabilities `p_{ev, k} / P^{ev}_{\mathrm{dis}}`
(Section 5.3). -/
noncomputable def totalThroughputEnhancement {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) : ℝ :=
  ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
      (extLinkThroughput N B cVb i k M - (N.moment (.link i k)).throughput N.demands M) *
        (N.probE i k / elemDisProbE N i) +
    ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
      (extNodeThroughput N B cVb j k M - (N.moment (.node j k)).throughput N.demands M) *
        (N.probV j k / elemDisProbV N j)

lemma totalThroughputEnhancement_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) :
    totalThroughputEnhancement N B cVb M =
      ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
          (extLinkThroughput N B cVb i k M - (N.moment (.link i k)).throughput N.demands M) *
            (N.probE i k / elemDisProbE N i) +
        ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
          (extNodeThroughput N B cVb j k M - (N.moment (.node j k)).throughput N.demands M) *
            (N.probV j k / elemDisProbV N j) := rfl

/-- Expected network throughput enhancement `\overline{\delta}` across the risk-aware network
(Section 5.3). -/
noncomputable def expectedThroughputEnhancement {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) : ℝ :=
  ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
      (extLinkThroughput N B cVb i k M - (N.moment (.link i k)).throughput N.demands M) *
        N.probE i k +
    ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
      (extNodeThroughput N B cVb j k M - (N.moment (.node j k)).throughput N.demands M) *
        N.probV j k

lemma expectedThroughputEnhancement_def {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) :
    expectedThroughputEnhancement N B cVb M =
      ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
          (extLinkThroughput N B cVb i k M - (N.moment (.link i k)).throughput N.demands M) *
            N.probE i k +
        ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
          (extNodeThroughput N B cVb j k M - (N.moment (.node j k)).throughput N.demands M) *
            N.probV j k := rfl

/-- Nonnegativity of total throughput enhancement `\delta \ge 0` under nonnegative backup
capacities and `0 ≤ M`. -/
theorem totalThroughputEnhancement_nonneg {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ totalThroughputEnhancement N B cVb M := by
  rw [totalThroughputEnhancement_def]
  refine add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (sub_nonneg.mpr (moment_link_throughput_le_ext hN B hcVb i k hM))
      (div_nonneg (hN.probE_nonneg i k) (elemDisProbE_nonneg hN i)))
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (sub_nonneg.mpr (moment_node_throughput_le_ext hN B hcVb j k hM))
      (div_nonneg (hN.probV_nonneg j k) (elemDisProbV_nonneg hN j)))

/-- Nonnegativity of expected throughput enhancement `\overline{\delta} \ge 0` under nonnegative
backup capacities and `0 ≤ M`. -/
theorem expectedThroughputEnhancement_nonneg {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {cVb : Fin N_Vb → ℝ} (hcVb : ∀ b, 0 ≤ cVb b)
    {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ expectedThroughputEnhancement N B cVb M := by
  rw [expectedThroughputEnhancement_def]
  refine add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (sub_nonneg.mpr (moment_link_throughput_le_ext hN B hcVb i k hM))
      (hN.probE_nonneg i k))
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (sub_nonneg.mpr (moment_node_throughput_le_ext hN B hcVb j k hM))
      (hN.probV_nonneg j k))

/-- Identity `\overline{\delta} = \mathbb{E}[S^*(\mathcal{N}^{ext})] -
\mathbb{E}[S^*(\mathcal{N})]`: expected throughput enhancement equals the gain in expected
network throughput. -/
theorem expectedThroughputEnhancement_eq_sub {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) :
    expectedThroughputEnhancement N B cVb M =
      expectedExtThroughput N B cVb M - expectedOrigThroughput N M := by
  rw [expectedThroughputEnhancement_def, expectedExtThroughput_def, expectedOrigThroughput_def]
  have hL : ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
      (extLinkThroughput N B cVb i k M - (N.moment (.link i k)).throughput N.demands M) *
        N.probE i k =
      (∑ i : Fin N_E, ∑ k : Fin (N.kE i), extLinkThroughput N B cVb i k M * N.probE i k) -
        ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
          (N.moment (.link i k)).throughput N.demands M * N.probE i k := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hV : ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
      (extNodeThroughput N B cVb j k M - (N.moment (.node j k)).throughput N.demands M) *
        N.probV j k =
      (∑ j : Fin N_V, ∑ k : Fin (N.kV j), extNodeThroughput N B cVb j k M * N.probV j k) -
        ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
          (N.moment (.node j k)).throughput N.demands M * N.probV j k := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hL, hV]
  ring

/-- With zero backup capacity (`cVb = 0`), expected throughput enhancement is zero. -/
theorem expectedThroughputEnhancement_zero {N_V N_E N_S N_Vb N_Eb : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb) {M : ℝ} (hM : 0 ≤ M) :
    expectedThroughputEnhancement N B 0 M = 0 := by
  rw [expectedThroughputEnhancement_eq_sub, expectedExtThroughput_zero hN B hM, sub_self]

/-- Under uniform element-disruption probabilities `P^{e_i}_{\mathrm{dis}} = P^{v_j}_{\mathrm{dis}}
= P_{\mathrm{dis}} / (N_{\mathcal{E}} + N_{\mathcal{V}})`, total throughput enhancement
scales as `\delta = \frac{N_{\mathcal{E}} + N_{\mathcal{V}}}{P_{\mathrm{dis}}} \overline{\delta}`
(Section 5.3). -/
theorem totalThroughputEnhancement_eq_of_uniform_disProb {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ)
    (hE : ∀ i : Fin N_E, elemDisProbE N i = N.probDis / ((N_E : ℝ) + N_V))
    (hV : ∀ j : Fin N_V, elemDisProbV N j = N.probDis / ((N_E : ℝ) + N_V)) :
    totalThroughputEnhancement N B cVb M =
      (((N_E : ℝ) + N_V) / N.probDis) * expectedThroughputEnhancement N B cVb M := by
  rw [totalThroughputEnhancement_def, expectedThroughputEnhancement_def, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hE i, div_div_eq_mul_div]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hV j, div_div_eq_mul_div]
    ring

/-- When `P_{\mathrm{dis}} = 1` and all network elements are disturbed with equal probability,
`\delta = (N_{\mathcal{E}} + N_{\mathcal{V}}) \overline{\delta}` (Section 5.3). -/
theorem totalThroughputEnhancement_eq_of_unit_uniform_disProb {N_V N_E N_S N_Vb N_Eb : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (M : ℝ) (hP1 : N.probDis = 1)
    (hE : ∀ i : Fin N_E, elemDisProbE N i = 1 / ((N_E : ℝ) + N_V))
    (hV : ∀ j : Fin N_V, elemDisProbV N j = 1 / ((N_E : ℝ) + N_V)) :
    totalThroughputEnhancement N B cVb M =
      ((N_E : ℝ) + N_V) * expectedThroughputEnhancement N B cVb M := by
  have h := totalThroughputEnhancement_eq_of_uniform_disProb N B cVb M
    (fun i ↦ by rw [hP1]; exact hE i) (fun j ↦ by rw [hP1]; exact hV j)
  rwa [hP1, div_one] at h

end ThroughputEnhancement

/-! ### Travel alternative diversity and maximum landing distance -/

section DiversityAndCoverage

/-- Travel alternative diversity of an O-D link `e`: `1` (for the direct link) plus the number
of active backup vertiports (`0 < cVb b`) providing a detour-qualified single-stop path
(Section 5.3). -/
noncomputable def travelAlternativeDiversity {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) : ℕ :=
  1 + (@Finset.filter (Fin N_Vb) (fun b ↦ 0 < cVb b ∧ IsDetourQualified G B e b)
    (fun _ ↦ Classical.propDecidable _) Finset.univ).card

lemma travelAlternativeDiversity_def {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) :
    travelAlternativeDiversity G B cVb e =
      1 + (@Finset.filter (Fin N_Vb) (fun b ↦ 0 < cVb b ∧ IsDetourQualified G B e b)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := rfl

/-- Every O-D link has travel alternative diversity at least `1` (the direct link itself). -/
theorem one_le_travelAlternativeDiversity {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) :
    1 ≤ travelAlternativeDiversity G B cVb e := by
  rw [travelAlternativeDiversity_def]
  exact Nat.le_add_right 1 _

/-- Without backup capacity (`cVb = 0`), every O-D link has travel alternative diversity `1`. -/
theorem travelAlternativeDiversity_zero {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (e : Fin N_E) :
    travelAlternativeDiversity G B 0 e = 1 := by
  rw [travelAlternativeDiversity_def]
  have hemp : (@Finset.filter (Fin N_Vb)
      (fun b ↦ 0 < (0 : Fin N_Vb → ℝ) b ∧ IsDetourQualified G B e b)
      (fun _ ↦ Classical.propDecidable _) Finset.univ) = ∅ := by
    ext b
    simp
  rw [hemp, Finset.card_empty]

/-- Monotonicity of travel alternative diversity with respect to backup node capacities. -/
theorem travelAlternativeDiversity_mono {N_V N_E N_Vb N_Eb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E)) (B : BackupInfrastructure N_V N_Vb N_Eb)
    {cVb₁ cVb₂ : Fin N_Vb → ℝ} (hle : ∀ b, cVb₁ b ≤ cVb₂ b) (e : Fin N_E) :
    travelAlternativeDiversity G B cVb₁ e ≤ travelAlternativeDiversity G B cVb₂ e := by
  rw [travelAlternativeDiversity_def, travelAlternativeDiversity_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun b hb ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨lt_of_lt_of_le hb.1 (hle b), hb.2⟩

/-- Finset of all active vertiports `\mathcal{V}^t` in the extended network: all `N_V` original
vertiports together with all candidate backup vertiports having strictly positive capacity
`0 < cVb b`. -/
noncomputable def activeVertiports (N_V : ℕ) {N_Vb : ℕ} (cVb : Fin N_Vb → ℝ) :
    Finset (Fin (N_V + N_Vb)) :=
  @Finset.filter (Fin (N_V + N_Vb))
    (Fin.addCases (fun _ ↦ True) (fun b ↦ 0 < cVb b))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

lemma mem_activeVertiports_castAdd (N_V : ℕ) {N_Vb : ℕ} (cVb : Fin N_Vb → ℝ) (i : Fin N_V) :
    Fin.castAdd N_Vb i ∈ activeVertiports N_V cVb := by
  simp [activeVertiports]

lemma mem_activeVertiports_natAdd (N_V : ℕ) {N_Vb : ℕ} (cVb : Fin N_Vb → ℝ) (b : Fin N_Vb) :
    Fin.natAdd N_V b ∈ activeVertiports N_V cVb ↔ 0 < cVb b := by
  simp [activeVertiports]

lemma activeVertiports_mono (N_V : ℕ) {N_Vb : ℕ} {cVb₁ cVb₂ : Fin N_Vb → ℝ}
    (hle : ∀ b, cVb₁ b ≤ cVb₂ b) :
    activeVertiports N_V cVb₁ ⊆ activeVertiports N_V cVb₂ := by
  intro v hv
  refine Fin.addCases (fun i _ ↦ mem_activeVertiports_castAdd N_V cVb₂ i) (fun b hb ↦ ?_) v hv
  rw [mem_activeVertiports_natAdd] at hb ⊢
  exact lt_of_lt_of_le hb (hle b)

/-- Minimum Euclidean landing distance `\min_{v \in \mathcal{V}^t} d(x, v)` from an en-route
location `x \in \mathbb{R}^2` to any active vertiport (Section 5.3). -/
noncomputable def minLandingDist {N_V N_Vb : ℕ}
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (hne : (activeVertiports N_V cVb).Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (activeVertiports N_V cVb).inf' hne fun v ↦ dist x (Fin.addCases posV posVb v)

lemma minLandingDist_def {N_V N_Vb : ℕ}
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (hne : (activeVertiports N_V cVb).Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) :
    minLandingDist posV posVb cVb hne x =
      (activeVertiports N_V cVb).inf' hne fun v ↦ dist x (Fin.addCases posV posVb v) := rfl

theorem minLandingDist_nonneg {N_V N_Vb : ℕ}
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (hne : (activeVertiports N_V cVb).Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ minLandingDist posV posVb cVb hne x := by
  rw [minLandingDist_def]
  exact (Finset.le_inf'_iff hne _).mpr fun _ _ ↦ dist_nonneg

theorem minLandingDist_le_dist {N_V N_Vb : ℕ}
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (hne : (activeVertiports N_V cVb).Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) {v : Fin (N_V + N_Vb)}
    (hv : v ∈ activeVertiports N_V cVb) :
    minLandingDist posV posVb cVb hne x ≤ dist x (Fin.addCases posV posVb v) :=
  Finset.inf'_le _ hv

theorem minLandingDist_anti {N_V N_Vb : ℕ}
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    {cVb₁ cVb₂ : Fin N_Vb → ℝ} (hle : ∀ b, cVb₁ b ≤ cVb₂ b)
    (hne₁ : (activeVertiports N_V cVb₁).Nonempty)
    (hne₂ : (activeVertiports N_V cVb₂).Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) :
    minLandingDist posV posVb cVb₂ hne₂ x ≤ minLandingDist posV posVb cVb₁ hne₁ x := by
  rw [minLandingDist_def, minLandingDist_def]
  refine (Finset.le_inf'_iff hne₁ _).mpr fun v hv ↦ ?_
  exact Finset.inf'_le _ (activeVertiports_mono N_V hle hv)

/-- Maximum landing distance `\max_{x \in e} \min_{v \in \mathcal{V}^t} d(x, v)` along the
line segment `x(t) = (1 - t)\,\mathrm{pos}(\tau_e) + t\,\mathrm{pos}(\sigma_e)` (`t \in [0, 1]`)
of an O-D link `e` (Section 5.3). -/
noncomputable def maxLandingDist {N_V N_E N_Vb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) : ℝ :=
  let hne : (activeVertiports N_V cVb).Nonempty :=
    ⟨Fin.castAdd N_Vb (G.src e), mem_activeVertiports_castAdd N_V cVb (G.src e)⟩
  sSup ((fun t : ℝ ↦ minLandingDist posV posVb cVb hne
    ((1 - t) • posV (G.src e) + t • posV (G.tgt e))) '' Set.Icc (0 : ℝ) 1)

lemma maxLandingDist_def {N_V N_E N_Vb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) :
    maxLandingDist G posV posVb cVb e =
      let hne : (activeVertiports N_V cVb).Nonempty :=
        ⟨Fin.castAdd N_Vb (G.src e), mem_activeVertiports_castAdd N_V cVb (G.src e)⟩
      sSup ((fun t : ℝ ↦ minLandingDist posV posVb cVb hne
        ((1 - t) • posV (G.src e) + t • posV (G.tgt e))) '' Set.Icc (0 : ℝ) 1) := rfl

/-- Boundedness above of the en-route minimum landing distance along `[0, 1]` by the corridor
length `dist (posV (G.tgt e)) (posV (G.src e))`. -/
theorem bddAbove_minLandingDist_image {N_V N_E N_Vb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) :
    let hne : (activeVertiports N_V cVb).Nonempty :=
      ⟨Fin.castAdd N_Vb (G.src e), mem_activeVertiports_castAdd N_V cVb (G.src e)⟩
    BddAbove ((fun t : ℝ ↦ minLandingDist posV posVb cVb hne
      ((1 - t) • posV (G.src e) + t • posV (G.tgt e))) '' Set.Icc (0 : ℝ) 1) := by
  intro hne
  refine ⟨dist (posV (G.tgt e)) (posV (G.src e)), ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hle := minLandingDist_le_dist posV posVb cVb hne
    ((1 - t) • posV (G.src e) + t • posV (G.tgt e))
    (mem_activeVertiports_castAdd N_V cVb (G.src e))
  have hcast : Fin.addCases posV posVb (Fin.castAdd N_Vb (G.src e)) = posV (G.src e) := by
    simp
  rw [hcast] at hle
  have hdiff : ((1 - t) • posV (G.src e) + t • posV (G.tgt e)) - posV (G.src e) =
      t • (posV (G.tgt e) - posV (G.src e)) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdist : dist ((1 - t) • posV (G.src e) + t • posV (G.tgt e)) (posV (G.src e)) =
      t * dist (posV (G.tgt e)) (posV (G.src e)) := by
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
  rw [hdist] at hle
  exact hle.trans (mul_le_of_le_one_left dist_nonneg ht1)

/-- Maximum landing distance along every O-D link is nonnegative. -/
theorem maxLandingDist_nonneg {N_V N_E N_Vb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    (cVb : Fin N_Vb → ℝ) (e : Fin N_E) :
    0 ≤ maxLandingDist G posV posVb cVb e := by
  rw [maxLandingDist_def]
  dsimp only
  let hne : (activeVertiports N_V cVb).Nonempty :=
    ⟨Fin.castAdd N_Vb (G.src e), mem_activeVertiports_castAdd N_V cVb (G.src e)⟩
  exact (minLandingDist_nonneg posV posVb cVb hne
    ((1 - (0 : ℝ)) • posV (G.src e) + (0 : ℝ) • posV (G.tgt e))).trans
    (le_csSup (bddAbove_minLandingDist_image G posV posVb cVb e)
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- Monotonicity (antitonicity) of maximum landing distance: adding backup vertiports never
increases the worst-case landing distance along any O-D corridor. -/
theorem maxLandingDist_anti {N_V N_E N_Vb : ℕ}
    (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (posV : Fin N_V → EuclideanSpace ℝ (Fin 2))
    (posVb : Fin N_Vb → EuclideanSpace ℝ (Fin 2))
    {cVb₁ cVb₂ : Fin N_Vb → ℝ} (hle : ∀ b, cVb₁ b ≤ cVb₂ b) (e : Fin N_E) :
    maxLandingDist G posV posVb cVb₂ e ≤ maxLandingDist G posV posVb cVb₁ e := by
  rw [maxLandingDist_def, maxLandingDist_def]
  dsimp only
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (minLandingDist_anti posV posVb hle _ _ _).trans
    (le_csSup (bddAbove_minLandingDist_image G posV posVb cVb₁ e) ⟨t, ht, rfl⟩)

end DiversityAndCoverage

/-! ### End-to-end non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `1 × 2` candidate backup capacity matrix `C^{b,all} = [0, 4]` for `twoNodeBackup`. -/
def twoNodeOptionsCapAll : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ m ↦ if m.val = 0 then 0 else 4

/-- Concrete `1 × 2` candidate backup construction cost matrix `F = [0, 6]` for `twoNodeBackup`. -/
def twoNodeOptionsF : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ m ↦ if m.val = 0 then 0 else 6

/-- `twoNodeOptionsCapAll` and `twoNodeOptionsF` satisfy `IsValidVertiportOptions`. -/
theorem isValidVertiportOptions_twoNode :
    IsValidVertiportOptions twoNodeOptionsCapAll twoNodeOptionsF := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro b m hm
    fin_cases m
    · simp [twoNodeOptionsCapAll, twoNodeOptionsF]
    · simp at hm
  · intro b m hm
    fin_cases m
    · simp at hm
    · norm_num [twoNodeOptionsCapAll, twoNodeOptionsF]
  · intro b m₁ m₂ hlt
    fin_cases m₁ <;> fin_cases m₂ <;> simp_all [twoNodeOptionsCapAll]

/-- Null-construction design `Z_0 = [1, 0]` for `twoNodeBackup`. -/
def twoNodeDesignZero : Matrix (Fin 1) (Fin 2) ℝ := zeroOptionDesign 1 2

/-- Active backup design `Z_1 = [0, 1]` selecting capacity `4` at cost `6` for `twoNodeBackup`. -/
def twoNodeDesignOne : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ m ↦ if m.val = 0 then 0 else 1

theorem isValidDesignMatrix_twoNodeDesignOne :
    IsValidDesignMatrix twoNodeDesignOne := by
  refine ⟨fun b m ↦ ?_, ?_⟩
  · fin_cases b; fin_cases m <;> simp [twoNodeDesignOne]
  · ext b
    fin_cases b
    simp [Matrix.mulVec, dotProduct, onesVec_apply, twoNodeDesignOne]

theorem selectedBackupCapV_twoNodeDesignOne :
    selectedBackupCapV twoNodeOptionsCapAll twoNodeDesignOne = fun _ : Fin 1 ↦ 4 := by
  ext b
  fin_cases b
  simp [selectedBackupCapV_apply, twoNodeOptionsCapAll, twoNodeDesignOne]

theorem designConstructionCost_twoNodeDesignOne :
    designConstructionCost twoNodeDesignOne twoNodeOptionsF = 6 := by
  simp [designConstructionCost_def, UnitCommitment.grandSum_def, Matrix.hadamard_apply,
    twoNodeDesignOne, twoNodeOptionsF]

theorem isBudgetFeasible_twoNodeDesignOne :
    IsBudgetFeasible twoNodeDesignOne twoNodeOptionsF 6 := by
  rw [isBudgetFeasible_iff, designConstructionCost_twoNodeDesignOne]

private lemma twoNode_design_eq_zero_or_one {Z : Matrix (Fin 1) (Fin 2) ℝ}
    (hZ : IsValidDesignMatrix Z) :
    Z = twoNodeDesignZero ∨ Z = twoNodeDesignOne := by
  have hrow := congr_fun hZ.row_sum_one 0
  simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Fin.sum_univ_two] at hrow
  rcases hZ.isBinary 0 0 with h00 | h00 <;> rcases hZ.isBinary 0 1 with h01 | h01
  · exfalso; linarith
  · right
    ext b m
    fin_cases b; fin_cases m
    · simpa [twoNodeDesignOne] using h00
    · simpa [twoNodeDesignOne] using h01
  · left
    ext b m
    fin_cases b; fin_cases m
    · simpa [twoNodeDesignZero] using h00
    · simpa [twoNodeDesignZero] using h01
  · exfalso; linarith

private lemma twoNode_probDis : twoNodeNetwork.probDis = 4 / 5 := rfl

private lemma twoNode_probE (i : Fin 2) (k : Fin (twoNodeNetwork.kE i)) :
    twoNodeNetwork.probE i k = 1 / 10 := rfl

private lemma twoNode_probV (j : Fin 2) (k : Fin (twoNodeNetwork.kV j)) :
    twoNodeNetwork.probV j k = 1 / 10 := rfl

private lemma twoNode_kE (i : Fin 2) : twoNodeNetwork.kE i = 2 := rfl

private lemma twoNode_kV (j : Fin 2) : twoNodeNetwork.kV j = 2 := rfl

/-- End-to-end quantitative redundancy witness on `twoNodeNetwork` + `twoNodeBackup`:
selecting `twoNodeDesignOne` yields strictly positive expected throughput enhancement
`\overline{\delta} \ge 1 / 5 > 0`, strictly positive total throughput enhancement
`\delta \ge 1 > 0`, increased travel alternative diversity `2 > 1`, and non-increasing
maximum landing distance. -/
theorem twoNode_strict_enhancement_and_diversity :
    let cVb := selectedBackupCapV twoNodeOptionsCapAll twoNodeDesignOne
    1 / 5 ≤ expectedThroughputEnhancement twoNodeNetwork twoNodeBackup cVb 10 ∧
      1 ≤ totalThroughputEnhancement twoNodeNetwork twoNodeBackup cVb 10 ∧
      travelAlternativeDiversity twoNodeNetwork.graph twoNodeBackup cVb 0 = 2 ∧
      maxLandingDist twoNodeNetwork.graph twoNodeBackup.posV twoNodeBackup.posVb cVb 0 ≤
        maxLandingDist twoNodeNetwork.graph twoNodeBackup.posV twoNodeBackup.posVb 0 0 := by
  intro cVb
  have hcVb_eq : cVb = fun _ ↦ 4 := selectedBackupCapV_twoNodeDesignOne
  have hcVb_nn : ∀ b, 0 ≤ cVb b := by
    intro b; rw [hcVb_eq]; norm_num
  let k₀ : Fin (twoNodeNetwork.kE 0) := ⟨0, by decide⟩
  have hdisc := twoNodeBackup_link_disrupted_strict_improvement
  dsimp only at hdisc
  have hgain_k0 :
      (2 : ℝ) ≤ extLinkThroughput twoNodeNetwork twoNodeBackup cVb 0 k₀ 10 -
        (twoNodeNetwork.moment (.link 0 k₀)).throughput twoNodeNetwork.demands 10 := by
    rw [hcVb_eq]
    linarith [hdisc.1, hdisc.2]
  have hterm_k0 :
      (1 / 5 : ℝ) ≤ (extLinkThroughput twoNodeNetwork twoNodeBackup cVb 0 k₀ 10 -
        (twoNodeNetwork.moment (.link 0 k₀)).throughput twoNodeNetwork.demands 10) *
        twoNodeNetwork.probE 0 k₀ := by
    rw [twoNode_probE]
    linarith
  have hlink_nn : ∀ i : Fin 2, ∀ k : Fin (twoNodeNetwork.kE i),
      0 ≤ (extLinkThroughput twoNodeNetwork twoNodeBackup cVb i k 10 -
        (twoNodeNetwork.moment (.link i k)).throughput twoNodeNetwork.demands 10) *
        twoNodeNetwork.probE i k := by
    intro i k
    exact mul_nonneg (sub_nonneg.mpr
      (moment_link_throughput_le_ext isValidDisturbedNetwork_twoNodeNetwork
        twoNodeBackup hcVb_nn i k (by norm_num)))
      (isValidDisturbedNetwork_twoNodeNetwork.probE_nonneg i k)
  have hnode_nn : ∀ j : Fin 2, ∀ k : Fin (twoNodeNetwork.kV j),
      0 ≤ (extNodeThroughput twoNodeNetwork twoNodeBackup cVb j k 10 -
        (twoNodeNetwork.moment (.node j k)).throughput twoNodeNetwork.demands 10) *
        twoNodeNetwork.probV j k := by
    intro j k
    exact mul_nonneg (sub_nonneg.mpr
      (moment_node_throughput_le_ext isValidDisturbedNetwork_twoNodeNetwork
        twoNodeBackup hcVb_nn j k (by norm_num)))
      (isValidDisturbedNetwork_twoNodeNetwork.probV_nonneg j k)
  have henh : 1 / 5 ≤ expectedThroughputEnhancement twoNodeNetwork twoNodeBackup cVb 10 := by
    rw [expectedThroughputEnhancement_def]
    have hk : (extLinkThroughput twoNodeNetwork twoNodeBackup cVb 0 k₀ 10 -
        (twoNodeNetwork.moment (.link 0 k₀)).throughput twoNodeNetwork.demands 10) *
        twoNodeNetwork.probE 0 k₀ ≤
        ∑ k : Fin (twoNodeNetwork.kE 0),
          (extLinkThroughput twoNodeNetwork twoNodeBackup cVb 0 k 10 -
            (twoNodeNetwork.moment (.link 0 k)).throughput twoNodeNetwork.demands 10) *
            twoNodeNetwork.probE 0 k :=
      Finset.single_le_sum (fun k _ ↦ hlink_nn 0 k) (Finset.mem_univ k₀)
    have hi : (∑ k : Fin (twoNodeNetwork.kE 0),
        (extLinkThroughput twoNodeNetwork twoNodeBackup cVb 0 k 10 -
          (twoNodeNetwork.moment (.link 0 k)).throughput twoNodeNetwork.demands 10) *
          twoNodeNetwork.probE 0 k) ≤
        ∑ i : Fin 2, ∑ k : Fin (twoNodeNetwork.kE i),
          (extLinkThroughput twoNodeNetwork twoNodeBackup cVb i k 10 -
            (twoNodeNetwork.moment (.link i k)).throughput twoNodeNetwork.demands 10) *
            twoNodeNetwork.probE i k :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hlink_nn i k)
        (Finset.mem_univ (0 : Fin 2))
    have hV_sum : 0 ≤ ∑ j : Fin 2, ∑ k : Fin (twoNodeNetwork.kV j),
        (extNodeThroughput twoNodeNetwork twoNodeBackup cVb j k 10 -
          (twoNodeNetwork.moment (.node j k)).throughput twoNodeNetwork.demands 10) *
          twoNodeNetwork.probV j k :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnode_nn j k
    linarith
  have htot : 1 ≤ totalThroughputEnhancement twoNodeNetwork twoNodeBackup cVb 10 := by
    have hunifE : ∀ i : Fin 2, elemDisProbE twoNodeNetwork i =
        twoNodeNetwork.probDis / ((2 : ℝ) + 2) := by
      intro i
      rw [elemDisProbE_def, twoNode_probDis]
      simp_rw [twoNode_probE]
      have hcardE : (Finset.univ : Finset (Fin (twoNodeNetwork.kE i))).card = 2 := by
        rw [Finset.card_fin]
        rfl
      rw [Finset.sum_const, hcardE, nsmul_eq_mul]
      norm_num
    have hunifV : ∀ j : Fin 2, elemDisProbV twoNodeNetwork j =
        twoNodeNetwork.probDis / ((2 : ℝ) + 2) := by
      intro j
      rw [elemDisProbV_def, twoNode_probDis]
      simp_rw [twoNode_probV]
      have hcardV : (Finset.univ : Finset (Fin (twoNodeNetwork.kV j))).card = 2 := by
        rw [Finset.card_fin]
        rfl
      rw [Finset.sum_const, hcardV, nsmul_eq_mul]
      norm_num
    rw [totalThroughputEnhancement_eq_of_uniform_disProb twoNodeNetwork twoNodeBackup cVb 10
      hunifE hunifV, twoNode_probDis]
    linarith
  have hdiv : travelAlternativeDiversity twoNodeNetwork.graph twoNodeBackup cVb 0 = 2 := by
    rw [travelAlternativeDiversity_def]
    have hcard : (@Finset.filter (Fin 1)
        (fun b ↦ 0 < cVb b ∧ IsDetourQualified twoNodeNetwork.graph twoNodeBackup 0 b)
        (fun _ ↦ Classical.propDecidable _) Finset.univ) = Finset.univ := by
      ext b
      fin_cases b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨?_, twoNodeBackup_detour_qualified⟩
      rw [hcVb_eq]
      norm_num
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hcov : maxLandingDist twoNodeNetwork.graph twoNodeBackup.posV twoNodeBackup.posVb cVb 0 ≤
      maxLandingDist twoNodeNetwork.graph twoNodeBackup.posV twoNodeBackup.posVb 0 0 :=
    maxLandingDist_anti twoNodeNetwork.graph twoNodeBackup.posV twoNodeBackup.posVb hcVb_nn 0
  exact ⟨henh, htot, hdiv, hcov⟩

/-- Full-pipeline optimality witness on `twoNodeNetwork` + `twoNodeBackup`: for valuation
`w = 1 / 100`, budget `6`, and `M = 10`, there exist `M_Λ > 0` and an optimal MILP solution
`msol^*` whose underlying design is `twoNodeDesignOne` and which simultaneously solves the
MILP, bilinear, and bi-level backup vertiport planning problems. -/
theorem twoNode_end_to_end_optimal_milp :
    ∃ M_Λ > 0, ∃ msol : MILPSol twoNodeNetwork.kE twoNodeNetwork.kV 2 1 4 2,
      IsMILPOptimal twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
        (1 / 100) 6 10 M_Λ msol ∧
      IsBilinearOptimal twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
        (1 / 100) 6 10 msol.toBilinearSol ∧
      IsBilevelOptimal twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
        (1 / 100) 6 10 msol.design ∧
      msol.design = twoNodeDesignOne := by
  have hN := isValidDisturbedNetwork_twoNodeNetwork
  have hOpt := isValidVertiportOptions_twoNode
  have hobj_zero : bilevelObj twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
      (1 / 100) 10 twoNodeDesignZero = expectedOrigThroughput twoNodeNetwork 10 := by
    rw [bilevelObj_def, twoNodeDesignZero,
      selectedBackupCapV_zeroOptionDesign (fun b m hm ↦ (hOpt.zero_eq b m hm).1),
      expectedExtThroughput_zero hN twoNodeBackup (by norm_num),
      designConstructionCost_zeroOptionDesign (fun b m hm ↦ (hOpt.zero_eq b m hm).2),
      mul_zero, sub_zero]
  have henh := twoNode_strict_enhancement_and_diversity.1
  rw [expectedThroughputEnhancement_eq_sub] at henh
  have hobj_one : expectedOrigThroughput twoNodeNetwork 10 + 14 / 100 ≤
      bilevelObj twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
        (1 / 100) 10 twoNodeDesignOne := by
    rw [bilevelObj_def, designConstructionCost_twoNodeDesignOne]
    linarith
  have hZ1_opt : IsBilevelOptimal twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
      (1 / 100) 6 10 twoNodeDesignOne := by
    refine ⟨⟨isValidDesignMatrix_twoNodeDesignOne, isBudgetFeasible_twoNodeDesignOne⟩, ?_⟩
    intro Z' hZ'
    rcases twoNode_design_eq_zero_or_one hZ'.1 with rfl | rfl
    · linarith
    · exact le_rfl
  obtain ⟨M_Λ, hU⟩ := exists_uniform_bigM_bound hN twoNodeBackup hOpt (M := 10) (by norm_num)
  obtain ⟨msol, hdes, hmilp⟩ :=
    (isBilevelOptimal_iff_exists_isMILPOptimal hU twoNodeDesignOne).mp hZ1_opt
  have hbfeas := toBilinearSol_isBilinearFeasible hmilp.1
  have hZ_msol : IsBilevelOptimal twoNodeNetwork twoNodeBackup twoNodeOptionsCapAll twoNodeOptionsF
      (1 / 100) 6 10 msol.design := by rwa [hdes]
  have hbilin :=
    (isBilinearOptimal_iff_isBilevelOptimal hN twoNodeBackup hOpt (1 / 100) 6
      (by norm_num) hbfeas).mpr hZ_msol
  exact ⟨M_Λ, hU.1, msol, hmilp, hbilin, hZ_msol, hdes⟩

/-- Negative separation witness: `twoNodeDesignOne` (cost `6`) violates the budget constraint
when `budget = 5`. -/
theorem not_isBudgetFeasible_twoNodeDesignOne_of_lt :
    ¬ IsBudgetFeasible twoNodeDesignOne twoNodeOptionsF 5 := by
  rw [isBudgetFeasible_iff, designConstructionCost_twoNodeDesignOne]
  norm_num

/-- Negative separation witness: the `1 × 2` all-ones matrix fails `IsValidDesignMatrix`
because it selects two capacity options simultaneously (`rowSum = 2 ≠ 1`). -/
theorem not_isValidDesignMatrix_allOnes :
    ¬ IsValidDesignMatrix (allOnesMatrix (Fin 1) (Fin 2)) := by
  intro ⟨_, hrow⟩
  have h0 := congr_fun hrow 0
  simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply, onesVec_apply] at h0

end Witnesses

end Papers.arxiv_2306_05581
