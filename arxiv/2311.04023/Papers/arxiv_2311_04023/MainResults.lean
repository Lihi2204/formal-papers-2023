module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04023.Renormalization

/-!
# Main Dichotomy Theorem (Theorem 1)

Formalizes Theorem 1 (Parts (1), (2)(a), and (2)(b)) of Emmanuel Jacob, *Only long edges can
erase the subcritical annulus-crossing phase of weight-dependent random connection models*
(`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.longEdgeEvent_three_subset_annulusCrossingEvent`: geometric
  inclusion $L(r, 3) \subseteq C(r)$ for $r > 0$.
- `Papers.arxiv_2311_04023.theorem_1_part2a`: **Theorem 1(2)(a)** — if $H(\lambda)$ holds for
  all $\lambda > 0$ in a generalized WDRCM, then $\widehat{\lambda}_c = 0$.
- `Papers.arxiv_2311_04023.theorem_1_part2b`: **Theorem 1(2)(b)** — if $H(\lambda)$ fails for
  some $\lambda > 0$ in a monotone mixing generalized WDRCM, then $\widehat{\lambda}_c > 0$.
- `Papers.arxiv_2311_04023.theorem_1_part1`: **Theorem 1(1)** — in a classical WDRCM,
  $H(\lambda)$ is independent of $\lambda > 0$ and is equivalent to $\widehat{\lambda}_c = 0$.
- `Papers.arxiv_2311_04023.theorem_1`: combined dichotomy theorem (`Theorem 1` of
  `arXiv:2311.04023v3`).

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Section 3, `arXiv:2311.04023v3`):
  - Theorem 1(1): `theorem_1_part1`.
  - Theorem 1(2)(a): `theorem_1_part2a`.
  - Theorem 1(2)(b): `theorem_1_part2b`.
  - Theorem 1 (combined): `theorem_1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Inclusion $L(r, 3) \subseteq C(r)$ and Theorem 1(2)(a) -/

/-- Any edge with one endpoint in $B(0, r)$ and length greater than $3r$ has its other endpoint
outside $B(0, 2r)$, yielding an annulus crossing: $L(r, 3) \subseteq C(r)$. -/
theorem longEdgeEvent_three_subset_annulusCrossingEvent {d : ℕ} (M : GeneralizedWDRCM d)
    (r : ℝ) :
    longEdgeEvent M r 3 ⊆ annulusCrossingEvent M r := by
  intro ω hω
  rw [longEdgeEvent_def] at hω
  rcases hω with ⟨x, y, hadj, hxB, hdist⟩
  rw [annulusCrossingEvent_def, pathEvent_def]
  refine ⟨x, y, hxB, ?_, hadj.reachable⟩
  rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
  rw [Metric.mem_ball, dist_zero_right] at hxB
  have htri : dist y.1.1 x.1.1 ≤ ‖y.1.1‖ + ‖x.1.1‖ := by
    calc dist y.1.1 x.1.1 = ‖y.1.1 - x.1.1‖ := dist_eq_norm y.1.1 x.1.1
      _ ≤ ‖y.1.1‖ + ‖x.1.1‖ := norm_sub_le y.1.1 x.1.1
  linarith

/-- Probability inequality $\mathbb{P}_\lambda(L(r, 3)) \le \mathbb{P}_\lambda(C(r))$. -/
theorem longEdgeProbReal_three_le_annulusCrossingProbReal {d : ℕ} (M : GeneralizedWDRCM d)
    (lam : ℝ≥0) (r : ℝ) :
    longEdgeProbReal M lam r 3 ≤ annulusCrossingProbReal M lam r := by
  rw [longEdgeProbReal_def, annulusCrossingProbReal_def]
  exact measureReal_mono (longEdgeEvent_three_subset_annulusCrossingEvent M r)

/-- If $H(\lambda, 3)$ holds, then $\mathbb{P}_\lambda(C(r))$ cannot converge to $0$ as
$r \to \infty$. -/
theorem not_tendsto_annulusCrossingProbReal_of_hasLongEdgesAt_three {d : ℕ}
    (M : GeneralizedWDRCM d) (lam : ℝ≥0) (hH3 : HasLongEdgesAt M lam 3) :
    ¬ Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop (nhds 0) := by
  intro hten
  have hL_tendsto : Tendsto (fun r : ℝ ↦ longEdgeProbReal M lam r 3) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
      (fun r ↦ longEdgeProbReal_nonneg M lam r 3)
      (fun r ↦ longEdgeProbReal_three_le_annulusCrossingProbReal M lam r)
  rw [hasLongEdgesAt_iff] at hH3
  exact (tendsto_zero_iff_not_pos_limsup_unit
    (fun r ↦ longEdgeProbReal_nonneg M lam r 3)
    (fun r ↦ longEdgeProbReal_le_one M lam r 3)).mp hL_tendsto hH3

/-- **Theorem 1(2)(a)** (`arXiv:2311.04023v3`, Section 3): in a generalized weight-dependent
random connection model, if $H(\lambda)$ holds for all $\lambda > 0$, then
$\widehat{\lambda}_c = 0$. -/
theorem theorem_1_part2a {d : ℕ} (M : GeneralizedWDRCM d)
    (hH : ∀ lam : ℝ≥0, 0 < lam → HasLongEdges M lam) :
    criticalAnnulusIntensity M = 0 := by
  by_contra hne
  have hpos : 0 < criticalAnnulusIntensity M := pos_iff_ne_zero.mpr hne
  rw [criticalAnnulusIntensity_def] at hpos
  obtain ⟨t, ⟨lam, hlam, _, hten⟩, _⟩ := lt_sSup_iff.mp hpos
  have hH3 : HasLongEdgesAt M lam 3 :=
    (hasLongEdgesAt_iff_hasLongEdges M lam (by norm_num : (0 : ℝ) < 3)).mpr (hH lam hlam)
  exact not_tendsto_annulusCrossingProbReal_of_hasLongEdgesAt_three M lam hH3 hten

/-! ### 2. Theorem 1(2)(b), Theorem 1(1), and the main dichotomy -/

/-- **Theorem 1(2)(b)** (`arXiv:2311.04023v3`, Section 3): in a generalized weight-dependent
random connection model satisfying the monotonicity and mixing hypotheses, if $H(\lambda)$ does
not hold for some $\lambda > 0$, then $\widehat{\lambda}_c > 0$. -/
theorem theorem_1_part2b {d : ℕ} (M : GeneralizedWDRCM d)
    (hmono : IsMonotone M) {zeta : ℝ} (hmix : IsMixing M zeta)
    {lam : ℝ≥0} (hlam : 0 < lam) (hnoH : ¬ HasLongEdges M lam) :
    0 < criticalAnnulusIntensity M := by
  have hno20 : ¬ HasLongEdgesAt M lam (1 / 20) := fun h20 ↦
    hnoH ((hasLongEdgesAt_iff_hasLongEdges M lam (by norm_num : (0 : ℝ) < 1 / 20)).mp h20)
  exact criticalAnnulusIntensity_pos M hmono hmix hlam hno20

/-- **Theorem 1(1)** (`arXiv:2311.04023v3`, Section 3): in a classical weight-dependent random
connection model, the property $H(\lambda)$ does not depend on $\lambda > 0$, and is equivalent
to $\widehat{\lambda}_c = 0$. -/
theorem theorem_1_part1 {d : ℕ} (C : ClassicalWDRCM d) :
    (∀ lam lam' : ℝ≥0, 0 < lam → 0 < lam' →
      (HasLongEdges C.toGeneralizedWDRCM lam ↔ HasLongEdges C.toGeneralizedWDRCM lam')) ∧
    (∀ lam : ℝ≥0, 0 < lam →
      (HasLongEdges C.toGeneralizedWDRCM lam ↔
        criticalAnnulusIntensity C.toGeneralizedWDRCM = 0)) := by
  refine ⟨fun lam lam' hlam hlam' ↦ hasLongEdges_classical_congr C hlam hlam', fun lam hlam ↦ ?_⟩
  constructor
  · intro hH
    exact theorem_1_part2a C.toGeneralizedWDRCM fun lam' hlam' ↦
      (hasLongEdges_classical_congr C hlam hlam').mp hH
  · intro hcrit
    by_contra hnoH
    have hpos := theorem_1_part2b C.toGeneralizedWDRCM C.isMonotone
      (C.isMixing zero_lt_one) hlam hnoH
    rw [hcrit] at hpos
    exact lt_irrefl 0 hpos

/-- Existence of a subcritical annulus-crossing phase in a classical WDRCM is equivalent to the
absence of long edges: $\widehat{\lambda}_c > 0 \iff \neg H(\lambda)$ for any $\lambda > 0$. -/
theorem ClassicalWDRCM.criticalAnnulusIntensity_pos_iff {d : ℕ} (C : ClassicalWDRCM d)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    0 < criticalAnnulusIntensity C.toGeneralizedWDRCM ↔
      ¬ HasLongEdges C.toGeneralizedWDRCM lam := by
  rw [(theorem_1_part1 C).2 lam hlam, pos_iff_ne_zero]

/-- **Theorem 1** (`arXiv:2311.04023v3`, Section 3): complete dichotomy for the existence of a
subcritical annulus-crossing phase ($\widehat{\lambda}_c > 0$ vs. $\widehat{\lambda}_c = 0$) in
classical and generalized weight-dependent random connection models. -/
theorem theorem_1 {d : ℕ} :
    (∀ (C : ClassicalWDRCM d),
      (∀ lam lam' : ℝ≥0, 0 < lam → 0 < lam' →
        (HasLongEdges C.toGeneralizedWDRCM lam ↔ HasLongEdges C.toGeneralizedWDRCM lam')) ∧
      (∀ lam : ℝ≥0, 0 < lam →
        (HasLongEdges C.toGeneralizedWDRCM lam ↔
          criticalAnnulusIntensity C.toGeneralizedWDRCM = 0))) ∧
    (∀ (M : GeneralizedWDRCM d),
      ((∀ lam : ℝ≥0, 0 < lam → HasLongEdges M lam) →
        criticalAnnulusIntensity M = 0) ∧
      (IsMonotone M → ∀ {zeta : ℝ}, IsMixing M zeta →
        ∀ {lam : ℝ≥0}, 0 < lam →
        ¬ HasLongEdges M lam → 0 < criticalAnnulusIntensity M)) :=
  ⟨fun C ↦ theorem_1_part1 C,
    fun M ↦ ⟨theorem_1_part2a M,
      fun hmono _ hmix _ hlam hnoH ↦ theorem_1_part2b M hmono hmix hlam hnoH⟩⟩

end Papers.arxiv_2311_04023
