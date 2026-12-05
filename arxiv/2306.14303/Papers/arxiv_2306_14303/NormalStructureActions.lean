module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Espínola, Maria Japón, Daniel Souza,
   "Orbital Lipschitzian mappings and semigroup actions on metric spaces", arXiv:2306.14303,
   https://arxiv.org/abs/2306.14303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.OrbitLipschitz
public import PaperLib.Topology.FixedPoint.PropertyP

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Strong-Orbit Lipschitzian Actions and Uniform Normal Structure

This module formalizes Section 5 of Rafael Espínola, Maria Japón, and Daniel Souza,
*"Orbital Lipschitzian mappings and semigroup actions on metric spaces"* (`arXiv:2306.14303`),
establishing the common fixed-point theorem (`\ref{teor:Nwrt}`), its repaired corollaries, and
the tail-subsemigroup reduction remark. Applications to Lim--Xu, Casini--Maluta, Prus's shift-limsup
isometry, `(\mathbb{R}^n, \|\cdot\|_\infty)`, and Isbell hyperconvex hulls are formalized in
`Papers.«arxiv-2306.14303».NormalStructureApplications`.

## Main declarations

- `Papers.«arxiv-2306.14303».leftIdealPreorder_isTotal_of_group`,
  `Papers.«arxiv-2306.14303».leftIdealPreorder_isTotal_pnat`,
  `Papers.«arxiv-2306.14303».leftIdealPreorder_isTotal_Ioi_one_mul`,
  `Papers.«arxiv-2306.14303».leftIdealPreorder_isDirectedOrder_Ioi_one_add`,
  `Papers.«arxiv-2306.14303».erratum_not_isTotal_leftIdealPreorder_Ioi_one_add`:
  Section 5 left-ideal preorder examples and the counterexample to totality on `((1, +\infty), +)`.
- `Papers.«arxiv-2306.14303».properSpace_hasNetPropertyP`: proper metric spaces satisfy property (P)
  for nets (`Metric.hasNetPropertyP_of_properSpace`).
- `Papers.«arxiv-2306.14303».edist_le_iInf_relativeRadius_of_mem_iInter_admissibleHull`:
  admissible-hull distance bound over an arbitrary intersection (`\ref{min}`).
- `Papers.«arxiv-2306.14303».commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP`:
  main common fixed-point theorem (`\ref{teor:Nwrt}`) for strong-orbit `k`-Lipschitzian actions of
  totally preordered semigroups with `k < \tilde{N}(X)^{-1/2}` and a bounded orbit, together with
  the non-degenerate witness (in `Papers.«arxiv-2306.14303»`)
  `nonvacuous_commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP`
  and the `k < 1` orbit-diameter counterexample
  `Papers.«arxiv-2306.14303».erratum_orbitDiam_lt_one_counterexample`.
- `Papers.«arxiv-2306.14303».commonFixedPt_of_isOrbitLipschitzAction_of_mul_subset`,
  `Papers.«arxiv-2306.14303».fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP`:
  repaired corollaries adding the missing bounded-orbit hypothesis, paired with the translation
  counterexamples `Papers.«arxiv-2306.14303».erratum_cor_orbitAction_unbounded_counterexample`
  and `Papers.«arxiv-2306.14303».erratum_cor_singleMap_unbounded_counterexample`.
- `Papers.«arxiv-2306.14303».isCommonFixedPt_of_isCommonFixedPt_tailSubsemigroup`,
  `Papers.«arxiv-2306.14303».isFixedPt_of_forall_ge_iterate_eq`: tail subsemigroup common
  fixed-point reduction (Remark L1036).

## Source correspondence

- `main.tex`, Section 5:
  - Left-ideal preorder examples (L850):
    `Papers.«arxiv-2306.14303».leftIdealPreorder_isTotal_of_group`,
    `Papers.«arxiv-2306.14303».leftIdealPreorder_isTotal_pnat`,
    `Papers.«arxiv-2306.14303».leftIdealPreorder_isTotal_Ioi_one_mul`,
    `Papers.«arxiv-2306.14303».leftIdealPreorder_isDirectedOrder_Ioi_one_add`.
  - Lemma L874: `Papers.«arxiv-2306.14303».properSpace_hasNetPropertyP`.
  - Remark `\ref{min}` (L892--897): `Metric.edist_le_relativeRadius_of_mem_admissibleHull`,
    `Papers.«arxiv-2306.14303».edist_le_iInf_relativeRadius_of_mem_iInter_admissibleHull`,
    `Metric.ediam_admissibleHull`.
  - Theorem `\ref{teor:Nwrt}` (L901):
    `Papers.«arxiv-2306.14303».commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP`.
  - Corollaries L1023 & L1029 (repaired with bounded orbit):
    `Papers.«arxiv-2306.14303».commonFixedPt_of_isOrbitLipschitzAction_of_mul_subset`,
    `Papers.«arxiv-2306.14303».fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP`.
  - Remark L1036: `Papers.«arxiv-2306.14303».isCommonFixedPt_of_isCommonFixedPt_tailSubsemigroup`,
    `Papers.«arxiv-2306.14303».isFixedPt_of_forall_ge_iterate_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2306_14303

open Metric Filter Set
open scoped ENNReal NNReal Topology

/-! ### Preliminaries for Section 5 -/

section Preliminaries

/-- Every group has a total left-ideal preorder. -/
theorem leftIdealPreorder_isTotal_of_group {G : Type*} [Group G] (s t : G) :
    @LE.le G (leftIdealPreorder G).toLE s t ∨ @LE.le G (leftIdealPreorder G).toLE t s :=
  Metric.leftIdealPreorder_isTotal_of_group s t

/-- The multiplicative semigroup `Multiplicative ℕ+` has a total left-ideal preorder. -/
theorem leftIdealPreorder_isTotal_pnat (s t : Multiplicative ℕ+) :
    @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE s t ∨
      @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE t s :=
  Metric.leftIdealPreorder_isTotal_pnat s t

/-- The multiplicative subsemigroup `(1, +∞)` of `ℝ` has a total left-ideal preorder. -/
theorem leftIdealPreorder_isTotal_Ioi_one_mul (s t : ioiOneMul) :
    @LE.le ioiOneMul (leftIdealPreorder ioiOneMul).toLE s t ∨
      @LE.le ioiOneMul (leftIdealPreorder ioiOneMul).toLE t s :=
  Metric.leftIdealPreorder_isTotal_Ioi_one_mul s t

/-- The additive subsemigroup `(1, +∞)` of `ℝ` (viewed multiplicatively) is upward directed under
the left-ideal preorder. -/
theorem leftIdealPreorder_isDirectedOrder_Ioi_one_add :
    @IsDirectedOrder (Multiplicative ioiOneAdd)
      (leftIdealPreorder (Multiplicative ioiOneAdd)).toLE :=
  Metric.leftIdealPreorder_isDirectedOrder_Ioi_one_add

/-- Disproof showing that the left-ideal preorder on `((1, +∞), +)` is not total. -/
theorem erratum_not_isTotal_leftIdealPreorder_Ioi_one_add :
    ¬ ∀ s t : Multiplicative ioiOneAdd,
      @LE.le (Multiplicative ioiOneAdd) (leftIdealPreorder (Multiplicative ioiOneAdd)).toLE s t ∨
        @LE.le (Multiplicative ioiOneAdd)
          (leftIdealPreorder (Multiplicative ioiOneAdd)).toLE t s :=
  Metric.not_isTotal_leftIdealPreorder_Ioi_one_add

/-- Every proper metric space satisfies property (P) for nets. -/
theorem properSpace_hasNetPropertyP.{v, u} {X : Type u} [MetricSpace X] [ProperSpace X] :
    HasNetPropertyP.{v, u} X :=
  hasNetPropertyP_of_properSpace

/-- If `z` lies in the intersection `⋂ s : ι, admissibleHull (A s)`, then for every `y : X`,
`edist z y ≤ ⨅ s : ι, relativeRadius y (A s)`. -/
theorem edist_le_iInf_relativeRadius_of_mem_iInter_admissibleHull {X : Type*}
    [PseudoMetricSpace X] {ι : Type*} (A : ι → Set X) {y z : X}
    (hz : z ∈ ⋂ s : ι, admissibleHull (A s)) :
    edist z y ≤ ⨅ s : ι, relativeRadius y (A s) := by
  refine le_iInf fun s ↦ ?_
  rw [edist_comm]
  exact edist_le_relativeRadius_of_mem_admissibleHull (Set.mem_iInter.mp hz s)

end Preliminaries

/-! ### Main Common Fixed Point Theorem and Repaired Corollaries -/

section MainTheorems

private lemma choose_c_of_lt_rpow_neg_half {N k : ℝ} (hN0 : 0 < N) (hN1 : N < 1) (hk0 : 0 ≤ k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal N) ^ (-1 / 2 : ℝ)) :
    ∃ c : ℝ, N < c ∧ c < 1 ∧ c * (max k 1) ^ 2 < 1 := by
  have hk_rpow : k < N ^ (-1 / 2 : ℝ) := by
    have hpow : (ENNReal.ofReal N) ^ (-1 / 2 : ℝ) = ENNReal.ofReal (N ^ (-1 / 2 : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_pos hN0]
    rw [hpow, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hN0 _)] at hk
    exact hk
  have hk_sq : k ^ 2 * N < 1 := by
    have hsq : k ^ 2 < (N ^ (-1 / 2 : ℝ)) ^ 2 :=
      sq_lt_sq' (by linarith [Real.rpow_pos_of_pos hN0 (-1 / 2 : ℝ)]) hk_rpow
    have hinv : (N ^ (-1 / 2 : ℝ)) ^ 2 = N⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
      exact Real.rpow_neg_one N
    rw [hinv] at hsq
    calc k ^ 2 * N < N⁻¹ * N := mul_lt_mul_of_pos_right hsq hN0
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  rcases le_or_gt k 1 with hk1 | hk1
  · refine ⟨(N + 1) / 2, by linarith, by linarith, ?_⟩
    rw [max_eq_right hk1, one_pow, mul_one]
    linarith
  · have hkpos : 0 < k ^ 2 := sq_pos_of_pos (by linarith)
    have hN_inv : N < 1 / k ^ 2 := (lt_div_iff₀ hkpos).mpr (by linarith)
    refine ⟨(N + min 1 (1 / k ^ 2)) / 2, by linarith [lt_min hN1 hN_inv],
      by linarith [lt_min hN1 hN_inv, min_le_left 1 (1 / k ^ 2)], ?_⟩
    rw [max_eq_left hk1.le]
    have hc_lt : (N + min 1 (1 / k ^ 2)) / 2 < 1 / k ^ 2 := by
      linarith [lt_min hN1 hN_inv, min_le_right 1 (1 / k ^ 2)]
    calc (N + min 1 (1 / k ^ 2)) / 2 * k ^ 2 < 1 / k ^ 2 * k ^ 2 :=
          mul_lt_mul_of_pos_right hc_lt hkpos
      _ = 1 := div_mul_cancel₀ 1 hkpos.ne'

private lemma actionOrbit_diam_le_of_isTotal {X S : Type*} [MetricSpace X] [Semigroup S]
    [SemigroupAction S X]
    (htot : ∀ s t : S,
      @LE.le S (leftIdealPreorder S).toLE s t ∨ @LE.le S (leftIdealPreorder S).toLE t s)
    {k : ℝ} (hk : 0 ≤ k) (hAct : IsStrongOrbitLipschitzAction S X k)
    {x : X} (hbdd : Bornology.IsBounded (actionOrbit S x)) :
    Metric.diam (actionOrbit S x) ≤ max k 1 * relRadius x (actionOrbit S x) := by
  have hrnn : 0 ≤ relRadius x (actionOrbit S x) := relRadius_nonneg
  have hknn : 0 ≤ max k 1 := le_trans zero_le_one (le_max_right k 1)
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hknn hrnn) fun y hy z hz ↦ ?_
  have h_pt : ∀ s : S, dist x (s • x) ≤ max k 1 * relRadius x (actionOrbit S x) := fun s ↦ by
    have h1 := dist_le_relRadius_of_isBounded hbdd (x := x) (smul_mem_actionOrbit s x)
    calc dist x (s • x) = 1 * dist x (s • x) := (one_mul _).symm
      _ ≤ max k 1 * relRadius x (actionOrbit S x) :=
        mul_le_mul (le_max_right k 1) h1 dist_nonneg hknn
  have h_pair : ∀ s t : S, dist (s • x) (t • x) ≤ max k 1 * relRadius x (actionOrbit S x) := by
    have h_le : ∀ {s t : S}, @LE.le S (leftIdealPreorder S).toLE s t →
        dist (s • x) (t • x) ≤ k * relRadius x (actionOrbit S x) := by
      intro s t hst
      rcases leftIdealPreorder_le_iff.mp hst with rfl | ⟨a, rfl⟩
      · rw [dist_self]; exact mul_nonneg hk hrnn
      · have hmem : (a * s) • x ∈ actionOrbit S (s • x) := by
          rw [mul_smul]; exact smul_mem_actionOrbit a (s • x)
        have hbd_s : Bornology.IsBounded (actionOrbit S (s • x)) :=
          hbdd.subset (actionOrbit_smul_subset s x)
        have h1 := dist_le_relRadius_of_isBounded hbd_s (x := s • x) hmem
        have h2 := hAct.relRadius_le_of_isBounded hk s x hbdd
        exact h1.trans h2
    intro s t
    rcases htot s t with hst | hts
    · exact (h_le hst).trans (mul_le_mul_of_nonneg_right (le_max_left k 1) hrnn)
    · rw [dist_comm]
      exact (h_le hts).trans (mul_le_mul_of_nonneg_right (le_max_left k 1) hrnn)
  rcases mem_actionOrbit_iff.mp hy with rfl | ⟨s, rfl⟩ <;>
    rcases mem_actionOrbit_iff.mp hz with rfl | ⟨t, rfl⟩
  · rw [dist_self]; exact mul_nonneg hknn hrnn
  · exact h_pt t
  · rw [dist_comm]; exact h_pt s
  · exact h_pair s t

private lemma isStrongOrbitLipschitzAction_max_zero {S X : Type*} [Semigroup S]
    [PseudoMetricSpace X] [SemigroupAction S X] {k : ℝ}
    (hAct : IsStrongOrbitLipschitzAction S X k) :
    IsStrongOrbitLipschitzAction S X (max k 0) := by
  intro s x y
  rcases le_total k 0 with hk0 | hk0
  · rw [max_eq_right hk0, ENNReal.ofReal_zero]
    simpa [ENNReal.ofReal_of_nonpos hk0] using hAct s x y
  · rw [max_eq_left hk0]
    exact hAct s x y

private lemma dist_smul_le_of_mem_iInter_admissibleHull {X S : Type*} [MetricSpace X]
    [Semigroup S] [SemigroupAction S X] {k : ℝ} (hk : 0 ≤ k)
    (hAct : IsStrongOrbitLipschitzAction S X k) {x w : X}
    (hxbdd : Bornology.IsBounded (actionOrbit S x))
    (hw_inter : w ∈ ⋂ r : S, admissibleHull (actionOrbit S (r • x))) (s t : S) :
    dist w (s • w) ≤ k * relRadius w (actionOrbit S (t • x)) := by
  have h1 : edist w (s • w) ≤ ⨅ r : S, relativeRadius (s • w) (actionOrbit S (r • x)) :=
    edist_le_iInf_relativeRadius_of_mem_iInter_admissibleHull
      (fun r ↦ actionOrbit S (r • x)) hw_inter
  have h2 : (⨅ r : S, relativeRadius (s • w) (actionOrbit S (r • x))) ≤
      relativeRadius (s • w) (actionOrbit S ((s * t) • x)) :=
    iInf_le (fun r : S ↦ relativeRadius (s • w) (actionOrbit S (r • x))) (s * t)
  have h3 : relativeRadius (s • w) (actionOrbit S ((s * t) • x)) ≤
      ENNReal.ofReal k * relativeRadius w (actionOrbit S (t • x)) := by
    rw [mul_smul]; exact hAct s w (t • x)
  have hbd_t : Bornology.IsBounded (actionOrbit S (t • x)) :=
    hxbdd.subset (actionOrbit_smul_subset t x)
  have hfin := relativeRadius_ne_top_of_isBounded hbd_t w
  have he : edist w (s • w) ≤
      ENNReal.ofReal (k * relRadius w (actionOrbit S (t • x))) := by
    refine (h1.trans (h2.trans h3)).trans_eq ?_
    rw [relRadius_def]
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_mul hk]
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk relRadius_nonneg) he

private lemma commonFixedPt_of_isStrongOrbitLipschitzAction_aux
    {X S : Type*} [MetricSpace X] [CompleteSpace X] [Semigroup S] [SemigroupAction S X]
    (hUN : IsMetricUniformNormal X)
    (htot : ∀ s t : S,
      @LE.le S (leftIdealPreorder S).toLE s t ∨ @LE.le S (leftIdealPreorder S).toLE t s)
    (hPS : ∀ (x z : S → X), Bornology.IsBounded (Set.range x) →
      Bornology.IsBounded (Set.range z) →
      (∀ s : S, z s ∈ admissibleHull (x '' @Set.Ici S (leftIdealPreorder S) s)) →
      ∃ w ∈ ⋂ s : S, admissibleHull (z '' @Set.Ici S (leftIdealPreorder S) s),
        Filter.limsup (fun s ↦ dist w (x s)) (@Filter.atTop S (leftIdealPreorder S)) ≤
          Filter.limsup (fun t ↦
            Filter.limsup (fun s ↦ dist (z t) (x s))
              (@Filter.atTop S (leftIdealPreorder S)))
            (@Filter.atTop S (leftIdealPreorder S)))
    {k : ℝ} (hAct : IsStrongOrbitLipschitzAction S X k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal (metricNormalCoeff X)) ^ (-1 / 2 : ℝ))
    (hbdd : ∃ x₀ : X, Bornology.IsBounded (actionOrbit S x₀)) :
    ∃ z : X, IsCommonFixedPt S z := by
  obtain ⟨x₀, hx₀⟩ := hbdd
  by_cases hS : IsEmpty S
  · exact ⟨x₀, fun s ↦ isEmptyElim s⟩
  have hSne : Nonempty S := not_isEmpty_iff.mp hS
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact ⟨x₀, fun s ↦ Subsingleton.elim _ _⟩
  let _ : Preorder S := leftIdealPreorder S
  have hdir : IsDirectedOrder S := leftIdealPreorder_isDirectedOrder_of_isTotal htot
  have hN0 : 0 < metricNormalCoeff X := lt_of_lt_of_le (by norm_num) (half_le_metricNormalCoeff X)
  have hN1 : metricNormalCoeff X < 1 := hUN
  let k₀ : ℝ := max k 0
  have hk₀0 : 0 ≤ k₀ := le_max_right k 0
  have hk_lt : ENNReal.ofReal k₀ < (ENNReal.ofReal (metricNormalCoeff X)) ^ (-1 / 2 : ℝ) := by
    rcases le_total k 0 with hkneg | hkpos
    · simp only [k₀, max_eq_right hkneg, ENNReal.ofReal_zero]
      rw [ENNReal.ofReal_rpow_of_pos hN0]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN0 _)
    · simpa [k₀, max_eq_left hkpos] using hk
  have hAct₀ : IsStrongOrbitLipschitzAction S X k₀ := isStrongOrbitLipschitzAction_max_zero hAct
  obtain ⟨c, hcN, hc1, hck⟩ := choose_c_of_lt_rpow_neg_half hN0 hN1 hk₀0 hk_lt
  let k₁ : ℝ := max k₀ 1
  have hk₁0 : 0 < k₁ := lt_of_lt_of_le zero_lt_one (le_max_right k₀ 1)
  have hc0 : 0 < c := lt_trans hN0 hcN
  have hstep : ∀ x : X, Bornology.IsBounded (actionOrbit S x) →
      ∃ w : X, (w ∈ ⋂ s : S, admissibleHull (actionOrbit S (s • x))) ∧
        (⨅ s : S, relRadius w (actionOrbit S (s • x))) ≤ c * Metric.diam (actionOrbit S x) ∧
        Bornology.IsBounded (actionOrbit S w) := by
    intro x hxbdd
    have hnet_bd : Bornology.IsBounded (Set.range fun s : S ↦ s • x) :=
      hxbdd.subset (by rintro _ ⟨s, rfl⟩; exact smul_mem_actionOrbit s x)
    have hzs_ex : ∀ s : S, ∃ z : X, z ∈ admissibleHull (actionOrbit S (s • x)) ∧
        relRadius z (actionOrbit S (s • x)) ≤ c * Metric.diam (actionOrbit S x) := by
      intro s
      let C : Set X := actionOrbit S (s • x)
      let A : Set X := admissibleHull C
      have hCne : C.Nonempty := actionOrbit_nonempty S (s • x)
      have hCbd : Bornology.IsBounded C := hxbdd.subset (actionOrbit_smul_subset s x)
      have hAdm : IsAdmissible A := isAdmissible_admissibleHull hCne hCbd
      have hAbd : Bornology.IsBounded A := isBounded_of_isAdmissible hAdm
      have hdiam_eq : Metric.diam A = Metric.diam C := diam_admissibleHull C
      have hdiam_le : Metric.diam C ≤ Metric.diam (actionOrbit S x) :=
        Metric.diam_mono (actionOrbit_smul_subset s x) hxbdd
      rcases eq_or_lt_of_le (Metric.diam_nonneg (s := A)) with hdiam0 | hdiam_pos
      · refine ⟨s • x, subset_admissibleHull C (mem_actionOrbit_self S (s • x)), ?_⟩
        have hrel0 : relRadius (s • x) C ≤ 0 := by
          refine (relRadius_le_iff_of_isBounded hCbd le_rfl).mpr fun y hy ↦ ?_
          exact (Metric.dist_le_diam_of_mem hAbd
            (subset_admissibleHull C (mem_actionOrbit_self S (s • x)))
            (subset_admissibleHull C hy)).trans hdiam0.symm.le
        exact hrel0.trans (mul_nonneg hc0.le Metric.diam_nonneg)
      · have hcheb_lt : chebRadius A < c * Metric.diam A :=
          lt_of_le_of_lt (chebRadius_le_metricNormalCoeff_mul_diam hAdm)
            (mul_lt_mul_of_pos_right hcN hdiam_pos)
        have hcheb_enn : chebyshevRadius A < ENNReal.ofReal (c * Metric.diam A) := by
          rw [← ENNReal.ofReal_toReal (chebyshevRadius_lt_top_of_nonempty_of_isBounded
            hAdm.nonempty hAbd).ne, ← chebRadius_def]
          exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc0 hdiam_pos)).mpr hcheb_lt
        have hex : ∃ z ∈ A, relativeRadius z A < ENNReal.ofReal (c * Metric.diam A) := by
          by_contra hno; push Not at hno
          exact not_lt_of_ge (le_chebyshevRadius_iff.mpr hno) hcheb_enn
        obtain ⟨z, hzA, hzrel⟩ := hex
        refine ⟨z, hzA, ?_⟩
        have hrel_le : relRadius z C ≤ c * Metric.diam A := by
          rw [relRadius_def, ← relativeRadius_admissibleHull z C]
          exact ENNReal.toReal_le_of_le_ofReal (mul_pos hc0 hdiam_pos).le hzrel.le
        exact hrel_le.trans (by rw [hdiam_eq]; exact mul_le_mul_of_nonneg_left hdiam_le hc0.le)
    choose z hzmem hzrel using hzs_ex
    have hz_bd : Bornology.IsBounded (Set.range z) := by
      refine ((isBounded_admissibleHull_iff (actionOrbit S x)).mpr hxbdd).subset ?_
      rintro _ ⟨s, rfl⟩
      exact admissibleHull_mono (actionOrbit_smul_subset s x) (hzmem s)
    have him_orb : ∀ s : S,
        (fun u : S ↦ u • x) '' Set.Ici s = actionOrbit S (s • x) := fun s ↦ by
      ext y; simp only [Set.mem_image, Set.mem_Ici]
      exact (mem_actionOrbit_smul_iff_le s x y).symm
    have hzx : ∀ s : S, z s ∈ admissibleHull ((fun u : S ↦ u • x) '' Set.Ici s) := fun s ↦ by
      rw [him_orb s]; exact hzmem s
    obtain ⟨w, hwmem, hwlim⟩ := hPS (fun u : S ↦ u • x) z hnet_bd hz_bd hzx
    have hw_inter : w ∈ ⋂ s : S, admissibleHull (actionOrbit S (s • x)) := by
      refine Set.mem_iInter.mpr fun s ↦ ?_
      have hsub : z '' Set.Ici s ⊆ admissibleHull (actionOrbit S (s • x)) := by
        rintro _ ⟨t, ht, rfl⟩
        exact admissibleHull_mono (actionOrbit_mono ht x) (hzmem t)
      have hmono := admissibleHull_mono hsub
      rw [admissibleHull_admissibleHull] at hmono
      exact hmono (Set.mem_iInter.mp hwmem s)
    have hw_inf : (⨅ s : S, relRadius w (actionOrbit S (s • x))) ≤
        c * Metric.diam (actionOrbit S x) := by
      have hlhs : Filter.limsup (fun s : S ↦ dist w (s • x)) Filter.atTop =
          ⨅ s : S, relRadius w (actionOrbit S (s • x)) := by
        rw [limsup_dist_eq_ciInf_relRadius hnet_bd w]
        exact iInf_congr fun s ↦ by rw [him_orb s]
      have hrhs_pt : ∀ t : S, Filter.limsup (fun s : S ↦ dist (z t) (s • x)) Filter.atTop ≤
          c * Metric.diam (actionOrbit S x) := fun t ↦ by
        rw [limsup_dist_eq_ciInf_relRadius hnet_bd (z t)]
        have hbdd_inf : BddBelow
            (Set.range fun s : S ↦ relRadius (z t) ((fun u ↦ u • x) '' Set.Ici s)) :=
          ⟨0, by rintro _ ⟨s, rfl⟩; exact relRadius_nonneg⟩
        have hle := ciInf_le hbdd_inf t
        rw [him_orb t] at hle
        exact hle.trans (hzrel t)
      have hcob : Filter.atTop.IsCoboundedUnder (· ≤ ·)
          (fun t : S ↦ Filter.limsup (fun s : S ↦ dist (z t) (s • x)) Filter.atTop) := by
        refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun t ↦ ?_
        rw [limsup_dist_eq_ciInf_relRadius hnet_bd (z t)]
        exact le_ciInf fun s ↦ relRadius_nonneg
      have hrhs :
          Filter.limsup (fun t : S ↦ Filter.limsup (fun s : S ↦ dist (z t) (s • x)) Filter.atTop)
            Filter.atTop ≤ c * Metric.diam (actionOrbit S x) :=
        Filter.limsup_le_of_le hcob (Filter.Eventually.of_forall hrhs_pt)
      rw [← hlhs]
      exact hwlim.trans hrhs
    have hw_bdd : Bornology.IsBounded (actionOrbit S w) := by
      obtain ⟨t₀⟩ := hSne
      let R : ℝ := k₀ * relRadius w (actionOrbit S (t₀ • x))
      refine (Metric.isBounded_iff_subset_closedBall w).mpr ⟨max R 0, fun y hy ↦ ?_⟩
      rcases mem_actionOrbit_iff.mp hy with rfl | ⟨s, rfl⟩
      · exact Metric.mem_closedBall'.mpr (by simp)
      · exact Metric.mem_closedBall'.mpr
          ((dist_smul_le_of_mem_iInter_admissibleHull hk₀0 hAct₀ hxbdd hw_inter s t₀).trans
            (le_max_left R 0))
    exact ⟨w, hw_inter, hw_inf, hw_bdd⟩
  let StepCarrier := {x : X // Bornology.IsBounded (actionOrbit S x)}
  let stepFn : StepCarrier → StepCarrier := fun x ↦
    ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.2.2⟩
  let seq : ℕ → StepCarrier := Nat.rec ⟨x₀, hx₀⟩ fun _ acc ↦ stepFn acc
  have hseq_inter : ∀ j : ℕ,
      (seq (j + 1)).1 ∈ ⋂ s : S, admissibleHull (actionOrbit S (s • (seq j).1)) := fun j ↦
    (hstep (seq j).1 (seq j).2).choose_spec.1
  have hseq_inf : ∀ j : ℕ,
      (⨅ s : S, relRadius (seq (j + 1)).1 (actionOrbit S (s • (seq j).1))) ≤
        c * Metric.diam (actionOrbit S (seq j).1) := fun j ↦
    (hstep (seq j).1 (seq j).2).choose_spec.2.1
  let D : ℕ → ℝ := fun j ↦ ⨅ s : S, relRadius (seq (j + 1)).1 (actionOrbit S (s • (seq j).1))
  have hD_nn : ∀ j : ℕ, 0 ≤ D j := fun j ↦ le_ciInf fun s ↦ relRadius_nonneg
  have hrel_le_D : ∀ j : ℕ,
      relRadius (seq (j + 1)).1 (actionOrbit S (seq (j + 1)).1) ≤ k₁ * D j := fun j ↦ by
    refine (relRadius_le_iff_of_isBounded (seq (j + 1)).2
      (mul_nonneg hk₁0.le (hD_nn j))).mpr fun y hy ↦ ?_
    rcases mem_actionOrbit_iff.mp hy with rfl | ⟨s, rfl⟩
    · rw [dist_self]; exact mul_nonneg hk₁0.le (hD_nn j)
    · have hdiv : dist (seq (j + 1)).1 (s • (seq (j + 1)).1) / k₁ ≤ D j := by
        refine le_ciInf fun t ↦ (div_le_iff₀' hk₁0).mpr ?_
        have hdt := dist_smul_le_of_mem_iInter_admissibleHull hk₀0 hAct₀ (seq j).2
          (hseq_inter j) s t
        exact hdt.trans (mul_le_mul_of_nonneg_right (le_max_left k₀ 1) relRadius_nonneg)
      exact (div_le_iff₀' hk₁0).mp hdiv
  let r : ℝ := c * k₁ ^ 2
  have hr0 : 0 ≤ r := mul_nonneg hc0.le (sq_nonneg k₁)
  have hr1 : r < 1 := hck
  have hD_step : ∀ j : ℕ, D (j + 1) ≤ r * D j := fun j ↦ by
    have h1 : D (j + 1) ≤ c * Metric.diam (actionOrbit S (seq (j + 1)).1) := hseq_inf (j + 1)
    have h2 : Metric.diam (actionOrbit S (seq (j + 1)).1) ≤
        k₁ * relRadius (seq (j + 1)).1 (actionOrbit S (seq (j + 1)).1) :=
      actionOrbit_diam_le_of_isTotal htot hk₀0 hAct₀ (seq (j + 1)).2
    have h3 : relRadius (seq (j + 1)).1 (actionOrbit S (seq (j + 1)).1) ≤ k₁ * D j :=
      hrel_le_D j
    calc D (j + 1) ≤ c * Metric.diam (actionOrbit S (seq (j + 1)).1) := h1
      _ ≤ c * (k₁ * relRadius (seq (j + 1)).1 (actionOrbit S (seq (j + 1)).1)) :=
          mul_le_mul_of_nonneg_left h2 hc0.le
      _ ≤ c * (k₁ * (k₁ * D j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hk₁0.le) hc0.le
      _ = r * D j := by dsimp [r]; ring
  have hD_pow : ∀ m : ℕ, D m ≤ D 0 * r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc D (m + 1) ≤ r * D m := hD_step m
        _ ≤ r * (D 0 * r ^ m) := mul_le_mul_of_nonneg_left ih hr0
        _ = D 0 * r ^ (m + 1) := by rw [pow_succ]; ring
  have hstep_dist : ∀ j : ℕ,
      dist (seq j).1 (seq (j + 1)).1 ≤ relRadius (seq j).1 (actionOrbit S (seq j).1) := fun j ↦ by
    obtain ⟨s₀⟩ := hSne
    have hbd_s₀ : Bornology.IsBounded (actionOrbit S (s₀ • (seq j).1)) :=
      (seq j).2.subset (actionOrbit_smul_subset s₀ (seq j).1)
    have hmem : (seq (j + 1)).1 ∈ admissibleHull (actionOrbit S (s₀ • (seq j).1)) :=
      Set.mem_iInter.mp (hseq_inter j) s₀
    exact (dist_le_relRadius_of_mem_admissibleHull hbd_s₀ hmem).trans
      (relRadius_mono (seq j).1 (actionOrbit_smul_subset s₀ (seq j).1) (seq j).2)
  have hcauchy : CauchySeq (fun m : ℕ ↦ (seq (m + 1)).1) := by
    refine cauchySeq_of_le_geometric r (k₁ * D 0) hr1 fun m ↦ ?_
    calc dist (seq (m + 1)).1 (seq (m + 2)).1
        ≤ relRadius (seq (m + 1)).1 (actionOrbit S (seq (m + 1)).1) := hstep_dist (m + 1)
      _ ≤ k₁ * D m := hrel_le_D m
      _ ≤ k₁ * (D 0 * r ^ m) := mul_le_mul_of_nonneg_left (hD_pow m) hk₁0.le
      _ = k₁ * D 0 * r ^ m := by ring
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpow_lim : Filter.Tendsto (fun m : ℕ ↦ k₁ * (D 0 * r ^ m)) Filter.atTop (𝓝 0) := by
    have hpow0 : Filter.Tendsto (fun m : ℕ ↦ r ^ m) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa only [mul_zero] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow0))
  have hrel_lim : Filter.Tendsto
      (fun m : ℕ ↦ relRadius (seq (m + 1)).1 (actionOrbit S (seq (m + 1)).1))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun m ↦ relRadius_nonneg) (fun m ↦ ?_)
    exact (hrel_le_D m).trans (mul_le_mul_of_nonneg_left (hD_pow m) hk₁0.le)
  have hw_dist_lim : Filter.Tendsto (fun m : ℕ ↦ dist w (seq (m + 1)).1) Filter.atTop (𝓝 0) := by
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hw_lim
  have hw_rel_lim : Filter.Tendsto
      (fun m : ℕ ↦ relRadius w (actionOrbit S (seq (m + 1)).1)) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hw_dist_lim.add hrel_lim) (fun _ ↦ relRadius_nonneg) fun m ↦ ?_
    exact relRadius_triangle (seq (m + 1)).2 w (seq (m + 1)).1
  refine ⟨w, fun s ↦ ?_⟩
  have hbound : ∀ m : ℕ, dist w (s • w) ≤
      dist w (seq (m + 1)).1 + relRadius (seq (m + 1)).1 (actionOrbit S (seq (m + 1)).1) +
        k₀ * relRadius w (actionOrbit S (seq (m + 1)).1) := fun m ↦ by
    have hmid : dist (seq (m + 1)).1 (s • (seq (m + 1)).1) ≤
        relRadius (seq (m + 1)).1 (actionOrbit S (seq (m + 1)).1) :=
      dist_le_relRadius_of_isBounded (seq (m + 1)).2
        (x := (seq (m + 1)).1) (smul_mem_actionOrbit s (seq (m + 1)).1)
    have hright : dist (s • (seq (m + 1)).1) (s • w) ≤
        k₀ * relRadius w (actionOrbit S (seq (m + 1)).1) := by
      rw [dist_comm]
      have hbd_s : Bornology.IsBounded (actionOrbit S (s • (seq (m + 1)).1)) :=
        (seq (m + 1)).2.subset (actionOrbit_smul_subset s (seq (m + 1)).1)
      have h1 := dist_le_relRadius_of_isBounded hbd_s (x := s • w)
        (mem_actionOrbit_self S (s • (seq (m + 1)).1))
      have h2 := hAct₀.relRadius_le_of_isBounded hk₀0 s w (seq (m + 1)).2
      exact h1.trans h2
    calc dist w (s • w) ≤ dist w (seq (m + 1)).1 + dist (seq (m + 1)).1 (s • w) :=
          dist_triangle _ _ _
      _ ≤ dist w (seq (m + 1)).1 +
            (dist (seq (m + 1)).1 (s • (seq (m + 1)).1) + dist (s • (seq (m + 1)).1) (s • w)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ ≤ dist w (seq (m + 1)).1 +
            (relRadius (seq (m + 1)).1 (actionOrbit S (seq (m + 1)).1) +
              k₀ * relRadius w (actionOrbit S (seq (m + 1)).1)) :=
          add_le_add le_rfl (add_le_add hmid hright)
      _ = _ := by ring
  have hrhs_lim : Filter.Tendsto (fun m : ℕ ↦
      dist w (seq (m + 1)).1 + relRadius (seq (m + 1)).1 (actionOrbit S (seq (m + 1)).1) +
        k₀ * relRadius w (actionOrbit S (seq (m + 1)).1)) Filter.atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (hw_dist_lim.add hrel_lim).add (tendsto_const_nhds.mul hw_rel_lim)
  have hle0 : dist w (s • w) ≤ 0 := ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall hbound)
  exact (eq_of_dist_eq_zero (le_antisymm hle0 dist_nonneg)).symm

/-- Common fixed-point theorem for strong-orbit `k`-Lipschitzian actions of totally preordered
semigroups on complete metric spaces with uniform metric normal structure and net property (P),
assuming `k < \tilde{N}(X)^{-1/2}` and at least one bounded orbit. -/
theorem commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP.{v, u}
    {X : Type u} [MetricSpace X] [CompleteSpace X] {S : Type v} [Semigroup S]
    [SemigroupAction S X] (hUN : IsMetricUniformNormal X) (hP : HasNetPropertyP.{v, u} X)
    (htot : ∀ s t : S,
      @LE.le S (leftIdealPreorder S).toLE s t ∨ @LE.le S (leftIdealPreorder S).toLE t s)
    {k : ℝ} (hAct : IsStrongOrbitLipschitzAction S X k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal (metricNormalCoeff X)) ^ (-1 / 2 : ℝ))
    (hbdd : ∃ x₀ : X, Bornology.IsBounded (actionOrbit S x₀)) :
    ∃ z : X, IsCommonFixedPt S z := by
  let _ : Preorder S := leftIdealPreorder S
  have hdir : IsDirectedOrder S := leftIdealPreorder_isDirectedOrder_of_isTotal htot
  by_cases hS : IsEmpty S
  · obtain ⟨x₀, _⟩ := hbdd; exact ⟨x₀, fun s ↦ isEmptyElim s⟩
  have hSne : Nonempty S := not_isEmpty_iff.mp hS
  exact commonFixedPt_of_isStrongOrbitLipschitzAction_aux hUN htot
    (fun x z hx hz hzx ↦ hP x z hx hz hzx) hAct hk hbdd

/-- Repaired common fixed-point corollary for orbit `k`-Lipschitzian actions of semigroups
satisfying `S * s ⊆ s * S` with total left-ideal preorder, under the explicit hypothesis that at
least one orbit is bounded. Completeness of `X` is deduced from `HasNetPropertyP`. -/
theorem commonFixedPt_of_isOrbitLipschitzAction_of_mul_subset.{v, u}
    {X : Type u} [MetricSpace X] {S : Type v} [Semigroup S] [SemigroupAction S X]
    (hUN : IsMetricUniformNormal X) (hP : HasNetPropertyP.{v, u} X)
    (hmul : ∀ s p : S, ∃ q : S, p * s = s * q)
    (htot : ∀ s t : S,
      @LE.le S (leftIdealPreorder S).toLE s t ∨ @LE.le S (leftIdealPreorder S).toLE t s)
    {k : ℝ} (hAct : IsOrbitLipschitzAction S X k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal (metricNormalCoeff X)) ^ (-1 / 2 : ℝ))
    (hbdd : ∃ x₀ : X, Bornology.IsBounded (actionOrbit S x₀)) :
    ∃ z : X, IsCommonFixedPt S z := by
  have hcomp : CompleteSpace X := completeSpace_of_hasNetPropertyP hP
  exact commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP hUN hP htot
    (hAct.isStrongOrbitLipschitzAction_of_mul_subset hmul) hk hbdd

private lemma hasSeqPropertyP_pnat {X : Type*} [PseudoMetricSpace X] (hP : HasSeqPropertyP X)
    (x z : Multiplicative ℕ+ → X) (hx : Bornology.IsBounded (Set.range x))
    (hz : Bornology.IsBounded (Set.range z))
    (hzx : ∀ s : Multiplicative ℕ+,
      z s ∈ admissibleHull (x '' @Set.Ici (Multiplicative ℕ+)
        (leftIdealPreorder (Multiplicative ℕ+)) s)) :
    ∃ w ∈ ⋂ s : Multiplicative ℕ+, admissibleHull (z '' @Set.Ici (Multiplicative ℕ+)
        (leftIdealPreorder (Multiplicative ℕ+)) s),
      Filter.limsup (fun s ↦ dist w (x s))
        (@Filter.atTop (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+))) ≤
        Filter.limsup (fun t ↦
          Filter.limsup (fun s ↦ dist (z t) (x s))
            (@Filter.atTop (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+))))
          (@Filter.atTop (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+))) := by
  let pP : Preorder (Multiplicative ℕ+) := leftIdealPreorder (Multiplicative ℕ+)
  let φ : ℕ → Multiplicative ℕ+ := fun n ↦ Multiplicative.ofAdd ⟨n + 1, Nat.succ_pos n⟩
  let ψ : Multiplicative ℕ+ → ℕ := fun s ↦ (s.toAdd : ℕ) - 1
  have hφψ : ∀ s : Multiplicative ℕ+, φ (ψ s) = s := fun s ↦ by
    apply Multiplicative.ext; apply Subtype.ext
    change ((s.toAdd : ℕ) - 1) + 1 = (s.toAdd : ℕ)
    exact Nat.sub_add_cancel s.toAdd.pos
  have hle_iff : ∀ (n m : ℕ), @LE.le _ pP.toLE (φ n) (φ m) ↔ n ≤ m := fun n m ↦ by
    rw [show @LE.le _ pP.toLE (φ n) (φ m) ↔
      @LE.le _ (leftIdealPreorder (Multiplicative ℕ+)).toLE (φ n) (φ m) from Iff.rfl]
    rw [leftIdealPreorder_pnat_le_iff]
    change (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) ≤ ⟨m + 1, Nat.succ_pos m⟩ ↔ n ≤ m
    simp
  have him_eq : ∀ (u : Multiplicative ℕ+ → X) (n : ℕ),
      (u ∘ φ) '' Set.Ici n = u '' @Set.Ici _ pP (φ n) := fun u n ↦ by
    ext y
    simp only [Set.mem_image, Function.comp_apply, Set.mem_Ici]
    refine ⟨fun ⟨m, hm, hmy⟩ ↦ ⟨φ m, (hle_iff n m).mpr hm, hmy⟩, fun ⟨s, hs, hsy⟩ ↦ ?_⟩
    refine ⟨ψ s, (hle_iff n (ψ s)).mp ?_, by rwa [hφψ s]⟩
    rwa [hφψ s]
  have hx' : Bornology.IsBounded (Set.range (x ∘ φ)) :=
    hx.subset (Set.range_comp_subset_range φ x)
  have hz' : Bornology.IsBounded (Set.range (z ∘ φ)) :=
    hz.subset (Set.range_comp_subset_range φ z)
  have hzx' : ∀ n : ℕ, (z ∘ φ) n ∈ admissibleHull ((x ∘ φ) '' Set.Ici n) := fun n ↦ by
    rw [him_eq x n]; exact hzx (φ n)
  obtain ⟨w, hw, hlim⟩ := hP (x ∘ φ) (z ∘ φ) hx' hz' hzx'
  have hmap : Filter.map φ Filter.atTop = @Filter.atTop _ pP := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun b ↦ Filter.le_principal_iff.mpr ?_
      refine Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨ψ b, fun n hn ↦ ?_⟩)
      change @LE.le _ pP.toLE b (φ n)
      rw [← hφψ b, hle_iff]; exact hn
    · intro s hs
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
      obtain ⟨n, hn⟩ := hs
      refine Filter.mem_iInf_of_mem (φ n) (Filter.mem_principal.mpr fun b hb ↦ ?_)
      have hmem : φ (ψ b) ∈ s := hn (ψ b) ((hle_iff n (ψ b)).mp (by rwa [hφψ b]))
      rwa [hφψ b] at hmem
  have hlim1 : Filter.limsup (fun s ↦ dist w (x s)) (@Filter.atTop _ pP) =
      Filter.limsup (fun n ↦ dist w ((x ∘ φ) n)) Filter.atTop := by
    rw [show (fun n ↦ dist w ((x ∘ φ) n)) = (fun s ↦ dist w (x s)) ∘ φ from rfl,
      Filter.limsup_comp, hmap]
  have hlim2_in : ∀ t : Multiplicative ℕ+,
      Filter.limsup (fun s ↦ dist (z t) (x s)) (@Filter.atTop _ pP) =
        Filter.limsup (fun n ↦ dist (z t) ((x ∘ φ) n)) Filter.atTop := fun t ↦ by
    rw [show (fun n ↦ dist (z t) ((x ∘ φ) n)) = (fun s ↦ dist (z t) (x s)) ∘ φ from rfl,
      Filter.limsup_comp, hmap]
  have hlim2 :
      Filter.limsup (fun t ↦ Filter.limsup (fun s ↦ dist (z t) (x s)) (@Filter.atTop _ pP))
        (@Filter.atTop _ pP) =
      Filter.limsup (fun m ↦ Filter.limsup (fun n ↦ dist ((z ∘ φ) m) ((x ∘ φ) n))
        Filter.atTop) Filter.atTop := by
    simp_rw [hlim2_in]
    rw [show (fun m ↦ Filter.limsup (fun n ↦ dist ((z ∘ φ) m) ((x ∘ φ) n)) Filter.atTop) =
        (fun t ↦ Filter.limsup (fun n ↦ dist (z t) ((x ∘ φ) n)) Filter.atTop) ∘ φ from rfl,
      Filter.limsup_comp, hmap]
  refine ⟨w, Set.mem_iInter.mpr fun s ↦ ?_, hlim1.symm ▸ hlim2.symm ▸ hlim⟩
  have heq_s : z '' @Set.Ici _ pP s = (z ∘ φ) '' Set.Ici (ψ s) := by
    rw [him_eq z (ψ s), hφψ s]
  rw [heq_s]
  exact Set.mem_iInter.mp hw (ψ s)

/-- Repaired single-map fixed-point corollary for orbit uniformly `k`-Lipschitzian maps on
metric spaces with uniform metric normal structure and sequential property (P), assuming
`k < \tilde{N}(X)^{-1/2}` and at least one bounded orbit. Completeness of `X` is deduced from
`HasSeqPropertyP`. -/
theorem fixedPt_of_isOrbitUniformlyLipschitz_of_hasSeqPropertyP
    {X : Type*} [MetricSpace X] (hUN : IsMetricUniformNormal X) (hP : HasSeqPropertyP X)
    {T : X → X} {k : ℝ} (hT : IsOrbitUniformlyLipschitz T k)
    (hk : ENNReal.ofReal k < (ENNReal.ofReal (metricNormalCoeff X)) ^ (-1 / 2 : ℝ))
    (hbdd : ∃ x₀ : X, Bornology.IsBounded (iterOrbit T x₀)) :
    ∃ z : X, Function.IsFixedPt T z := by
  have hcomp : CompleteSpace X := completeSpace_of_hasSeqPropertyP hP
  let _ : SemigroupAction (Multiplicative ℕ+) X := pnatAction T
  obtain ⟨x₀, hx₀⟩ := hbdd
  have hbdd' :
      ∃ x₀ : X, Bornology.IsBounded (@actionOrbit (Multiplicative ℕ+) X _ (pnatAction T) x₀) :=
    ⟨x₀, by rwa [← iterOrbit_eq_actionOrbit]⟩
  obtain ⟨z, hz⟩ := commonFixedPt_of_isStrongOrbitLipschitzAction_aux hUN
    leftIdealPreorder_isTotal_pnat (hasSeqPropertyP_pnat hP)
    hT.isStrongOrbitLipschitzAction_pnatAction hk hbdd'
  exact ⟨z, isCommonFixedPt_pnatAction_iff.mp hz⟩

private lemma half_rpow_neg_half_eq_sqrt_two :
    (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
  rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two, Real.sqrt_eq_rpow]
  norm_num

private lemma one_lt_half_rpow_neg_half :
    ENNReal.ofReal 1 < (ENNReal.ofReal (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  refine ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _) |>.mpr ?_
  rw [half_rpow_neg_half_eq_sqrt_two, Real.lt_sqrt (by norm_num)]
  norm_num

/-- Counterexample showing that the unguarded semigroup-action corollary (without a bounded-orbit
assumption) fails on `ℝ` for the `Multiplicative ℕ+` action of `x ↦ x + 1`. -/
theorem erratum_cor_orbitAction_unbounded_counterexample :
    let T : ℝ → ℝ := fun x ↦ x + 1
    let _ : SemigroupAction (Multiplicative ℕ+) ℝ := pnatAction T
    IsMetricUniformNormal ℝ ∧
    HasNetPropertyP.{0, 0} ℝ ∧
    (∀ s p : Multiplicative ℕ+, ∃ q : Multiplicative ℕ+, p * s = s * q) ∧
    (∀ s t : Multiplicative ℕ+,
      @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE s t ∨
        @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE t s) ∧
    IsOrbitLipschitzAction (Multiplicative ℕ+) ℝ 1 ∧
    ENNReal.ofReal 1 < (ENNReal.ofReal (metricNormalCoeff ℝ)) ^ (-1 / 2 : ℝ) ∧
    ¬ ∃ z : ℝ, IsCommonFixedPt (Multiplicative ℕ+) z := by
  let T : ℝ → ℝ := fun x ↦ x + 1
  let _ : SemigroupAction (Multiplicative ℕ+) ℝ := pnatAction T
  have hT_iter : ∀ (n : ℕ) (x : ℝ), T^[n] x = x + n := fun n x ↦ by
    induction n generalizing x with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; dsimp [T]; push_cast; ring
  have hLip : IsUniformlyLipschitz T 1 := by
    refine (isUniformlyLipschitz_iff_dist zero_le_one).mpr fun n _ x y ↦ ?_
    simp [hT_iter, Real.dist_eq]
  have hOrbitLip : IsOrbitLipschitzAction (Multiplicative ℕ+) ℝ 1 :=
    (isOrbitLipschitzAction_pnatAction_iff T 1).mpr hLip.isOrbitUniformlyLipschitz
  have hk_lt : ENNReal.ofReal 1 < (ENNReal.ofReal (metricNormalCoeff ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [metricNormalCoeff_real_eq_half]; exact one_lt_half_rpow_neg_half
  refine ⟨isHyperconvex_real.isMetricUniformNormal, hasNetPropertyP_real,
    fun s p ↦ ⟨p, mul_comm p s⟩, leftIdealPreorder_isTotal_pnat, hOrbitLip, hk_lt, ?_⟩
  rintro ⟨z, hz⟩
  have hfp := isCommonFixedPt_pnatAction_iff.mp hz
  change z + 1 = z at hfp
  linarith

/-- Counterexample showing that the unguarded single-map corollary (without a bounded-orbit
assumption) fails on `ℝ` for `T x = x + 1`. -/
theorem erratum_cor_singleMap_unbounded_counterexample :
    let T : ℝ → ℝ := fun x ↦ x + 1
    IsMetricUniformNormal ℝ ∧
    HasSeqPropertyP ℝ ∧
    IsOrbitUniformlyLipschitz T 1 ∧
    ENNReal.ofReal 1 < (ENNReal.ofReal (metricNormalCoeff ℝ)) ^ (-1 / 2 : ℝ) ∧
    ¬ ∃ z : ℝ, Function.IsFixedPt T z := by
  let T : ℝ → ℝ := fun x ↦ x + 1
  have hT_iter : ∀ (n : ℕ) (x : ℝ), T^[n] x = x + n := fun n x ↦ by
    induction n generalizing x with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; dsimp [T]; push_cast; ring
  have hLip : IsUniformlyLipschitz T 1 :=
    (isUniformlyLipschitz_iff_dist zero_le_one).mpr fun n _ x y ↦ by simp [hT_iter, Real.dist_eq]
  have hk_lt : ENNReal.ofReal 1 < (ENNReal.ofReal (metricNormalCoeff ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [metricNormalCoeff_real_eq_half]; exact one_lt_half_rpow_neg_half
  refine ⟨isHyperconvex_real.isMetricUniformNormal, hasSeqPropertyP_real,
    hLip.isOrbitUniformlyLipschitz, hk_lt, ?_⟩
  rintro ⟨z, hz⟩
  change z + 1 = z at hz
  linarith

/-- Counterexample showing that for a strong-orbit `k`-Lipschitzian action with `k < 1`,
the orbit diameter bound `\delta(o(x)) \le k D(x, o(x))` without `\max(k, 1)` fails: for
`T x = x / 2` and `k = 1 / 2` on `ℝ`, the orbit of `1` satisfies
`(1 / 2) * D(1, o(1)) < \delta(o(1))`. -/
theorem erratum_orbitDiam_lt_one_counterexample :
    let T : ℝ → ℝ := fun x ↦ x / 2
    let _ : SemigroupAction (Multiplicative ℕ+) ℝ := pnatAction T
    (∀ s t : Multiplicative ℕ+,
      @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE s t ∨
        @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE t s) ∧
    IsStrongOrbitLipschitzAction (Multiplicative ℕ+) ℝ (1 / 2) ∧
    Bornology.IsBounded (actionOrbit (Multiplicative ℕ+) (1 : ℝ)) ∧
    (1 / 2 : ℝ) * relRadius (1 : ℝ) (actionOrbit (Multiplicative ℕ+) (1 : ℝ)) <
      Metric.diam (actionOrbit (Multiplicative ℕ+) (1 : ℝ)) := by
  let T : ℝ → ℝ := fun x ↦ x / 2
  let _ : SemigroupAction (Multiplicative ℕ+) ℝ := pnatAction T
  have hT_iter : ∀ n : ℕ, T^[n] 1 = (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      dsimp [T]
      ring
  have hdist : ∀ y ∈ actionOrbit (Multiplicative ℕ+) (1 : ℝ), dist (1 : ℝ) y ≤ 1 := by
    intro y hy
    rw [← iterOrbit_eq_actionOrbit, mem_iterOrbit_iff] at hy
    obtain ⟨n, rfl⟩ := hy
    rw [hT_iter n, Real.dist_eq]
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have hbdd : Bornology.IsBounded (actionOrbit (Multiplicative ℕ+) (1 : ℝ)) :=
    (Metric.isBounded_iff_subset_closedBall (1 : ℝ)).mpr
      ⟨1, fun y hy ↦ Metric.mem_closedBall'.mpr (hdist y hy)⟩
  have hrel : relRadius (1 : ℝ) (actionOrbit (Multiplicative ℕ+) (1 : ℝ)) ≤ 1 :=
    (relRadius_le_iff_of_isBounded hbdd zero_le_one).mpr hdist
  have hmem1 : (1 : ℝ) ∈ actionOrbit (Multiplicative ℕ+) (1 : ℝ) :=
    mem_actionOrbit_self (Multiplicative ℕ+) (1 : ℝ)
  have hmem2 : T^[2] 1 ∈ actionOrbit (Multiplicative ℕ+) (1 : ℝ) := by
    rw [← iterOrbit_eq_actionOrbit]
    exact iterate_mem_iterOrbit T 2 1
  have hdiam_ge : (3 / 4 : ℝ) ≤ Metric.diam (actionOrbit (Multiplicative ℕ+) (1 : ℝ)) := by
    have hle := Metric.dist_le_diam_of_mem hbdd hmem1 hmem2
    rw [hT_iter 2, Real.dist_eq] at hle
    norm_num at hle
    exact hle
  refine ⟨leftIdealPreorder_isTotal_pnat,
    isOrbitUniformlyLipschitz_half.isStrongOrbitLipschitzAction_pnatAction, hbdd, ?_⟩
  linarith

/-- Non-degenerate joint-hypothesis witness for
`commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP` on `ℝ` with `T x = x / 2` and
`k = 1 / 2`. -/
theorem nonvacuous_commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP :
    let T : ℝ → ℝ := fun x ↦ x / 2
    let _ : SemigroupAction (Multiplicative ℕ+) ℝ := pnatAction T
    Nontrivial ℝ ∧
    IsMetricUniformNormal ℝ ∧
    HasNetPropertyP.{0, 0} ℝ ∧
    (∀ s t : Multiplicative ℕ+,
      @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE s t ∨
        @LE.le (Multiplicative ℕ+) (leftIdealPreorder (Multiplicative ℕ+)).toLE t s) ∧
    IsStrongOrbitLipschitzAction (Multiplicative ℕ+) ℝ (1 / 2) ∧
    ENNReal.ofReal (1 / 2 : ℝ) < (ENNReal.ofReal (metricNormalCoeff ℝ)) ^ (-1 / 2 : ℝ) ∧
    (∃ x₀ : ℝ, Bornology.IsBounded (actionOrbit (Multiplicative ℕ+) x₀)) ∧
    (∃ z : ℝ, IsCommonFixedPt (Multiplicative ℕ+) z) := by
  let T : ℝ → ℝ := fun x ↦ x / 2
  let _ : SemigroupAction (Multiplicative ℕ+) ℝ := pnatAction T
  have hUN : IsMetricUniformNormal ℝ := isHyperconvex_real.isMetricUniformNormal
  have hP : HasNetPropertyP.{0, 0} ℝ := hasNetPropertyP_real
  have hAct : IsStrongOrbitLipschitzAction (Multiplicative ℕ+) ℝ (1 / 2) :=
    isOrbitUniformlyLipschitz_half.isStrongOrbitLipschitzAction_pnatAction
  have hk : ENNReal.ofReal (1 / 2 : ℝ) < (ENNReal.ofReal (metricNormalCoeff ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [metricNormalCoeff_real_eq_half]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num)) one_lt_half_rpow_neg_half
  have hbdd : ∃ x₀ : ℝ, Bornology.IsBounded (actionOrbit (Multiplicative ℕ+) x₀) :=
    ⟨1, erratum_orbitDiam_lt_one_counterexample.2.2.1⟩
  exact ⟨inferInstance, hUN, hP, leftIdealPreorder_isTotal_pnat, hAct, hk, hbdd,
    commonFixedPt_of_isStrongOrbitLipschitzAction_of_hasNetPropertyP hUN hP
      leftIdealPreorder_isTotal_pnat hAct hk hbdd⟩

end MainTheorems

/-! ### Tail Subsemigroup Reduction (Remark L1036) -/

section TailSubsemigroup

/-- Remark L1036: if `w` is fixed by every element of `tailSubsemigroup S t`, then `w` is a
common fixed point for all of `S`. -/
theorem isCommonFixedPt_of_isCommonFixedPt_tailSubsemigroup {S X : Type*} [Semigroup S]
    [SemigroupAction S X] (t : S) {w : X} (hw : ∀ s ∈ tailSubsemigroup S t, s • w = w) :
    IsCommonFixedPt S w :=
  Metric.isCommonFixedPt_of_isCommonFixedPt_tailSubsemigroup t hw

/-- Remark L1036 (single-map case): if `w` is fixed by `T^[n]` for all `n ≥ n₀` (with `1 ≤ n₀`),
then `w` is a fixed point of `T`. -/
theorem isFixedPt_of_forall_ge_iterate_eq {X : Type*} {T : X → X} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {w : X} (hw : ∀ n : ℕ, n₀ ≤ n → T^[n] w = w) : Function.IsFixedPt T w :=
  Metric.isFixedPt_of_forall_ge_iterate_eq hn₀ hw

end TailSubsemigroup

end Papers.arxiv_2306_14303
