module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Papers.arxiv_2306_16295.TVMetricBaire

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Non-Estimability of the Absolute-Continuity Functional

Formalization of Theorem 3 (`thdensity`, Section 6 and Appendix B) of Cholaquidis, Moreno, and
Pateiro-López, *On standardness: estimation of the standardness constant and decidability aspects*
(`arXiv:2306.16295`, `arxiv_13_09_24.tex`):

- Total-variation continuity witnesses at Dirac point masses showing why the absolute-continuity
  indicator $\alpha(\nu) = \mathbf{1}\{\nu \ll \mu\}$ is actually continuous in total variation at
  $\delta_0$ (`Papers.arxiv_2306_16295.tvDist_eq_two_of_absolutelyContinuous_dirac`,
  `Papers.arxiv_2306_16295.continuousAt_absContFunctional_dirac`).
- Direct proof via nested dyadic Cantor subdivision, second-moment collision bounds, and weak
  sequential compactness that $\alpha(\nu)$ cannot be consistently estimated in probability or
  almost surely from i.i.d. observations in $\mathbb{R}^d$ ($d \ge 1$)
  (`Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_absContFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_absContFunctional`).

## Main declarations

- `Papers.arxiv_2306_16295.tvDist_eq_two_of_absolutelyContinuous_dirac`,
  `Papers.arxiv_2306_16295.continuousAt_absContFunctional_dirac`.
- `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_absContFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_absContFunctional`.

## Source correspondence

From `arxiv_13_09_24.tex` (Section 6, lines 576–578, and Appendix B,
lines 787–795):
- `thdensity`:
  `Papers.arxiv_2306_16295.not_isConsistentlyEstimableOn_absContFunctional`,
  `Papers.arxiv_2306_16295.not_isASConsistentlyEstimableOn_absContFunctional`.

## Formalization Notes

In the proof of `thdensity` (lines 790–795 of `arXiv:2306.16295v2`), Gaussian convolution
$\lambda_n * \nu$ does not converge to $\nu$ in total variation when $\nu$ has a singular
component: for $\nu = \delta_0$, $\|\lambda_n - \delta_0\|_{\mathrm{TV}} = 2$ for every
$\lambda_n \ll \mu$, so $\alpha$ is continuous at $\delta_0$ in total variation
(`Papers.arxiv_2306_16295.tvDist_eq_two_of_absolutelyContinuous_dirac`,
`Papers.arxiv_2306_16295.continuousAt_absContFunctional_dirac`). Non-estimability of $\alpha$
holds via nested dyadic Cantor-type refinement and weak sequential compactness.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Total-Variation Continuity Witnesses at Point Masses for $\alpha$ -/

section AbsContTVWitnesses

/-- In dimension $d \ge 1$, every Borel probability measure $\lambda$ on $\mathbb{R}^d$ that is
absolutely continuous with respect to Lebesgue measure lies at maximal total-variation distance $2$
from the point mass $\delta_0$. -/
theorem tvDist_eq_two_of_absolutelyContinuous_dirac {d : ℕ} [NeZero d]
    (lam : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hlam : (lam : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume) :
    tvDist (lam : Measure (EuclideanSpace ℝ (Fin d))) (Measure.dirac 0) = 2 := by
  have hvol0 : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [← Metric.closedBall_zero, volume_closedBall_euclidean 0 le_rfl, zero_pow (NeZero.ne d),
      zero_mul, ENNReal.ofReal_zero]
  have hlam0 : (lam : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := hlam hvol0
  rw [tvDist_comm, tvDist_dirac_left, measureReal_def, hlam0, ENNReal.toReal_zero, sub_zero,
    mul_one]

/-- In dimension $d \ge 1$, the absolute-continuity indicator $\alpha = \mathrm{absContFunctional}$
is continuous in total variation at the Dirac point mass $\delta_0$, vanishing identically on the
open total-variation ball of radius $2$ around $\delta_0$. -/
theorem continuousAt_absContFunctional_dirac (d : ℕ) [NeZero d] :
    ContinuousAt
      (fun μ : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
        absContFunctional d μ.toProbabilityMeasure)
      (TVProbabilityMeasure.ofProbabilityMeasure ⟨Measure.dirac 0, inferInstance⟩) := by
  let δ₀ : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    TVProbabilityMeasure.ofProbabilityMeasure ⟨Measure.dirac 0, inferInstance⟩
  have heq : (fun μ : TVProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
      absContFunctional d μ.toProbabilityMeasure) =ᶠ[𝓝 δ₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds δ₀ zero_lt_two] with μ hμ
    rw [Metric.mem_ball, TVProbabilityMeasure.dist_def] at hμ
    classical
    rw [absContFunctional_def]
    split_ifs with hac
    · exfalso
      have h2 := tvDist_eq_two_of_absolutelyContinuous_dirac μ.toProbabilityMeasure hac
      exact hμ.ne h2
    · rfl
  exact continuousAt_const.congr heq.symm

end AbsContTVWitnesses

/-! ### 2. Non-Estimability of the Absolute-Continuity Functional $\alpha$ -/

section AbsContNonEstimable

private def dyadicIcc (D : ℕ) (m : Fin (2 ^ D)) : Set ℝ :=
  Set.Icc ((m.1 : ℝ) / (2 : ℝ) ^ D) (((m.1 : ℝ) + 1) / (2 : ℝ) ^ D)

private def dyadicIoo (D : ℕ) (m : Fin (2 ^ D)) : Set ℝ :=
  Set.Ioo ((m.1 : ℝ) / (2 : ℝ) ^ D) (((m.1 : ℝ) + 1) / (2 : ℝ) ^ D)

private lemma dyadicIoo_subset_dyadicIcc (D : ℕ) (m : Fin (2 ^ D)) :
    dyadicIoo D m ⊆ dyadicIcc D m :=
  Set.Ioo_subset_Icc_self

private lemma dyadicIcc_subset_unitIcc (D : ℕ) (m : Fin (2 ^ D)) :
    dyadicIcc D m ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  have hpow : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hm1 : (m.1 : ℝ) + 1 ≤ (2 : ℝ) ^ D := by exact_mod_cast m.2
  exact ⟨le_trans (by positivity) ht.1, ht.2.trans ((div_le_one hpow).mpr hm1)⟩

private lemma disjoint_dyadicIoo_dyadicIcc {D : ℕ} {m₁ m₂ : Fin (2 ^ D)} (hne : m₁ ≠ m₂) :
    Disjoint (dyadicIoo D m₁) (dyadicIcc D m₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  have hpow : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hdiv : ((m₁.1 : ℝ) + 1) / (2 : ℝ) ^ D ≤ (m₂.1 : ℝ) / (2 : ℝ) ^ D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hpow.le
    linarith [ht₁.2, ht₂.1]
  · have hdiv : ((m₂.1 : ℝ) + 1) / (2 : ℝ) ^ D ≤ (m₁.1 : ℝ) / (2 : ℝ) ^ D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hpow.le
    linarith [ht₁.1, ht₂.2]

private lemma disjoint_dyadicIoo {D : ℕ} {m₁ m₂ : Fin (2 ^ D)} (hne : m₁ ≠ m₂) :
    Disjoint (dyadicIoo D m₁) (dyadicIoo D m₂) :=
  (disjoint_dyadicIoo_dyadicIcc hne).mono_right (dyadicIoo_subset_dyadicIcc D m₂)

private lemma volume_dyadicIoo (D : ℕ) (m : Fin (2 ^ D)) :
    volume (dyadicIoo D m) = ((2 : ℝ≥0∞) ^ D)⁻¹ := by
  rw [dyadicIoo, Real.volume_Ioo]
  have hdiff : ((m.1 : ℝ) + 1) / (2 : ℝ) ^ D - (m.1 : ℝ) / (2 : ℝ) ^ D = ((2 : ℝ) ^ D)⁻¹ := by ring
  rw [hdiff, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

private lemma volume_dyadicIcc (D : ℕ) (m : Fin (2 ^ D)) :
    volume (dyadicIcc D m) = ((2 : ℝ≥0∞) ^ D)⁻¹ := by
  rw [dyadicIcc, Real.volume_Icc]
  have hdiff : ((m.1 : ℝ) + 1) / (2 : ℝ) ^ D - (m.1 : ℝ) / (2 : ℝ) ^ D = ((2 : ℝ) ^ D)⁻¹ := by ring
  rw [hdiff, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

private def dyadicSet (D : ℕ) (A : Finset (Fin (2 ^ D))) : Set ℝ :=
  ⋃ m ∈ A, dyadicIcc D m

private lemma isClosed_dyadicSet (D : ℕ) (A : Finset (Fin (2 ^ D))) :
    IsClosed (dyadicSet D A) :=
  A.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc

private lemma dyadicSet_subset_unitIcc (D : ℕ) (A : Finset (Fin (2 ^ D))) :
    dyadicSet D A ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.iUnion₂_subset fun m _ ↦ dyadicIcc_subset_unitIcc D m

private lemma volume_dyadicSet (D : ℕ) (A : Finset (Fin (2 ^ D))) :
    volume (dyadicSet D A) = (A.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ D)⁻¹ := by
  refine le_antisymm ?_ ?_
  · calc volume (dyadicSet D A)
        ≤ ∑ m ∈ A, volume (dyadicIcc D m) := measure_biUnion_finset_le A (dyadicIcc D)
      _ = (A.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ D)⁻¹ := by simp [volume_dyadicIcc]
  · calc (A.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ D)⁻¹
        = ∑ m ∈ A, volume (dyadicIoo D m) := by simp [volume_dyadicIoo]
      _ = volume (⋃ m ∈ A, dyadicIoo D m) :=
          (measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_dyadicIoo hne)
            fun _ _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (dyadicSet D A) :=
          measure_mono (Set.iUnion₂_mono fun m _ ↦ dyadicIoo_subset_dyadicIcc D m)

private def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

private lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩ i; exact hy i⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous

private def cubeCyl (d : ℕ) [NeZero d] (F : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  unitCube d ∩ {x | x.ofLp 0 ∈ F}

private lemma cubeCyl_subset_unitCube (d : ℕ) [NeZero d] (F : Set ℝ) :
    cubeCyl d F ⊆ unitCube d :=
  Set.inter_subset_left

private lemma isClosed_cubeCyl {d : ℕ} [NeZero d] {F : Set ℝ} (hF : IsClosed F) :
    IsClosed (cubeCyl d F) :=
  (isCompact_unitCube d).isClosed.inter (hF.preimage (PiLp.continuous_apply 2 _ 0))

private lemma measurableSet_cubeCyl {d : ℕ} [NeZero d] {F : Set ℝ} (hF : MeasurableSet F) :
    MeasurableSet (cubeCyl d F) :=
  (isCompact_unitCube d).isClosed.measurableSet.inter
    ((PiLp.continuous_apply 2 _ 0).measurable hF)

private lemma volume_cubeCyl {d : ℕ} [NeZero d] {F : Set ℝ} (hFm : MeasurableSet F)
    (hFsub : F ⊆ Set.Icc (0 : ℝ) 1) :
    volume (cubeCyl d F) = volume F := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    Measure.map_apply (PiLp.volume_preserving_toLp (Fin d)).measurable
      (measurableSet_cubeCyl hFm)]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' cubeCyl d F =
      Set.univ.pi (fun i : Fin d ↦ if i = 0 then F else Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_preimage, cubeCyl, unitCube, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_univ_pi]
    refine ⟨fun ⟨hy1, hy0⟩ i ↦ ?_, fun hy ↦ ⟨fun i ↦ ?_, by simpa using hy 0⟩⟩
    · split_ifs with hi
      · exact hi ▸ hy0
      · exact hy1 i
    · by_cases hi : i = 0
      · subst hi; exact hFsub (by simpa using hy 0)
      · simpa [hi] using hy i
  rw [hpre, volume_pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
  have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin d),
      volume (if i = 0 then F else Set.Icc (0 : ℝ) 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi, Real.volume_Icc]
  simp [hrest]

private lemma two_pow_sub_mul_inv {a b : ℕ} (hab : b ≤ a) :
    ((2 : ℝ≥0∞) ^ (a - b)) * ((2 : ℝ≥0∞) ^ a)⁻¹ = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  have hpow : (2 : ℝ≥0∞) ^ a = (2 : ℝ≥0∞) ^ (a - b) * (2 : ℝ≥0∞) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

private structure DyadicState (k : ℕ) where
  depth : ℕ
  le_depth : k ≤ depth
  cells : Finset (Fin (2 ^ depth))
  card_cells : cells.card = 2 ^ (depth - k)

private def initDyadicState : DyadicState 0 where
  depth := 0
  le_depth := le_rfl
  cells := Finset.univ
  card_cells := by simp

private lemma volume_dyadicState_set {k : ℕ} (st : DyadicState k) :
    volume (dyadicSet st.depth st.cells) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [volume_dyadicSet, st.card_cells, Nat.cast_pow, Nat.cast_ofNat]
  exact two_pow_sub_mul_inv st.le_depth

private def dyadicStateMeasure (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((2 : ℝ≥0∞) ^ k) • volume.restrict (cubeCyl d (dyadicSet st.depth st.cells))

private lemma isProbabilityMeasure_dyadicStateMeasure (d : ℕ) [NeZero d] {k : ℕ}
    (st : DyadicState k) : IsProbabilityMeasure (dyadicStateMeasure d st) := by
  refine ⟨?_⟩
  rw [dyadicStateMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    volume_cubeCyl (isClosed_dyadicSet _ _).measurableSet (dyadicSet_subset_unitIcc _ _),
    volume_dyadicState_set,
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

private def dyadicStateProb (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨dyadicStateMeasure d st, isProbabilityMeasure_dyadicStateMeasure d st⟩

private lemma absContFunctional_dyadicStateProb (d : ℕ) [NeZero d] {k : ℕ}
    (st : DyadicState k) : absContFunctional d (dyadicStateProb d st) = 1 := by
  rw [absContFunctional_eq_one_iff]
  refine Measure.AbsolutelyContinuous.mk fun B _ hB0 ↦ ?_
  change dyadicStateMeasure d st B = 0
  have h0 : (volume.restrict (cubeCyl d (dyadicSet st.depth st.cells))) B = 0 :=
    measure_mono_null (fun _ h ↦ h)
      (le_antisymm ((Measure.restrict_apply_le _ B).trans_eq hB0) zero_le)
  rw [dyadicStateMeasure, smul_apply, smul_eq_mul, h0, mul_zero]

private def dyadicParent {D r : ℕ} (p : Fin (2 ^ (D + r))) : Fin (2 ^ D) :=
  ⟨p.1 / 2 ^ r, Nat.div_lt_of_lt_mul (by rw [← pow_add, add_comm r D]; exact p.2)⟩

private def activePairs {k : ℕ} (st : DyadicState k) (r : ℕ) :
    Finset (Fin (2 ^ (st.depth + r))) :=
  Finset.univ.filter fun p ↦ dyadicParent p ∈ st.cells

private lemma card_activePairs {k : ℕ} (st : DyadicState k) (r : ℕ) :
    (activePairs st r).card = 2 ^ (st.depth + r - k) := by
  let e : Fin (2 ^ st.depth) × Fin (2 ^ r) ≃ Fin (2 ^ (st.depth + r)) :=
    { toFun := fun q ↦ ⟨q.1.1 * 2 ^ r + q.2.1, by
        have h1 : q.1.1 + 1 ≤ 2 ^ st.depth := q.1.2
        have h2 : q.2.1 < 2 ^ r := q.2.2
        calc q.1.1 * 2 ^ r + q.2.1 < q.1.1 * 2 ^ r + 2 ^ r := by omega
          _ = (q.1.1 + 1) * 2 ^ r := by ring
          _ ≤ 2 ^ st.depth * 2 ^ r := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (st.depth + r) := (pow_add 2 st.depth r).symm⟩
      invFun := fun p ↦
        (dyadicParent p, ⟨p.1 % 2 ^ r, Nat.mod_lt _ (pow_pos (by decide : 0 < 2) r)⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have hpos : 0 < 2 ^ r := pow_pos (by decide : 0 < 2) r
        ext <;> dsimp [dyadicParent]
        · rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt b.2, add_zero]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      right_inv := fun p ↦ by ext; dsimp [dyadicParent]; rw [mul_comm, Nat.div_add_mod] }
  have himg : activePairs st r = (st.cells ×ˢ (Finset.univ : Finset (Fin (2 ^ r)))).map
      e.toEmbedding := by
    ext p
    simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_product, Equiv.coe_toEmbedding]
    refine ⟨fun hp ↦ ⟨e.symm p, ⟨hp, trivial⟩, e.apply_symm_apply p⟩, ?_⟩
    rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    have hdiv : dyadicParent (e (a, b)) = a := congrArg Prod.fst (e.left_inv (a, b))
    rwa [hdiv]
  rw [himg, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    st.card_cells, ← pow_add,
    show st.depth - k + r = st.depth + r - k by have := st.le_depth; omega]

private def dyadicChild {D : ℕ} (p : Fin (2 ^ D)) (b : Bool) : Fin (2 ^ (D + 1)) :=
  ⟨2 * p.1 + if b then 1 else 0, by
    have hp : p.1 < 2 ^ D := p.2
    have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := pow_succ' 2 D
    cases b <;> simp <;> omega⟩

private lemma dyadicChild_injective {D : ℕ} :
    Function.Injective (fun q : Fin (2 ^ D) × Bool ↦ dyadicChild q.1 q.2) := by
  rintro ⟨⟨p₁, hp₁⟩, b₁⟩ ⟨⟨p₂, hp₂⟩, b₂⟩ h
  have hval := congrArg Fin.val h
  rcases b₁ with _ | _ <;> rcases b₂ with _ | _
  · change 2 * p₁ + 0 = 2 * p₂ + 0 at hval
    exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  · change 2 * p₁ + 0 = 2 * p₂ + 1 at hval
    omega
  · change 2 * p₁ + 1 = 2 * p₂ + 0 at hval
    omega
  · change 2 * p₁ + 1 = 2 * p₂ + 1 at hval
    exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

private lemma dyadicIoo_child_subset {D : ℕ} (p : Fin (2 ^ D)) (b : Bool) :
    dyadicIoo (D + 1) (dyadicChild p b) ⊆ dyadicIoo D p := by
  intro t ht
  have hpow : (2 : ℝ) ^ (D + 1) = 2 * (2 : ℝ) ^ D := pow_succ' (2 : ℝ) D
  have hpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  rcases b with _ | _
  · simp only [dyadicIoo, dyadicChild, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul,
      Nat.cast_ofNat, Set.mem_Ioo] at ht ⊢
    rw [hpow] at ht
    refine ⟨?_, ?_⟩
    · have heq : 2 * (p.1 : ℝ) / (2 * (2 : ℝ) ^ D) = (p.1 : ℝ) / (2 : ℝ) ^ D :=
        mul_div_mul_left (p.1 : ℝ) ((2 : ℝ) ^ D) two_ne_zero
      linarith [ht.1]
    · have hle : (2 * (p.1 : ℝ) + 1) / (2 * (2 : ℝ) ^ D) ≤ ((p.1 : ℝ) + 1) / (2 : ℝ) ^ D := by
        rw [div_le_div_iff₀ (by positivity) hpos]; linarith
      linarith [ht.2]
  · simp only [dyadicIoo, dyadicChild, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Set.mem_Ioo] at ht ⊢
    rw [hpow] at ht
    refine ⟨?_, ?_⟩
    · have hle : (p.1 : ℝ) / (2 : ℝ) ^ D ≤ (2 * (p.1 : ℝ) + 1) / (2 * (2 : ℝ) ^ D) := by
        rw [div_le_div_iff₀ hpos (by positivity)]; linarith
      linarith [ht.1]
    · have heq : (2 * (p.1 : ℝ) + 1 + 1) / (2 * (2 : ℝ) ^ D) = ((p.1 : ℝ) + 1) / (2 : ℝ) ^ D := by
        rw [show 2 * (p.1 : ℝ) + 1 + 1 = 2 * ((p.1 : ℝ) + 1) by ring]
        exact mul_div_mul_left ((p.1 : ℝ) + 1) ((2 : ℝ) ^ D) two_ne_zero
      linarith [ht.2]

private lemma dyadicIcc_child_subset_parent {D r : ℕ} (p : Fin (2 ^ (D + r))) (b : Bool) :
    dyadicIcc (D + r + 1) (dyadicChild p b) ⊆ dyadicIcc D (dyadicParent p) := by
  intro t ht
  let m : ℕ := (dyadicParent p).1
  have hm1 : m * 2 ^ r ≤ p.1 := Nat.div_mul_le_self p.1 (2 ^ r)
  have hm2 : p.1 + 1 ≤ (m + 1) * 2 ^ r := by
    have hlt : p.1 < 2 ^ r * (m + 1) := Nat.lt_mul_div_succ p.1 (pow_pos (by decide : 0 < 2) r)
    linarith [mul_comm (2 ^ r) (m + 1)]
  have h2r : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
  have hc1 : m * 2 ^ (r + 1) ≤ (dyadicChild p b).1 := by
    have hge : 2 * p.1 ≤ (dyadicChild p b).1 := by dsimp [dyadicChild]; cases b <;> dsimp <;> omega
    calc m * 2 ^ (r + 1) = m * 2 ^ r * 2 := by rw [h2r, mul_assoc]
      _ ≤ p.1 * 2 := Nat.mul_le_mul_right 2 hm1
      _ = 2 * p.1 := mul_comm _ _
      _ ≤ (dyadicChild p b).1 := hge
  have hc2 : (dyadicChild p b).1 + 1 ≤ (m + 1) * 2 ^ (r + 1) := by
    have hle : (dyadicChild p b).1 + 1 ≤ 2 * (p.1 + 1) := by
      dsimp [dyadicChild]; cases b <;> dsimp <;> omega
    calc (dyadicChild p b).1 + 1 ≤ 2 * (p.1 + 1) := hle
      _ = (p.1 + 1) * 2 := mul_comm _ _
      _ ≤ (m + 1) * 2 ^ r * 2 := Nat.mul_le_mul_right 2 hm2
      _ = (m + 1) * 2 ^ (r + 1) := by rw [mul_assoc, ← h2r]
  have hpowD : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hpowR : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
  have hpowEq : (2 : ℝ) ^ (D + r + 1) = (2 : ℝ) ^ D * (2 : ℝ) ^ (r + 1) := by
    rw [add_assoc, pow_add]
  refine ⟨?_, ?_⟩
  · have hcast : (m : ℝ) * (2 : ℝ) ^ (r + 1) ≤ ((dyadicChild p b).1 : ℝ) := by exact_mod_cast hc1
    have hdiv : (m : ℝ) / (2 : ℝ) ^ D ≤ ((dyadicChild p b).1 : ℝ) / (2 : ℝ) ^ (D + r + 1) := by
      rw [hpowEq, div_le_div_iff₀ hpowD (mul_pos hpowD hpowR)]; nlinarith
    exact hdiv.trans ht.1
  · have hcast : ((dyadicChild p b).1 : ℝ) + 1 ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (r + 1) := by
      exact_mod_cast hc2
    have hdiv : (((dyadicChild p b).1 : ℝ) + 1) / (2 : ℝ) ^ (D + r + 1) ≤
        ((m : ℝ) + 1) / (2 : ℝ) ^ D := by
      rw [hpowEq, div_le_div_iff₀ (mul_pos hpowD hpowR) hpowD]; nlinarith
    exact ht.2.trans hdiv

private def refineState {k : ℕ} (st : DyadicState k) (r : ℕ)
    (s : Fin (2 ^ (st.depth + r)) → Bool) : DyadicState (k + 1) where
  depth := st.depth + r + 1
  le_depth := by have := st.le_depth; omega
  cells := (activePairs st r).image fun p ↦ dyadicChild p (s p)
  card_cells := by
    have hinj : Function.Injective (fun p : Fin (2 ^ (st.depth + r)) ↦ dyadicChild p (s p)) :=
      fun p₁ p₂ h ↦
        congrArg Prod.fst (@dyadicChild_injective (st.depth + r) (p₁, s p₁) (p₂, s p₂) h)
    rw [Finset.card_image_of_injective _ hinj, card_activePairs]
    congr 1; have := st.le_depth; omega

private lemma dyadicSet_refineState_subset {k : ℕ} (st : DyadicState k) (r : ℕ)
    (s : Fin (2 ^ (st.depth + r)) → Bool) :
    dyadicSet (refineState st r s).depth (refineState st r s).cells ⊆
      dyadicSet st.depth st.cells := by
  intro t ht
  obtain ⟨c, hc, htc⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Set.mem_biUnion hp (dyadicIcc_child_subset_parent p (s p) htc)

private lemma dyadicStateMeasure_refineState (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k)
    (r : ℕ) (s : Fin (2 ^ (st.depth + r)) → Bool) :
    dyadicStateMeasure d (refineState st r s) =
      (2 : ℝ≥0∞) • (dyadicStateMeasure d st).restrict
        {x : EuclideanSpace ℝ (Fin d) |
          x.ofLp 0 ∈ dyadicSet (refineState st r s).depth (refineState st r s).cells} := by
  have hsub := dyadicSet_refineState_subset st r s
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) |
        x.ofLp 0 ∈ dyadicSet (refineState st r s).depth (refineState st r s).cells} :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable
      (isClosed_dyadicSet _ _).measurableSet
  have hinter : cubeCyl d (dyadicSet st.depth st.cells) ∩
      {x : EuclideanSpace ℝ (Fin d) |
        x.ofLp 0 ∈ dyadicSet (refineState st r s).depth (refineState st r s).cells} =
      cubeCyl d (dyadicSet (refineState st r s).depth (refineState st r s).cells) := by
    ext x
    simp only [cubeCyl, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hx1, _⟩, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hsub hx2⟩, hx2⟩⟩
  rw [dyadicStateMeasure, dyadicStateMeasure, pow_succ', Measure.restrict_smul, smul_smul,
    Measure.restrict_restrict hmeas, Set.inter_comm, hinter]

private def goodReal {k : ℕ} (st : DyadicState k) (r : ℕ) : Set ℝ :=
  ⋃ p ∈ activePairs st r, ⋃ b : Bool, dyadicIoo (st.depth + r + 1) (dyadicChild p b)

private lemma measurableSet_goodReal {k : ℕ} (st : DyadicState k) (r : ℕ) :
    MeasurableSet (goodReal st r) :=
  MeasurableSet.biUnion (activePairs st r).countable_toSet fun _ _ ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo

private lemma goodReal_subset_dyadicSet {k : ℕ} (st : DyadicState k) (r : ℕ) :
    goodReal st r ⊆ dyadicSet st.depth st.cells := by
  intro t ht
  simp only [goodReal, Set.mem_iUnion, exists_prop] at ht
  obtain ⟨p, hp, b, htb⟩ := ht
  simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Set.mem_biUnion hp
    (dyadicIcc_child_subset_parent p b (dyadicIoo_subset_dyadicIcc _ _ htb))

private lemma volume_goodReal {k : ℕ} (st : DyadicState k) (r : ℕ) :
    volume (goodReal st r) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  let S : Finset (Fin (2 ^ (st.depth + r)) × Bool) :=
    activePairs st r ×ˢ (Finset.univ : Finset Bool)
  have heq : goodReal st r =
      ⋃ q ∈ S, dyadicIoo (st.depth + r + 1) (dyadicChild q.1 q.2) := by ext t; simp [goodReal, S]
  rw [heq, measure_biUnion_finset
    (fun q₁ _ q₂ _ hne ↦ disjoint_dyadicIoo (fun hc ↦ hne (dyadicChild_injective hc)))
    (fun _ _ ↦ measurableSet_Ioo)]
  simp only [volume_dyadicIoo, Finset.sum_const, nsmul_eq_mul]
  have hcard : S.card = 2 ^ (st.depth + r + 1 - k) := by
    rw [Finset.card_product, card_activePairs, Finset.card_univ, Fintype.card_bool, ← pow_succ]
    congr 1; have := st.le_depth; omega
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  exact two_pow_sub_mul_inv (by have := st.le_depth; omega)

private lemma ae_mem_goodReal (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k) (r : ℕ) :
    ∀ᵐ x ∂(dyadicStateMeasure d st), x.ofLp 0 ∈ goodReal st r := by
  rw [ae_iff]
  let Bbad : Set (EuclideanSpace ℝ (Fin d)) := {x | x.ofLp 0 ∉ goodReal st r}
  have hBbad : MeasurableSet Bbad :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable (measurableSet_goodReal st r).compl
  have hsub : Bbad ∩ cubeCyl d (dyadicSet st.depth st.cells) =
      cubeCyl d (dyadicSet st.depth st.cells \ goodReal st r) := by
    ext x
    simp only [Bbad, cubeCyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto
  have hdiff_meas : MeasurableSet (dyadicSet st.depth st.cells \ goodReal st r) :=
    (isClosed_dyadicSet _ _).measurableSet.diff (measurableSet_goodReal st r)
  have hvol_diff : volume (dyadicSet st.depth st.cells \ goodReal st r) = 0 := by
    rw [measure_sdiff (goodReal_subset_dyadicSet st r)
      (measurableSet_goodReal st r).nullMeasurableSet
      (by rw [volume_goodReal]; exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)),
      volume_dyadicState_set, volume_goodReal, tsub_self]
  change dyadicStateMeasure d st Bbad = 0
  rw [dyadicStateMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply hBbad, hsub,
    volume_cubeCyl hdiff_meas (Set.sdiff_subset.trans (dyadicSet_subset_unitIcc _ _)),
    hvol_diff, mul_zero]

private lemma mem_refineState_iff_of_goodReal {k : ℕ} {st : DyadicState k} {r : ℕ} {t : ℝ}
    (ht : t ∈ goodReal st r) :
    ∃ p : Fin (2 ^ (st.depth + r)), ∃ b : Bool,
      t ∈ dyadicIoo (st.depth + r) p ∧
      ∀ s : Fin (2 ^ (st.depth + r)) → Bool,
        (t ∈ dyadicSet (refineState st r s).depth (refineState st r s).cells ↔ s p = b) := by
  simp only [goodReal, Set.mem_iUnion, exists_prop] at ht
  obtain ⟨p, hp, b, htb⟩ := ht
  refine ⟨p, b, dyadicIoo_child_subset p b htb, fun s ↦ ⟨fun hmem ↦ ?_, fun hsb ↦ ?_⟩⟩
  · obtain ⟨c, hc, htc⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hc
    by_contra hne
    have hchild_ne : dyadicChild p b ≠ dyadicChild p' (s p') := fun heq ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@dyadicChild_injective (st.depth + r) (p, b) (p', s p') heq)
      exact hne rfl
    exact Set.disjoint_left.mp (disjoint_dyadicIoo_dyadicIcc hchild_ne) htb htc
  · refine Set.mem_biUnion ?_ (dyadicIoo_subset_dyadicIcc _ _ htb)
    exact Finset.mem_image.mpr ⟨p, hp, by rw [hsb]⟩

private lemma card_bool_fun (M : ℕ) :
    ((Finset.univ : Finset (Fin M → Bool)).card : ℝ) = (2 : ℝ) ^ M := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]

private lemma avg_bool_prod_eq_one {M : ℕ} {α : Type*} [Fintype α]
    {idx : α → Fin M} (hinj : Function.Injective idx)
    {φ : α → Bool → ℝ} (hφ : ∀ a, φ a true + φ a false = 2) :
    ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool, ∏ a : α, φ a (s (idx a)) = 1 := by
  classical
  let w : Fin M → Bool → ℝ := fun m b ↦
    if h : ∃ a : α, idx a = m then φ (Classical.choose h) b else 1
  have hw_sum (m : Fin M) : ∑ b : Bool, w m b = 2 := by
    rw [Fintype.sum_bool]; dsimp [w]; split_ifs with h
    · exact hφ (Classical.choose h)
    · norm_num
  have hw_prod (s : Fin M → Bool) :
      ∏ m : Fin M, w m (s m) = ∏ a : α, φ a (s (idx a)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image idx)) fun m _ hm ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm; simp [w, hm]]
    rw [Finset.prod_image fun a₁ _ a₂ _ h ↦ hinj h]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hex : ∃ a' : α, idx a' = idx a := ⟨a, rfl⟩
    simp [w, hex, hinj (Classical.choose_spec hex)]
  simp_rw [← hw_prod, ← Fintype.prod_sum, hw_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow]

private lemma avg_bool_centered_prod_mul_eq_zero {M n : ℕ}
    {idx₁ idx₂ : Fin n → Fin M} (hinj : Function.Injective (Sum.elim idx₁ idx₂))
    (b₁ b₂ : Fin n → Bool) :
    ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool,
      ((∏ i : Fin n, if s (idx₁ i) = b₁ i then (2 : ℝ) else 0) - 1) *
      ((∏ j : Fin n, if s (idx₂ j) = b₂ j then (2 : ℝ) else 0) - 1) = 0 := by
  let φ₁ : Fin n → Bool → ℝ := fun i b ↦ if b = b₁ i then 2 else 0
  let φ₂ : Fin n → Bool → ℝ := fun j b ↦ if b = b₂ j then 2 else 0
  let φ₁₂ : Fin n ⊕ Fin n → Bool → ℝ := Sum.elim φ₁ φ₂
  have hφ₁ (i : Fin n) : φ₁ i true + φ₁ i false = 2 := by dsimp [φ₁]; cases b₁ i <;> norm_num
  have hφ₂ (j : Fin n) : φ₂ j true + φ₂ j false = 2 := by dsimp [φ₂]; cases b₂ j <;> norm_num
  have hφ₁₂ (u : Fin n ⊕ Fin n) : φ₁₂ u true + φ₁₂ u false = 2 := by
    rcases u with i | j; exacts [hφ₁ i, hφ₂ j]
  have hinj₁ : Function.Injective idx₁ := fun i₁ i₂ h ↦ Sum.inl.inj (hinj h)
  have hinj₂ : Function.Injective idx₂ := fun j₁ j₂ h ↦ Sum.inr.inj (hinj h)
  have hprod₁₂ (s : Fin M → Bool) :
      (∏ i : Fin n, φ₁ i (s (idx₁ i))) * (∏ j : Fin n, φ₂ j (s (idx₂ j))) =
        ∏ u : Fin n ⊕ Fin n, φ₁₂ u (s (Sum.elim idx₁ idx₂ u)) :=
    (Fintype.prod_sum_type fun u ↦ φ₁₂ u (s (Sum.elim idx₁ idx₂ u))).symm
  have hexp (s : Fin M → Bool) :
      ((∏ i : Fin n, φ₁ i (s (idx₁ i))) - 1) * ((∏ j : Fin n, φ₂ j (s (idx₂ j))) - 1) =
        (∏ u : Fin n ⊕ Fin n, φ₁₂ u (s (Sum.elim idx₁ idx₂ u))) -
          (∏ i : Fin n, φ₁ i (s (idx₁ i))) -
          (∏ j : Fin n, φ₂ j (s (idx₂ j))) + 1 := by
    rw [← hprod₁₂ s]; ring
  change ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool,
    ((∏ i : Fin n, φ₁ i (s (idx₁ i))) - 1) * ((∏ j : Fin n, φ₂ j (s (idx₂ j))) - 1) = 0
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
    avg_bool_prod_eq_one hinj hφ₁₂, avg_bool_prod_eq_one hinj₁ hφ₁,
    avg_bool_prod_eq_one hinj₂ hφ₂, Finset.sum_const, nsmul_eq_mul, card_bool_fun M, mul_one,
    ← mul_pow, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow]
  ring

private lemma pi_smul_restrict_eq {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] (A : Set E) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ (2 : ℝ≥0∞) • P.restrict A) =
      ((2 : ℝ≥0∞) ^ n) • (Measure.pi fun _ : Fin n ↦ P).restrict
        (Set.univ.pi fun _ : Fin n ↦ A) := by
  have _ : IsFiniteMeasure ((2 : ℝ≥0∞) • P.restrict A) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun B hB ↦ ?_
  have hinter : Set.univ.pi B ∩ Set.univ.pi (fun _ : Fin n ↦ A) =
      Set.univ.pi (fun i : Fin n ↦ B i ∩ A) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hB), hinter,
    Measure.pi_pi]
  calc (2 : ℝ≥0∞) ^ n * ∏ i : Fin n, P (B i ∩ A)
      = (∏ _ : Fin n, (2 : ℝ≥0∞)) * ∏ i : Fin n, (P.restrict A) (B i) := by
          simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Measure.restrict_apply (hB _)]
    _ = ∏ i : Fin n, ((2 : ℝ≥0∞) • P.restrict A) (B i) := by
          rw [← Finset.prod_mul_distrib]; rfl

private lemma measureReal_pi_smul_restrict_eq_setIntegral {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {A : Set E} (hA : MeasurableSet A)
    {n : ℕ} {C : Set (Fin n → E)} (hC : MeasurableSet C) :
    (Measure.pi fun _ : Fin n ↦ (2 : ℝ≥0∞) • P.restrict A).real C -
      (Measure.pi fun _ : Fin n ↦ P).real C =
      ∫ x in C, ((∏ i : Fin n, 2 * A.indicator (1 : E → ℝ) (x i)) - 1)
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  let Pn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ P
  let Api : Set (Fin n → E) := Set.univ.pi fun _ : Fin n ↦ A
  have hApi : MeasurableSet Api := MeasurableSet.univ_pi fun _ ↦ hA
  have hpt (x : Fin n → E) :
      ∏ i : Fin n, 2 * A.indicator (1 : E → ℝ) (x i) =
        (2 : ℝ) ^ n * Api.indicator (1 : (Fin n → E) → ℝ) x := by
    by_cases hx : x ∈ Api
    · have hxA : ∀ i : Fin n, x i ∈ A := fun i ↦ hx i (Set.mem_univ i)
      rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have hfac (i : Fin n) : 2 * A.indicator (1 : E → ℝ) (x i) = 2 := by
        rw [Set.indicator_of_mem (hxA i), Pi.one_apply, mul_one]
      simp [hfac]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      simp only [Api, Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have h1_int : IntegrableOn (fun x : Fin n → E ↦ (2 : ℝ) ^ n * Api.indicator 1 x) C Pn :=
    (((integrable_const (1 : ℝ)).indicator hApi).const_mul ((2 : ℝ) ^ n)).integrableOn
  simp_rw [hpt]
  rw [integral_sub h1_int (integrableOn_const (hs := measure_ne_top _ _)),
    setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, integral_indicator_one hApi,
    measureReal_restrict_apply hApi, Set.inter_comm, pi_smul_restrict_eq P A n,
    measureReal_def, smul_apply, smul_eq_mul, Measure.restrict_apply hC,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← measureReal_def]

private def pairCoord {E : Type*} {n : ℕ} (u : Fin n ⊕ Fin n)
    (z : (Fin n → E) × (Fin n → E)) : E :=
  Sum.elim (fun i ↦ z.1 i) (fun j ↦ z.2 j) u

private lemma pi_single_apply {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) (B : Set E) :
    (Measure.pi fun _ : Fin n ↦ P) {x : Fin n → E | x i ∈ B} = P B := by
  have heq : {x : Fin n → E | x i ∈ B} =
      Set.univ.pi (fun k : Fin n ↦ if k = i then B else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun hx k ↦ by split_ifs with hk; exacts [hk ▸ hx, Set.mem_univ _],
      fun hx ↦ by simpa using hx i⟩
  rw [heq, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ k ∈ Finset.univ.erase i, P (if k = i then B else Set.univ) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  simp [hrest]

private lemma prod_pi_coord_apply {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} (u : Fin n ⊕ Fin n) (B : Set E) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      {z | pairCoord u z ∈ B} = P B := by
  rcases u with i | j
  · have heq : {z : (Fin n → E) × (Fin n → E) | pairCoord (Sum.inl i) z ∈ B} =
        {x | x i ∈ B} ×ˢ Set.univ := by ext ⟨x, y⟩; simp [pairCoord]
    rw [heq, Measure.prod_prod, pi_single_apply P i B, measure_univ, mul_one]
  · have heq : {z : (Fin n → E) × (Fin n → E) | pairCoord (Sum.inr j) z ∈ B} =
        Set.univ ×ˢ {y | y j ∈ B} := by ext ⟨x, y⟩; simp [pairCoord]
    rw [heq, Measure.prod_prod, measure_univ, one_mul, pi_single_apply P j B]

private lemma prod_pi_pair_apply {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] {n : ℕ} {u₁ u₂ : Fin n ⊕ Fin n} (hne : u₁ ≠ u₂)
    (B₁ B₂ : Set E) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      {z | pairCoord u₁ z ∈ B₁ ∧ pairCoord u₂ z ∈ B₂} = P B₁ * P B₂ := by
  let Pn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ P
  have hdouble {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) :
      Pn {x : Fin n → E | x i₁ ∈ B₁ ∧ x i₂ ∈ B₂} = P B₁ * P B₂ := by
    have heq : {x : Fin n → E | x i₁ ∈ B₁ ∧ x i₂ ∈ B₂} =
        Set.univ.pi (fun k : Fin n ↦ if k = i₁ then B₁ else if k = i₂ then B₂ else Set.univ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine ⟨fun ⟨hx1, hx2⟩ k ↦ ?_,
        fun hx ↦ ⟨by simpa using hx i₁, by simpa [hi.symm] using hx i₂⟩⟩
      split_ifs with h1 h2; exacts [h1 ▸ hx1, h2 ▸ hx2, Set.mem_univ _]
    rw [heq, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₂⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i₁).erase i₂,
        P (if k = i₁ then B₁ else if k = i₂ then B₂ else Set.univ) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hk1, hk2]
    simp [hi.symm, hrest]
  rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
    have heq : {z : (Fin n → E) × (Fin n → E) | pairCoord (Sum.inl i₁) z ∈ B₁ ∧
        pairCoord (Sum.inl i₂) z ∈ B₂} = {x | x i₁ ∈ B₁ ∧ x i₂ ∈ B₂} ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp [pairCoord]
    rw [heq, Measure.prod_prod, hdouble hi, measure_univ, mul_one]
  · have heq : {z : (Fin n → E) × (Fin n → E) | pairCoord (Sum.inl i₁) z ∈ B₁ ∧
        pairCoord (Sum.inr j₂) z ∈ B₂} = {x | x i₁ ∈ B₁} ×ˢ {y | y j₂ ∈ B₂} := by
      ext ⟨x, y⟩; simp [pairCoord]
    rw [heq, Measure.prod_prod, pi_single_apply P i₁ B₁, pi_single_apply P j₂ B₂]
  · have heq : {z : (Fin n → E) × (Fin n → E) | pairCoord (Sum.inr j₁) z ∈ B₁ ∧
        pairCoord (Sum.inl i₂) z ∈ B₂} = {x | x i₂ ∈ B₂} ×ˢ {y | y j₁ ∈ B₁} := by
      ext ⟨x, y⟩; simp [pairCoord, and_comm]
    rw [heq, Measure.prod_prod, pi_single_apply P i₂ B₂, pi_single_apply P j₁ B₁, mul_comm]
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
    have heq : {z : (Fin n → E) × (Fin n → E) | pairCoord (Sum.inr j₁) z ∈ B₁ ∧
        pairCoord (Sum.inr j₂) z ∈ B₂} = Set.univ ×ˢ {y | y j₁ ∈ B₁ ∧ y j₂ ∈ B₂} := by
      ext ⟨x, y⟩; simp [pairCoord]
    rw [heq, Measure.prod_prod, measure_univ, one_mul, hdouble hj]

private def collisionSet (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k) (r n : ℕ) :
    Set ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
  ⋃ (u₁ : Fin n ⊕ Fin n) (u₂ : Fin n ⊕ Fin n),
    if u₁ = u₂ then ∅
    else ⋃ p : Fin (2 ^ (st.depth + r)),
      {z | (pairCoord u₁ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p ∧
        (pairCoord u₂ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p}

private lemma measurableSet_collisionSet (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k)
    (r n : ℕ) : MeasurableSet (collisionSet d st r n) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcoord (u : Fin n ⊕ Fin n) :
      Measurable fun z : (Fin n → E) × (Fin n → E) ↦ (pairCoord u z).ofLp 0 := by
    rcases u with i | j
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable.comp
        ((measurable_pi_apply (X := fun _ : Fin n ↦ E) i).comp measurable_fst)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable.comp
        ((measurable_pi_apply (X := fun _ : Fin n ↦ E) j).comp measurable_snd)
  refine MeasurableSet.iUnion fun u₁ ↦ MeasurableSet.iUnion fun u₂ ↦ ?_
  split_ifs
  · exact MeasurableSet.empty
  · exact MeasurableSet.iUnion fun _ ↦
      (hcoord u₁ measurableSet_Ioo).inter (hcoord u₂ measurableSet_Ioo)

private lemma collisionSet_measureReal_le (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k)
    (r n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ dyadicStateMeasure d st).prod
      (Measure.pi fun _ : Fin n ↦ dyadicStateMeasure d st)).real (collisionSet d st r n) ≤
      (2 * (n : ℝ)) ^ 2 * ((2 : ℝ)⁻¹) ^ r := by
  let E := EuclideanSpace ℝ (Fin d)
  let P : Measure E := dyadicStateMeasure d st
  let Pn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ P
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_dyadicStateMeasure d st
  have hcell_le (p : Fin (2 ^ (st.depth + r))) :
      P {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p} ≤ ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    have hmeas_p : MeasurableSet {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p} :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable measurableSet_Ioo
    calc P {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p}
        ≤ ((2 : ℝ≥0∞) ^ k) * volume (cubeCyl d (dyadicIoo (st.depth + r) p)) := by
          dsimp only [P]
          rw [dyadicStateMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_p]
          gcongr
          intro x ⟨hx1, hx2⟩
          exact ⟨cubeCyl_subset_unitCube _ _ hx2, hx1⟩
      _ = ((2 : ℝ≥0∞) ^ k) * ((2 : ℝ≥0∞) ^ (st.depth + r))⁻¹ := by
          rw [volume_cubeCyl (F := dyadicIoo (st.depth + r) p) measurableSet_Ioo
            ((dyadicIoo_subset_dyadicIcc _ _).trans (dyadicIcc_subset_unitIcc _ _)),
            volume_dyadicIoo]
      _ ≤ ((2 : ℝ≥0∞) ^ st.depth) * ((2 : ℝ≥0∞) ^ (st.depth + r))⁻¹ := by
          gcongr
          · exact one_le_two
          · exact st.le_depth
      _ = ((2 : ℝ≥0∞) ^ r)⁻¹ := by
          simpa [Nat.add_sub_cancel_left] using two_pow_sub_mul_inv (Nat.le_add_left r st.depth)
  have hpair_le (u₁ u₂ : Fin n ⊕ Fin n) :
      (Pn.prod Pn) (if u₁ = u₂ then ∅ else ⋃ p : Fin (2 ^ (st.depth + r)),
        {z | (pairCoord u₁ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p ∧
          (pairCoord u₂ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p}) ≤ ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    split_ifs with hne
    · simp
    · calc (Pn.prod Pn) (⋃ p : Fin (2 ^ (st.depth + r)),
            {z | (pairCoord u₁ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p ∧
              (pairCoord u₂ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p})
          ≤ ∑ p : Fin (2 ^ (st.depth + r)), (Pn.prod Pn)
              {z | (pairCoord u₁ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p ∧
                (pairCoord u₂ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p} :=
            measure_iUnion_fintype_le _ _
        _ = ∑ p : Fin (2 ^ (st.depth + r)),
              P {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p} *
                P {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p} :=
            Finset.sum_congr rfl fun p _ ↦ prod_pi_pair_apply P hne
              {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p}
              {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p}
        _ ≤ ∑ p : Fin (2 ^ (st.depth + r)), ((2 : ℝ≥0∞) ^ r)⁻¹ *
              P {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p} :=
            Finset.sum_le_sum fun p _ ↦ by gcongr; exact hcell_le p
        _ = ((2 : ℝ≥0∞) ^ r)⁻¹ * P (⋃ p ∈ (Finset.univ : Finset (Fin (2 ^ (st.depth + r)))),
              {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p}) := by
            rw [← Finset.mul_sum, measure_biUnion_finset
              (f := fun p ↦ {x : E | x.ofLp 0 ∈ dyadicIoo (st.depth + r) p})
              (fun p₁ _ p₂ _ hp ↦ (disjoint_dyadicIoo hp).preimage _)
              (fun _ _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable
                measurableSet_Ioo)]
        _ ≤ ((2 : ℝ≥0∞) ^ r)⁻¹ * 1 := by
            gcongr; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        _ = ((2 : ℝ≥0∞) ^ r)⁻¹ := mul_one _
  have hetv : (Pn.prod Pn) (collisionSet d st r n) ≤
      ((Fintype.card (Fin n ⊕ Fin n) : ℝ≥0∞) * (Fintype.card (Fin n ⊕ Fin n) : ℝ≥0∞)) *
        ((2 : ℝ≥0∞) ^ r)⁻¹ := by
    calc (Pn.prod Pn) (collisionSet d st r n)
        ≤ ∑ u₁ : Fin n ⊕ Fin n, ∑ u₂ : Fin n ⊕ Fin n,
            (Pn.prod Pn) (if u₁ = u₂ then ∅ else ⋃ p : Fin (2 ^ (st.depth + r)),
              {z | (pairCoord u₁ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p ∧
                (pairCoord u₂ z).ofLp 0 ∈ dyadicIoo (st.depth + r) p}) :=
          (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun u₁ _ ↦ measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _ : Fin n ⊕ Fin n, ∑ _ : Fin n ⊕ Fin n, ((2 : ℝ≥0∞) ^ r)⁻¹ :=
          Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦ hpair_le u₁ u₂
      _ = _ := by simp [mul_assoc]
  have hfin_rhs : ((Fintype.card (Fin n ⊕ Fin n) : ℝ≥0∞) *
      (Fintype.card (Fin n ⊕ Fin n) : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ r)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))
  have htr := ENNReal.toReal_mono hfin_rhs hetv
  rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Fintype.card_sum,
    Fintype.card_fin, Nat.cast_add, ← two_mul, ← sq, ← inv_pow] at htr
  exact htr

private lemma avg_refineState_sq_le (d : ℕ) [NeZero d] {k : ℕ} (st : DyadicState k)
    (r : ℕ) {n : ℕ} {C : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C) :
    let M := 2 ^ (st.depth + r)
    ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool,
      ((Measure.pi fun _ : Fin n ↦ dyadicStateMeasure d (refineState st r s)).real C -
        (Measure.pi fun _ : Fin n ↦ dyadicStateMeasure d st).real C) ^ 2 ≤
      (4 : ℝ) ^ n * ((2 * (n : ℝ)) ^ 2 * ((2 : ℝ)⁻¹) ^ r) := by
  intro M
  let E := EuclideanSpace ℝ (Fin d)
  let P : Measure E := dyadicStateMeasure d st
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_dyadicStateMeasure d st
  let Pn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ P
  let As : (Fin M → Bool) → Set E := fun s ↦
    {x : E | x.ofLp 0 ∈ dyadicSet (refineState st r s).depth (refineState st r s).cells}
  have hAs_meas (s : Fin M → Bool) : MeasurableSet (As s) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) 0).measurable
      (isClosed_dyadicSet _ _).measurableSet
  let gs : (Fin M → Bool) → (Fin n → E) → ℝ := fun s x ↦
    (∏ i : Fin n, 2 * (As s).indicator (1 : E → ℝ) (x i)) - 1
  have hgs_meas (s : Fin M → Bool) : Measurable (gs s) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_const.indicator (hAs_meas s)).comp
        (measurable_pi_apply i))).sub measurable_const
  have hgs_bound (s : Fin M → Bool) (x : Fin n → E) : |gs s x| ≤ (2 : ℝ) ^ n := by
    have hprod_nn : 0 ≤ ∏ i : Fin n, 2 * (As s).indicator (1 : E → ℝ) (x i) :=
      Finset.prod_nonneg fun i _ ↦
        mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hprod_le : ∏ i : Fin n, 2 * (As s).indicator (1 : E → ℝ) (x i) ≤ (2 : ℝ) ^ n := by
      calc ∏ i : Fin n, 2 * (As s).indicator (1 : E → ℝ) (x i)
          ≤ ∏ _ : Fin n, (2 : ℝ) := Finset.prod_le_prod₀
            (fun i _ ↦ mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
            (fun i _ ↦ by by_cases hx : x i ∈ As s <;> simp [hx])
        _ = (2 : ℝ) ^ n := by simp
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    dsimp [gs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_s (s : Fin M → Bool) :
      ((Measure.pi fun _ : Fin n ↦ dyadicStateMeasure d (refineState st r s)).real C -
        Pn.real C) ^ 2 = ∫ z in C ×ˢ C, gs s z.1 * gs s z.2 ∂(Pn.prod Pn) := by
    rw [sq, dyadicStateMeasure_refineState,
      measureReal_pi_smul_restrict_eq_setIntegral P (hAs_meas s) hC,
      ← setIntegral_prod_mul (gs s) (gs s) C C]
  have hprod_int (s : Fin M → Bool) :
      IntegrableOn (fun z : (Fin n → E) × (Fin n → E) ↦ gs s z.1 * gs s z.2) (C ×ˢ C)
        (Pn.prod Pn) := by
    refine (Integrable.of_bound
      (((hgs_meas s).comp measurable_fst).mul
        ((hgs_meas s).comp measurable_snd)).aestronglyMeasurable ((4 : ℝ) ^ n)
      (.of_forall fun z ↦ ?_)).integrableOn
    change |gs s z.1 * gs s z.2| ≤ (4 : ℝ) ^ n
    rw [abs_mul]
    calc |gs s z.1| * |gs s z.2| ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
          mul_le_mul (hgs_bound s z.1) (hgs_bound s z.2) (abs_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  let H : (Fin n → E) × (Fin n → E) → ℝ := fun z ↦
    ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool, gs s z.1 * gs s z.2
  have hlhs_eq :
      ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool,
        ((Measure.pi fun _ : Fin n ↦ dyadicStateMeasure d (refineState st r s)).real C -
          Pn.real C) ^ 2 = ∫ z in C ×ˢ C, H z ∂(Pn.prod Pn) := by
    simp_rw [hdiff_s]
    rw [← integral_finsetSum Finset.univ fun s _ ↦ hprod_int s, ← integral_const_mul]
  rw [hlhs_eq]
  let Coll := collisionSet d st r n
  have hColl_meas : MeasurableSet Coll := measurableSet_collisionSet d st r n
  have hae_good : ∀ᵐ z ∂(Pn.prod Pn), ∀ u : Fin n ⊕ Fin n,
      (pairCoord u z).ofLp 0 ∈ goodReal st r := by
    rw [ae_all_iff]
    intro u
    rw [ae_iff]
    change (Pn.prod Pn) {z | pairCoord u z ∈ {x : E | x.ofLp 0 ∉ goodReal st r}} = 0
    rw [prod_pi_coord_apply P u]
    exact ae_iff.mp (ae_mem_goodReal d st r)
  have hae_bound : ∀ᵐ z ∂(Pn.prod Pn).restrict (C ×ˢ C),
      H z ≤ (4 : ℝ) ^ n * Coll.indicator (1 : ((Fin n → E) × (Fin n → E)) → ℝ) z := by
    filter_upwards [ae_restrict_of_ae hae_good] with z hz
    by_cases hzc : z ∈ Coll
    · rw [Set.indicator_of_mem hzc, Pi.one_apply, mul_one]
      have hterm (s : Fin M → Bool) : gs s z.1 * gs s z.2 ≤ (4 : ℝ) ^ n := by
        calc gs s z.1 * gs s z.2 ≤ |gs s z.1| * |gs s z.2| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
              mul_le_mul (hgs_bound s z.1) (hgs_bound s z.2) (abs_nonneg _) (by positivity)
          _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      calc H z ≤ ((2 : ℝ)⁻¹) ^ M * ∑ _ : Fin M → Bool, (4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hterm s) (by positivity)
        _ = (4 : ℝ) ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul, card_bool_fun M, ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow, one_mul]
    · rw [Set.indicator_of_notMem hzc, mul_zero]
      have hex (u : Fin n ⊕ Fin n) := mem_refineState_iff_of_goodReal (hz u)
      let pOf : Fin n ⊕ Fin n → Fin M := fun u ↦ Classical.choose (hex u)
      let bOf : Fin n ⊕ Fin n → Bool := fun u ↦ Classical.choose (Classical.choose_spec (hex u))
      have hp_spec (u : Fin n ⊕ Fin n) := Classical.choose_spec (Classical.choose_spec (hex u))
      have hinj : Function.Injective pOf := fun u₁ u₂ heq ↦ by
        by_contra hne
        refine hzc (Set.mem_iUnion.mpr ⟨u₁, Set.mem_iUnion.mpr ⟨u₂, ?_⟩⟩)
        simp only [hne, ↓reduceIte]
        exact Set.mem_iUnion.mpr ⟨pOf u₁, (hp_spec u₁).1, heq ▸ (hp_spec u₂).1⟩
      have hgs1 (s : Fin M → Bool) :
          gs s z.1 =
            (∏ i : Fin n, if s (pOf (Sum.inl i)) = bOf (Sum.inl i) then (2 : ℝ) else 0) - 1 := by
        dsimp [gs]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hiff := (hp_spec (Sum.inl i)).2 s
        by_cases hs : s (pOf (Sum.inl i)) = bOf (Sum.inl i)
        · simp [hs, show z.1 i ∈ As s from hiff.mpr hs]
        · simp [hs, show z.1 i ∉ As s from fun hm ↦ hs (hiff.mp hm)]
      have hgs2 (s : Fin M → Bool) :
          gs s z.2 =
            (∏ j : Fin n, if s (pOf (Sum.inr j)) = bOf (Sum.inr j) then (2 : ℝ) else 0) - 1 := by
        dsimp [gs]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hiff := (hp_spec (Sum.inr j)).2 s
        by_cases hs : s (pOf (Sum.inr j)) = bOf (Sum.inr j)
        · simp [hs, show z.2 j ∈ As s from hiff.mpr hs]
        · simp [hs, show z.2 j ∉ As s from fun hm ↦ hs (hiff.mp hm)]
      have hH0 : H z = 0 := by
        dsimp [H]; simp_rw [hgs1, hgs2]
        have hsum_elim : Sum.elim (fun i ↦ pOf (Sum.inl i)) (fun j ↦ pOf (Sum.inr j)) = pOf := by
          ext u; rcases u with _ | _ <;> rfl
        exact avg_bool_centered_prod_mul_eq_zero (by rwa [hsum_elim])
          (fun i ↦ bOf (Sum.inl i)) (fun j ↦ bOf (Sum.inr j))
      exact hH0.le
  have hH_int : IntegrableOn H (C ×ˢ C) (Pn.prod Pn) :=
    (integrable_finsetSum Finset.univ fun s _ ↦ hprod_int s).const_mul _
  have hdom_int : IntegrableOn
      (fun z ↦ (4 : ℝ) ^ n * Coll.indicator (1 : ((Fin n → E) × (Fin n → E)) → ℝ) z)
      (C ×ˢ C) (Pn.prod Pn) :=
    (((integrable_const (1 : ℝ)).indicator hColl_meas).const_mul ((4 : ℝ) ^ n)).integrableOn
  calc ∫ z in C ×ˢ C, H z ∂(Pn.prod Pn)
      ≤ ∫ z in C ×ˢ C,
          (4 : ℝ) ^ n * Coll.indicator (1 : ((Fin n → E) × (Fin n → E)) → ℝ) z ∂(Pn.prod Pn) :=
        integral_mono_ae hH_int hdom_int hae_bound
    _ = (4 : ℝ) ^ n * ((Pn.prod Pn).restrict (C ×ˢ C)).real Coll := by
        rw [integral_const_mul, integral_indicator_one hColl_meas]
    _ ≤ (4 : ℝ) ^ n * (Pn.prod Pn).real Coll := by
        gcongr; rw [measureReal_restrict_apply hColl_meas]
        exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
    _ ≤ (4 : ℝ) ^ n * ((2 * (n : ℝ)) ^ 2 * ((2 : ℝ)⁻¹) ^ r) := by
        gcongr; exact collisionSet_measureReal_le d st r n

private structure StepBundle (d : ℕ) [NeZero d]
    (T : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ) (k : ℕ) where
  st : DyadicState k
  lastN : ℕ
  hist : Fin k → Σ n : ℕ, {C : Set (Fin n → EuclideanSpace ℝ (Fin d)) //
    IsClosed C ∧ C ⊆ {x | |T n x - 1| ≤ 1 / 3}}
  le_lastN : ∀ j : Fin k, (hist j).1 ≤ lastN
  prob_gt : ∀ j : Fin k,
    1 / 2 + ((2 : ℝ)⁻¹) ^ (k + 2) <
      (Measure.pi fun _ : Fin (hist j).1 ↦ dyadicStateMeasure d st).real (hist j).2.1

private lemma exists_next_stepBundle {d : ℕ} [NeZero d]
    {T : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hTcons : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)), ∀ ε > 0,
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (ν : Measure _)).real
        {x | ε ≤ |T n x - absContFunctional d ν|}) atTop (𝓝 0))
    {k : ℕ} (b : StepBundle d T k) :
    ∃ b' : StepBundle d T (k + 1),
      dyadicSet b'.st.depth b'.st.cells ⊆ dyadicSet b.st.depth b.st.cells ∧
      b.lastN < (b'.hist (Fin.last k)).1 ∧
      ∀ j : Fin k, b'.hist j.castSucc = b.hist j := by
  let E := EuclideanSpace ℝ (Fin d)
  let νk := dyadicStateProb d b.st
  have hαk : absContFunctional d νk = 1 := absContFunctional_dyadicStateProb d b.st
  have htend := hTcons νk (1 / 3) (by positivity)
  rw [hαk] at htend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 8)))
  let nk : ℕ := max N₀ (b.lastN + 1)
  have hnk_gt : b.lastN < nk := Nat.lt_of_succ_le (le_max_right N₀ (b.lastN + 1))
  have htail_lt : (Measure.pi fun _ : Fin nk ↦ dyadicStateMeasure d b.st).real
      {x : Fin nk → E | (1 / 3 : ℝ) ≤ |T nk x - 1|} < 1 / 8 :=
    hN₀ nk (le_max_left N₀ (b.lastN + 1))
  let Pnk : Measure (Fin nk → E) := Measure.pi fun _ : Fin nk ↦ dyadicStateMeasure d b.st
  have _ : IsProbabilityMeasure (dyadicStateMeasure d b.st) :=
    isProbabilityMeasure_dyadicStateMeasure d b.st
  let Ak : Set (Fin nk → E) := {x | |T nk x - 1| ≤ 1 / 3}
  have hAk_meas : MeasurableSet Ak :=
    measurableSet_le (continuous_abs.measurable.comp ((hTm nk).sub measurable_const))
      measurable_const
  have hAk_gt : (7 / 8 : ℝ) < Pnk.real Ak := by
    have hsub : ({x : Fin nk → E | (1 / 3 : ℝ) ≤ |T nk x - 1|})ᶜ ⊆ Ak := fun x hx ↦ by
      change |T nk x - 1| ≤ 1 / 3
      exact le_of_lt (not_le.mp hx)
    have hcompl : Pnk.real ({x : Fin nk → E | (1 / 3 : ℝ) ≤ |T nk x - 1|})ᶜ =
        1 - Pnk.real {x : Fin nk → E | (1 / 3 : ℝ) ≤ |T nk x - 1|} :=
      probReal_compl_eq_one_sub (measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hTm nk).sub measurable_const)))
    linarith [measureReal_mono hsub (measure_ne_top Pnk Ak)]
  have hAk_enn : ENNReal.ofReal (13 / 16 : ℝ) < Pnk Ak := by
    rw [← ofReal_measureReal (measure_ne_top Pnk Ak)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨Ck, hCk_sub, hCk_closed, hCk_gt_enn⟩ :=
    hAk_meas.exists_lt_isClosed_of_ne_top (measure_ne_top Pnk Ak) hAk_enn
  have hCk_gt : 1 / 2 + ((2 : ℝ)⁻¹) ^ (k + 2) < Pnk.real Ck := by
    have h13 : (13 / 16 : ℝ) < Pnk.real Ck := by
      have htr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top Pnk Ck)).mpr
        hCk_gt_enn
      rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htr
    have hpow_le : ((2 : ℝ)⁻¹) ^ (k + 2) ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    norm_num at hpow_le; linarith
  let newHist : Fin (k + 1) → Σ n : ℕ, {C : Set (Fin n → E) //
      IsClosed C ∧ C ⊆ {x | |T n x - 1| ≤ 1 / 3}} :=
    Fin.lastCases ⟨nk, ⟨Ck, hCk_closed, hCk_sub⟩⟩ b.hist
  have hhist_old (j : Fin (k + 1)) :
      1 / 2 + ((2 : ℝ)⁻¹) ^ (k + 2) <
        (Measure.pi fun _ : Fin (newHist j).1 ↦ dyadicStateMeasure d b.st).real
          (newHist j).2.1 := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hl : newHist (Fin.last k) = ⟨nk, ⟨Ck, hCk_closed, hCk_sub⟩⟩ := Fin.lastCases_last
      rw [hl]
      exact hCk_gt
    · have hc : newHist i.castSucc = b.hist i := Fin.lastCases_castSucc i
      rw [hc]
      exact b.prob_gt i
  let Ctot : ℝ := ∑ j : Fin (k + 1), (4 : ℝ) ^ (newHist j).1 * (2 * ((newHist j).1 : ℝ)) ^ 2
  let εk : ℝ := ((2 : ℝ)⁻¹) ^ (k + 3)
  have htend_r : Tendsto (fun r : ℕ ↦ Ctot * ((2 : ℝ)⁻¹) ^ r) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul Ctot
  obtain ⟨r, hr⟩ := (htend_r.eventually (gt_mem_nhds (by positivity : 0 < εk ^ 2))).exists
  let M := 2 ^ (b.st.depth + r)
  have havg_lt :
      ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool, ∑ j : Fin (k + 1),
        ((Measure.pi fun _ : Fin (newHist j).1 ↦
            dyadicStateMeasure d (refineState b.st r s)).real (newHist j).2.1 -
          (Measure.pi fun _ : Fin (newHist j).1 ↦ dyadicStateMeasure d b.st).real
            (newHist j).2.1) ^ 2 < εk ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ j : Fin (k + 1), ((2 : ℝ)⁻¹) ^ M * ∑ s : Fin M → Bool,
            ((Measure.pi fun _ : Fin (newHist j).1 ↦
                dyadicStateMeasure d (refineState b.st r s)).real (newHist j).2.1 -
              (Measure.pi fun _ : Fin (newHist j).1 ↦
                dyadicStateMeasure d b.st).real (newHist j).2.1) ^ 2
        ≤ ∑ j : Fin (k + 1),
            (4 : ℝ) ^ (newHist j).1 * ((2 * ((newHist j).1 : ℝ)) ^ 2 * ((2 : ℝ)⁻¹) ^ r) :=
          Finset.sum_le_sum fun j _ ↦
            avg_refineState_sq_le d b.st r (newHist j).2.2.1.measurableSet
      _ = Ctot * ((2 : ℝ)⁻¹) ^ r := by
          dsimp [Ctot]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ < εk ^ 2 := hr
  have hex_s : ∃ s : Fin M → Bool, ∑ j : Fin (k + 1),
      ((Measure.pi fun _ : Fin (newHist j).1 ↦
          dyadicStateMeasure d (refineState b.st r s)).real (newHist j).2.1 -
        (Measure.pi fun _ : Fin (newHist j).1 ↦ dyadicStateMeasure d b.st).real
          (newHist j).2.1) ^ 2 < εk ^ 2 := by
    by_contra! hall
    refine havg_lt.not_ge ?_
    calc εk ^ 2 = ((2 : ℝ)⁻¹) ^ M * ∑ _ : Fin M → Bool, εk ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_bool_fun M, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hall s) (by positivity)
  obtain ⟨s₀, hs₀⟩ := hex_s
  refine ⟨{
    st := refineState b.st r s₀
    lastN := nk
    hist := newHist
    le_lastN := fun j ↦ Fin.lastCases (by simp [newHist])
      (fun i ↦ by simpa [newHist] using (b.le_lastN i).trans hnk_gt.le) j
    prob_gt := fun j ↦ by
      have hsq_lt := lt_of_le_of_lt
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) hs₀
      have habs_lt :
          |(Measure.pi fun _ : Fin (newHist j).1 ↦
              dyadicStateMeasure d (refineState b.st r s₀)).real (newHist j).2.1 -
            (Measure.pi fun _ : Fin (newHist j).1 ↦
              dyadicStateMeasure d b.st).real (newHist j).2.1| < εk := by
        simpa [abs_of_pos (by positivity : (0 : ℝ) < εk)] using sq_lt_sq.mp hsq_lt
      have hhalf : ((2 : ℝ)⁻¹) ^ (k + 2) - εk = ((2 : ℝ)⁻¹) ^ (k + 1 + 2) := by
        dsimp [εk]
        rw [show k + 1 + 2 = k + 3 by omega, show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
      linarith [(abs_lt.mp habs_lt).1, hhist_old j]
  }, dyadicSet_refineState_subset b.st r s₀, by simpa [newHist] using hnk_gt,
    fun j ↦ by simp [newHist]⟩

/-- In any Euclidean dimension $d \ge 1$, the absolute-continuity indicator functional
$\alpha(\nu) = \mathbf{1}\{\nu \ll \mu\}$ (`absContFunctional d`) cannot be consistently estimated
in probability on the space of Borel probability measures from i.i.d. observations. -/
theorem not_isConsistentlyEstimableOn_absContFunctional (d : ℕ) [NeZero d] :
    ¬ IsConsistentlyEstimableOn
        (Set.univ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (absContFunctional d) := by
  rw [isConsistentlyEstimableOn_iff]
  rintro ⟨T, hTm, hTcons⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hT_univ : ∀ ν : ProbabilityMeasure E, ∀ ε > 0,
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (ν : Measure E)).real
        {x | ε ≤ |T n x - absContFunctional d ν|}) atTop (𝓝 0) :=
    fun ν ↦ hTcons ν (Set.mem_univ ν)
  let initB : StepBundle d T 0 :=
    { st := initDyadicState, lastN := 0, hist := Fin.elim0,
      le_lastN := fun j ↦ Fin.elim0 j, prob_gt := fun j ↦ Fin.elim0 j }
  let seq : (k : ℕ) → StepBundle d T k :=
    Nat.rec initB fun _ bk ↦ Classical.choose (exists_next_stepBundle hTm hT_univ bk)
  have hseq_spec (k : ℕ) := Classical.choose_spec (exists_next_stepBundle hTm hT_univ (seq k))
  let Fset : ℕ → Set ℝ := fun k ↦ dyadicSet (seq k).st.depth (seq k).st.cells
  have hF_anti : Antitone Fset := antitone_nat_of_succ_le fun k ↦ (hseq_spec k).1
  let Pseq : ℕ → ProbabilityMeasure E := fun k ↦ dyadicStateProb d (seq k).st
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range Pseq} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
      ⟨unitCube d, isCompact_unitCube d, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have h0 : (Pseq k : Measure E) (unitCube d)ᶜ = 0 := by
      change dyadicStateMeasure d (seq k).st (unitCube d)ᶜ = 0
      rw [dyadicStateMeasure, smul_apply, smul_eq_mul,
        Measure.restrict_apply (isCompact_unitCube d).isClosed.measurableSet.compl,
        Set.disjoint_iff_inter_eq_empty.mp
          (disjoint_compl_left.mono_right (cubeCyl_subset_unitCube _ _)),
        measure_empty, mul_zero]
    simp [h0]
  obtain ⟨Pinf, _, sub, hsub_mono, hP_tend⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact
      fun k ↦ subset_closure (Set.mem_range_self k)
  have hPinf_cyl (m : ℕ) : (Pinf : Measure E) (cubeCyl d (Fset m)) = 1 := by
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP_tend
      (isClosed_cubeCyl (d := d) (F := Fset m) (isClosed_dyadicSet _ _))
    have hev1 : ∀ᶠ l in atTop, ((Pseq ∘ sub) l : Measure E) (cubeCyl d (Fset m)) = 1 := by
      filter_upwards [eventually_ge_atTop m] with l hl
      have hsub_set : cubeCyl d (Fset (sub l)) ⊆ cubeCyl d (Fset m) :=
        Set.inter_subset_inter_right _ (fun x hx ↦ hF_anti (hl.trans hsub_mono.le_apply) hx)
      refine le_antisymm prob_le_one ?_
      have hfull : (Pseq (sub l) : Measure E) (cubeCyl d (Fset (sub l))) = 1 := by
        have huniv : dyadicStateMeasure d (seq (sub l)).st Set.univ = 1 :=
          (isProbabilityMeasure_dyadicStateMeasure d (seq (sub l)).st).measure_univ
        change dyadicStateMeasure d (seq (sub l)).st (cubeCyl d (Fset (sub l))) = 1
        rw [← huniv, dyadicStateMeasure, smul_apply, smul_apply,
          Measure.restrict_apply (measurableSet_cubeCyl (isClosed_dyadicSet _ _).measurableSet),
          Measure.restrict_apply MeasurableSet.univ, Set.inter_self, Set.univ_inter]
      exact hfull ▸ measure_mono hsub_set
    rw [limsup_congr hev1, limsup_const] at hlimsup
    exact le_antisymm prob_le_one hlimsup
  have hα_inf : absContFunctional d Pinf = 0 := by
    classical
    rw [absContFunctional_def]; split_ifs with hac
    · exfalso
      let S_inf : Set E := ⋂ m : ℕ, cubeCyl d (Fset m)
      have hS_anti : Antitone fun m : ℕ ↦ cubeCyl d (Fset m) :=
        fun _ _ hm ↦ Set.inter_subset_inter_right _ (fun _ hx ↦ hF_anti hm hx)
      have hS_nm (ρ : Measure E) (m : ℕ) : NullMeasurableSet (cubeCyl d (Fset m)) ρ :=
        (isClosed_cubeCyl (isClosed_dyadicSet _ _)).measurableSet.nullMeasurableSet
      have hvol_m (m : ℕ) : volume (cubeCyl d (Fset m)) = ((2 : ℝ≥0∞) ^ m)⁻¹ :=
        (volume_cubeCyl (isClosed_dyadicSet _ _).measurableSet
          (dyadicSet_subset_unitIcc _ _)).trans (volume_dyadicState_set (seq m).st)
      have hvol_tend : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0∞) ^ m)⁻¹) atTop (𝓝 0) := by
        simp_rw [ENNReal.inv_pow]
        exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      have hvol_zero : volume S_inf = 0 :=
        tendsto_nhds_unique
          (tendsto_measure_iInter_atTop (hS_nm volume) hS_anti
            ⟨0, by rw [hvol_m 0]; exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)⟩)
          (hvol_tend.congr fun m ↦ (hvol_m m).symm)
      have hPinf_one : (Pinf : Measure E) S_inf = 1 :=
        tendsto_nhds_unique
          (tendsto_measure_iInter_atTop (hS_nm (Pinf : Measure E)) hS_anti
            ⟨0, measure_ne_top _ _⟩)
          (tendsto_const_nhds.congr fun m ↦ (hPinf_cyl m).symm)
      exact one_ne_zero (hPinf_one.symm.trans (hac hvol_zero))
    · rfl
  let item : ℕ → Σ n : ℕ, {C : Set (Fin n → E) //
      IsClosed C ∧ C ⊆ {x | |T n x - 1| ≤ 1 / 3}} :=
    fun j ↦ (seq (j + 1)).hist (Fin.last j)
  have hn_strict : StrictMono fun j : ℕ ↦ (item j).1 :=
    strictMono_nat_of_lt_succ fun j ↦
      lt_of_le_of_lt ((seq (j + 1)).le_lastN (Fin.last j)) (hseq_spec (j + 1)).2.1
  have hitem_persist : ∀ {j k : ℕ} (_ : j + 1 ≤ k),
      ∃ idx : Fin k, (seq k).hist idx = item j := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨Fin.last j, rfl⟩
    | succ k _ ih =>
      obtain ⟨idx, hidx⟩ := ih
      exact ⟨idx.castSucc, ((hseq_spec k).2.2 idx).trans hidx⟩
  have hPinf_half (j : ℕ) :
      (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin (item j).1 ↦ (Pinf : Measure E)).real
        {x : Fin (item j).1 → E | (1 / 3 : ℝ) ≤ |T (item j).1 x - absContFunctional d Pinf|} := by
    have hpi_tend : Tendsto
        (fun l : ℕ ↦ ProbabilityMeasure.pi fun _ : Fin (item j).1 ↦ Pseq (sub l)) atTop
        (𝓝 (ProbabilityMeasure.pi fun _ : Fin (item j).1 ↦ Pinf)) :=
      (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun _ ↦ hP_tend)
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hpi_tend (item j).2.2.1
    have hev_half : ∀ᶠ l in atTop,
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          ((ProbabilityMeasure.pi fun _ : Fin (item j).1 ↦ Pseq (sub l)) :
            Measure (Fin (item j).1 → E)) (item j).2.1 := by
      filter_upwards [eventually_ge_atTop (j + 1)] with l hl
      obtain ⟨idx, hidx⟩ := hitem_persist (hl.trans hsub_mono.le_apply)
      have hgt : 1 / 2 + ((2 : ℝ)⁻¹) ^ (sub l + 2) <
          (Measure.pi fun _ : Fin (item j).1 ↦ dyadicStateMeasure d (seq (sub l)).st).real
            (item j).2.1 := by
        have h := (seq (sub l)).prob_gt idx
        rwa [hidx] at h
      have hhalf_lt : (1 / 2 : ℝ) <
          (Measure.pi fun _ : Fin (item j).1 ↦ dyadicStateMeasure d (seq (sub l)).st).real
            (item j).2.1 := by
        have : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (sub l + 2) := by positivity
        linarith
      rw [← ofReal_measureReal (measure_ne_top _ (item j).2.1)]
      exact ENNReal.ofReal_le_ofReal hhalf_lt.le
    have hCj_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤
        (Measure.pi fun _ : Fin (item j).1 ↦ (Pinf : Measure E)) (item j).2.1 :=
      (le_limsup_of_frequently_le hev_half.frequently
        ⟨1, by simp only [eventually_map]; exact Eventually.of_forall fun _ ↦ prob_le_one⟩).trans
        hlimsup
    have hCj_real : (1 / 2 : ℝ) ≤
        (Measure.pi fun _ : Fin (item j).1 ↦ (Pinf : Measure E)).real (item j).2.1 := by
      have htr := ENNReal.toReal_mono (measure_ne_top _ _) hCj_ge
      rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htr
    refine hCj_real.trans (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _))
    have hx1 : |T (item j).1 x - 1| ≤ 1 / 3 := (item j).2.2.2 hx
    simp only [Set.mem_ofPred_eq, hα_inf, sub_zero]
    have hge : 2 / 3 ≤ T (item j).1 x := by linarith [(abs_le.mp hx1).1]
    linarith [hge.trans (le_abs_self _)]
  have hlim_zero := (hT_univ Pinf (1 / 3) (by positivity)).comp hn_strict.tendsto_atTop
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hlim_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 4)))
  have hJ0 : (Measure.pi fun _ : Fin (item J).1 ↦ (Pinf : Measure E)).real
      {x : Fin (item J).1 → E | (1 / 3 : ℝ) ≤ |T (item J).1 x - absContFunctional d Pinf|} <
      1 / 4 := hJ J le_rfl
  linarith [hPinf_half J, hJ0]

/-- Almost-sure corollary: in any Euclidean dimension $d \ge 1$, the absolute-continuity indicator
functional $\alpha(\nu) = \mathbf{1}\{\nu \ll \mu\}$ (`absContFunctional d`) cannot be almost-surely
consistently estimated from an infinite i.i.d. sequence. -/
theorem not_isASConsistentlyEstimableOn_absContFunctional (d : ℕ) [NeZero d] :
    ¬ IsASConsistentlyEstimableOn
        (Set.univ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
        (absContFunctional d) :=
  fun h ↦ not_isConsistentlyEstimableOn_absContFunctional d h.isConsistentlyEstimableOn

end AbsContNonEstimable

end Papers.arxiv_2306_16295
