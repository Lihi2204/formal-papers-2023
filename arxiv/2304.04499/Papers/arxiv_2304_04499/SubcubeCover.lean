module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "A note on the weak Harnack inequality for unbounded minimizers of
   elliptic functionals with generalized Orlicz growth", arXiv:2304.04499,
   https://arxiv.org/abs/2304.04499, DOI: https://doi.org/10.1007/s10231-025-01553-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Section 3 Geometric Helper: Dense Open-Subcube Partition of a Ball

Provides the pigeonhole subcube-partition lemma `exists_dense_openCube_of_ball` used in the proof
of Lemma 3.1 (`lem3_1`) and its full-ball variant (`lem3_1_ball`) in
Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

private def subcubeCenter {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (m : ℕ)
    (i : Fin n → Fin m) : Fin n → ℝ :=
  fun j => c j - r + (2 * (i j : ℝ) + 1) * (r / m)

private def subcube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) (m : ℕ)
    (i : Fin n → Fin m) : Opens (EuclideanSpace ℝ (Fin n)) :=
  openCube (subcubeCenter c r m i) (r / m)

private lemma subcube_le {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    (i : Fin n → Fin m) : subcube c r m i ≤ openCube c r := by
  intro x hx
  dsimp only [subcube] at hx
  rw [← SetLike.mem_coe] at hx ⊢
  have hrm : 0 < r / m := div_pos hr (Nat.cast_pos.2 hm)
  rw [mem_openCube_iff_forall hrm] at hx
  rw [mem_openCube_iff_forall hr]
  intro j
  have hxj := hx j
  have hi_nonneg : (0 : ℝ) ≤ (i j : ℕ) := Nat.cast_nonneg _
  have hi_le : ((i j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (i j).isLt
  have hlo : r / m ≤ (2 * (i j : ℝ) + 1) * (r / m) := by nlinarith
  have hhi : (2 * (i j : ℝ) + 1) * (r / m) ≤ (2 * (m : ℝ) - 1) * (r / m) := by
    gcongr; linarith
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have heq : (2 * (m : ℝ) - 1) * (r / m) = 2 * r - r / m := by field_simp [hm_ne]
  rw [abs_sub_lt_iff] at hxj ⊢
  dsimp only [subcubeCenter] at hxj
  constructor <;> linarith

private lemma pairwiseDisjoint_subcube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint fun i : Fin n → Fin m =>
      (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  dsimp only [subcube] at hx₁ hx₂
  have hrm : 0 < r / m := div_pos hr (Nat.cast_pos.2 hm)
  rw [mem_openCube_iff_forall hrm] at hx₁ hx₂
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hdiff_ge : (1 : ℝ) ≤ |(i₁ j : ℝ) - (i₂ j : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · have : ((i₁ j : ℕ) : ℝ) + 1 ≤ (i₂ j : ℕ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((i₂ j : ℕ) : ℝ) + 1 ≤ (i₁ j : ℕ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hc_ge : 2 * (r / m) ≤ |subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j| := by
    have heq : subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j =
        2 * ((i₁ j : ℝ) - (i₂ j : ℝ)) * (r / m) := by dsimp only [subcubeCenter]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hrm]
    calc 2 * (r / m) = 2 * 1 * (r / m) := by ring
      _ ≤ 2 * |(i₁ j : ℝ) - (i₂ j : ℝ)| * (r / m) := by gcongr
  have hlt : |subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j| < 2 * (r / m) := by
    rw [show subcubeCenter c r m i₁ j - subcubeCenter c r m i₂ j =
      (x.ofLp j - subcubeCenter c r m i₂ j) - (x.ofLp j - subcubeCenter c r m i₁ j) by ring]
    exact (abs_sub _ _).trans_lt (by linarith [hx₁ j, hx₂ j])
  linarith

private lemma ae_eq_iUnion_subcube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : 0 < m) :
    (⋃ i : Fin n → Fin m, (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      (openCube c r : Set (EuclideanSpace ℝ (Fin n))) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin n → Fin m, (subcube c r m i : Set _)
  let Q : Set (EuclideanSpace ℝ (Fin n)) := (openCube c r : Set _)
  have hUQ : U ⊆ Q := iUnion_subset fun i => subcube_le c hr hm i
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun i => (subcube c r m i).isOpen.measurableSet
  have hrm : 0 < r / m := div_pos hr (Nat.cast_pos.2 hm)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hvolU : volume U = volume Q := by
    rw [measure_iUnion (pairwiseDisjoint_subcube c hr hm)
      fun i => (subcube c r m i).isOpen.measurableSet, tsum_fintype]
    have hterm : ∀ i : Fin n → Fin m,
        volume (subcube c r m i : Set (EuclideanSpace ℝ (Fin n))) =
          ENNReal.ofReal ((2 * (r / m)) ^ n) := fun i =>
      volume_openCube (subcubeCenter c r m i) hrm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ← ENNReal.ofReal_mul (by positivity), volume_openCube c hr, ← mul_pow]
    congr 2; field_simp [hm_ne]
  have hU_top : volume U ≠ ⊤ := by rw [hvolU, volume_openCube c hr]; exact ENNReal.ofReal_ne_top
  rw [ae_eq_set]
  exact ⟨by rw [sdiff_eq_empty.2 hUQ, measure_empty],
    by rw [measure_sdiff hUQ hU_meas.nullMeasurableSet hU_top, hvolU, tsub_self]⟩

private lemma measureReal_restrict_openCube_eq_sum {n : ℕ} (c : Fin n → ℝ) {r : ℝ}
    (hr : 0 < r) {m : ℕ} (hm : 0 < m) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) :
    (volume.restrict (openCube c r : Set (EuclideanSpace ℝ (Fin n)))).real S =
      ∑ i : Fin n → Fin m,
        (volume.restrict (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))).real S := by
  rw [Measure.restrict_congr_set (ae_eq_iUnion_subcube c hr hm).symm, measureReal_def,
    Measure.restrict_apply hS, inter_iUnion]
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin n → Fin m =>
      S ∩ (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) :=
    (pairwiseDisjoint_subcube c hr hm).mono
      fun _ _ h => h.mono inter_subset_right inter_subset_right
  have hmeas : ∀ i : Fin n → Fin m,
      MeasurableSet (S ∩ (subcube c r m i : Set (EuclideanSpace ℝ (Fin n)))) := fun i =>
    hS.inter (subcube c r m i).isOpen.measurableSet
  rw [measure_iUnion hdisj hmeas, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_; rw [measureReal_def, Measure.restrict_apply hS]
  · intro i _
    exact (measure_mono inter_subset_right |>.trans_lt (isBounded_openCube _ _).measure_lt_top).ne

private lemma volume_real_ball_eq_aux {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- Partitioning the circumscribed open cube of `ball x₀ r₀` into `m ^ n` subcubes of half-edge
`r₀ / m` produces a dense subcube intersecting `ball x₀ r₀`. -/
lemma exists_dense_openCube_of_ball {n : ℕ} [NeZero n]
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 < r₀) {m : ℕ} (hm : 0 < m)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) {α : ℝ} (hα : 0 < α)
    (hmeas : α * volume.real (ball x₀ r₀) ≤ (volume.restrict (ball x₀ r₀)).real S) :
    ∃ c_i : Fin n → ℝ, ∃ z ∈ (openCube c_i (r₀ / m) : Set _) ∩ ball x₀ r₀,
      (openCube c_i (r₀ / m) : Set _) ⊆ ball z (2 * Real.sqrt n * (r₀ / m)) ∧
      (α * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n) *
          volume.real (openCube c_i (r₀ / m) : Set (EuclideanSpace ℝ (Fin n))) ≤
        (volume.restrict (openCube c_i (r₀ / m) : Set (EuclideanSpace ℝ (Fin n)))).real
          (ball x₀ r₀ ∩ S) := by
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hs_pos : 0 < r₀ / m := div_pos hr₀ hm_real
  let Qi := subcube x₀.ofLp r₀ m
  let QiS : (Fin n → Fin m) → Set (EuclideanSpace ℝ (Fin n)) := fun i => (Qi i : Set _)
  have hB_sub : ball x₀ r₀ ⊆ (openCube x₀.ofLp r₀ : Set _) := ball_subset_openCube_ofLp x₀ r₀
  have hmeas_split : (volume.restrict (ball x₀ r₀)).real S =
      ∑ i : Fin n → Fin m, (volume.restrict (QiS i)).real (ball x₀ r₀ ∩ S) := by
    have heq : (volume.restrict (ball x₀ r₀)).real S =
        (volume.restrict (openCube x₀.ofLp r₀ : Set _)).real (ball x₀ r₀ ∩ S) := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply hS,
        Measure.restrict_apply (measurableSet_ball.inter hS)]
      congr 2; ext x
      exact ⟨fun hx => ⟨⟨hx.2, hx.1⟩, hB_sub hx.2⟩, fun hx => ⟨hx.1.2, hx.1.1⟩⟩
    rw [heq]
    exact measureReal_restrict_openCube_eq_sum x₀.ofLp hr₀ hm (measurableSet_ball.inter hS)
  have hsum_ge : ∑ _i : Fin n → Fin m, (α * volume.real (ball x₀ r₀)) / (m : ℝ) ^ n ≤
      ∑ i : Fin n → Fin m, (volume.restrict (QiS i)).real (ball x₀ r₀ ∩ S) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ (pow_pos hm_real n).ne']
    exact hmeas.trans_eq hmeas_split
  have : Nonempty (Fin n → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  obtain ⟨i₀, _, hi₀_ge⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_ge
  have hvolB : volume.real (ball x₀ r₀) = ω * r₀ ^ n := by
    rw [volume_real_ball_eq_aux x₀ hr₀]; ring
  have hvolQi : volume.real (QiS i₀) = (2 * (r₀ / m)) ^ n := by
    dsimp only [QiS, Qi, subcube]
    rw [measureReal_def, volume_openCube (subcubeCenter x₀.ofLp r₀ m i₀) hs_pos,
      ENNReal.toReal_ofReal (by positivity)]
  have hcoeff : (α * ω / 2 ^ n) * volume.real (QiS i₀) =
      (α * volume.real (ball x₀ r₀)) / (m : ℝ) ^ n := by
    rw [hvolQi, hvolB, mul_pow, div_pow]; field_simp
  have hi₀_dense : (α * ω / 2 ^ n) * volume.real (QiS i₀) ≤
      (volume.restrict (QiS i₀)).real (ball x₀ r₀ ∩ S) := hcoeff.symm ▸ hi₀_ge
  have hi₀_ne : (QiS i₀ ∩ ball x₀ r₀).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hinter : (ball x₀ r₀ ∩ S) ∩ QiS i₀ = ∅ := by
      ext x; exact ⟨fun hx => (Set.eq_empty_iff_forall_notMem.1 hemp x) ⟨hx.2, hx.1.1⟩,
        fun hx => hx.elim⟩
    have h0 : (volume.restrict (QiS i₀)).real (ball x₀ r₀ ∩ S) = 0 := by
      rw [measureReal_def, Measure.restrict_apply (measurableSet_ball.inter hS), hinter,
        measure_empty, ENNReal.toReal_zero]
    have hpos : 0 < (α * ω / 2 ^ n) * volume.real (QiS i₀) := by rw [hvolQi]; positivity
    linarith
  obtain ⟨z, hz_Qi, hz_B⟩ := hi₀_ne
  refine ⟨subcubeCenter x₀.ofLp r₀ m i₀, z, ⟨hz_Qi, hz_B⟩, fun x hx => ?_, hi₀_dense⟩
  rw [mem_ball]
  exact dist_lt_of_mem_openCube hx hz_Qi

end Papers.arxiv_2304_04499
