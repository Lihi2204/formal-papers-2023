module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import Papers.arxiv_2304_02882.AnisotropicBoxes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Anisotropic Frostman Lemma, Boundary Vanishing, and Riesz Energy Bound

## Main declarations

- `Papers.arxiv_2304_02882.exists_aniso_frostman_measure_of_isCompact`: anisotropic Frostman
  measure existence on compact subsets of `EuclideanSpace ℝ (Fin d)` for all `0 ≤ s`, obeying
  `ϑ (interior (Q.toSet n)) ≤ ENNReal.ofReal (Q.length ^ s)` and
  `ϑ (Q.toSet n) ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (Q.length ^ s)`.
- `Papers.arxiv_2304_02882.anisoBox_frontier_null_of_frostman`: vanishing of anisotropic
  Frostman measures on box frontiers for `anisoSum n - 1 < s`.
- `Papers.arxiv_2304_02882.anisoEnergyConst`, `anisoEnergyConst_def`, `anisoEnergyConst_pos`,
  `anisoEnergyConst_anti`: constant `E(t) = 6^d / (1 - 2^{-t})`, positivity, and antitonicity.
- `Papers.arxiv_2304_02882.rieszEnergy_le_of_aniso_frostman`: quantitative upper bound on
  `rieszEnergy σ ϑ` on `closedUnitCube d` for `σ + anisoSum n - d < s` (generalizing the source
  statement by omitting the unused ambient hypotheses `1 ≤ d` and `σ < d`).
- `Papers.arxiv_2304_02882.exists_aniso_frostman_witness_closedUnitCube_two`,
  `anisoBox_frontier_pos_critical_witness`, `rieszEnergy_eq_top_critical_witness`: positive and
  critical-threshold negative witnesses in `EuclideanSpace ℝ (Fin 2)` with `n = ![1, 2]`.

## Source correspondence

All anchors refer to `main.tex` (`2025-08-20`):
- `\label{alternate Frostman}` (Section 8.1, lines 1048–1050; Appendix 10.3.3, lines 1448–1486):
  `exists_aniso_frostman_measure_of_isCompact` (and
  `exists_aniso_frostman_measure_exact_of_isCompact` in `MeasureConstruction.lean` for
  `anisoSum n - 1 < s`).
- `\label{zero on boundary}` (Section 8.2.2, lines 1165–1189):
  `anisoBox_frontier_null_of_frostman`.
- `\label{energy bound}` (Section 8.1, lines 1054–1059; Appendix 10.3.4, lines 1489–1525):
  `anisoEnergyConst`, `anisoEnergyConst_pos`, `anisoEnergyConst_anti`,
  `rieszEnergy_le_of_aniso_frostman`.

## Formalization Notes

In Appendix 10.3.3 (line 1481), the proof of Lemma 8.3 passes from
`ϑ^j(Q) ≤ ℓ(Q)^s` along a weak-* limit `ϑ^{j_m} ⇀ ϑ` directly to `ϑ(Q) ≤ ℓ(Q)^s` on half-open
boxes `Q ∈ 𝒟*`, which are not open (`exists_tendsto_measure_halfOpen_anisoBox_portmanteau_fails` in
`MainResults.lean`). Applying Portmanteau lower semicontinuity to `interior (Q.toSet n)` and the
`3^d`-box open halo yields `ϑ (interior (Q.toSet n)) ≤ ENNReal.ofReal (Q.length ^ s)` and
`ϑ (Q.toSet n) ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (Q.length ^ s)` for all `0 ≤ s`
(`exists_aniso_frostman_measure_of_isCompact`), while combining this with
`anisoBox_frontier_null_of_frostman` recovers the exact unit-constant bound
`ϑ (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s)` for all `anisoSum n - 1 < s`
(`exists_aniso_frostman_measure_exact_of_isCompact` in `MeasureConstruction.lean`), covering the
entire regime `s > σ + anisoSum n - d > anisoSum n - 1` required in Section 8.2.2.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_02882

/-! ### Dyadic power helpers, box topology, halos, and coarse-scale covers -/

section BoxGeometry
private lemma zpow_neg_mul_mul_zpow {a b : ℤ} : (2 : ℝ) ^ (-a * b) * (2 : ℝ) ^ (a * b) = 1 := by
  rw [← zpow_add₀ (by norm_num), show -a * b + a * b = 0 by ring, zpow_zero]
private lemma mul_zpow_neg_mul_cancel {x y : ℝ} {a b : ℤ} :
    x * (y * (2 : ℝ) ^ (-a * b)) * (2 : ℝ) ^ (a * b) = x * y := by
  rw [mul_assoc, mul_assoc, zpow_neg_mul_mul_zpow, mul_one]
private lemma zpow_neg_mul_cancel_left {y : ℝ} {a b : ℤ} :
    y * (2 : ℝ) ^ (-a * b) * (2 : ℝ) ^ (a * b) = y := by
  rw [mul_assoc, zpow_neg_mul_mul_zpow, mul_one]
private lemma le_floor_mul_zpow {x : ℝ} {a b c : ℤ}
    (ha : (c : ℝ) * (2 : ℝ) ^ (-a * b) ≤ x) :
    c ≤ ⌊x * (2 : ℝ) ^ (a * b)⌋ := by
  refine Int.le_floor.mpr ?_
  have hmul := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (a * b))
  rwa [zpow_neg_mul_cancel_left] at hmul
private lemma floor_mul_zpow_lt {x : ℝ} {a b c : ℤ}
    (ha : x < (c : ℝ) * (2 : ℝ) ^ (-a * b)) :
    ⌊x * (2 : ℝ) ^ (a * b)⌋ < c := by
  refine Int.floor_lt.mpr ?_
  have hmul := mul_lt_mul_of_pos_right ha (by positivity : (0 : ℝ) < (2 : ℝ) ^ (a * b))
  rwa [zpow_neg_mul_cancel_left] at hmul
private lemma anisoBox_length_rpow {d : ℕ} (Q : AnisoBox d) (s : ℝ) :
    Q.length ^ s = (2 : ℝ) ^ (-(Q.level : ℝ) * s) := by
  rw [AnisoBox.length_def, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_neg]
private lemma anisoBox_length_rpow_le_of_level_le {d : ℕ} {Q₁ Q₂ : AnisoBox d}
    (h : Q₂.level ≤ Q₁.level) {s : ℝ} (hs : 0 ≤ s) :
    Q₁.length ^ s ≤ Q₂.length ^ s := by
  refine Real.rpow_le_rpow Q₁.length_pos.le ?_ hs
  simp only [AnisoBox.length_def]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
private lemma isOpen_boxIoo {d : ℕ} (a b : Fin d → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Ioo (a i) (b i)} := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Ioo (a i) (b i)} =
      e ⁻¹' Set.univ.pi (fun i ↦ Ioo (a i) (b i)) := by ext x; simp [e]
  rw [heq]; exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous
private def boxOpenSet {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (Q.origin n i) (Q.origin n i + Q.sideLen n i)}
private lemma isOpen_boxOpenSet {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) :
    IsOpen (boxOpenSet n Q) := isOpen_boxIoo _ _
private lemma interior_toSet_eq_boxOpenSet {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) :
    interior (Q.toSet n) = boxOpenSet n Q := by
  refine subset_antisymm ?_
    (interior_maximal (fun _ hx i ↦ Ioo_subset_Ico_self (hx i)) (isOpen_boxOpenSet n Q))
  intro x hx i
  have hxQ : x ∈ Q.toSet n := interior_subset hx
  classical
  let φ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)
  have hφ_cont : Continuous φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using continuous_id'
      · simpa [hji] using continuous_const)
  have hpre : φ ⁻¹' Q.toSet n = Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i) := by
    ext t; simp only [mem_preimage, AnisoBox.mem_toSet_iff, φ]
    refine ⟨fun h ↦ by simpa using h i, fun ht j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using ht
    · simpa [hji] using hxQ j
  have hnhds : Ico (Q.origin n i) (Q.origin n i + Q.sideLen n i) ∈ 𝓝 (x i) := by
    rw [← hpre]; exact hφ_cont.continuousAt ((by ext j; simp [φ] : φ (x i) = x).symm ▸
      mem_interior_iff_mem_nhds.mp hx)
  simpa [interior_Ico] using mem_interior_iff_mem_nhds.mpr hnhds
private lemma mem_frontier_toSet_iff {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier (Q.toSet n) ↔
      x ∈ closure (Q.toSet n) ∧
        ∃ i : Fin d, x i = Q.origin n i ∨ x i = Q.origin n i + Q.sideLen n i := by
  rw [frontier, Set.mem_sdiff, interior_toSet_eq_boxOpenSet, Q.closure_toSet]
  change (∀ i : Fin d, x i ∈ Icc (Q.origin n i) (Q.origin n i + Q.sideLen n i)) ∧
      ¬ (∀ i : Fin d, x i ∈ Ioo (Q.origin n i) (Q.origin n i + Q.sideLen n i)) ↔ _
  simp only [mem_Icc, mem_Ioo, not_forall, not_and_or, not_lt]
  refine ⟨fun ⟨hcl, ⟨i, hi⟩⟩ ↦ ⟨hcl, i, hi.elim (fun h ↦ Or.inl (le_antisymm h (hcl i).1))
    (fun h ↦ Or.inr (le_antisymm (hcl i).2 h))⟩,
    fun ⟨hcl, i, hi⟩ ↦ ⟨hcl, i, hi.elim (fun h ↦ Or.inl (le_of_eq h))
      (fun h ↦ Or.inr (le_of_eq h.symm))⟩⟩
private def boxHalo {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (Q.origin n i - Q.sideLen n i) (Q.origin n i + 2 * Q.sideLen n i)}
private lemma isOpen_boxHalo {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) : IsOpen (boxHalo n Q) :=
  isOpen_boxIoo _ _
private lemma toSet_subset_boxHalo {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) :
    Q.toSet n ⊆ boxHalo n Q := fun _ hx i ↦ by
  have hs := Q.sideLen_pos n i; have hxi := hx i
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
private def boxNeighbors {d : ℕ} (Q : AnisoBox d) : Finset (AnisoBox d) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) 1).image
    (fun δ ↦ ⟨Q.level, fun i ↦ Q.coord i + δ i⟩)
private lemma card_boxNeighbors_le {d : ℕ} (Q : AnisoBox d) : (boxNeighbors Q).card ≤ 3 ^ d := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]; simp [show (Finset.Icc (-1 : ℤ) 1).card = 3 by decide]
private lemma level_of_mem_boxNeighbors {d : ℕ} {Q R : AnisoBox d} (hR : R ∈ boxNeighbors Q) :
    R.level = Q.level := by
  rw [boxNeighbors, Finset.mem_image] at hR; obtain ⟨_, _, rfl⟩ := hR; rfl
private lemma boxHalo_subset_iUnion_boxNeighbors {d : ℕ} (n : Fin d → ℕ) (Q : AnisoBox d) :
    boxHalo n Q ⊆ ⋃ R ∈ boxNeighbors Q, R.toSet n := fun x hx ↦ by
  let R := AnisoBox.ofPoint n Q.level x
  refine mem_iUnion₂.mpr ⟨R, Finset.mem_image.mpr ⟨fun i ↦ R.coord i - Q.coord i,
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_,
    AnisoBox.ext rfl (funext fun i ↦ by simp)⟩, AnisoBox.mem_ofPoint n Q.level x⟩
  have hxi := hx i
  simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, mem_Ioo] at hxi
  have hfl1 : Q.coord i - 1 ≤ R.coord i := le_floor_mul_zpow (by push_cast; linarith [hxi.1])
  have hfl2 : R.coord i < Q.coord i + 2 := floor_mul_zpow_lt (by push_cast; linarith [hxi.2])
  omega
private def boxBall {d : ℕ} (n : Fin d → ℕ) (J : ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (-(2 : ℝ) ^ (-(n i : ℤ) * J)) ((2 : ℝ) ^ (-(n i : ℤ) * J))}
private def coarseBoxes {d : ℕ} (J : ℤ) : Finset (AnisoBox d) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) 0).image (fun c ↦ ⟨J, c⟩)
private lemma card_coarseBoxes_le {d : ℕ} (J : ℤ) : (coarseBoxes (d := d) J).card ≤ 2 ^ d := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]; simp [show (Finset.Icc (-1 : ℤ) 0).card = 2 by decide]
private lemma level_of_mem_coarseBoxes {d : ℕ} {J : ℤ} {Q : AnisoBox d} (hQ : Q ∈ coarseBoxes J) :
    Q.level = J := by
  rw [coarseBoxes, Finset.mem_image] at hQ; obtain ⟨_, _, rfl⟩ := hQ; rfl
private lemma boxBall_subset_iUnion_coarseBoxes {d : ℕ} (n : Fin d → ℕ) (J : ℤ) :
    boxBall n J ⊆ ⋃ Q ∈ coarseBoxes J, Q.toSet n := fun x hx ↦ by
  let Q := AnisoBox.ofPoint n J x
  refine mem_iUnion₂.mpr ⟨Q, Finset.mem_image.mpr ⟨Q.coord,
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, AnisoBox.ext rfl rfl⟩,
    AnisoBox.mem_ofPoint n J x⟩
  have hxi : -(2 : ℝ) ^ (-(n i : ℤ) * J) < x i ∧ x i < (2 : ℝ) ^ (-(n i : ℤ) * J) := hx i
  have hfl1 : (-1 : ℤ) ≤ Q.coord i := le_floor_mul_zpow (by push_cast; linarith [hxi.1])
  have hfl2 : Q.coord i < (1 : ℤ) := floor_mul_zpow_lt (by push_cast; linarith [hxi.2])
  omega
private lemma exists_coarse_level_subset_boxBall {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E) :
    ∃ J : ℤ, E ⊆ boxBall n J := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
  refine ⟨-(M : ℤ), fun x hx i ↦ ?_⟩
  have hxi : |x i| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans
      (by have := hR hx; rwa [Metric.mem_closedBall, dist_zero_right] at this)
  have hRM : R < (2 : ℝ) ^ M :=
    (le_max_left R 0).trans_lt (hM.trans (by exact_mod_cast Nat.lt_two_pow_self))
  have hle_pow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (-(n i : ℤ) * -(M : ℤ)) := by
    rw [← zpow_natCast]; refine zpow_le_zpow_right₀ (by norm_num) ?_
    have hmulZ : (M : ℤ) ≤ (n i : ℤ) * (M : ℤ) :=
      by exact_mod_cast (by have := Nat.mul_le_mul_right M (hn i); omega : M ≤ n i * M)
    linarith
  exact abs_lt.mp (hxi.trans_lt (hRM.trans_le hle_pow))
private lemma boxBall_inter_toSet_of_level_le {d : ℕ} (n : Fin d → ℕ) {J : ℤ} {Q : AnisoBox d}
    (hQJ : Q.level ≤ J) :
    (Disjoint (boxBall n J) (Q.toSet n) ∧ Disjoint (boxBall n J) (interior (Q.toSet n))) ∨
      (boxBall n J ∩ Q.toSet n ⊆ (AnisoBox.mk J Q.coord).toSet n ∧
        boxBall n J ∩ interior (Q.toSet n) ⊆ interior ((AnisoBox.mk J Q.coord).toSet n)) := by
  by_cases hcoord : ∀ i : Fin d, Q.coord i ∈ Finset.Icc (-1 : ℤ) 0
  · right
    have hcase : ∀ i : Fin d, Q.coord i = -1 ∨ Q.coord i = 0 := fun i ↦ by
      have := Finset.mem_Icc.mp (hcoord i); omega
    refine ⟨fun x ⟨hxB, hxQ⟩ i ↦ ?_, fun x ⟨hxB, hxQ⟩ ↦ ?_⟩
    · have hBi : -(2 : ℝ) ^ (-(n i : ℤ) * J) < x i ∧ x i < (2 : ℝ) ^ (-(n i : ℤ) * J) := hxB i
      have hQi := hxQ i
      simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, mem_Ico] at hQi ⊢
      rcases hcase i with hc | hc <;> rw [hc] at hQi ⊢
      · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_add_cancel] at hQi ⊢
        exact ⟨hBi.1.le, hQi.2⟩
      · simp only [Int.cast_zero, zero_mul, zero_add] at hQi ⊢; exact ⟨hQi.1, hBi.2⟩
    · rw [interior_toSet_eq_boxOpenSet] at hxQ ⊢; intro i
      have hBi : -(2 : ℝ) ^ (-(n i : ℤ) * J) < x i ∧ x i < (2 : ℝ) ^ (-(n i : ℤ) * J) := hxB i
      have hQi := hxQ i
      simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, mem_Ioo] at hQi ⊢
      rcases hcase i with hc | hc <;> rw [hc] at hQi ⊢
      · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_add_cancel] at hQi ⊢
        exact ⟨hBi.1, hQi.2⟩
      · simp only [Int.cast_zero, zero_mul, zero_add] at hQi ⊢; exact ⟨hQi.1, hBi.2⟩
  · left
    push Not at hcoord; obtain ⟨i, hi⟩ := hcoord
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    have hpow_le : (2 : ℝ) ^ (-(n i : ℤ) * J) ≤ (2 : ℝ) ^ (-(n i : ℤ) * Q.level) :=
      zpow_le_zpow_right₀ (by norm_num) (mul_le_mul_of_nonpos_left hQJ (by omega))
    have hdisj : Disjoint (boxBall n J) (Q.toSet n) := by
      refine Set.disjoint_left.mpr fun x hxB hxQ ↦ ?_
      have hBi : -(2 : ℝ) ^ (-(n i : ℤ) * J) < x i ∧ x i < (2 : ℝ) ^ (-(n i : ℤ) * J) := hxB i
      have hQi := hxQ i
      simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, mem_Ico] at hQi
      have hspos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
      rcases hi with hlt | hgt
      · have hle : (Q.coord i : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : Q.coord i + 1 ≤ -1)
        linarith [hBi.1, hQi.2, mul_le_mul_of_nonneg_right hle hspos.le, neg_le_neg hpow_le]
      · have h1 : (1 : ℝ) ≤ (Q.coord i : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q.coord i)
        linarith [hBi.2, hQi.1, show (2 : ℝ) ^ (-(n i : ℤ) * Q.level) ≤
          (Q.coord i : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) by nlinarith]
    exact ⟨hdisj, hdisj.mono_right interior_subset⟩

end BoxGeometry

/-! ### Discrete anisotropic push-down measures -/

section PushDown
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma level_le_of_toSet_subset {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {Q R : AnisoBox d} (hsub : Q.toSet n ⊆ R.toSet n) :
    R.level ≤ Q.level := by
  by_contra hlt; push Not at hlt
  let i0 : Fin d := ⟨0, hd⟩
  have hx := (hsub (Q.center_mem_toSet n) i0).2
  have hy := (hsub (Q.origin_mem_toSet n) i0).1
  simp only [AnisoBox.center_apply, AnisoBox.origin_apply, AnisoBox.sideLen_def] at hx hy
  have hdiff : (2 : ℝ) ^ (-(n i0 : ℤ) * Q.level - 1) < (2 : ℝ) ^ (-(n i0 : ℤ) * R.level) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]; linarith
  have hexp := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hdiff
  have hni0 : 1 ≤ n i0 := hn i0; nlinarith
private lemma mem_descendants_iff_toSet_subset {d : ℕ} (n : Fin d → ℕ) {Q R : AnisoBox d}
    {T : ℕ} (hlev : R.level = Q.level + (T : ℤ)) :
    R ∈ Q.descendants n T ↔ R.toSet n ⊆ Q.toSet n := by
  refine ⟨AnisoBox.toSet_subset_of_mem_descendants, fun hsub ↦ ?_⟩
  obtain ⟨x, hxR⟩ := R.nonempty_toSet n
  have hanc : R.ancestor n Q.level = Q :=
    AnisoBox.eq_of_level_eq_of_mem rfl (R.toSet_subset_ancestor n (by omega) hxR) (hsub hxR)
  refine AnisoBox.mem_descendants_iff.mpr ⟨hlev, fun i ↦ ?_⟩
  have hi := congrArg (fun B : AnisoBox d ↦ B.coord i) hanc
  simp only [AnisoBox.ancestor_def, hlev, add_sub_cancel_left, Int.toNat_natCast] at hi
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n i * T) := by positivity
  have hrem := Int.emod_add_mul_ediv (R.coord i) ((2 : ℤ) ^ (n i * T))
  rw [hi] at hrem
  exact ⟨by nlinarith [Int.emod_nonneg (R.coord i) h2pos.ne'],
    by nlinarith [Int.emod_lt_of_pos (R.coord i) h2pos]⟩
private noncomputable def boxWeight {d : ℕ} (s : ℝ) (Q : AnisoBox d) : ℝ≥0∞ :=
  ENNReal.ofReal (Q.length ^ s)
private lemma boxWeight_ne_top {d : ℕ} (s : ℝ) (Q : AnisoBox d) : boxWeight s Q ≠ ⊤ :=
  ENNReal.ofReal_ne_top
private noncomputable def initBoxWeight {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (R : AnisoBox d) : ℝ≥0∞ := by
  classical
  exact if (E ∩ R.toSet n).Nonempty then boxWeight s R else 0
private noncomputable def rescaleBoxAtLevel {d : ℕ} (n : Fin d → ℕ) (s : ℝ) (l : ℤ)
    (w : AnisoBox d → ℝ≥0∞) (R : AnisoBox d) : ℝ≥0∞ := let A := R.ancestor n l
  let S := ∑ D ∈ A.descendants n (R.level - l).toNat, w D
  if boxWeight s A < S then w R * (boxWeight s A / S) else w R
private noncomputable def pushDownBoxWeight {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) : ℕ → AnisoBox d → ℝ≥0∞
  | 0 => initBoxWeight n s E
  | r + 1 => rescaleBoxAtLevel n s (j - ((r + 1 : ℕ) : ℤ)) (pushDownBoxWeight n s E j r)
private lemma rescaleBoxAtLevel_le {d : ℕ} (n : Fin d → ℕ) (s : ℝ) (l : ℤ)
    (w : AnisoBox d → ℝ≥0∞) (R : AnisoBox d) :
    rescaleBoxAtLevel n s l w R ≤ w R := by
  dsimp only [rescaleBoxAtLevel]
  split_ifs with hlt
  · exact (mul_le_mul_right (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hlt.le)) _).trans_eq
      (mul_one _)
  · exact le_rfl
private lemma rescaleBoxAtLevel_sum_eq {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    {w : AnisoBox d → ℝ≥0∞} (hw_fin : ∀ R, w R ≠ ⊤) (Q : AnisoBox d) (T : ℕ) :
    ∑ R ∈ Q.descendants n T, rescaleBoxAtLevel n s Q.level w R =
      min (∑ R ∈ Q.descendants n T, w R) (boxWeight s Q) := by
  have hcongr : ∑ R ∈ Q.descendants n T, rescaleBoxAtLevel n s Q.level w R =
      ∑ R ∈ Q.descendants n T,
        if boxWeight s Q < ∑ D ∈ Q.descendants n T, w D then
          w R * (boxWeight s Q / ∑ D ∈ Q.descendants n T, w D)
        else w R := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hlev : (R.level - Q.level).toNat = T := by
      rw [(AnisoBox.mem_descendants_iff.mp hR).1]; simp
    simp only [rescaleBoxAtLevel, AnisoBox.ancestor_of_mem_descendants hR, hlev]
  rw [hcongr]
  by_cases hlt : boxWeight s Q < ∑ D ∈ Q.descendants n T, w D
  · simp only [hlt, ↓reduceIte, ← Finset.sum_mul, min_eq_right hlt.le]
    rw [mul_comm, ENNReal.div_mul_cancel (lt_of_le_of_lt zero_le hlt).ne'
      (ENNReal.sum_ne_top.mpr fun D _ ↦ hw_fin D)]
  · simp only [hlt, ↓reduceIte, min_eq_left (not_lt.mp hlt)]
private lemma pushDownBoxWeight_ne_top {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) (r : ℕ) (R : AnisoBox d) :
    pushDownBoxWeight n s E j r R ≠ ⊤ := by
  induction r with
  | zero =>
    classical
    dsimp only [pushDownBoxWeight, initBoxWeight]
    split_ifs
    · exact boxWeight_ne_top s R
    · exact ENNReal.zero_ne_top
  | succ r ih => exact ne_top_of_le_ne_top ih (rescaleBoxAtLevel_le n s _ _ R)
private lemma pushDownBoxWeight_zero_of_disjoint {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) (r : ℕ) (R : AnisoBox d)
    (hR : ¬ (E ∩ R.toSet n).Nonempty) : pushDownBoxWeight n s E j r R = 0 := by
  induction r with
  | zero =>
    classical
    simp [pushDownBoxWeight, initBoxWeight, hR]
  | succ r ih => exact le_bot_iff.mp ((rescaleBoxAtLevel_le n s _ _ R).trans_eq ih)
private lemma pushDownBoxWeight_sum_le {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) :
    ∀ (r : ℕ) (Q : AnisoBox d), j - (r : ℤ) ≤ Q.level → Q.level ≤ j →
      ∑ R ∈ Q.descendants n (j - Q.level).toNat, pushDownBoxWeight n s E j r R ≤
        boxWeight s Q := by
  intro r
  induction r with
  | zero =>
    intro Q hlo hhi
    have hsub : Q.descendants n (j - Q.level).toNat ⊆ {Q} := fun R hR ↦ by
      obtain ⟨hlev, _⟩ := AnisoBox.mem_descendants_iff.mp hR
      obtain ⟨x, hxR⟩ := R.nonempty_toSet n
      exact Finset.mem_singleton.mpr (AnisoBox.eq_of_level_eq_of_mem (by omega) hxR
        (AnisoBox.toSet_subset_of_mem_descendants hR hxR))
    refine ((Finset.sum_le_sum_of_subset hsub).trans_eq (Finset.sum_singleton _ _)).trans ?_
    classical
    dsimp only [pushDownBoxWeight, initBoxWeight]
    split_ifs
    · exact le_rfl
    · exact zero_le
  | succ r ih =>
    intro Q hlo hhi
    rcases eq_or_lt_of_le hlo with hEq | hLt
    · dsimp only [pushDownBoxWeight]
      rw [hEq, rescaleBoxAtLevel_sum_eq n s (pushDownBoxWeight_ne_top n s E j r) Q
        (j - Q.level).toNat]
      exact min_le_right _ _
    · exact (Finset.sum_le_sum fun R _ ↦ rescaleBoxAtLevel_le n s _ _ R).trans (ih Q (by omega) hhi)
private lemma exists_saturated_aniso_ancestor {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (j : ℤ) :
    ∀ (r : ℕ) (R : AnisoBox d), R.level = j → (E ∩ R.toSet n).Nonempty →
      ∃ l : ℤ, j - (r : ℤ) ≤ l ∧ l ≤ j ∧ ∑ D ∈ (R.ancestor n l).descendants n (j - l).toNat,
          pushDownBoxWeight n s E j r D = boxWeight s (R.ancestor n l) := by
  intro r
  induction r with
  | zero =>
    intro R hRj hne
    refine ⟨j, by omega, le_rfl, ?_⟩
    have hdesc : R.descendants n (j - j).toNat = {R} := by
      ext D
      simp only [sub_self, Int.toNat_zero, AnisoBox.mem_descendants_iff, Nat.cast_zero, add_zero,
        mul_zero, pow_zero, mul_one, Finset.mem_singleton]
      exact ⟨fun ⟨hl, hc⟩ ↦ AnisoBox.ext hl (funext fun i ↦ by have := hc i; omega),
        fun hEq ↦ hEq ▸ ⟨rfl, fun _ ↦ ⟨le_rfl, lt_add_one _⟩⟩⟩
    rw [show R.ancestor n j = R by rw [← hRj, AnisoBox.ancestor_self], hdesc, Finset.sum_singleton]
    classical
    dsimp only [pushDownBoxWeight, initBoxWeight]
    exact ite_eq_left hne
  | succ r ih =>
    intro R hRj hne
    let l₀ : ℤ := j - ((r + 1 : ℕ) : ℤ)
    let A₀ : AnisoBox d := R.ancestor n l₀
    have hA₀l : A₀.level = l₀ := AnisoBox.ancestor_level n R l₀
    by_cases hgt : boxWeight s A₀ <
        ∑ D ∈ A₀.descendants n (j - l₀).toNat, pushDownBoxWeight n s E j r D
    · refine ⟨l₀, le_rfl, by omega, ?_⟩
      rw [← hA₀l] at hgt ⊢
      change ∑ D ∈ A₀.descendants n (j - A₀.level).toNat,
        rescaleBoxAtLevel n s A₀.level (pushDownBoxWeight n s E j r) D = boxWeight s A₀
      rw [rescaleBoxAtLevel_sum_eq n s (pushDownBoxWeight_ne_top n s E j r) A₀ (j - A₀.level).toNat,
        min_eq_right hgt.le]
    · obtain ⟨l, hlo, hhi, hsat⟩ := ih R hRj hne
      refine ⟨l, by omega, hhi, ?_⟩
      let A : AnisoBox d := R.ancestor n l
      have hAl : A.level = l := AnisoBox.ancestor_level n R l
      have hA_sub : A.toSet n ⊆ A₀.toSet n := by
        obtain ⟨x, hxR⟩ := R.nonempty_toSet n
        have hle_A : l₀ ≤ A.level := by rw [hAl]; omega
        have heq : A₀ = A.ancestor n l₀ := AnisoBox.eq_of_level_eq_of_mem hA₀l
          (R.toSet_subset_ancestor n (by omega) hxR)
          (A.toSet_subset_ancestor n hle_A (R.toSet_subset_ancestor n (by omega) hxR))
        rw [heq]; exact A.toSet_subset_ancestor n hle_A
      have hcongr : ∑ D ∈ A.descendants n (j - l).toNat, pushDownBoxWeight n s E j (r + 1) D =
          ∑ D ∈ A.descendants n (j - l).toNat, pushDownBoxWeight n s E j r D := by
        refine Finset.sum_congr rfl fun D hD ↦ ?_
        have hDj : D.level = j := by rw [(AnisoBox.mem_descendants_iff.mp hD).1, hAl]; omega
        have hD_in_A₀ : D ∈ A₀.descendants n (j - l₀).toNat := by
          rw [mem_descendants_iff_toSet_subset n (by rw [hDj, hA₀l]; omega)]
          exact (AnisoBox.toSet_subset_of_mem_descendants hD).trans hA_sub
        have hanc_D : D.ancestor n l₀ = A₀ := by
          rw [← hA₀l]; exact AnisoBox.ancestor_of_mem_descendants hD_in_A₀
        dsimp only [pushDownBoxWeight, rescaleBoxAtLevel]
        change (if boxWeight s (D.ancestor n l₀) <
            ∑ E' ∈ (D.ancestor n l₀).descendants n (D.level - l₀).toNat,
              pushDownBoxWeight n s E j r E' then _ else _) = _
        rw [hanc_D, hDj, ite_eq_right (fun h ↦ hgt h)]
      rw [hcongr]; exact hsat
private def levelBoxes {d : ℕ} (n : Fin d → ℕ) (J j : ℤ) : Finset (AnisoBox d) :=
  (coarseBoxes J).biUnion fun Q₀ ↦ Q₀.descendants n (j - J).toNat
private lemma level_of_mem_levelBoxes {d : ℕ} {n : Fin d → ℕ} {J j : ℤ} (hJj : J ≤ j)
    {R : AnisoBox d} (hR : R ∈ levelBoxes n J j) : R.level = j := by
  rw [levelBoxes, Finset.mem_biUnion] at hR; obtain ⟨Q₀, hQ₀, hRQ₀⟩ := hR
  rw [(AnisoBox.mem_descendants_iff.mp hRQ₀).1, level_of_mem_coarseBoxes hQ₀]; omega
private lemma ofPoint_mem_levelBoxes {d : ℕ} (n : Fin d → ℕ) {J j : ℤ} (hJj : J ≤ j)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ boxBall n J) :
    AnisoBox.ofPoint n j x ∈ levelBoxes n J j := by
  obtain ⟨Q₀, hQ₀, hxQ₀⟩ := mem_iUnion₂.mp (boxBall_subset_iUnion_coarseBoxes n J hx)
  rw [levelBoxes, Finset.mem_biUnion]
  refine ⟨Q₀, hQ₀, ?_⟩
  have hQ₀l : Q₀.level = J := level_of_mem_coarseBoxes hQ₀
  rw [mem_descendants_iff_toSet_subset n (by simp [hQ₀l]; omega)]
  exact (AnisoBox.disjoint_or_subset n (Q₁ := Q₀) (Q₂ := AnisoBox.ofPoint n j x)
    (by simp [hQ₀l, hJj])).resolve_left fun hd ↦
      Set.disjoint_left.mp hd hxQ₀ (AnisoBox.mem_ofPoint n j x)
private noncomputable def frostmanAtom {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (J j : ℤ) (R : AnisoBox d) :
    Measure (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : (E ∩ R.toSet n).Nonempty then
    pushDownBoxWeight n s E j (j - J).toNat R • Measure.dirac (Classical.choose h)
  else 0
private noncomputable def frostmanApprox {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (J j : ℤ) :
    Measure (EuclideanSpace ℝ (Fin d)) := ∑ R ∈ levelBoxes n J j, frostmanAtom n s E J j R
private lemma frostmanApprox_apply {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (J j : ℤ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    frostmanApprox n s E J j A = ∑ R ∈ levelBoxes n J j, frostmanAtom n s E J j R A :=
  finset_sum_measure_apply _ _ A
private lemma frostmanAtom_compl_apply {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (J j : ℤ) (R : AnisoBox d) :
    frostmanAtom n s E J j R Eᶜ = 0 := by
  classical
  dsimp only [frostmanAtom]
  split_ifs with h
  · simp [smul_apply, not_not.mpr (Classical.choose_spec h).1]
  · simp
private lemma frostmanApprox_compl_eq_zero {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin d))) (J j : ℤ) :
    frostmanApprox n s E J j Eᶜ = 0 := by
  rw [frostmanApprox_apply]
  exact Finset.sum_eq_zero fun R _ ↦ frostmanAtom_compl_apply n s E J j R
private lemma frostmanApprox_apply_toSet {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} {J j : ℤ} (hEJ : E ⊆ boxBall n J) (hJj : J ≤ j)
    (Q : AnisoBox d) (hQj : Q.level ≤ j) :
    frostmanApprox n s E J j (Q.toSet n) =
      ∑ R ∈ Q.descendants n (j - Q.level).toNat, pushDownBoxWeight n s E j (j - J).toNat R := by
  classical
  rw [frostmanApprox_apply]
  have h1 : ∑ R ∈ levelBoxes n J j, frostmanAtom n s E J j R (Q.toSet n) =
      ∑ R ∈ levelBoxes n J j ∩ Q.descendants n (j - Q.level).toNat,
        pushDownBoxWeight n s E j (j - J).toNat R := by
    rw [← Finset.sum_subset Finset.inter_subset_left]
    · refine Finset.sum_congr rfl fun R hR ↦ ?_
      dsimp only [frostmanAtom]
      split_ifs with h
      · simp [AnisoBox.toSet_subset_of_mem_descendants (Finset.mem_inter.mp hR).2
          (Classical.choose_spec h).2]
      · simp [pushDownBoxWeight_zero_of_disjoint n s E j (j - J).toNat R h]
    · intro R hR hnot
      have hRl : R.level = j := level_of_mem_levelBoxes hJj hR
      have hnot_sub : ¬ R.toSet n ⊆ Q.toSet n := by
        rw [← mem_descendants_iff_toSet_subset n (T := (j - Q.level).toNat) (by omega)]
        exact fun hRQ ↦ hnot (Finset.mem_inter.mpr ⟨hR, hRQ⟩)
      have hdisj : Disjoint (Q.toSet n) (R.toSet n) :=
        (AnisoBox.disjoint_or_subset n (Q₁ := Q) (Q₂ := R) (hRl ▸ hQj)).resolve_right hnot_sub
      dsimp only [frostmanAtom]
      split_ifs with h
      · simp [Set.disjoint_right.mp hdisj (Classical.choose_spec h).2]
      · simp
  have h2 : ∑ R ∈ Q.descendants n (j - Q.level).toNat, pushDownBoxWeight n s E j (j - J).toNat R =
      ∑ R ∈ levelBoxes n J j ∩ Q.descendants n (j - Q.level).toNat,
        pushDownBoxWeight n s E j (j - J).toNat R := by
    rw [← Finset.sum_subset Finset.inter_subset_right]
    intro R hR hnot
    have hRl : R.level = j := by rw [(AnisoBox.mem_descendants_iff.mp hR).1]; omega
    refine pushDownBoxWeight_zero_of_disjoint n s E j (j - J).toNat R ?_
    rintro ⟨x, hxE, hxR⟩
    have heq : R = AnisoBox.ofPoint n j x :=
      AnisoBox.eq_of_level_eq_of_mem (by simp [hRl]) hxR (AnisoBox.mem_ofPoint n j x)
    exact hnot (Finset.mem_inter.mpr ⟨heq ▸ ofPoint_mem_levelBoxes n hJj (hEJ hxE), hR⟩)
  rw [h1, h2]
private lemma frostmanApprox_apply_toSet_le {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} {J j : ℤ} (hEJ : E ⊆ boxBall n J) (hJj : J ≤ j)
    (Q : AnisoBox d) (hJQ : J ≤ Q.level) (hQj : Q.level ≤ j) :
    frostmanApprox n s E J j (Q.toSet n) ≤ ENNReal.ofReal (Q.length ^ s) := by
  rw [frostmanApprox_apply_toSet n s hEJ hJj Q hQj]
  exact pushDownBoxWeight_sum_le n s E j (j - J).toNat Q (by omega) hQj
private lemma frostmanApprox_univ_le {d : ℕ} (n : Fin d → ℕ) (s : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin d))} {J j : ℤ} (hEJ : E ⊆ boxBall n J) (hJj : J ≤ j) :
    frostmanApprox n s E J j Set.univ ≤
      (2 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ (-J * s)) := by
  have huniv : frostmanApprox n s E J j Set.univ ≤
      ∑ Q₀ ∈ coarseBoxes J, frostmanApprox n s E J j (Q₀.toSet n) := by
    have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (⋃ Q₀ ∈ coarseBoxes J, Q₀.toSet n) ∪ Eᶜ := fun x _ ↦ by
      by_cases hxE : x ∈ E
      · exact Or.inl (boxBall_subset_iUnion_coarseBoxes n J (hEJ hxE))
      · exact Or.inr hxE
    calc frostmanApprox n s E J j Set.univ
        ≤ frostmanApprox n s E J j ((⋃ Q₀ ∈ coarseBoxes J, Q₀.toSet n) ∪ Eᶜ) := measure_mono hcov
      _ ≤ (∑ Q₀ ∈ coarseBoxes J, frostmanApprox n s E J j (Q₀.toSet n)) +
            frostmanApprox n s E J j Eᶜ :=
          (measure_union_le _ _).trans (add_le_add_left (measure_biUnion_finset_le _ _) _)
      _ = ∑ Q₀ ∈ coarseBoxes J, frostmanApprox n s E J j (Q₀.toSet n) := by
          rw [frostmanApprox_compl_eq_zero, add_zero]
  refine huniv.trans ?_
  calc ∑ Q₀ ∈ coarseBoxes J, frostmanApprox n s E J j (Q₀.toSet n)
      ≤ ∑ _Q₀ ∈ coarseBoxes J, ENNReal.ofReal ((2 : ℝ) ^ (-J * s)) := by
        refine Finset.sum_le_sum fun Q₀ hQ₀ ↦ ?_
        have hQ₀l : Q₀.level = J := level_of_mem_coarseBoxes hQ₀
        refine (frostmanApprox_apply_toSet_le n s hEJ hJj Q₀ (by omega) (by omega)).trans_eq ?_
        rw [anisoBox_length_rpow, hQ₀l]
    _ = ((coarseBoxes (d := d) J).card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-J * s)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ (-J * s)) :=
        mul_le_mul_left (by exact_mod_cast card_coarseBoxes_le J) _
private lemma anisoContent_le_frostmanApprox_univ {d : ℕ} (hd : 1 ≤ d) (n : Fin d → ℕ)
    (hn : ∀ i, 1 ≤ n i) (s : ℝ) {E : Set (EuclideanSpace ℝ (Fin d))} {J j : ℤ}
    (hEJ : E ⊆ boxBall n J) (hJj : J ≤ j) :
    anisoContent n s E ≤ frostmanApprox n s E J j Set.univ := by
  classical
  let 𝒰 : Set (AnisoBox d) := {Q | J ≤ Q.level ∧ Q.level ≤ j ∧
    frostmanApprox n s E J j (Q.toSet n) = ENNReal.ofReal (Q.length ^ s)}
  have hcov : E ⊆ ⋃ Q ∈ 𝒰, Q.toSet n := fun x hxE ↦ by
    let R := AnisoBox.ofPoint n j x
    have hxR : x ∈ R.toSet n := AnisoBox.mem_ofPoint n j x
    obtain ⟨l, hlo, hhi, hsat⟩ :=
      exists_saturated_aniso_ancestor n s E j (j - J).toNat R rfl ⟨x, hxE, hxR⟩
    let Q := R.ancestor n l
    have hQl : Q.level = l := AnisoBox.ancestor_level n R l
    refine mem_iUnion₂.mpr ⟨Q, ⟨by omega, by omega, ?_⟩, R.toSet_subset_ancestor n hhi hxR⟩
    rw [frostmanApprox_apply_toSet n s hEJ hJj Q (by omega)]; exact hsat
  let ℳ : Set (AnisoBox d) := {Q ∈ 𝒰 | ∀ R ∈ 𝒰, Q.toSet n ⊆ R.toSet n → R = Q}
  have hℳcov : E ⊆ ⋃ Q ∈ ℳ, Q.toSet n := fun x hxE ↦ by
    obtain ⟨Q₀, hQ₀, hxQ₀⟩ := mem_iUnion₂.mp (hcov hxE)
    let S : Set ℕ := {k : ℕ | ∃ R ∈ 𝒰, (R.level - J).toNat = k ∧ Q₀.toSet n ⊆ R.toSet n}
    obtain ⟨M, hM𝒰, _, hQ₀M⟩ :=
      Nat.find_spec (⟨(Q₀.level - J).toNat, Q₀, hQ₀, rfl, Subset.rfl⟩ : S.Nonempty)
    refine mem_iUnion₂.mpr ⟨M, ⟨hM𝒰, fun R hR hMR ↦ ?_⟩, hQ₀M hxQ₀⟩
    have hRl_le := level_le_of_toSet_subset hd hn hMR
    have hfind := Nat.find_min' (⟨(Q₀.level - J).toNat, Q₀, hQ₀, rfl, Subset.rfl⟩ : S.Nonempty)
      ⟨R, hR, rfl, hQ₀M.trans hMR⟩
    have hJ_M := hM𝒰.1; have hJ_R := hR.1
    obtain ⟨y, hyM⟩ := M.nonempty_toSet n
    exact AnisoBox.eq_of_level_eq_of_mem (by omega) (hMR hyM) hyM
  let ℳ' : Set (AnisoBox d) := {Q ∈ ℳ | (E ∩ Q.toSet n).Nonempty}
  have hℳ'fin : ℳ'.Finite := by
    let T : ℕ := (j - J).toNat
    have hT_eq : (T : ℤ) = j - J := Int.toNat_of_nonneg (sub_nonneg.mpr hJj)
    let B : Finset (AnisoBox d) := (Finset.Icc J j).biUnion fun l ↦
      (Fintype.piFinset fun i : Fin d ↦
        Finset.Icc (-(2 : ℤ) ^ (n i * T) - 1) ((2 : ℤ) ^ (n i * T) + 1)).image (fun c ↦ ⟨l, c⟩)
    refine B.finite_toSet.subset fun Q ⟨⟨hQ𝒰, _⟩, ⟨x, hxE, hxQ⟩⟩ ↦ ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨Q.level, Finset.mem_Icc.mpr ⟨hQ𝒰.1, hQ𝒰.2.1⟩, Finset.mem_image.mpr
      ⟨Q.coord, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, AnisoBox.ext rfl rfl⟩⟩
    have hxB : -(2 : ℝ) ^ (-(n i : ℤ) * J) < x i ∧ x i < (2 : ℝ) ^ (-(n i : ℤ) * J) := hEJ hxE i
    have hxQi := hxQ i
    simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, mem_Ico] at hxQi
    have hpow_le : (2 : ℝ) ^ (-(n i : ℤ) * J) ≤
        ((2 : ℤ) ^ (n i * T) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have hni : 0 ≤ (n i : ℤ) := Nat.cast_nonneg _
      have hle_diff : Q.level - J ≤ (T : ℤ) := by linarith [hQ𝒰.2.1]
      have hmul := mul_le_mul_of_nonneg_left hle_diff hni
      rw [Nat.cast_mul]; linarith
    have hside_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
    have h1Z : Q.coord i < (2 : ℤ) ^ (n i * T) := by
      exact_mod_cast lt_of_mul_lt_mul_right (hxQi.1.trans_lt (hxB.2.trans_le hpow_le)) hside_pos.le
    have h2Z : -(2 : ℤ) ^ (n i * T) < Q.coord i + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right (show (-((2 : ℤ) ^ (n i * T) : ℝ)) *
        (2 : ℝ) ^ (-(n i : ℤ) * Q.level) <
          ((Q.coord i : ℝ) + 1) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) by
          linarith [neg_le_neg hpow_le, hxB.1, hxQi.2]) hside_pos.le
    omega
  let ℳf : Finset (AnisoBox d) := hℳ'fin.toFinset
  have hℳf_mem : ∀ Q, Q ∈ ℳf ↔ Q ∈ ℳ' := fun Q ↦ hℳ'fin.mem_toFinset
  have hℳfcov : E ⊆ ⋃ Q ∈ (ℳf : Set (AnisoBox d)), Q.toSet n := fun x hxE ↦ by
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hℳcov hxE)
    exact mem_iUnion₂.mpr ⟨Q, (hℳf_mem Q).mpr ⟨hQ, ⟨x, hxE, hxQ⟩⟩, hxQ⟩
  have hℳfdisj : (ℳf : Set (AnisoBox d)).PairwiseDisjoint (fun Q ↦ Q.toSet n) := by
    intro Q hQ R hR hQR
    have hQM : Q ∈ ℳ := ((hℳf_mem Q).mp (Finset.mem_coe.mp hQ)).1
    have hRM : R ∈ ℳ := ((hℳf_mem R).mp (Finset.mem_coe.mp hR)).1
    rcases AnisoBox.dichotomy n Q R with hd | hsub | hsub
    · exact hd
    · exact absurd (hQM.2 R hRM.1 hsub).symm hQR
    · exact absurd (hRM.2 Q hQM.1 hsub) hQR
  refine (iInf₂_le (ℳf : Set (AnisoBox d)) hℳfcov).trans ?_
  rw [tsum_fintype]
  calc ∑ Q : (ℳf : Set (AnisoBox d)), ENNReal.ofReal (Q.1.length ^ s)
      = ∑ Q ∈ ℳf, ENNReal.ofReal (Q.length ^ s) :=
        Finset.sum_coe_sort ℳf (fun Q ↦ ENNReal.ofReal (Q.length ^ s))
    _ = ∑ Q ∈ ℳf, frostmanApprox n s E J j (Q.toSet n) :=
        Finset.sum_congr rfl fun Q hQ ↦ ((hℳf_mem Q).mp hQ).1.1.2.2.symm
    _ = frostmanApprox n s E J j (⋃ Q ∈ ℳf, Q.toSet n) :=
        (measure_biUnion_finset hℳfdisj fun Q _ ↦ Q.measurableSet_toSet n).symm
    _ ≤ frostmanApprox n s E J j Set.univ := measure_mono (subset_univ _)

end PushDown

/-! ### Anisotropic Frostman's lemma (Lemma 8.3) -/

section AlternateFrostman

/-- **Anisotropic Frostman's lemma**: for every compact set
`E ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`, `∀ i, 1 ≤ n i`) and `0 ≤ s`, there exists a finite Borel
measure `ϑ` supported on `E` such that `anisoContent n s E ≤ ϑ Set.univ`,
`ϑ (interior (Q.toSet n)) ≤ ENNReal.ofReal (Q.length ^ s)` for all `Q : AnisoBox d`, and
`ϑ (Q.toSet n) ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (Q.length ^ s)` for all `Q : AnisoBox d`. -/
theorem exists_aniso_frostman_measure_of_isCompact {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {s : ℝ} (hs : 0 ≤ s) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsCompact E) :
    ∃ ϑ : Measure (EuclideanSpace ℝ (Fin d)),
      IsFiniteMeasure ϑ ∧
      ϑ Eᶜ = 0 ∧
      ϑ.support ⊆ E ∧
      anisoContent n s E ≤ ϑ Set.univ ∧
      (∀ Q : AnisoBox d, ϑ (interior (Q.toSet n)) ≤ ENNReal.ofReal (Q.length ^ s)) ∧
      (∀ Q : AnisoBox d, ϑ (Q.toSet n) ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (Q.length ^ s)) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, inferInstance, by simp, by simp, by simp, fun _ ↦ zero_le, fun _ ↦ zero_le⟩
  obtain ⟨J, hEJ⟩ := exists_coarse_level_subset_boxBall hn hE.isBounded
  let M₀ : ℝ≥0 := ⟨(2 : ℝ) ^ d * (2 : ℝ) ^ (-J * s), by positivity⟩
  have hM₀_coe : (M₀ : ℝ≥0∞) = (2 : ℝ≥0∞) ^ d * ENNReal.ofReal ((2 : ℝ) ^ (-J * s)) := by
    rw [← ENNReal.ofReal_coe_nnreal]; change ENNReal.ofReal ((2 : ℝ) ^ d * (2 : ℝ) ^ (-J * s)) = _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  let seq : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦ frostmanApprox n s E J (J + (k : ℤ))
  have hfin_k : ∀ k : ℕ, IsFiniteMeasure (seq k) := fun k ↦
    ⟨(frostmanApprox_univ_le n s hEJ (by omega)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) ENNReal.ofReal_lt_top)⟩
  let ν : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun k ↦ ⟨seq k, hfin_k k⟩
  let S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d))) := {μ | μ.mass ≤ M₀ ∧ μ Eᶜ = 0}
  have hν_mem : ∀ k : ℕ, ν k ∈ S := fun k ↦ by
    refine ⟨ENNReal.coe_le_coe.mp ?_, ?_⟩
    · rw [FiniteMeasure.ennreal_mass]
      exact hM₀_coe ▸ frostmanApprox_univ_le n s hEJ (by omega)
    · change (seq k Eᶜ).toNNReal = 0
      simp [seq, frostmanApprox_compl_eq_zero n s E J (J + (k : ℤ))]
  obtain ⟨ϑ_fin, hϑ_mem, _⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact M₀ hE).exists_mapClusterPt_of_frequently
      (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let L : Filter ℕ := atTop ⊓ comap ν (𝓝 ϑ_fin)
  have hL_neBot : L.NeBot := by
    have hmap' : (map ν atTop ⊓ 𝓝 ϑ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]; intro hbot
    exact hmap'.ne ((by dsimp only [L]; rw [Filter.push_pull] : map ν L = _).symm.trans
      (by rw [hbot, Filter.map_bot]))
  have hL_tendsto : Tendsto ν L (𝓝 ϑ_fin) := tendsto_comap.mono_left inf_le_right
  let ϑ : Measure (EuclideanSpace ℝ (Fin d)) := ϑ_fin
  have hϑ_compl : ϑ Eᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null ϑ_fin Eᶜ).mp hϑ_mem.2
  have huniv_lim : Tendsto (fun k ↦ seq k Set.univ) L (𝓝 (ϑ Set.univ)) := by
    have h1 : Tendsto (fun k ↦ ((ν k).mass : ℝ≥0∞)) L (𝓝 (ϑ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun k ↦ ((ν k).mass : ℝ≥0∞)) = fun k ↦ seq k Set.univ :=
      funext fun k ↦ FiniteMeasure.ennreal_mass (μ := ν k)
    rwa [hfun, FiniteMeasure.ennreal_mass] at h1
  have hportmanteau : ∀ {U : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ≥0∞},
      IsOpen U → (∀ᶠ k : ℕ in L, seq k U ≤ B) → ϑ U ≤ B := fun {U B} hU hevU ↦ by
    have hlimsup := FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
      (isClosed_compl_iff.mpr hU)
    have hev_le : ∀ᶠ k : ℕ in L, seq k Set.univ ≤ B + seq k Uᶜ := by
      filter_upwards [hevU] with k hk
      rw [← measure_add_measure_compl (μ := seq k) hU.measurableSet]; exact add_le_add_left hk _
    have hϑ_univ_le : ϑ Set.univ ≤ B + ϑ Uᶜ := by
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ B + t) := fun _ _ h ↦ add_le_add_right h B
      calc ϑ Set.univ = L.limsup (fun k ↦ seq k Set.univ) := huniv_lim.limsup_eq.symm
        _ ≤ L.limsup (fun k ↦ B + seq k Uᶜ) := limsup_le_limsup hev_le
        _ = B + L.limsup (fun k ↦ seq k Uᶜ) := (hmono.map_limsup_of_continuousAt (F := L) _
              (continuous_const.add continuous_id).continuousAt).symm
        _ ≤ B + ϑ Uᶜ := add_le_add_right hlimsup B
    rw [← measure_add_measure_compl (μ := ϑ) hU.measurableSet] at hϑ_univ_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top ϑ _)).mp hϑ_univ_le
  have hJ_int : ∀ Q : AnisoBox d, J ≤ Q.level →
      ϑ (interior (Q.toSet n)) ≤ ENNReal.ofReal (Q.length ^ s) := fun Q hJQ ↦ by
    rw [interior_toSet_eq_boxOpenSet]
    refine hportmanteau (isOpen_boxOpenSet n Q) ?_
    have hev : ∀ᶠ k : ℕ in L, (Q.level - J).toNat ≤ k :=
      (Filter.tendsto_atTop.mp tendsto_id _).filter_mono inf_le_left
    filter_upwards [hev] with k hk
    have hsub : boxOpenSet n Q ⊆ Q.toSet n := fun x hx i ↦ Ioo_subset_Ico_self (hx i)
    exact (measure_mono hsub).trans
      (frostmanApprox_apply_toSet_le n s hEJ (by omega) Q hJQ (by omega))
  have hJ_box : ∀ Q : AnisoBox d, J ≤ Q.level →
      ϑ (Q.toSet n) ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (Q.length ^ s) := fun Q hJQ ↦ by
    refine (measure_mono (toSet_subset_boxHalo n Q)).trans (hportmanteau (isOpen_boxHalo n Q) ?_)
    have hev : ∀ᶠ k : ℕ in L, (Q.level - J).toNat ≤ k :=
      (Filter.tendsto_atTop.mp tendsto_id _).filter_mono inf_le_left
    filter_upwards [hev] with k hk
    calc seq k (boxHalo n Q)
        ≤ seq k (⋃ R ∈ boxNeighbors Q, R.toSet n) :=
          measure_mono (boxHalo_subset_iUnion_boxNeighbors n Q)
      _ ≤ ∑ R ∈ boxNeighbors Q, seq k (R.toSet n) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _R ∈ boxNeighbors Q, ENNReal.ofReal (Q.length ^ s) := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          have hRl : R.level = Q.level := level_of_mem_boxNeighbors hR
          have hlen : R.length = Q.length := by simp [AnisoBox.length_def, hRl]
          rw [← hlen]
          exact frostmanApprox_apply_toSet_le n s hEJ (by omega) R (by omega) (by omega)
      _ = ((boxNeighbors Q).card : ℝ≥0∞) * ENNReal.ofReal (Q.length ^ s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (Q.length ^ s) :=
          mul_le_mul_left (by exact_mod_cast card_boxNeighbors_le Q) _
  have hcap : ∀ A : Set (EuclideanSpace ℝ (Fin d)), ϑ A ≤ ϑ (boxBall n J ∩ A) := fun A ↦ by
    have hsub : A ⊆ (boxBall n J ∩ A) ∪ Eᶜ := fun x hxA ↦ by
      by_cases hxE : x ∈ E
      · exact Or.inl ⟨hEJ hxE, hxA⟩
      · exact Or.inr hxE
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hϑ_compl, add_zero]))
  refine ⟨ϑ, ϑ_fin.prop, hϑ_compl, Measure.support_subset_of_isClosed hE.isClosed hϑ_compl,
    ge_of_tendsto huniv_lim (Eventually.of_forall fun k ↦
      anisoContent_le_frostmanApprox_univ hd n hn s hEJ (by omega)), fun Q ↦ ?_, fun Q ↦ ?_⟩
  · by_cases hJQ : J ≤ Q.level
    · exact hJ_int Q hJQ
    · rcases boxBall_inter_toSet_of_level_le n (le_of_not_ge hJQ) with ⟨_, hdisj⟩ | ⟨_, hsub⟩
      · exact (hcap _).trans
          (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]; exact zero_le)
      · let Q' : AnisoBox d := ⟨J, Q.coord⟩
        exact ((hcap _).trans (measure_mono hsub)).trans ((hJ_int Q' le_rfl).trans
          (ENNReal.ofReal_le_ofReal (anisoBox_length_rpow_le_of_level_le (Q₁ := Q') (Q₂ := Q)
            (by dsimp only [Q']; omega) hs)))
  · by_cases hJQ : J ≤ Q.level
    · exact hJ_box Q hJQ
    · rcases boxBall_inter_toSet_of_level_le n (le_of_not_ge hJQ) with ⟨hdisj, _⟩ | ⟨hsub, _⟩
      · exact (hcap _).trans
          (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]; exact zero_le)
      · let Q' : AnisoBox d := ⟨J, Q.coord⟩
        exact ((hcap _).trans (measure_mono hsub)).trans ((hJ_box Q' le_rfl).trans
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal (anisoBox_length_rpow_le_of_level_le
            (Q₁ := Q') (Q₂ := Q) (by dsimp only [Q']; omega) hs)) _))

end AlternateFrostman

/-! ### Vanishing of Frostman measures on box boundaries -/

section FrontierNull
private def expFace {d : ℕ} (n : Fin d → ℕ) (i m : Fin d) : ℕ := if m = i then 0 else n m
private lemma sum_expFace_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) (i : Fin d) :
    ∑ m : Fin d, expFace n i m ≤ anisoSum n - 1 := by
  have hadd : (∑ m : Fin d, expFace n i m) + n i = anisoSum n := by
    rw [anisoSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [expFace, ↓reduceIte, zero_add, add_comm]
    congr 1; exact Finset.sum_congr rfl fun m hm ↦
      ite_eq_right (fun h ↦ (Finset.ne_of_mem_erase hm h).elim)
  have hni : 1 ≤ n i := hn i; omega
private def frontierCoordSet {d : ℕ} (n : Fin d → ℕ) (q : AnisoBox d) (T : ℕ)
    (i m : Fin d) : Finset ℤ := if m = i then
    {q.coord i * (2 : ℤ) ^ (n i * T), (q.coord i + 1) * (2 : ℤ) ^ (n i * T)}
  else
    Finset.Icc (q.coord m * (2 : ℤ) ^ (n m * T)) ((q.coord m + 1) * (2 : ℤ) ^ (n m * T))
private lemma card_frontierCoordSet_le {d : ℕ} (n : Fin d → ℕ) (q : AnisoBox d) (T : ℕ)
    (i m : Fin d) :
    (frontierCoordSet n q T i m).card ≤ 2 * 2 ^ (expFace n i m * T) := by
  dsimp only [frontierCoordSet, expFace]
  split_ifs with hmi
  · simp only [zero_mul, pow_zero, mul_one]; exact (Finset.card_insert_le _ _).trans (by simp)
  · rw [Int.card_Icc, show (q.coord m + 1) * (2 : ℤ) ^ (n m * T) + 1 -
      q.coord m * (2 : ℤ) ^ (n m * T) = ((2 ^ (n m * T) + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
    have hpow : 1 ≤ 2 ^ (n m * T) := Nat.one_le_two_pow; omega
private def frontierFaceBoxes {d : ℕ} (n : Fin d → ℕ) (q : AnisoBox d) (T : ℕ)
    (i : Fin d) : Finset (AnisoBox d) :=
  (Fintype.piFinset (frontierCoordSet n q T i)).image (fun c ↦ ⟨q.level + (T : ℤ), c⟩)
private lemma card_frontierFaceBoxes_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    (q : AnisoBox d) (T : ℕ) (i : Fin d) :
    (frontierFaceBoxes n q T i).card ≤ 2 ^ d * 2 ^ ((anisoSum n - 1) * T) := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ m : Fin d, (frontierCoordSet n q T i m).card
      ≤ ∏ m : Fin d, (2 * 2 ^ (expFace n i m * T)) :=
        Finset.prod_le_prod fun m _ ↦ card_frontierCoordSet_le n q T i m
    _ = 2 ^ d * 2 ^ (∑ m : Fin d, expFace n i m * T) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
    _ ≤ 2 ^ d * 2 ^ ((anisoSum n - 1) * T) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right T (sum_expFace_le hn i)))
private def frontierBoxes {d : ℕ} (n : Fin d → ℕ) (q : AnisoBox d) (T : ℕ) : Finset (AnisoBox d) :=
  Finset.univ.biUnion (frontierFaceBoxes n q T)
private lemma card_frontierBoxes_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    (q : AnisoBox d) (T : ℕ) :
    (frontierBoxes n q T).card ≤ d * 2 ^ d * 2 ^ ((anisoSum n - 1) * T) := by
  calc (frontierBoxes n q T).card
      ≤ ∑ i : Fin d, (frontierFaceBoxes n q T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, (2 ^ d * 2 ^ ((anisoSum n - 1) * T)) :=
        Finset.sum_le_sum fun i _ ↦ card_frontierFaceBoxes_le hn q T i
    _ = d * 2 ^ d * 2 ^ ((anisoSum n - 1) * T) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
private lemma frontier_subset_iUnion_frontierBoxes {d : ℕ} (n : Fin d → ℕ) (q : AnisoBox d)
    (T : ℕ) :
    frontier (q.toSet n) ⊆ ⋃ Q ∈ frontierBoxes n q T, Q.toSet n := fun x hx ↦ by
  obtain ⟨hcl, i, hi⟩ := (mem_frontier_toSet_iff n q).mp hx
  rw [q.closure_toSet] at hcl
  let Q := AnisoBox.ofPoint n (q.level + (T : ℤ)) x
  refine mem_iUnion₂.mpr ⟨Q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_image.mpr ⟨Q.coord, Fintype.mem_piFinset.mpr fun m ↦ ?_, AnisoBox.ext rfl rfl⟩⟩,
    AnisoBox.mem_ofPoint n (q.level + (T : ℤ)) x⟩
  have hpow_eq : (2 : ℝ) ^ (-(n m : ℤ) * q.level) =
      ((2 : ℤ) ^ (n m * T) : ℝ) * (2 : ℝ) ^ (-(n m : ℤ) * (q.level + (T : ℤ))) := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n m : ℤ) * (q.level + (T : ℤ))) := by positivity
  dsimp only [frontierCoordSet]
  split_ifs with hmi
  · subst hmi
    simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, hpow_eq] at hi
    rcases hi with h0 | h1
    · have hmul : x m * (2 : ℝ) ^ ((n m : ℤ) * (q.level + (T : ℤ))) =
          ((q.coord m * (2 : ℤ) ^ (n m * T) : ℤ) : ℝ) := by
        rw [h0, mul_zpow_neg_mul_cancel]; push_cast; ring
      have hfl : Q.coord m = q.coord m * (2 : ℤ) ^ (n m * T) := by
        simp only [Q, AnisoBox.ofPoint_coord, hmul, Int.floor_intCast]
      rw [hfl]; exact Finset.mem_insert_self _ _
    · have hmul : x m * (2 : ℝ) ^ ((n m : ℤ) * (q.level + (T : ℤ))) =
          (((q.coord m + 1) * (2 : ℤ) ^ (n m * T) : ℤ) : ℝ) := by
        rw [h1, add_mul, mul_zpow_neg_mul_cancel, zpow_neg_mul_cancel_left]; push_cast; ring
      have hfl : Q.coord m = (q.coord m + 1) * (2 : ℤ) ^ (n m * T) := by
        simp only [Q, AnisoBox.ofPoint_coord, hmul, Int.floor_intCast]
      rw [hfl]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · have hm := hcl m
    simp only [mem_Icc, AnisoBox.origin_apply, AnisoBox.sideLen_def, hpow_eq] at hm
    have hlo : ((q.coord m * (2 : ℤ) ^ (n m * T) : ℤ) : ℝ) ≤
        x m * (2 : ℝ) ^ ((n m : ℤ) * (q.level + (T : ℤ))) := by
      have hmul := mul_le_mul_of_nonneg_right hm.1 hpos.le
      rw [mul_zpow_neg_mul_cancel] at hmul; push_cast; exact hmul
    have hhi : x m * (2 : ℝ) ^ ((n m : ℤ) * (q.level + (T : ℤ))) ≤
        (((q.coord m + 1) * (2 : ℤ) ^ (n m * T) : ℤ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hm.2 hpos.le
      rw [add_mul, mul_zpow_neg_mul_cancel, zpow_neg_mul_cancel_left] at hmul
      push_cast at hmul ⊢; linarith
    have hhi_lt : x m * (2 : ℝ) ^ ((n m : ℤ) * (q.level + (T : ℤ))) <
        (((q.coord m + 1) * (2 : ℤ) ^ (n m * T) : ℤ) : ℝ) + 1 := by linarith
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo,
      Int.le_of_lt_add_one (Int.floor_lt.mpr (by exact_mod_cast hhi_lt))⟩

/-- Vanishing of Frostman measures on box boundaries: if `1 ≤ d`, `∀ i, 1 ≤ n i`,
`anisoSum n - 1 < s`, `0 ≤ L`, and `ϑ` is a Borel measure satisfying
`ϑ (Q.toSet n) ≤ ENNReal.ofReal (L * Q.length ^ s)` for all `Q : AnisoBox d`, then
`ϑ (frontier (q.toSet n)) = 0` for every `q : AnisoBox d`. -/
theorem anisoBox_frontier_null_of_frostman {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {s : ℝ} (hs : (anisoSum n : ℝ) - 1 < s) {L : ℝ} (hL : 0 ≤ L)
    (ϑ : Measure (EuclideanSpace ℝ (Fin d)))
    (hϑ : ∀ Q : AnisoBox d, ϑ (Q.toSet n) ≤ ENNReal.ofReal (L * Q.length ^ s))
    (q : AnisoBox d) :
    ϑ (frontier (q.toSet n)) = 0 := by
  have hS1 : 1 ≤ anisoSum n := (hd.trans (dim_le_anisoSum hn))
  let r : ℝ := (2 : ℝ) ^ (((anisoSum n - 1 : ℕ) : ℝ) - s)
  have hexp_neg : ((anisoSum n - 1 : ℕ) : ℝ) - s < 0 := by
    rw [Nat.cast_sub hS1]; push_cast; linarith
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt_one : r < 1 := by
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_neg
  let C : ℝ := (d : ℝ) * (2 : ℝ) ^ d * L * (2 : ℝ) ^ (-(q.level : ℝ) * s)
  have hC_nonneg : 0 ≤ C := by positivity
  have hbound : ∀ T : ℕ, ϑ (frontier (q.toSet n)) ≤ ENNReal.ofReal (C * r ^ T) := fun T ↦ by
    calc ϑ (frontier (q.toSet n))
        ≤ ϑ (⋃ Q ∈ frontierBoxes n q T, Q.toSet n) :=
          measure_mono (frontier_subset_iUnion_frontierBoxes n q T)
      _ ≤ ∑ Q ∈ frontierBoxes n q T, ϑ (Q.toSet n) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _Q ∈ frontierBoxes n q T,
            ENNReal.ofReal (L * ((2 : ℝ) ^ (-(q.level : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ T)) := by
          refine Finset.sum_le_sum fun Q hQ ↦ (hϑ Q).trans_eq ?_
          have hQl : Q.level = q.level + (T : ℤ) := by
            rw [frontierBoxes, Finset.mem_biUnion] at hQ; obtain ⟨i, _, hi⟩ := hQ
            rw [frontierFaceBoxes, Finset.mem_image] at hi; obtain ⟨_, _, rfl⟩ := hi; rfl
          congr 2
          rw [anisoBox_length_rpow, hQl, Int.cast_add, Int.cast_natCast, neg_add, add_mul,
            Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) T,
            ← Real.rpow_mul (by norm_num)]
          congr 2; ring
      _ = ((frontierBoxes n q T).card : ℝ≥0∞) *
            ENNReal.ofReal (L * ((2 : ℝ) ^ (-(q.level : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ T)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((d * 2 ^ d * 2 ^ ((anisoSum n - 1) * T) : ℕ) : ℝ) *
            ENNReal.ofReal (L * ((2 : ℝ) ^ (-(q.level : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ T)) := by
          refine mul_le_mul_left ?_ _
          rw [ENNReal.ofReal_natCast]; exact_mod_cast card_frontierBoxes_le hn q T
      _ = ENNReal.ofReal (C * r ^ T) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast
          have hpow1 : (2 : ℝ) ^ ((anisoSum n - 1) * T) =
              ((2 : ℝ) ^ ((anisoSum n - 1 : ℕ) : ℝ)) ^ T := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast ((2 : ℝ) ^ _) T,
              ← Real.rpow_mul (by norm_num), Nat.cast_mul]
          have hr_pow : r ^ T =
              ((2 : ℝ) ^ ((anisoSum n - 1 : ℕ) : ℝ)) ^ T * ((2 : ℝ) ^ (-s)) ^ T := by
            rw [← mul_pow, ← Real.rpow_add (by norm_num), ← sub_eq_add_neg]
          rw [hpow1, hr_pow]; dsimp only [C]; ring
  have htend : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (C * r ^ T)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h1 : Tendsto (fun T : ℕ ↦ C * r ^ T) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul C
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  exact le_bot_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound))

end FrontierNull

/-! ### Dimension constant `anisoEnergyConst` and Riesz energy bound (Lemma 8.4) -/

section EnergyConst
/-- The geometric-series constant `E(t) = 6^d / (1 - 2^{-t})` appearing in the anisotropic
Frostman Riesz energy bound. -/
noncomputable def anisoEnergyConst (d : ℕ) (t : ℝ) : ℝ := (6 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-t))
/-- Definitional unfolding of `anisoEnergyConst`. -/
theorem anisoEnergyConst_def (d : ℕ) (t : ℝ) :
    anisoEnergyConst d t = (6 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-t)) := rfl
/-- Positivity of `anisoEnergyConst d t` for `0 < t`. -/
theorem anisoEnergyConst_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < anisoEnergyConst d t := by
  rw [anisoEnergyConst_def]
  exact div_pos (by positivity) (sub_pos.mpr (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr ht)))
/-- Antitonicity of `anisoEnergyConst d t` on `(0, ∞)`. -/
theorem anisoEnergyConst_anti (d : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    anisoEnergyConst d t₂ ≤ anisoEnergyConst d t₁ := by
  rw [anisoEnergyConst_def, anisoEnergyConst_def]
  have hlt1 : (2 : ℝ) ^ (-t₁) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr ht₁)
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hlt1) (by
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg h)])
end EnergyConst

section EnergyBound
private def unitGridBox (d : ℕ) (k : ℕ) (c : Fin d → ℤ) : AnisoBox d := ⟨(k : ℤ), c⟩
private def unitGridSet (d : ℕ) (k : ℕ) (c : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (unitGridBox d k c).toSet (fun _ ↦ 1)
private lemma measurableSet_unitGridSet (d : ℕ) (k : ℕ) (c : Fin d → ℤ) :
    MeasurableSet (unitGridSet d k c) := (unitGridBox d k c).measurableSet_toSet (fun _ ↦ 1)
private lemma mem_unitGridSet_iff {d : ℕ} {k : ℕ} {c : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitGridSet d k c ↔
      ∀ i : Fin d, x i ∈ Ico ((c i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
        (((c i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) := by
  simp only [unitGridSet, unitGridBox, AnisoBox.mem_toSet_iff, AnisoBox.origin_apply,
    AnisoBox.sideLen_def, Nat.cast_one, neg_mul, one_mul, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
private lemma mem_unitGridSet_floor (d k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitGridSet d (k + 1) (fun i ↦ ⌊x i * (2 : ℝ) ^ (k + 1)⌋) := by
  rw [mem_unitGridSet_iff]
  intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [show (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (k + 1))⁻¹ by rw [zpow_neg, zpow_natCast]]
  exact ⟨(mul_inv_le_iff₀ h2pos).mpr (Int.floor_le _),
    (lt_mul_inv_iff₀ h2pos).mpr (Int.lt_floor_add_one _)⟩
private def unitGridCoords (d : ℕ) (k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 0 ((2 : ℤ) ^ k)
private def unitNeighborCoords {d : ℕ} (c : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (2 * (c i / 2) - 2) (2 * (c i / 2) + 3)
private lemma card_unitNeighborCoords {d : ℕ} (c : Fin d → ℤ) :
    (unitNeighborCoords c).card = 6 ^ d := by
  rw [unitNeighborCoords, Fintype.card_piFinset]
  simp [show ∀ i : Fin d, (Finset.Icc (2 * (c i / 2) - 2) (2 * (c i / 2) + 3)).card = 6 by
    intro i; rw [Int.card_Icc]; omega]
private def unitGridPairSet (d : ℕ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (⋃ c ∈ unitGridCoords d k, ⋃ c' ∈ unitNeighborCoords c,
    unitGridSet d k c ×ˢ unitGridSet d k c') ∩
    {p | (2 : ℝ) ^ (-(k : ℤ)) ≤ dist p.1 p.2}
private lemma measurableSet_unitGridPairSet (d : ℕ) (k : ℕ) :
    MeasurableSet (unitGridPairSet d k) := by
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biUnion _ fun c _ ↦ Finset.measurableSet_biUnion _ fun c' _ ↦ ?_
    exact (measurableSet_unitGridSet d k c).prod (measurableSet_unitGridSet d k c')
  · exact measurableSet_le measurable_const continuous_dist.measurable
private lemma closedUnitCube_prod_diff_diag_subset_iUnion (d : ℕ) :
    (closedUnitCube d ×ˢ closedUnitCube d) ∩ {p | p.1 ≠ p.2} ⊆
      ⋃ k : ℕ, unitGridPairSet d (k + 1) := by
  intro ⟨x, y⟩ ⟨⟨hx, hy⟩, hne⟩
  let P : ℕ → Prop := fun m ↦ ∃ i : Fin d, 2 ≤ |⌊x i * (2 : ℝ) ^ m⌋ - ⌊y i * (2 : ℝ) ^ m⌋|
  have hP0 : ¬ P 0 := by
    rintro ⟨i, hi⟩; simp only [pow_zero, mul_one] at hi
    have hfx : (0 : ℤ) ≤ ⌊x i⌋ ∧ ⌊x i⌋ ≤ 1 := ⟨Int.floor_nonneg.mpr (hx i).1,
      Int.le_of_lt_add_one (Int.floor_lt.mpr
        (by exact_mod_cast (by linarith [(hx i).2] : x i < 1 + 1)))⟩
    have hfy : (0 : ℤ) ≤ ⌊y i⌋ ∧ ⌊y i⌋ ≤ 1 := ⟨Int.floor_nonneg.mpr (hy i).1,
      Int.le_of_lt_add_one (Int.floor_lt.mpr
        (by exact_mod_cast (by linarith [(hy i).2] : y i < 1 + 1)))⟩
    have := abs_le.mpr (show -1 ≤ ⌊x i⌋ - ⌊y i⌋ ∧ ⌊x i⌋ - ⌊y i⌋ ≤ 1 by omega)
    omega
  have hP_ex : ∃ m : ℕ, P m := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hne (PiLp.ext hall)
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (3 / |x i - y i|)).exists
    refine ⟨m, i, ?_⟩
    have h3 : 3 ≤ |x i - y i| * (2 : ℝ) ^ m := by
      have := (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hi))).mp hm; linarith
    have hfx1 := Int.floor_le (x i * (2 : ℝ) ^ m)
    have hfx2 := Int.sub_one_lt_floor (x i * (2 : ℝ) ^ m)
    have hfy1 := Int.floor_le (y i * (2 : ℝ) ^ m)
    have hfy2 := Int.sub_one_lt_floor (y i * (2 : ℝ) ^ m)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at h3
      have hgt1Z : (1 : ℤ) < ⌊y i * (2 : ℝ) ^ m⌋ - ⌊x i * (2 : ℝ) ^ m⌋ := by
        exact_mod_cast (show (1 : ℝ) < ((⌊y i * (2 : ℝ) ^ m⌋ - ⌊x i * (2 : ℝ) ^ m⌋ : ℤ) : ℝ) by
          push_cast
          linarith [show (y i - x i) * (2 : ℝ) ^ m = y i * (2 : ℝ) ^ m - x i * (2 : ℝ) ^ m by ring])
      exact (show (2 : ℤ) ≤ ⌊y i * (2 : ℝ) ^ m⌋ - ⌊x i * (2 : ℝ) ^ m⌋ by omega).trans
        ((neg_le_abs _).trans' (by omega))
    · rw [abs_of_pos (sub_pos.mpr hgt)] at h3
      have hgt1Z : (1 : ℤ) < ⌊x i * (2 : ℝ) ^ m⌋ - ⌊y i * (2 : ℝ) ^ m⌋ := by
        exact_mod_cast (show (1 : ℝ) < ((⌊x i * (2 : ℝ) ^ m⌋ - ⌊y i * (2 : ℝ) ^ m⌋ : ℤ) : ℝ) by
          push_cast
          linarith [show (x i - y i) * (2 : ℝ) ^ m = x i * (2 : ℝ) ^ m - y i * (2 : ℝ) ^ m by ring])
      exact (show (2 : ℤ) ≤ ⌊x i * (2 : ℝ) ^ m⌋ - ⌊y i * (2 : ℝ) ^ m⌋ by omega).trans
        (le_abs_self _)
  classical
  let j := Nat.find hP_ex
  have hj_spec : P j := Nat.find_spec hP_ex
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hP0 (hj0 ▸ hj_spec)
  let k := j - 1
  have hjk : j = k + 1 := (Nat.sub_add_cancel hj_pos).symm
  have hk_not : ¬ P k := Nat.find_min hP_ex (Nat.sub_lt hj_pos zero_lt_one)
  let c : Fin d → ℤ := fun i ↦ ⌊x i * (2 : ℝ) ^ (k + 1)⌋
  let c' : Fin d → ℤ := fun i ↦ ⌊y i * (2 : ℝ) ^ (k + 1)⌋
  refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
  · refine mem_iUnion₂.mpr ⟨c, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_,
      mem_iUnion₂.mpr ⟨c', Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_,
        mem_unitGridSet_floor d k x, mem_unitGridSet_floor d k y⟩⟩
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      exact ⟨Int.floor_nonneg.mpr (mul_nonneg (hx i).1 h2pos.le),
        Int.le_of_lt_add_one (Int.floor_lt.mpr (by
          exact_mod_cast (show x i * (2 : ℝ) ^ (k + 1) < (((2 : ℤ) ^ (k + 1) + 1 : ℤ) : ℝ) by
            have := mul_le_mul_of_nonneg_right (hx i).2 h2pos.le; push_cast; linarith)))⟩
    · let p : ℤ := ⌊x i * (2 : ℝ) ^ k⌋; let q : ℤ := ⌊y i * (2 : ℝ) ^ k⌋
      have hpq : |p - q| ≤ 1 := by
        by_contra hgt; push Not at hgt; exact hk_not ⟨i, hgt⟩
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
      have hcp1 : 2 * p ≤ c i := Int.le_floor.mpr (by
        exact_mod_cast (show 2 * (p : ℝ) ≤ x i * (2 : ℝ) ^ (k + 1) by
          rw [hpow]; linarith [Int.floor_le (x i * (2 : ℝ) ^ k)]))
      have hcp2 : c i < 2 * p + 2 := Int.floor_lt.mpr (by
        push_cast; rw [hpow]; linarith [Int.lt_floor_add_one (x i * (2 : ℝ) ^ k)])
      have hcq1 : 2 * q ≤ c' i := Int.le_floor.mpr (by
        exact_mod_cast (show 2 * (q : ℝ) ≤ y i * (2 : ℝ) ^ (k + 1) by
          rw [hpow]; linarith [Int.floor_le (y i * (2 : ℝ) ^ k)]))
      have hcq2 : c' i < 2 * q + 2 := Int.floor_lt.mpr (by
        push_cast; rw [hpow]; linarith [Int.lt_floor_add_one (y i * (2 : ℝ) ^ k)])
      have hp_eq : p = c i / 2 := by omega
      have hq_bounds := abs_le.mp hpq
      omega
  · obtain ⟨i, hi⟩ := hjk ▸ hj_spec
    have hci_abs : 2 ≤ |c i - c' i| := hi
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hfx1 : (c i : ℝ) ≤ x i * (2 : ℝ) ^ (k + 1) := Int.floor_le _
    have hfx2 : x i * (2 : ℝ) ^ (k + 1) < (c i : ℝ) + 1 := Int.lt_floor_add_one _
    have hfy1 : (c' i : ℝ) ≤ y i * (2 : ℝ) ^ (k + 1) := Int.floor_le _
    have hfy2 : y i * (2 : ℝ) ^ (k + 1) < (c' i : ℝ) + 1 := Int.lt_floor_add_one _
    have hgt1 : 1 < |x i - y i| * (2 : ℝ) ^ (k + 1) := by
      rcases lt_or_gt_of_ne (show c i ≠ c' i by
          intro heq; rw [heq, sub_self, abs_zero] at hci_abs; omega) with hlt | hgt
      · have hleR : (c i : ℝ) + 2 ≤ (c' i : ℝ) := by
          exact_mod_cast (show c i + 2 ≤ c' i by rcases le_abs.mp hci_abs with h1 | h2 <;> omega)
        rw [abs_of_neg (by nlinarith : x i - y i < 0)]; nlinarith
      · have hleR : (c' i : ℝ) + 2 ≤ (c i : ℝ) := by
          exact_mod_cast (show c' i + 2 ≤ c i by rcases le_abs.mp hci_abs with h1 | h2 <;> omega)
        rw [abs_of_pos (by nlinarith : 0 < x i - y i)]; nlinarith
    rw [mem_ofPred_eq, show (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (k + 1))⁻¹ by
      rw [zpow_neg, zpow_natCast]]
    refine ((inv_lt_iff_one_lt_mul₀ h2pos).mpr hgt1).le.trans ?_
    simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
private lemma measure_unitGridSet_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) {L s : ℝ}
    (ϑ : Measure (EuclideanSpace ℝ (Fin d)))
    (hϑ : ∀ Q : AnisoBox d, ϑ (Q.toSet n) ≤ ENNReal.ofReal (L * Q.length ^ s))
    (k : ℕ) (c : Fin d → ℤ) :
    ϑ (unitGridSet d k c) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((anisoSum n : ℝ) - (d : ℝ)) * (k : ℝ)) *
        (L * ((2 : ℝ) ^ (-(k : ℤ))) ^ s)) := by
  let P : Finset (AnisoBox d) := (Fintype.piFinset fun i : Fin d ↦
      Finset.Ico (c i * (2 : ℤ) ^ ((n i - 1) * k)) ((c i + 1) * (2 : ℤ) ^ ((n i - 1) * k))).image
      (fun m ↦ ⟨(k : ℤ), m⟩)
  have hcov : unitGridSet d k c ⊆ ⋃ Q ∈ P, Q.toSet n := fun x hx ↦ by
    rw [mem_unitGridSet_iff] at hx
    let Q := AnisoBox.ofPoint n (k : ℤ) x
    refine mem_iUnion₂.mpr ⟨Q, Finset.mem_image.mpr ⟨Q.coord,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr ?_, AnisoBox.ext rfl rfl⟩,
      AnisoBox.mem_ofPoint n (k : ℤ) x⟩
    have hxi := hx i; have hni : 1 ≤ n i := hn i
    have hpow_eq : (2 : ℝ) ^ (-(k : ℤ)) =
        ((2 : ℤ) ^ ((n i - 1) * k) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * (k : ℤ)) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; rw [Nat.cast_mul, Nat.cast_sub hni]; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n i : ℤ) * (k : ℤ)) := by positivity
    rw [hpow_eq] at hxi
    have hlo : ((c i * (2 : ℤ) ^ ((n i - 1) * k) : ℤ) : ℝ) ≤
        x i * (2 : ℝ) ^ ((n i : ℤ) * (k : ℤ)) := by
      have hmul := mul_le_mul_of_nonneg_right hxi.1 hpos.le
      rw [mul_zpow_neg_mul_cancel] at hmul; push_cast; exact hmul
    have hhi : x i * (2 : ℝ) ^ ((n i : ℤ) * (k : ℤ)) <
        (((c i + 1) * (2 : ℤ) ^ ((n i - 1) * k) : ℤ) : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hxi.2 hpos
      rw [mul_zpow_neg_mul_cancel] at hmul; push_cast; exact hmul
    exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩
  have hcard : P.card = 2 ^ ((anisoSum n - d) * k) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg AnisoBox.coord h),
      Fintype.card_piFinset]
    have hci : ∀ i : Fin d, (Finset.Ico (c i * (2 : ℤ) ^ ((n i - 1) * k))
        ((c i + 1) * (2 : ℤ) ^ ((n i - 1) * k))).card = 2 ^ ((n i - 1) * k) := fun i ↦ by
      rw [Int.card_Ico, show (c i + 1) * (2 : ℤ) ^ ((n i - 1) * k) -
        c i * (2 : ℤ) ^ ((n i - 1) * k) = ((2 ^ ((n i - 1) * k) : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    simp_rw [hci, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
    congr 2
    have hsum : (∑ i : Fin d, (n i - 1)) + d = anisoSum n := by
      rw [anisoSum_def]
      have hd_eq : d = ∑ _i : Fin d, (1 : ℕ) := by simp
      calc (∑ i : Fin d, (n i - 1)) + d
          = (∑ i : Fin d, (n i - 1)) + ∑ _i : Fin d, (1 : ℕ) := by rw [← hd_eq]
        _ = ∑ i : Fin d, (n i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin d, n i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hn i)
    omega
  calc ϑ (unitGridSet d k c) ≤ ϑ (⋃ Q ∈ P, Q.toSet n) := measure_mono hcov
    _ ≤ ∑ Q ∈ P, ϑ (Q.toSet n) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _Q ∈ P, ENNReal.ofReal (L * ((2 : ℝ) ^ (-(k : ℤ))) ^ s) := by
        refine Finset.sum_le_sum fun Q hQ ↦ (hϑ Q).trans_eq ?_
        have hQl : Q.level = (k : ℤ) := by
          rw [Finset.mem_image] at hQ; obtain ⟨_, _, rfl⟩ := hQ; rfl
        rw [AnisoBox.length_def, hQl]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((anisoSum n : ℝ) - (d : ℝ)) * (k : ℝ)) *
          (L * ((2 : ℝ) ^ (-(k : ℤ))) ^ s)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) ((anisoSum n - d) * k),
          Nat.cast_mul, Nat.cast_sub (dim_le_anisoSum hn)]
private lemma sum_measure_unitGridSet_le_one {d : ℕ} (k : ℕ)
    (ϑ : Measure (EuclideanSpace ℝ (Fin d))) (hmass : ϑ Set.univ ≤ 1) :
    ∑ c ∈ unitGridCoords d k, ϑ (unitGridSet d k c) ≤ 1 := by
  have hdisj : (unitGridCoords d k : Set (Fin d → ℤ)).PairwiseDisjoint (unitGridSet d k) := by
    intro c₁ _ c₂ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    exact congrArg AnisoBox.coord (AnisoBox.eq_of_level_eq_of_mem (n := fun _ ↦ 1)
      (Q := unitGridBox d k c₁) (R := unitGridBox d k c₂) rfl hx₁ hx₂)
  rw [← measure_biUnion_finset hdisj (fun c _ ↦ measurableSet_unitGridSet d k c)]
  exact (measure_mono (subset_univ _)).trans hmass

/-- **Riesz energy bound from anisotropic Frostman condition**: for
`∀ i, 1 ≤ n i`, `0 ≤ L`, `0 < σ`, and `σ + anisoSum n - d < s`, any finite Borel measure `ϑ`
supported on `closedUnitCube d` with `ϑ Set.univ ≤ 1` and
`ϑ (Q.toSet n) ≤ ENNReal.ofReal (L * Q.length ^ s)` for all `Q : AnisoBox d` satisfies
`rieszEnergy σ ϑ ≤ ENNReal.ofReal (L * anisoEnergyConst d (s - σ - anisoSum n + d))`
(generalizing the source statement by omitting the unused ambient conditions `1 ≤ d`
and `σ < d`). -/
theorem rieszEnergy_le_of_aniso_frostman {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {L : ℝ} (hL : 0 ≤ L) {σ s : ℝ} (hσ0 : 0 < σ)
    (hs : σ + (anisoSum n : ℝ) - (d : ℝ) < s)
    (ϑ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ϑ]
    (hsupp : ϑ (closedUnitCube d)ᶜ = 0)
    (hmass : ϑ Set.univ ≤ 1)
    (hϑ : ∀ Q : AnisoBox d, ϑ (Q.toSet n) ≤ ENNReal.ofReal (L * Q.length ^ s)) :
    rieszEnergy σ ϑ ≤
      ENNReal.ofReal (L * anisoEnergyConst d (s - σ - (anisoSum n : ℝ) + (d : ℝ))) := by
  have hs_pos : 0 < s := by
    have hd_le : (d : ℝ) ≤ (anisoSum n : ℝ) := by exact_mod_cast dim_le_anisoSum hn
    linarith
  have hnull_sing : NullSingletonClass ϑ := by
    refine ⟨fun x ↦ le_bot_iff.mp ?_⟩
    have hr1 : (2 : ℝ) ^ (-s) < 1 := by
      simpa using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hs_pos)
    have h1 : Tendsto (fun k : ℕ ↦ L * ((2 : ℝ) ^ (-s)) ^ k) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr1).const_mul L
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (L * ((2 : ℝ) ^ (-s)) ^ k))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h1
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    let Q := AnisoBox.ofPoint n (k : ℤ) x
    calc ϑ {x} ≤ ϑ (Q.toSet n) :=
          measure_mono (singleton_subset_iff.mpr (AnisoBox.mem_ofPoint n (k : ℤ) x))
      _ ≤ ENNReal.ofReal (L * Q.length ^ s) := hϑ Q
      _ = ENNReal.ofReal (L * ((2 : ℝ) ^ (-s)) ^ k) := by
          congr 2; rw [anisoBox_length_rpow, AnisoBox.ofPoint_level, Int.cast_natCast,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  have hprod_compl : (ϑ.prod ϑ) ((closedUnitCube d ×ˢ closedUnitCube d)ᶜ) = 0 := by
    have hsub : (closedUnitCube d ×ˢ closedUnitCube d)ᶜ ⊆
        ((closedUnitCube d)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (closedUnitCube d)ᶜ) := by
      rintro ⟨x, y⟩ hxy; rw [mem_compl_iff, mem_prod, not_and_or] at hxy
      exact hxy.elim (fun hx ↦ Or.inl ⟨hx, mem_univ y⟩) (fun hy ↦ Or.inr ⟨mem_univ x, hy⟩)
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    rw [Measure.prod_prod, Measure.prod_prod, hsupp, zero_mul, mul_zero, add_zero]
  have hm_cube : MeasurableSet (closedUnitCube d ×ˢ closedUnitCube d) :=
    (isClosed_closedUnitCube d).measurableSet.prod (isClosed_closedUnitCube d).measurableSet
  have hm_ne :
      MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  have hker_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist p.1 p.2 ^ (-σ)) :=
    ENNReal.continuous_rpow_const.measurable.comp measurable_edist
  have henergy_eq : rieszEnergy σ ϑ =
      ∫⁻ p in (closedUnitCube d ×ˢ closedUnitCube d) ∩ {p | p.1 ≠ p.2},
        edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) := by
    rw [rieszEnergy_eq_setLIntegral_ne_of_nullSingletonClass σ ϑ,
      ← lintegral_indicator hm_ne, ← lintegral_indicator (hm_cube.inter hm_ne)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hprod_compl] with p hp
    by_cases hne : p.1 ≠ p.2 <;> simp [hp, hne]
  let t : ℝ := s - σ - (anisoSum n : ℝ) + (d : ℝ)
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  let r : ℝ := (2 : ℝ) ^ (-t)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt_one : r < 1 := by
    simpa [r] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr ht_pos)
  have hterm_le : ∀ k : ℕ,
      ∫⁻ p in unitGridPairSet d (k + 1), edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) ≤
        ENNReal.ofReal (L * (6 : ℝ) ^ d * r ^ k) := fun k ↦ by
    let j : ℕ := k + 1
    have hker_bound : ∀ p ∈ unitGridPairSet d j,
        edist p.1 p.2 ^ (-σ) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ (-σ)) := fun p hp ↦ by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
      rw [edist_dist, ENNReal.ofReal_rpow_of_pos (hpos2.trans_le hp.2)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hpos2 hp.2 (neg_nonpos.mpr hσ0.le))
    let M_box : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (((anisoSum n : ℝ) - (d : ℝ)) * (j : ℝ)) *
      (L * ((2 : ℝ) ^ (-(j : ℤ))) ^ s))
    have hmeas_pair : (ϑ.prod ϑ) (unitGridPairSet d j) ≤ (6 : ℝ≥0∞) ^ d * M_box := by
      calc (ϑ.prod ϑ) (unitGridPairSet d j)
          ≤ (ϑ.prod ϑ) (⋃ c ∈ unitGridCoords d j, ⋃ c' ∈ unitNeighborCoords c,
              unitGridSet d j c ×ˢ unitGridSet d j c') := measure_mono inter_subset_left
        _ ≤ ∑ c ∈ unitGridCoords d j, ∑ c' ∈ unitNeighborCoords c,
              (ϑ.prod ϑ) (unitGridSet d j c ×ˢ unitGridSet d j c') :=
            (measure_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun c _ ↦ measure_biUnion_finset_le _ _)
        _ = ∑ c ∈ unitGridCoords d j,
              ϑ (unitGridSet d j c) * ∑ c' ∈ unitNeighborCoords c, ϑ (unitGridSet d j c') :=
            Finset.sum_congr rfl fun c _ ↦ by simp_rw [Measure.prod_prod, ← Finset.mul_sum]
        _ ≤ ∑ c ∈ unitGridCoords d j, ϑ (unitGridSet d j c) * ((6 : ℝ≥0∞) ^ d * M_box) := by
            refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_right ?_ _
            calc ∑ c' ∈ unitNeighborCoords c, ϑ (unitGridSet d j c')
                ≤ ∑ _c' ∈ unitNeighborCoords c, M_box :=
                  Finset.sum_le_sum fun c' _ ↦ measure_unitGridSet_le hn ϑ hϑ j c'
              _ = (6 : ℝ≥0∞) ^ d * M_box := by
                  rw [Finset.sum_const, nsmul_eq_mul, card_unitNeighborCoords]; norm_cast
        _ = (∑ c ∈ unitGridCoords d j, ϑ (unitGridSet d j c)) * ((6 : ℝ≥0∞) ^ d * M_box) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (6 : ℝ≥0∞) ^ d * M_box :=
            (mul_le_mul_left (sum_measure_unitGridSet_le_one j ϑ hmass) _).trans_eq (one_mul _)
    calc ∫⁻ p in unitGridPairSet d j, edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ)
        ≤ ∫⁻ _p in unitGridPairSet d j,
            ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ (-σ)) ∂(ϑ.prod ϑ) :=
          setLIntegral_mono' (measurableSet_unitGridPairSet d j) hker_bound
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ (-σ)) * ((6 : ℝ≥0∞) ^ d * M_box) := by
          rw [setLIntegral_const]; exact mul_le_mul_right hmeas_pair _
      _ ≤ ENNReal.ofReal (L * (6 : ℝ) ^ d * r ^ k) := by
          have h6 : (6 : ℝ≥0∞) ^ d = ENNReal.ofReal ((6 : ℝ) ^ d) := by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          rw [h6, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_eq : ((2 : ℝ) ^ (-(j : ℤ))) ^ (-σ) *
              ((6 : ℝ) ^ d * ((2 : ℝ) ^ (((anisoSum n : ℝ) - (d : ℝ)) * (j : ℝ)) *
                (L * ((2 : ℝ) ^ (-(j : ℤ))) ^ s))) = L * (6 : ℝ) ^ d * r ^ j := by
            have h1 : ((2 : ℝ) ^ (-(j : ℤ))) ^ (-σ) = (2 : ℝ) ^ ((j : ℝ) * σ) := by
              rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
            have h2 : ((2 : ℝ) ^ (-(j : ℤ))) ^ s = (2 : ℝ) ^ (-(j : ℝ) * s) := by
              rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
            have hrj : r ^ j = (2 : ℝ) ^ ((j : ℝ) * (-t)) := by
              dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
            rw [h1, h2, hrj]
            have hprod : (2 : ℝ) ^ ((j : ℝ) * σ) *
                ((2 : ℝ) ^ (((anisoSum n : ℝ) - (d : ℝ)) * (j : ℝ)) *
                  (2 : ℝ) ^ (-(j : ℝ) * s)) = (2 : ℝ) ^ ((j : ℝ) * (-t)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; dsimp only [t]; ring
            linear_combination L * (6 : ℝ) ^ d * hprod
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_left (by
            dsimp only [j]; rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hr_nonneg k) hr_lt_one.le)
            (mul_nonneg hL (by positivity))
  have hiUnion_le :
      ∫⁻ p in ⋃ k : ℕ, unitGridPairSet d (k + 1), edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) ≤
        ∑' k : ℕ, ∫⁻ p in unitGridPairSet d (k + 1), edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) := by
    rw [← lintegral_indicator
      (MeasurableSet.iUnion fun k ↦ measurableSet_unitGridPairSet d (k + 1))]
    simp_rw [← lintegral_indicator (measurableSet_unitGridPairSet d (_ + 1))]
    rw [← lintegral_tsum fun k ↦
      (hker_meas.indicator (measurableSet_unitGridPairSet d (k + 1))).aemeasurable]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ ⋃ k : ℕ, unitGridPairSet d (k + 1)
    · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hp
      rw [indicator_of_mem hp]
      exact (indicator_of_mem hk₀ _).symm.trans_le
        (le_tsum (fun k ↦ (unitGridPairSet d (k + 1)).indicator
          (fun q ↦ edist q.1 q.2 ^ (-σ)) p) k₀)
    · rw [indicator_of_notMem hp]; exact zero_le
  calc rieszEnergy σ ϑ
      = ∫⁻ p in (closedUnitCube d ×ˢ closedUnitCube d) ∩ {p | p.1 ≠ p.2},
          edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) := henergy_eq
    _ ≤ ∫⁻ p in ⋃ k : ℕ, unitGridPairSet d (k + 1), edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) :=
        lintegral_mono_set (closedUnitCube_prod_diff_diag_subset_iUnion d)
    _ ≤ ∑' k : ℕ, ∫⁻ p in unitGridPairSet d (k + 1), edist p.1 p.2 ^ (-σ) ∂(ϑ.prod ϑ) := hiUnion_le
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (L * (6 : ℝ) ^ d * r ^ k) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (L * (6 : ℝ) ^ d) * ∑' k : ℕ, (ENNReal.ofReal r) ^ k := by
        rw [show (fun k : ℕ ↦ ENNReal.ofReal (L * (6 : ℝ) ^ d * r ^ k)) =
          fun k : ℕ ↦ ENNReal.ofReal (L * (6 : ℝ) ^ d) * (ENNReal.ofReal r) ^ k from
            funext fun k ↦ by
              rw [ENNReal.ofReal_mul (mul_nonneg hL (by positivity)), ENNReal.ofReal_pow hr_nonneg],
          ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (L * anisoEnergyConst d t) := by
        rw [ENNReal.tsum_geometric,
          show (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal (1 - r) by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hr_nonneg],
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt_one),
          ← ENNReal.ofReal_mul (mul_nonneg hL (by positivity)), anisoEnergyConst_def]
        congr 1; ring

end EnergyBound

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses
private noncomputable def verticalSegMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, t]
private lemma isometry_verticalSegMap : Isometry verticalSegMap := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [verticalSegMap, Real.dist_eq, Real.sqrt_sq_eq_abs]
private noncomputable def verticalSegMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map verticalSegMap
private lemma isProbabilityMeasure_verticalSegMeasure : IsProbabilityMeasure verticalSegMeasure :=
  ⟨by rw [verticalSegMeasure, Measure.map_apply isometry_verticalSegMap.continuous.measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc]; norm_num⟩
private lemma verticalSegMeasure_compl_closedUnitCube :
    verticalSegMeasure (closedUnitCube 2)ᶜ = 0 := by
  have hmeas := isometry_verticalSegMap.continuous.measurable
  rw [verticalSegMeasure, Measure.map_apply hmeas (isClosed_closedUnitCube 2).measurableSet.compl,
    Measure.restrict_apply (hmeas (isClosed_closedUnitCube 2).measurableSet.compl)]
  have hemp : verticalSegMap ⁻¹' (closedUnitCube 2)ᶜ ∩ Icc (0 : ℝ) 1 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun t ⟨htc, ht⟩ ↦ htc fun i ↦ ?_
    fin_cases i
    · simp [verticalSegMap]
    · simpa [verticalSegMap] using ht
  rw [hemp, measure_empty]
private lemma verticalSegMeasure_box_le (Q : AnisoBox 2) :
    verticalSegMeasure (Q.toSet ![1, 2]) ≤ ENNReal.ofReal ((1 : ℝ) * Q.length ^ (2 : ℝ)) := by
  have hmeas := isometry_verticalSegMap.continuous.measurable
  rw [verticalSegMeasure, Measure.map_apply hmeas (Q.measurableSet_toSet ![1, 2]),
    Measure.restrict_apply (hmeas (Q.measurableSet_toSet ![1, 2])), one_mul]
  calc volume (verticalSegMap ⁻¹' Q.toSet ![1, 2] ∩ Icc (0 : ℝ) 1)
      ≤ volume (Ico (Q.origin ![1, 2] 1) (Q.origin ![1, 2] 1 + Q.sideLen ![1, 2] 1)) :=
        measure_mono fun t ht ↦ by have h1 := ht.1 1; simpa [verticalSegMap] using h1
    _ = ENNReal.ofReal (Q.length ^ (2 : ℝ)) := by
        rw [Real.volume_Ico, add_sub_cancel_left, Q.sideLen_eq_length_pow ![1, 2] 1]; simp
/-- **Positive witness on `closedUnitCube 2` with anisotropic exponents `n = ![1, 2]`**:
there exists a nontrivial probability measure `ϑ` supported on `closedUnitCube 2` satisfying an
anisotropic `(5 / 2)`-Frostman box bound, vanishing on the frontier of every anisotropic box, and
having finite Riesz `1`-energy. -/
theorem exists_aniso_frostman_witness_closedUnitCube_two :
    ∃ ϑ : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure ϑ ∧ ϑ (closedUnitCube 2)ᶜ = 0 ∧
      (∀ q : AnisoBox 2, ϑ (frontier (q.toSet ![1, 2])) = 0) ∧ rieszEnergy 1 ϑ < ⊤ := by
  let n : Fin 2 → ℕ := ![1, 2]
  have hn : ∀ i : Fin 2, 1 ≤ n i := fun i ↦ by fin_cases i <;> decide
  have hS : anisoSum n = 3 := by rw [anisoSum_def, Fin.sum_univ_two]; rfl
  have hN : anisoMax n = 2 := by rw [anisoMax_def]; decide
  have hcube_compact : IsCompact (closedUnitCube 2) := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph
    rw [show closedUnitCube 2 = e '' Set.univ.pi (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) from by
      ext x; exact ⟨fun hx ↦ ⟨fun i ↦ x i, fun i _ ↦ hx i, by ext i; rfl⟩,
        fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i (mem_univ i)⟩]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
  obtain ⟨ϑ₀, _, hcompl₀, _, hmass_ge₀, _, hbox₀⟩ :=
    exists_aniso_frostman_measure_of_isCompact (by omega) hn
      (s := 5 / 2) (by norm_num) hcube_compact
  have hint : (interior (closedUnitCube 2)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    refine ⟨p, mem_interior.mpr ⟨Metric.ball p (1 / 4), fun x hx i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    have hxi : |x i - p i| < 1 / 4 := (by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) i :
      |x i - p i| ≤ dist x p).trans_lt (Metric.mem_ball.mp hx)
    have hpi : p i = 1 / 2 := rfl; rw [hpi, abs_lt] at hxi; exact ⟨by linarith, by linarith⟩
  have hdim : (dimH (closedUnitCube 2)).toReal = 2 := by
    rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
    norm_num
  have hmass_pos : 0 < ϑ₀ Set.univ := (anisoContent_pos_of_lt_dimH (by omega) hn (by norm_num)
    (by rw [hS, hN, hdim]; norm_num)).trans_le hmass_ge₀
  let c : ℝ := (ϑ₀ Set.univ)⁻¹.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top ϑ₀ Set.univ))
    (ENNReal.inv_ne_top.mpr hmass_pos.ne')
  let ϑ : Measure (EuclideanSpace ℝ (Fin 2)) := (ϑ₀ Set.univ)⁻¹ • ϑ₀
  have hprob : IsProbabilityMeasure ϑ := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hmass_pos.ne' (measure_ne_top ϑ₀ Set.univ)]⟩
  have hcompl : ϑ (closedUnitCube 2)ᶜ = 0 := by rw [smul_apply, smul_eq_mul, hcompl₀, mul_zero]
  let L : ℝ := c * (3 : ℝ) ^ (2 : ℕ); have hL : 0 ≤ L := by positivity
  have hbox : ∀ Q : AnisoBox 2, ϑ (Q.toSet n) ≤ ENNReal.ofReal (L * Q.length ^ (5 / 2 : ℝ)) := by
    intro Q; rw [smul_apply, smul_eq_mul]
    refine (mul_le_mul_right (hbox₀ Q) _).trans_eq ?_
    rw [(ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hmass_pos.ne')).symm,
      show (3 : ℝ≥0∞) ^ (2 : ℕ) = ENNReal.ofReal ((3 : ℝ) ^ (2 : ℕ)) by norm_num,
      ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ϑ, hprob, hcompl,
    anisoBox_frontier_null_of_frostman (by omega) hn (by rw [hS]; norm_num) hL ϑ hbox,
    (rieszEnergy_le_of_aniso_frostman hn hL zero_lt_one (by rw [hS]; norm_num) ϑ hcompl
      (by simp [hprob.measure_univ]) hbox).trans_lt ENNReal.ofReal_lt_top⟩
/-- **Critical-threshold negative witness for box boundary vanishing**: in
`EuclideanSpace ℝ (Fin 2)` with `n = ![1, 2]` and critical exponent `s = 2 = anisoSum n - 1`,
the vertical segment measure on `{0} × [0, 1]` satisfies the global `2`-Frostman box bound with
constant `L = 1`, yet assigns full mass `1` to the frontier of the unit box `⟨0, 0⟩`. -/
theorem anisoBox_frontier_pos_critical_witness :
    ∃ (ϑ : Measure (EuclideanSpace ℝ (Fin 2))) (q : AnisoBox 2), IsProbabilityMeasure ϑ ∧
      (∀ Q : AnisoBox 2, ϑ (Q.toSet ![1, 2]) ≤ ENNReal.ofReal ((1 : ℝ) * Q.length ^ (2 : ℝ))) ∧
      ϑ (frontier (q.toSet ![1, 2])) = 1 := by
  let q : AnisoBox 2 := ⟨0, 0⟩
  refine ⟨verticalSegMeasure, q, isProbabilityMeasure_verticalSegMeasure,
    verticalSegMeasure_box_le, ?_⟩
  have hmeas := isometry_verticalSegMap.continuous.measurable
  rw [verticalSegMeasure, Measure.map_apply hmeas isClosed_frontier.measurableSet,
    Measure.restrict_apply (hmeas isClosed_frontier.measurableSet)]
  have hsub : Icc (0 : ℝ) 1 ⊆ verticalSegMap ⁻¹' frontier (q.toSet ![1, 2]) ∩ Icc (0 : ℝ) 1 := by
    intro t ht; refine ⟨?_, ht⟩
    rw [mem_preimage, mem_frontier_toSet_iff]; refine ⟨?_, 0, Or.inl (by simp [verticalSegMap, q])⟩
    dsimp only [q]; rw [AnisoBox.closure_toSet]; intro i; fin_cases i
    · simp [verticalSegMap, AnisoBox.origin_apply, AnisoBox.sideLen_def]
    · simp [verticalSegMap, AnisoBox.origin_apply, AnisoBox.sideLen_def, ht.1, ht.2]
  rw [subset_antisymm inter_subset_right hsub, Real.volume_Icc]; norm_num
/-- **Critical-threshold negative witness for Riesz energy**: in `EuclideanSpace ℝ (Fin 2)` with
`n = ![1, 2]`, `s = 2`, and `σ = 1 = s - anisoSum n + d`, the vertical segment measure on
`{0} × [0, 1]` is a probability measure supported on `closedUnitCube 2` satisfying the global
`2`-Frostman box bound with constant `L = 1`, yet has infinite Riesz `1`-energy (`= ⊤`). -/
theorem rieszEnergy_eq_top_critical_witness :
    ∃ ϑ : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure ϑ ∧
      ϑ (closedUnitCube 2)ᶜ = 0 ∧
      (∀ Q : AnisoBox 2, ϑ (Q.toSet ![1, 2]) ≤ ENNReal.ofReal ((1 : ℝ) * Q.length ^ (2 : ℝ))) ∧
      rieszEnergy 1 ϑ = ⊤ := by
  refine ⟨verticalSegMeasure, isProbabilityMeasure_verticalSegMeasure,
    verticalSegMeasure_compl_closedUnitCube, verticalSegMeasure_box_le, ?_⟩
  rw [verticalSegMeasure, rieszEnergy_map_isometry 1
    isometry_verticalSegMap.continuous.measurable isometry_verticalSegMap]
  by_contra hne
  exact not_lt_of_ge le_rfl
    ((rieszEnergy_volume_restrict_Icc_lt_top_iff zero_le_one).mp (lt_top_iff_ne_top.mpr hne))
end Witnesses

end Papers.arxiv_2304_02882
