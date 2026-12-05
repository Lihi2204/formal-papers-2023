module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2303_04728.Norms

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lorentz Balls, Uniform Measures, and Asymptotic Constants

This module defines the Lorentz unit balls and normalizations (`lorentzUnitBall`,
`normalizedLorentzBall`, `normalizedPosLorentzBall`, `lpUnitBall`, `volNormalizedLorentzBall`,
`volNormalizedLpBall`), their uniform probability measures (`lorentzUniformMeasure`,
`normalizedLorentzUniformMeasure`, `volNormalizedLorentzUniformMeasure`), the Weyl chamber and
cumulative weights (`weylChamber`, `kappa`), and the limiting densities, curves, and asymptotic
constants (`limitingDensity`, `limitingMeasure`, `limitingProbMeasure`, `limitOrderCurve`,
`approxErrorScale`, `meanOrderCoeff`, `cltSigmaSq`, `llnLimitNorm`, `intersectThreshold`).

## Source correspondence

Corresponds to Section 1, Section 2, and Section 3.1 of Zakhar Kabluchko, Joscha Prochno,
and Mathias Sonnleitner, "A probabilistic approach to Lorentz balls $\ell_{q,1}^n$"
(`arXiv:2303.04728`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Pointwise

namespace Papers.arxiv_2303_04728

/-! ### 3. Lorentz Balls, Normalization, and Uniform Probability Measures -/

/-- The unit ball $\mathbb{B}_{q,p}^n = \{x \in \mathbb{R}^n : \|x\|_{q,p} \le 1\}$. -/
def lorentzUnitBall (q p : ℝ≥0∞) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lorentzNorm q p x ≤ 1}

theorem mem_lorentzUnitBall_iff {q p : ℝ≥0∞} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lorentzUnitBall q p n ↔ lorentzNorm q p x ≤ 1 := Iff.rfl

theorem zero_mem_lorentzUnitBall {q p : ℝ≥0∞} (hp0 : p ≠ 0) (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ lorentzUnitBall q p n := by
  simp [mem_lorentzUnitBall_iff, lorentzNorm_zero hp0]

/-- Normalization scale: $n^{1/q}$ for $q < \infty$ and $\log(n + 1)$ for $q = \infty$. -/
def normScale (q : ℝ≥0∞) (n : ℕ) : ℝ :=
  if q = ⊤ then Real.log (n + 1) else (n : ℝ) ^ invExp q

theorem normScale_def (q : ℝ≥0∞) (n : ℕ) :
    normScale q n = if q = ⊤ then Real.log (n + 1) else (n : ℝ) ^ invExp q := rfl

@[simp]
theorem normScale_top (n : ℕ) : normScale ⊤ n = Real.log (n + 1) := by
  simp [normScale_def]

theorem normScale_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ⊤) (n : ℕ) :
    normScale q n = (n : ℝ) ^ invExp q := by
  simp only [normScale_def, hq, ↓reduceIte]

theorem normScale_pos {q : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n) : 0 < normScale q n := by
  by_cases hq : q = ⊤
  · subst hq; rw [normScale_top]
    exact Real.log_pos (by norm_cast; omega)
  · rw [normScale_of_ne_top hq]
    exact Real.rpow_pos_of_pos (by positivity) _

/-- The normalized Lorentz ball $\widetilde{\mathbb{D}}_{q,p}^n = s_{n,q} \mathbb{B}_{q,p}^n$. -/
def normalizedLorentzBall (q p : ℝ≥0∞) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  normScale q n • lorentzUnitBall q p n

theorem normalizedLorentzBall_def (q p : ℝ≥0∞) (n : ℕ) :
    normalizedLorentzBall q p n = normScale q n • lorentzUnitBall q p n := rfl

theorem mem_normalizedLorentzBall_iff {q p : ℝ≥0∞} (hp0 : p ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ normalizedLorentzBall q p n ↔ lorentzNorm q p x ≤ normScale q n := by
  have hs := normScale_pos (q := q) hn
  rw [normalizedLorentzBall_def, Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne',
    mem_lorentzUnitBall_iff, lorentzNorm_smul hp0, abs_of_pos (inv_pos.mpr hs),
    inv_mul_le_iff₀ hs, mul_one]

theorem mem_normalizedLorentzBall_iff_sum_div {q p : ℝ≥0∞} (hq : q ≠ ⊤) (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ normalizedLorentzBall q p n ↔
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (((i : ℕ) + 1 : ℝ) / n) ^ (p.toReal * invExp q - 1) *
          nonIncreasingAbsRearr x i ^ p.toReal ≤ 1 := by
  rw [mem_normalizedLorentzBall_iff hp0 hn, normScale_of_ne_top hq, lorentzNorm_of_ne_top hp]
  have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_nn : 0 ≤ ∑ i : Fin n,
      (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) * nonIncreasingAbsRearr x i) ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (nonIncreasingAbsRearr_nonneg x _)) _
  rw [invExp_eq_inv_toReal p] at hS_nn ⊢
  have hrpow_iff :
      (∑ i : Fin n,
        (((i : ℕ) + 1 : ℝ) ^ (invExp q - p.toReal⁻¹) *
          nonIncreasingAbsRearr x i) ^ p.toReal) ^ p.toReal⁻¹ ≤ (n : ℝ) ^ invExp q ↔
      ∑ i : Fin n,
        (((i : ℕ) + 1 : ℝ) ^ (invExp q - p.toReal⁻¹) *
          nonIncreasingAbsRearr x i) ^ p.toReal ≤ (n : ℝ) ^ (p.toReal * invExp q) := by
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg (by positivity) _) hpt,
      ← Real.rpow_mul hS_nn, inv_mul_cancel₀ hpt.ne', Real.rpow_one,
      ← Real.rpow_mul hn0.le, mul_comm (invExp q) p.toReal]
  rw [hrpow_iff]
  have hfactor : ∀ i : Fin n,
      (((i : ℕ) + 1 : ℝ) ^ (invExp q - p.toReal⁻¹) * nonIncreasingAbsRearr x i) ^ p.toReal =
      (n : ℝ) ^ (p.toReal * invExp q - 1) *
        ((((i : ℕ) + 1 : ℝ) / n) ^ (p.toReal * invExp q - 1) *
          nonIncreasingAbsRearr x i ^ p.toReal) := fun i ↦ by
    have hi : (0 : ℝ) < (i : ℕ) + 1 := by positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hi.le _) (nonIncreasingAbsRearr_nonneg x i),
      ← Real.rpow_mul hi.le, sub_mul, inv_mul_cancel₀ hpt.ne', mul_comm _ p.toReal,
      Real.div_rpow hi.le hn0.le]
    have hnn : (n : ℝ) ^ (p.toReal * invExp q - 1) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    field_simp [hnn]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hpow_pos : 0 < (n : ℝ) ^ (p.toReal * invExp q) := Real.rpow_pos_of_pos hn0 _
  have hpow_rel :
      (n : ℝ) ^ (p.toReal * invExp q - 1) = (n : ℝ) ^ (p.toReal * invExp q) * (n : ℝ)⁻¹ := by
    rw [Real.rpow_sub hn0, Real.rpow_one, div_eq_mul_inv]
  rw [hpow_rel, mul_assoc]
  constructor
  · intro h
    exact (mul_le_mul_iff_right₀ hpow_pos).mp (h.trans_eq (mul_one _).symm)
  · intro h
    exact (mul_le_mul_of_nonneg_left h hpow_pos.le).trans_eq (mul_one _)

/-- The positive-orthant normalized Lorentz ball
$\widetilde{\mathbb{D}}_{q,p,+}^n = \widetilde{\mathbb{D}}_{q,p}^n \cap \mathbb{R}_+^n$. -/
def normalizedPosLorentzBall (q p : ℝ≥0∞) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  normalizedLorentzBall q p n ∩ {x | ∀ i, 0 ≤ x i}

theorem mem_normalizedPosLorentzBall_iff {q p : ℝ≥0∞} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ normalizedPosLorentzBall q p n ↔ x ∈ normalizedLorentzBall q p n ∧ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The $\ell_r^n$ unit ball $\mathbb{B}_r^n = \{x \in \mathbb{R}^n : \|x\|_r \le 1\}$. -/
def lpUnitBall (r : ℝ≥0∞) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lpNorm r x ≤ 1}

theorem mem_lpUnitBall_iff {r : ℝ≥0∞} {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpUnitBall r n ↔ lpNorm r x ≤ 1 := Iff.rfl

/-- The volume-normalized Lorentz ball
$\mathbb{D}_{q,1}^n = \mathrm{vol}_n(\mathbb{B}_{q,1}^n)^{-1/n} \mathbb{B}_{q,1}^n$. -/
def volNormalizedLorentzBall (q : ℝ≥0∞) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) • lorentzUnitBall q 1 n

/-- The volume-normalized $\ell_r^n$ ball
$\mathbb{D}_r^n = \mathrm{vol}_n(\mathbb{B}_r^n)^{-1/n} \mathbb{B}_r^n$. -/
def volNormalizedLpBall (r : ℝ≥0∞) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (volume.real (lpUnitBall r n)) ^ (-(n : ℝ)⁻¹) • lpUnitBall r n

theorem convex_lorentzUnitBall {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) :
    Convex ℝ (lorentzUnitBall q 1 n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lorentzUnitBall_iff] at hx hy ⊢
  calc lorentzNorm q 1 (a • x + b • y)
      ≤ lorentzNorm q 1 (a • x) + lorentzNorm q 1 (b • y) :=
        lorentzNorm_one_add_le hq _ _
    _ = a * lorentzNorm q 1 x + b * lorentzNorm q 1 y := by
        rw [lorentzNorm_smul one_ne_zero, lorentzNorm_smul one_ne_zero,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

theorem isClosed_lorentzUnitBall (q p : ℝ≥0∞) (n : ℕ) :
    IsClosed (lorentzUnitBall q p n) :=
  isClosed_le (continuous_lorentzNorm q p) continuous_const

theorem measurableSet_lorentzUnitBall (q p : ℝ≥0∞) (n : ℕ) :
    MeasurableSet (lorentzUnitBall q p n) :=
  (isClosed_lorentzUnitBall q p n).measurableSet

theorem isBounded_lorentzUnitBall {q p : ℝ≥0∞} (hp0 : p ≠ 0) (n : ℕ) :
    Bornology.IsBounded (lorentzUnitBall q p n) := by
  cases n with
  | zero =>
    exact (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  | succ m =>
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (m + 1), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hinf : lInfNorm x ≤ 1 := (lInfNorm_le_lorentzNorm hp0 x).trans hx
    have hsum : ∑ i : Fin (m + 1), ‖x i‖ ^ 2 ≤ (m + 1 : ℝ) := by
      calc ∑ i : Fin (m + 1), ‖x i‖ ^ 2
          ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi : |x i| ≤ 1 := by
              rw [lInfNorm_eq_sup'] at hinf
              exact (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)).trans hinf
            simpa [Real.norm_eq_abs, sq_le_one_iff_abs_le_one] using hi
        _ = (m + 1 : ℝ) := by simp
    exact Real.sqrt_le_sqrt hsum

theorem isCompact_lorentzUnitBall {q p : ℝ≥0∞} (hp0 : p ≠ 0) (n : ℕ) :
    IsCompact (lorentzUnitBall q p n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lorentzUnitBall q p n)
    (isBounded_lorentzUnitBall hp0 n)

theorem closedBall_subset_lorentzUnitBall (q p : ℝ≥0∞) {n : ℕ} :
    ∃ r > 0, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ lorentzUnitBall q p n := by
  cases n with
  | zero =>
    exact ⟨1, one_pos, fun x _ ↦ by
      rw [Subsingleton.elim x 0, mem_lorentzUnitBall_iff, lorentzNorm_def]
      split_ifs
      · simp
      · simp
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact Real.rpow_le_one le_rfl zero_le_one (invExp_nonneg _)⟩
  | succ m =>
    let C : ℝ := if p = ⊤ then (m + 1 : ℝ) ^ invExp q
      else (m + 1 : ℝ) ^ invExp p * max ((m + 1 : ℝ) ^ (invExp q - invExp p)) 1
    have hC_pos : 0 < C := by
      dsimp only [C]; split_ifs
      · positivity
      · exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
          (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun x hx ↦ ?_⟩
    rw [mem_lorentzUnitBall_iff]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : ∀ i : Fin (m + 1), nonIncreasingAbsRearr x i ≤ C⁻¹ := fun i ↦ by
      have h0 : nonIncreasingAbsRearr x 0 ≤ ‖x‖ := by
        rw [← lInfNorm_eq_nonIncreasingAbsRearr_zero, lInfNorm_eq_sup', Finset.sup'_le_iff]
        intro j _
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      exact (nonIncreasingAbsRearr_antitone x (Fin.zero_le i)).trans (h0.trans hx)
    by_cases hp : p = ⊤
    · have hC_eq : C = (m + 1 : ℝ) ^ invExp q := by simp only [C, hp, ↓reduceIte]
      rw [lorentzNorm_def]
      simp only [hp, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      calc ((i : ℕ) + 1 : ℝ) ^ invExp q * nonIncreasingAbsRearr x i
          ≤ (m + 1 : ℝ) ^ invExp q * ((m + 1 : ℝ) ^ invExp q)⁻¹ := by
            refine mul_le_mul ?_ (hC_eq ▸ hcoord i)
              (nonIncreasingAbsRearr_nonneg x i) (by positivity)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
              (invExp_nonneg q)
        _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
    · by_cases hp0 : p = 0
      · subst hp0
        rw [lorentzNorm_of_ne_top (by simp)]
        simp
      · have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
        have hC_eq : C = (m + 1 : ℝ) ^ invExp p * max ((m + 1 : ℝ) ^ (invExp q - invExp p)) 1 := by
          simp only [C, hp, ↓reduceIte]
        rw [lorentzNorm_of_ne_top hp]
        have hterm : ∀ i : Fin (m + 1),
            (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
              nonIncreasingAbsRearr x i) ^ p.toReal ≤ ((m + 1 : ℝ) ^ invExp p)⁻¹ ^ p.toReal :=
          fun i ↦ by
            have hw : ((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) ≤
                max ((m + 1 : ℝ) ^ (invExp q - invExp p)) 1 := by
              by_cases hexp : 0 ≤ invExp q - invExp p
              · exact (Real.rpow_le_rpow (by positivity)
                  (by exact_mod_cast Nat.succ_le_of_lt i.isLt) hexp).trans (le_max_left _ _)
              · have h1 : ((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos _)
                    (not_le.mp hexp).le
                exact h1.trans (le_max_right _ _)
            have hprod : ((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
                nonIncreasingAbsRearr x i ≤ ((m + 1 : ℝ) ^ invExp p)⁻¹ := by
              calc ((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) * nonIncreasingAbsRearr x i
                  ≤ max ((m + 1 : ℝ) ^ (invExp q - invExp p)) 1 * C⁻¹ :=
                    mul_le_mul hw (hcoord i) (nonIncreasingAbsRearr_nonneg x i)
                      (le_trans zero_le_one (le_max_right _ _))
                _ = ((m + 1 : ℝ) ^ invExp p)⁻¹ := by
                    rw [hC_eq, mul_inv, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
            exact Real.rpow_le_rpow
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) (nonIncreasingAbsRearr_nonneg x i))
              hprod hpt.le
        have hsum_le : ∑ i : Fin (m + 1),
            (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
              nonIncreasingAbsRearr x i) ^ p.toReal ≤ 1 := by
          calc ∑ i : Fin (m + 1),
                (((i : ℕ) + 1 : ℝ) ^ (invExp q - invExp p) *
                  nonIncreasingAbsRearr x i) ^ p.toReal
              ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℝ) ^ invExp p)⁻¹ ^ p.toReal :=
                Finset.sum_le_sum fun i _ ↦ hterm i
            _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℝ) ^ invExp p) ^ p.toReal)⁻¹ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Real.inv_rpow (Real.rpow_nonneg (by positivity) _)]
            _ = (m + 1 : ℝ) * (m + 1 : ℝ)⁻¹ := by
                push_cast
                rw [← Real.rpow_mul (by positivity), invExp_eq_inv_toReal p,
                  inv_mul_cancel₀ hpt.ne', Real.rpow_one]
            _ = 1 := mul_inv_cancel₀ (by positivity)
        exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (nonIncreasingAbsRearr_nonneg x _)) _)
          hsum_le (invExp_nonneg p)

theorem nonempty_interior_lorentzUnitBall (q p : ℝ≥0∞) (n : ℕ) :
    (interior (lorentzUnitBall q p n)).Nonempty := by
  obtain ⟨r, hr, hsub⟩ := closedBall_subset_lorentzUnitBall q p (n := n)
  exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr,
    Metric.ball_subset_closedBall.trans hsub⟩)⟩

theorem zero_lt_volume_lorentzUnitBall (q p : ℝ≥0∞) (n : ℕ) :
    0 < volume (lorentzUnitBall q p n) := by
  obtain ⟨x, hx⟩ := nonempty_interior_lorentzUnitBall q p n
  exact (isOpen_interior.measure_pos volume ⟨x, hx⟩).trans_le (measure_mono interior_subset)

theorem volume_lorentzUnitBall_ne_zero (q p : ℝ≥0∞) (n : ℕ) :
    volume (lorentzUnitBall q p n) ≠ 0 :=
  (zero_lt_volume_lorentzUnitBall q p n).ne'

theorem volume_lorentzUnitBall_ne_top {q p : ℝ≥0∞} (hp0 : p ≠ 0) (n : ℕ) :
    volume (lorentzUnitBall q p n) ≠ ⊤ :=
  (isCompact_lorentzUnitBall hp0 n).measure_lt_top.ne

theorem volume_real_lorentzUnitBall_pos {q p : ℝ≥0∞} (hp0 : p ≠ 0) (n : ℕ) :
    0 < volume.real (lorentzUnitBall q p n) :=
  ENNReal.toReal_pos (volume_lorentzUnitBall_ne_zero q p n) (volume_lorentzUnitBall_ne_top hp0 n)

theorem isCompact_lpUnitBall {r : ℝ≥0∞} (hr0 : r ≠ 0) (n : ℕ) :
    IsCompact (lpUnitBall r n) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_lpNorm r) continuous_const) ?_
  cases n with
  | zero =>
    exact (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  | succ m =>
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (m + 1), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hinf : lInfNorm x ≤ 1 := (lInfNorm_le_lpNorm hr0 x).trans hx
    have hsum : ∑ i : Fin (m + 1), ‖x i‖ ^ 2 ≤ (m + 1 : ℝ) := by
      calc ∑ i : Fin (m + 1), ‖x i‖ ^ 2
          ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi : |x i| ≤ 1 := by
              rw [lInfNorm_eq_sup'] at hinf
              exact (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)).trans hinf
            simpa [Real.norm_eq_abs, sq_le_one_iff_abs_le_one] using hi
        _ = (m + 1 : ℝ) := by simp
    exact Real.sqrt_le_sqrt hsum

theorem closedBall_subset_lpUnitBall (r : ℝ≥0∞) {n : ℕ} :
    ∃ ρ > 0, Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ lpUnitBall r n := by
  cases n with
  | zero =>
    exact ⟨1, one_pos, fun x _ ↦ by
      rw [Subsingleton.elim x 0, mem_lpUnitBall_iff, lpNorm_def]
      split_ifs
      · simp
      · exact Real.rpow_le_one le_rfl zero_le_one (invExp_nonneg _)⟩
  | succ m =>
    by_cases hr0 : r = 0
    · subst hr0; refine ⟨1, one_pos, fun x _ ↦ ?_⟩
      simp [mem_lpUnitBall_iff, lpNorm_def]
    · by_cases hr : r = ⊤
      · subst hr; refine ⟨1, one_pos, fun x hx ↦ ?_⟩
        rw [mem_lpUnitBall_iff, lpNorm_top, lInfNorm_eq_sup', Finset.sup'_le_iff]
        intro i _
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hi : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        exact hi.trans hx
      · refine ⟨((m + 1 : ℝ) ^ invExp r)⁻¹, inv_pos.mpr (by positivity), fun x hx ↦ ?_⟩
        rw [mem_lpUnitBall_iff, lpNorm_of_ne_top hr]
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        have hpt : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
        have hterm : ∀ i : Fin (m + 1), |x i| ^ r.toReal ≤ (m + 1 : ℝ)⁻¹ := fun i ↦ by
          have hxi : |x i| ≤ ‖x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          have hi : |x i| ≤ ((m + 1 : ℝ) ^ invExp r)⁻¹ := hxi.trans hx
          calc |x i| ^ r.toReal
              ≤ (((m + 1 : ℝ) ^ invExp r)⁻¹) ^ r.toReal :=
                Real.rpow_le_rpow (abs_nonneg _) hi hpt.le
            _ = (((m + 1 : ℝ) ^ invExp r) ^ r.toReal)⁻¹ :=
                Real.inv_rpow (Real.rpow_nonneg (by positivity) _) _
            _ = (m + 1 : ℝ)⁻¹ := by
                rw [← Real.rpow_mul (by positivity), invExp_eq_inv_toReal r,
                  inv_mul_cancel₀ hpt.ne', Real.rpow_one]
        have hsum : ∑ i : Fin (m + 1), |x i| ^ r.toReal ≤ 1 := by
          calc ∑ i : Fin (m + 1), |x i| ^ r.toReal
              ≤ ∑ _i : Fin (m + 1), (m + 1 : ℝ)⁻¹ := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                exact mul_inv_cancel₀ (by positivity)
        exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum (invExp_nonneg r)

theorem zero_lt_volume_lpUnitBall (r : ℝ≥0∞) (n : ℕ) : 0 < volume (lpUnitBall r n) := by
  obtain ⟨ρ, hρ, hsub⟩ := closedBall_subset_lpUnitBall r (n := n)
  exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hρ⟩).trans_le
    (measure_mono (Metric.ball_subset_closedBall.trans hsub))

theorem volume_lpUnitBall_ne_zero (r : ℝ≥0∞) (n : ℕ) : volume (lpUnitBall r n) ≠ 0 :=
  (zero_lt_volume_lpUnitBall r n).ne'

theorem volume_lpUnitBall_ne_top {r : ℝ≥0∞} (hr0 : r ≠ 0) (n : ℕ) :
    volume (lpUnitBall r n) ≠ ⊤ :=
  (isCompact_lpUnitBall hr0 n).measure_lt_top.ne

theorem volume_real_lpUnitBall_pos {r : ℝ≥0∞} (hr0 : r ≠ 0) (n : ℕ) :
    0 < volume.real (lpUnitBall r n) :=
  ENNReal.toReal_pos (volume_lpUnitBall_ne_zero r n) (volume_lpUnitBall_ne_top hr0 n)

/-- Exact volume of the $\ell_r^n$ unit ball $\mathbb{B}_r^n$ for $1 \le r \le \infty$, $n \ge 1$.
-/
theorem volume_lpUnitBall_eq {r : ℝ≥0∞} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    volume (lpUnitBall r n) =
      if r = ⊤ then (2 : ℝ≥0∞) ^ n
      else ENNReal.ofReal
        ((2 * Real.Gamma (1 / r.toReal + 1)) ^ n / Real.Gamma (n / r.toReal + 1)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpres := PiLp.volume_preserving_ofLp (Fin n)
  by_cases hrt : r = ⊤
  · subst hrt
    simp only [↓reduceIte]
    have hpre : ((@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1)) =
        lpUnitBall ⊤ n := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
        mem_lpUnitBall_iff, lpNorm_top, lInfNorm_def]
      constructor
      · intro h
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        exact abs_le.mpr (h i)
      · intro h i
        exact abs_le.mp ((norm_le_pi_norm x.ofLp i).trans h)
    rw [← hpre, hpres.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi]
    simp [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat]
  · simp only [hrt, ↓reduceIte]
    have hr1 : 1 ≤ r.toReal := by
      simpa using ENNReal.toReal_mono hrt hr
    have hpre : ((@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
        {y : Fin n → ℝ | (∑ i, |y i| ^ r.toReal) ^ (1 / r.toReal) ≤ 1}) =
        lpUnitBall r n := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_lpUnitBall_iff,
        lpNorm_of_ne_top hrt, invExp_eq_inv_toReal r, one_div]
    have hm : MeasurableSet {y : Fin n → ℝ | (∑ i, |y i| ^ r.toReal) ^ (1 / r.toReal) ≤ 1} :=
      measurableSet_le
        (((continuous_finsetSum _ fun i _ ↦
          (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦
            Or.inr (by positivity)).rpow_const fun _ ↦ Or.inr (by positivity)).measurable)
        measurable_const
    rw [← hpre, hpres.measure_preimage hm.nullMeasurableSet,
      MeasureTheory.volume_sum_rpow_le (Fin n) hr1 1]
    simp [Fintype.card_fin]

/-- The uniform probability measure on $\mathbb{B}_{q,p}^n$. -/
def lorentzUniformMeasure (q p : ℝ≥0∞) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Convex.uniformBodyMeasure (lorentzUnitBall q p n)

/-- The uniform probability measure on $\widetilde{\mathbb{D}}_{q,p}^n$. -/
def normalizedLorentzUniformMeasure (q p : ℝ≥0∞) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Convex.uniformBodyMeasure (normalizedLorentzBall q p n)

/-- The uniform probability measure on $\mathbb{D}_{q,1}^n$. -/
def volNormalizedLorentzUniformMeasure (q : ℝ≥0∞) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Convex.uniformBodyMeasure (volNormalizedLorentzBall q n)

theorem isProbabilityMeasure_lorentzUniformMeasure {q p : ℝ≥0∞} (hp0 : p ≠ 0) (n : ℕ) :
    IsProbabilityMeasure (lorentzUniformMeasure q p n) :=
  Convex.isProbabilityMeasure_uniformBodyMeasure (volume_lorentzUnitBall_ne_zero q p n)
    (volume_lorentzUnitBall_ne_top hp0 n)

theorem uniformBodyMeasure_smul_pos {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (hKm : MeasurableSet K) {c : ℝ} (hc : 0 < c) :
    (Convex.uniformBodyMeasure K).map (fun x ↦ c • x) = Convex.uniformBodyMeasure (c • K) := by
  have hvol_smul : volume (c • K) = ENNReal.ofReal (c ^ n) * volume K := by
    simp [abs_of_pos hc, ENNReal.ofReal_pow hc.le]
  have hcKm : MeasurableSet (c • K) := by
    rw [show c • K = (fun x : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • x) ⁻¹' K by
      ext x; rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']]
    exact (continuous_const_smul c⁻¹).measurable hKm
  have hmap_rest :
      (volume.restrict K).map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) =
        ENNReal.ofReal (c ^ n)⁻¹ • volume.restrict (c • K) := by
    ext s hs
    have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) ⁻¹' s = c⁻¹ • s := by
      ext x; rw [Set.mem_preimage, Set.mem_inv_smul_set_iff₀ hc.ne']
    rw [Measure.map_apply (continuous_const_smul c).measurable hs,
      Measure.restrict_apply' hKm, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply' hcKm, himg]
    have hha : volume (c⁻¹ • s ∩ K) = ENNReal.ofReal ((c⁻¹) ^ n) * volume (s ∩ c • K) := by
      have hpre_inter : c⁻¹ • (s ∩ c • K) = c⁻¹ • s ∩ K := by
        ext x
        simp only [Set.mem_inv_smul_set_iff₀ hc.ne', Set.mem_inter_iff,
          Set.smul_mem_smul_set_iff₀ hc.ne']
      rw [← hpre_inter, (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_smul c⁻¹ (s ∩ c • K)]
      simp [abs_of_pos hc]
    rw [hha, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hc n)]
  rw [Convex.uniformBodyMeasure_def, Convex.uniformBodyMeasure_def,
    Measure.map_smul _ (continuous_const_smul c).measurable.aemeasurable, hmap_rest,
    smul_smul, hvol_smul, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hc n)).ne')
      (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_inv_of_pos (pow_pos hc n), mul_comm ((volume K)⁻¹)]

theorem uniformBodyMeasure_map_linearIsometryEquiv {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKm : MeasurableSet K)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hLK : L ⁻¹' K = K) :
    (Convex.uniformBodyMeasure K).map L = Convex.uniformBodyMeasure K := by
  have hmp : MeasurePreserving L volume volume := L.measurePreserving
  have hrest : (volume.restrict K).map L = volume.restrict K := by
    conv_lhs => rw [← hLK]
    rw [← Measure.restrict_map L.continuous.measurable hKm, hmp.map_eq]
  rw [Convex.uniformBodyMeasure_def,
    Measure.map_smul _ L.continuous.measurable.aemeasurable, hrest]

theorem normalizedLorentzUniformMeasure_eq_map_smul {q p : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n) :
    normalizedLorentzUniformMeasure q p n =
      (lorentzUniformMeasure q p n).map (fun x ↦ normScale q n • x) := by
  rw [normalizedLorentzUniformMeasure, lorentzUniformMeasure, normalizedLorentzBall,
    uniformBodyMeasure_smul_pos (lorentzUnitBall q p n) (measurableSet_lorentzUnitBall q p n)
      (normScale_pos hn)]

theorem volNormalizedLorentzUniformMeasure_eq_map_smul {q : ℝ≥0∞} (n : ℕ) :
    volNormalizedLorentzUniformMeasure q n =
      (lorentzUniformMeasure q 1 n).map
        (fun x ↦ (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) • x) := by
  have hvol := volume_real_lorentzUnitBall_pos (q := q) one_ne_zero n
  rw [volNormalizedLorentzUniformMeasure, lorentzUniformMeasure, volNormalizedLorentzBall,
    uniformBodyMeasure_smul_pos (lorentzUnitBall q 1 n) (measurableSet_lorentzUnitBall q 1 n)
      (Real.rpow_pos_of_pos hvol _)]

theorem isProbabilityMeasure_normalizedLorentzUniformMeasure {q p : ℝ≥0∞} (hp0 : p ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (normalizedLorentzUniformMeasure q p n) := by
  have : IsProbabilityMeasure (lorentzUniformMeasure q p n) :=
    isProbabilityMeasure_lorentzUniformMeasure hp0 n
  rw [normalizedLorentzUniformMeasure_eq_map_smul hn]
  exact inferInstance

theorem isProbabilityMeasure_volNormalizedLorentzUniformMeasure (q : ℝ≥0∞) (n : ℕ) :
    IsProbabilityMeasure (volNormalizedLorentzUniformMeasure q n) := by
  have : IsProbabilityMeasure (lorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_lorentzUniformMeasure one_ne_zero n
  rw [volNormalizedLorentzUniformMeasure_eq_map_smul n]
  exact inferInstance

theorem lorentzUniformMeasure_map_permVec (q p : ℝ≥0∞) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (lorentzUniformMeasure q p n).map (permVec σ) = lorentzUniformMeasure q p n := by
  refine uniformBodyMeasure_map_linearIsometryEquiv _ (measurableSet_lorentzUnitBall q p n)
    (permVec σ) ?_
  ext x; simp [mem_lorentzUnitBall_iff]

theorem lorentzUniformMeasure_map_signVecMul (q p : ℝ≥0∞) {n : ℕ} (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (lorentzUniformMeasure q p n).map (signVecMul ε hε) = lorentzUniformMeasure q p n := by
  refine uniformBodyMeasure_map_linearIsometryEquiv _ (measurableSet_lorentzUnitBall q p n)
    (signVecMul ε hε) ?_
  ext x; simp [mem_lorentzUnitBall_iff]

theorem normalizedLorentzUniformMeasure_map_permVec (q p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (normalizedLorentzUniformMeasure q p n).map (permVec σ) =
      normalizedLorentzUniformMeasure q p n := by
  rw [normalizedLorentzUniformMeasure_eq_map_smul hn,
    Measure.map_map (permVec σ).continuous.measurable (continuous_const_smul _).measurable]
  have hcomm : (permVec σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
      (fun x ↦ normScale q n • x) =
      (fun x ↦ normScale q n • x) ∘ permVec σ := by
    ext x i; simp
  rw [hcomm, ← Measure.map_map (continuous_const_smul _).measurable
    (permVec σ).continuous.measurable, lorentzUniformMeasure_map_permVec]

theorem normalizedLorentzUniformMeasure_map_signVecMul (q p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (normalizedLorentzUniformMeasure q p n).map (signVecMul ε hε) =
      normalizedLorentzUniformMeasure q p n := by
  rw [normalizedLorentzUniformMeasure_eq_map_smul hn,
    Measure.map_map (signVecMul ε hε).continuous.measurable (continuous_const_smul _).measurable]
  have hcomm : (signVecMul ε hε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
      (fun x ↦ normScale q n • x) =
      (fun x ↦ normScale q n • x) ∘ signVecMul ε hε := by
    ext x i; simp
  rw [hcomm, ← Measure.map_map (continuous_const_smul _).measurable
    (signVecMul ε hε).continuous.measurable, lorentzUniformMeasure_map_signVecMul]

/-! ### 4. Weyl Chamber and Cumulative Weights $\kappa_q(j)$ -/

/-- The Weyl chamber $W = \{x \in \mathbb{R}^n : x_1 \ge \dots \ge x_n \ge 0\}$. -/
def weylChamber (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Antitone x ∧ ∀ i, 0 ≤ x i}

theorem mem_weylChamber_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ weylChamber n ↔ Antitone x ∧ ∀ i, 0 ≤ x i := Iff.rfl

theorem convex_weylChamber (n : ℕ) : Convex ℝ (weylChamber n) := by
  intro x hx y hy a b ha hb _
  rw [mem_weylChamber_iff] at hx hy ⊢
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.1 hij) hb)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))

theorem isClosed_weylChamber (n : ℕ) : IsClosed (weylChamber n) := by
  have heq : weylChamber n =
      (⋂ i : Fin n, ⋂ j : Fin n, if i ≤ j then {x | x j ≤ x i} else Set.univ) ∩
        (⋂ i : Fin n, {x | 0 ≤ x i}) := by
    ext x
    simp only [mem_weylChamber_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hnn⟩
      refine ⟨fun i j ↦ ?_, hnn⟩
      split_ifs with hij
      · exact ha hij
      · exact Set.mem_univ _
    · rintro ⟨hanti, hnn⟩
      refine ⟨fun i j hij ↦ ?_, hnn⟩
      simpa [hij] using hanti i j
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous)
  split_ifs
  · exact isClosed_le (EuclideanSpace.proj j).continuous (EuclideanSpace.proj i).continuous
  · exact isClosed_univ

theorem measurableSet_weylChamber (n : ℕ) : MeasurableSet (weylChamber n) :=
  (isClosed_weylChamber n).measurableSet

theorem nonIncreasingAbsRearr_eq_of_mem_weylChamber {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ weylChamber n) (i : Fin n) : nonIncreasingAbsRearr x i = x i := by
  rw [nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def]
  have hsort : Monotone (fun k ↦ |x (Fin.rev k)|) := fun k₁ k₂ hk ↦ by
    dsimp only
    rw [abs_of_nonneg (hx.2 _), abs_of_nonneg (hx.2 _)]
    exact hx.1 (Fin.rev_le_rev.mpr hk)
  have heq : (fun k ↦ |x k|) ∘ Tuple.sort (fun k ↦ |x k|) =
      (fun k ↦ |x k|) ∘ (Fin.revPerm : Fin n → Fin n) :=
    Tuple.unique_monotone (Tuple.monotone_sort (fun k ↦ |x k|)) hsort
  have hpt := congrFun heq (Fin.rev i)
  simpa [Function.comp_def, abs_of_nonneg (hx.2 i)] using hpt

/-- Cumulative weights $\kappa_q(j) = \sum_{i=1}^j i^{1/q - 1}$. -/
def kappa (q : ℝ≥0∞) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 j, (i : ℝ) ^ (invExp q - 1)

theorem kappa_def (q : ℝ≥0∞) (j : ℕ) :
    kappa q j = ∑ i ∈ Finset.Icc 1 j, (i : ℝ) ^ (invExp q - 1) := rfl

@[simp]
theorem kappa_zero (q : ℝ≥0∞) : kappa q 0 = 0 := by simp [kappa_def]

@[simp]
theorem kappa_one (q : ℝ≥0∞) : kappa q 1 = 1 := by simp [kappa_def]

theorem kappa_succ (q : ℝ≥0∞) (j : ℕ) :
    kappa q (j + 1) = kappa q j + ((j + 1 : ℕ) : ℝ) ^ (invExp q - 1) := by
  rw [kappa_def, kappa_def, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le j))]

theorem kappa_eq_sum_range (q : ℝ≥0∞) (j : ℕ) :
    kappa q j = ∑ i ∈ Finset.range j, ((i + 1 : ℕ) : ℝ) ^ (invExp q - 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [kappa_succ, Finset.sum_range_succ, ih]

theorem kappa_pos (q : ℝ≥0∞) {j : ℕ} (hj : 1 ≤ j) : 0 < kappa q j := by
  rw [kappa_def]
  refine Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, by simp⟩

theorem kappa_strictMono (q : ℝ≥0∞) : StrictMono (kappa q) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [kappa_succ]
  exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos (by positivity) _)

theorem kappa_top_eq_harmonic (j : ℕ) : kappa ⊤ j = ∑ i ∈ Finset.Icc 1 j, (i : ℝ)⁻¹ := by
  simp [kappa_def, invExp_top, Real.rpow_neg_one]

theorem kappa_one_eq_natCast (j : ℕ) : kappa 1 j = j := by
  simp [kappa_def, invExp_one]

/-! ### 5. Limiting Measures, Curves, and Asymptotic Constants -/

/-- Limiting coordinate density $f_{q,1}(x)$ on $\mathbb{R}$ for $1 < q \le \infty$. -/
def limitingDensity (q : ℝ≥0∞) (x : ℝ) : ℝ :=
  if q = ⊤ then
    if |x| ≤ 1 then 1 / 2 else 0
  else
    if |x| ≤ (q.toReal - 1)⁻¹ then
      (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ (q.toReal - 1)⁻¹
    else 0

theorem limitingDensity_def (q : ℝ≥0∞) (x : ℝ) :
    limitingDensity q x =
      if q = ⊤ then
        if |x| ≤ 1 then 1 / 2 else 0
      else
        if |x| ≤ (q.toReal - 1)⁻¹ then
          (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ (q.toReal - 1)⁻¹
        else 0 := rfl

@[simp]
theorem limitingDensity_neg (q : ℝ≥0∞) (x : ℝ) : limitingDensity q (-x) = limitingDensity q x := by
  simp [limitingDensity_def]

theorem limitingDensity_nonneg {q : ℝ≥0∞} (hq : 1 < q) (x : ℝ) : 0 ≤ limitingDensity q x := by
  rw [limitingDensity_def]
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hqt, ↓reduceIte]
    split_ifs with hle
    · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
      have hbase : 0 ≤ 1 - (q.toReal - 1) * |x| := by
        have hm := mul_le_mul_of_nonneg_left hle (sub_pos.mpr hq1).le
        rw [mul_inv_cancel₀ (sub_pos.mpr hq1).ne'] at hm
        linarith
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hbase _)
    · exact le_rfl

@[fun_prop]
theorem measurable_limitingDensity (q : ℝ≥0∞) : Measurable (limitingDensity q) := by
  by_cases hqt : q = ⊤
  · subst hqt
    have hfn : limitingDensity ⊤ = fun x ↦ if |x| ≤ 1 then (1 / 2 : ℝ) else 0 := by
      ext x; simp [limitingDensity_def]
    rw [hfn]
    exact measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const
  · have hfn : limitingDensity q = fun x ↦
        if |x| ≤ (q.toReal - 1)⁻¹ then
          (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ (q.toReal - 1)⁻¹
        else 0 := by
      ext x; simp [limitingDensity_def, hqt]
    rw [hfn]
    refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_const.mul ?_) measurable_const
    exact (measurable_const.sub (measurable_const.mul continuous_abs.measurable)).pow_const _

/-- The limiting probability measure $\nu_{q,1}$ on $\mathbb{R}$ for $1 < q \le \infty$. -/
def limitingMeasure (q : ℝ≥0∞) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (limitingDensity q x)

theorem limitingMeasure_def (q : ℝ≥0∞) :
    limitingMeasure q = volume.withDensity fun x ↦ ENNReal.ofReal (limitingDensity q x) := rfl

theorem integral_limitingDensity_eq_one {q : ℝ≥0∞} (hq : 1 < q) :
    ∫ x, limitingDensity q x = 1 := by
  by_cases hqt : q = ⊤
  · subst hqt
    have hfn : limitingDensity ⊤ = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1 / 2) := by
      ext x
      simp only [limitingDensity_def, ↓reduceIte, Set.indicator_apply, Set.mem_Icc, abs_le]
    rw [hfn, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by norm_num), smul_eq_mul]
    norm_num
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    let r : ℝ := (q.toReal - 1)⁻¹
    have hr : 0 < r := inv_pos.mpr (sub_pos.mpr hq1)
    have hfn : limitingDensity q =
        (Set.Icc (-r) r).indicator
          (fun x ↦ (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r) := by
      ext x
      simp only [limitingDensity_def, hqt, ↓reduceIte, Set.indicator_apply, Set.mem_Icc, abs_le, r]
    rw [hfn, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have heven : ∫ x in -r..r, (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r =
        2 * ∫ x in 0..r, (q.toReal / 2) * (1 - (q.toReal - 1) * x) ^ r := by
      have hsplit : ∫ x in -r..r, (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r =
          (∫ x in -r..0, (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r) +
            (∫ x in 0..r, (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r) :=
        (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · have hleft : ∫ x in -r..0, (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r =
            ∫ x in 0..r, (q.toReal / 2) * (1 - (q.toReal - 1) * x) ^ r := by
          conv_lhs => rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
          simp only [abs_neg]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hr.le] at hx
          rw [abs_of_nonneg hx.1]
        have hright : ∫ x in 0..r, (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r =
            ∫ x in 0..r, (q.toReal / 2) * (1 - (q.toReal - 1) * x) ^ r := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hr.le] at hx
          rw [abs_of_nonneg hx.1]
        rw [hsplit, hleft, hright, two_mul]
      all_goals
        refine Continuous.intervalIntegrable ?_ _ _
        exact continuous_const.mul ((continuous_const.sub
          (continuous_const.mul continuous_abs)).rpow_const fun _ ↦ Or.inr hr.le)
    rw [heven, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun x ↦ -(q.toReal)⁻¹ * (1 - (q.toReal - 1) * x) ^ (r + 1)
    have hderiv : ∀ x ∈ Set.uIcc 0 r, HasDerivAt F ((1 - (q.toReal - 1) * x) ^ r) x := by
      intro x hx
      rw [Set.uIcc_of_le hr.le] at hx
      have hlin : HasDerivAt (fun t ↦ 1 - (q.toReal - 1) * t) (-(q.toReal - 1)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (q.toReal - 1) * t) (0 - (q.toReal - 1) * 1) x :=
          (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (q.toReal - 1))
        simpa only [zero_sub, mul_one] using h1
      have hpow := HasDerivAt.rpow_const hlin (p := r + 1) (Or.inr (by linarith : (1 : ℝ) ≤ r + 1))
      have hmul := hpow.const_mul (-(q.toReal)⁻¹)
      refine hmul.congr_deriv ?_
      have hr1 : r + 1 = q.toReal / (q.toReal - 1) := by
        dsimp only [r]; field_simp [(sub_pos.mpr hq1).ne']; ring
      rw [add_sub_cancel_right, hr1]
      field_simp [(by linarith : q.toReal ≠ 0), (sub_pos.mpr hq1).ne']
    have hint_right : IntervalIntegrable (fun x ↦ (1 - (q.toReal - 1) * x) ^ r) volume 0 r :=
      (Continuous.rpow_const (continuous_const.sub (continuous_const.mul continuous_id))
        fun _ ↦ Or.inr hr.le).intervalIntegrable 0 r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_right]
    have hFr : F r = 0 := by
      dsimp only [F, r]
      rw [mul_inv_cancel₀ (sub_pos.mpr hq1).ne', sub_self, Real.zero_rpow (by positivity), mul_zero]
    have hF0 : F 0 = -(q.toReal)⁻¹ := by
      dsimp only [F]
      simp
    rw [hFr, hF0, zero_sub, neg_neg]
    field_simp [(by linarith : q.toReal ≠ 0)]

theorem isProbabilityMeasure_limitingMeasure {q : ℝ≥0∞} (hq : 1 < q) :
    IsProbabilityMeasure (limitingMeasure q) := by
  refine ⟨?_⟩
  rw [limitingMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (limitingDensity q) volume := by
    by_cases hqt : q = ⊤
    · subst hqt
      have hfn : limitingDensity ⊤ = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1 / 2) := by
        ext x; simp [limitingDensity_def, Set.indicator_apply, abs_le]
      rw [hfn]
      exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
      let r : ℝ := (q.toReal - 1)⁻¹
      have hfn : limitingDensity q =
          (Set.Icc (-r) r).indicator
            (fun x ↦ (q.toReal / 2) * (1 - (q.toReal - 1) * |x|) ^ r) := by
        ext x; simp [limitingDensity_def, hqt, Set.indicator_apply, abs_le, r]
      rw [hfn]
      refine ContinuousOn.integrableOn_Icc ?_ |>.integrable_indicator measurableSet_Icc
      exact (continuous_const.mul ((continuous_const.sub
        (continuous_const.mul continuous_abs)).rpow_const fun _ ↦
          Or.inr (inv_pos.mpr (sub_pos.mpr hq1)).le)).continuousOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (limitingDensity_nonneg hq)),
    integral_limitingDensity_eq_one hq, ENNReal.ofReal_one]

theorem limitingMeasure_isNegInvariant (q : ℝ≥0∞) :
    (limitingMeasure q).IsNegInvariant := by
  refine ⟨?_⟩
  change (limitingMeasure q).map (fun x : ℝ ↦ -x) = limitingMeasure q
  rw [limitingMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding _ s]
  simp [limitingDensity_neg]

/-- The limiting probability measure $\nu_{q,1}$ bundled as a `ProbabilityMeasure ℝ`. -/
def limitingProbMeasure (q : ℝ≥0∞) (hq : 1 < q) : ProbabilityMeasure ℝ :=
  ⟨limitingMeasure q, isProbabilityMeasure_limitingMeasure hq⟩

/-- Limit order curve $G_q : [0,1] \to \mathbb{R}$ in Lemma `lem:uniform-app`. -/
def limitOrderCurve (q : ℝ≥0∞) (x : ℝ) : ℝ :=
  if q = ⊤ then 1 - x else (q.toReal - 1)⁻¹ * (1 - x ^ (1 - invExp q))

theorem limitOrderCurve_def (q : ℝ≥0∞) (x : ℝ) :
    limitOrderCurve q x =
      if q = ⊤ then 1 - x else (q.toReal - 1)⁻¹ * (1 - x ^ (1 - invExp q)) := rfl

@[simp]
theorem limitOrderCurve_top (x : ℝ) : limitOrderCurve ⊤ x = 1 - x := by
  simp [limitOrderCurve_def]

theorem limitOrderCurve_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ⊤) (x : ℝ) :
    limitOrderCurve q x = (q.toReal - 1)⁻¹ * (1 - x ^ (1 - invExp q)) := by
  simp only [limitOrderCurve_def, hq, ↓reduceIte]

@[simp]
theorem limitOrderCurve_one (q : ℝ≥0∞) : limitOrderCurve q 1 = 0 := by
  rw [limitOrderCurve_def]; split_ifs <;> simp

theorem limitOrderCurve_zero {q : ℝ≥0∞} (hq : 1 < q) :
    limitOrderCurve q 0 = if q = ⊤ then 1 else (q.toReal - 1)⁻¹ := by
  rw [limitOrderCurve_def]; split_ifs with hqt
  · simp
  · have hpos : 1 - invExp q ≠ 0 := sub_ne_zero.mpr (invExp_lt_one hq).ne'
    simp [Real.zero_rpow hpos]

theorem continuousOn_limitOrderCurve {q : ℝ≥0∞} (hq : 1 < q) :
    ContinuousOn (limitOrderCurve q) (Set.Icc 0 1) := by
  by_cases hqt : q = ⊤
  · subst hqt
    rw [show limitOrderCurve ⊤ = fun x ↦ 1 - x from funext limitOrderCurve_top]
    exact (continuous_const.sub continuous_id).continuousOn
  · have hfn : limitOrderCurve q = fun x ↦ (q.toReal - 1)⁻¹ * (1 - x ^ (1 - invExp q)) :=
      funext (limitOrderCurve_of_ne_top hqt)
    rw [hfn]
    have hexp : 0 ≤ 1 - invExp q := sub_nonneg.mpr (invExp_le_one hq.le)
    exact (continuous_const.mul (continuous_const.sub
      (continuous_id.rpow_const fun _ ↦ Or.inr hexp))).continuousOn

/-- Approximation error scale $\delta_n$ in Lemma `lem:uniform-app`. -/
def approxErrorScale (q : ℝ≥0∞) (n : ℕ) : ℝ :=
  if q = ⊤ then (Real.log n)⁻¹
  else if q < 2 then (n : ℝ) ^ (-(1 - invExp q))
  else if q = 2 then (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n
  else (n : ℝ) ^ (-invExp q)

theorem approxErrorScale_def (q : ℝ≥0∞) (n : ℕ) :
    approxErrorScale q n =
      if q = ⊤ then (Real.log n)⁻¹
      else if q < 2 then (n : ℝ) ^ (-(1 - invExp q))
      else if q = 2 then (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n
      else (n : ℝ) ^ (-invExp q) := rfl

theorem approxErrorScale_pos {q : ℝ≥0∞} {n : ℕ} (hn : 2 ≤ n) : 0 < approxErrorScale q n := by
  rw [approxErrorScale_def]
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  split_ifs <;> positivity

/-- Centering sequence $\mu_{q,n} = \frac{1}{n} \sum_{j=1}^n \frac{n^{1/q}}{\kappa_q(j)}$ in
Theorem `thm:clt-inf`. -/
def meanOrderCoeff (q : ℝ≥0∞) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (n : ℝ) ^ invExp q / kappa q j

theorem meanOrderCoeff_def (q : ℝ≥0∞) (n : ℕ) :
    meanOrderCoeff q n = (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (n : ℝ) ^ invExp q / kappa q j := rfl

/-- Asymptotic variance $\sigma_q^2 = \frac{1}{q(q-1)^2(q-2)}$ in Theorem `thm:clt-inf` (iii). -/
def cltSigmaSq (q : ℝ) : ℝ := (q * (q - 1) ^ 2 * (q - 2))⁻¹

theorem cltSigmaSq_def (q : ℝ) : cltSigmaSq q = (q * (q - 1) ^ 2 * (q - 2))⁻¹ := rfl

theorem cltSigmaSq_pos {q : ℝ} (hq : 2 < q) : 0 < cltSigmaSq q := by
  rw [cltSigmaSq_def]
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  positivity

/-- Limit constant $m_{q,r}$ in Theorem `pro:lln-norm`. -/
def llnLimitNorm (q r : ℝ≥0∞) : ℝ :=
  if q = ⊤ then
    if r = ⊤ then 1 / 2 else (1 / 2) * (1 / (r.toReal + 1)) ^ r.toReal⁻¹
  else
    let base := (2 * Real.exp q.toReal⁻¹)⁻¹ * (q.toReal / (q.toReal - 1))
    if r = ⊤ then base
    else base *
      (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
        Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹

theorem llnLimitNorm_def (q r : ℝ≥0∞) :
    llnLimitNorm q r =
      if q = ⊤ then
        if r = ⊤ then 1 / 2 else (1 / 2) * (1 / (r.toReal + 1)) ^ r.toReal⁻¹
      else
        let base := (2 * Real.exp q.toReal⁻¹)⁻¹ * (q.toReal / (q.toReal - 1))
        if r = ⊤ then base
        else base *
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
            Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹ := rfl

private lemma gamma_lorentz_pos {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r)
    (hqt : q ≠ ⊤) (hrt : r ≠ ⊤) :
    0 < q.toReal - 1 ∧
      0 < Real.Gamma (r.toReal + 1) ∧
      0 < Real.Gamma (1 + q.toReal / (q.toReal - 1)) ∧
      0 < Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1)) := by
  have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
  have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
  have hqsub : 0 < q.toReal - 1 := sub_pos.mpr hq1
  exact ⟨hqsub, Real.Gamma_pos_of_pos (by linarith), Real.Gamma_pos_of_pos (by positivity),
    Real.Gamma_pos_of_pos (by positivity)⟩

theorem llnLimitNorm_pos {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) :
    0 < llnLimitNorm q r := by
  rw [llnLimitNorm_def]
  split_ifs with hqt hrt hrt'
  · norm_num
  · have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
    positivity
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqpos : 0 < q.toReal := by linarith
    have hqsub : 0 < q.toReal - 1 := sub_pos.mpr hq1
    positivity
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqpos : 0 < q.toReal := by linarith
    obtain ⟨hqsub, hg1, hg2, hg3⟩ := gamma_lorentz_pos hq hr hqt hrt'
    positivity

/-- Intersection threshold $A_{q,r}$ in Corollary `pro:intersect`. -/
def intersectThreshold (q r : ℝ≥0∞) : ℝ :=
  if q = ⊤ then
    if r = ⊤ then 1
    else (Real.Gamma (1 + r.toReal⁻¹))⁻¹ * ((r.toReal + 1) / (r.toReal * Real.exp 1)) ^ r.toReal⁻¹
  else
    if r = ⊤ then Real.exp q.toReal⁻¹ * ((q.toReal - 1) / q.toReal)
    else
      (Real.exp (q.toReal⁻¹ - r.toReal⁻¹) * ((q.toReal - 1) / q.toReal) /
        (Real.Gamma (1 + r.toReal⁻¹) * r.toReal ^ r.toReal⁻¹)) *
        (Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1)) /
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)))) ^ r.toReal⁻¹

theorem intersectThreshold_def (q r : ℝ≥0∞) :
    intersectThreshold q r =
      if q = ⊤ then
        if r = ⊤ then 1
        else (Real.Gamma (1 + r.toReal⁻¹))⁻¹ *
          ((r.toReal + 1) / (r.toReal * Real.exp 1)) ^ r.toReal⁻¹
      else
        if r = ⊤ then Real.exp q.toReal⁻¹ * ((q.toReal - 1) / q.toReal)
        else
          (Real.exp (q.toReal⁻¹ - r.toReal⁻¹) * ((q.toReal - 1) / q.toReal) /
            (Real.Gamma (1 + r.toReal⁻¹) * r.toReal ^ r.toReal⁻¹)) *
            (Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1)) /
              (Real.Gamma (r.toReal + 1) *
                Real.Gamma (1 + q.toReal / (q.toReal - 1)))) ^ r.toReal⁻¹ := rfl

theorem intersectThreshold_pos {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) :
    0 < intersectThreshold q r := by
  rw [intersectThreshold_def]
  split_ifs with hqt hrt hrt'
  · exact one_pos
  · have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
    have hg : 0 < Real.Gamma (1 + r.toReal⁻¹) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqpos : 0 < q.toReal := by linarith
    have hqsub : 0 < q.toReal - 1 := sub_pos.mpr hq1
    positivity
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqpos : 0 < q.toReal := by linarith
    have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt' hr
    have hg0 : 0 < Real.Gamma (1 + r.toReal⁻¹) := Real.Gamma_pos_of_pos (by positivity)
    obtain ⟨hqsub, hg1, hg2, hg3⟩ := gamma_lorentz_pos hq hr hqt hrt'
    positivity

theorem intersectThreshold_eq_div_llnLimitNorm {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) :
    intersectThreshold q r =
      (if r = ⊤ then (1 / 2 : ℝ)
        else (2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹)⁻¹) /
        llnLimitNorm q r := by
  rw [intersectThreshold_def, llnLimitNorm_def]
  by_cases hqt : q = ⊤
  · by_cases hrt : r = ⊤
    · subst hqt; subst hrt; norm_num
    · have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
      have hrpos : 0 < r.toReal := by linarith
      simp only [hqt, hrt, ↓reduceIte]
      have hpow1 : (Real.exp 1 * r.toReal) ^ r.toReal⁻¹ =
          (Real.exp 1) ^ r.toReal⁻¹ * r.toReal ^ r.toReal⁻¹ :=
        Real.mul_rpow (Real.exp_pos 1).le hrpos.le
      have hpow2 : ((r.toReal + 1) / (r.toReal * Real.exp 1)) ^ r.toReal⁻¹ =
          (r.toReal + 1) ^ r.toReal⁻¹ / ((Real.exp 1) ^ r.toReal⁻¹ * r.toReal ^ r.toReal⁻¹) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hrpos.le (Real.exp_pos 1).le, mul_comm (r.toReal ^ r.toReal⁻¹)]
      have hpow3 : (1 / (r.toReal + 1)) ^ r.toReal⁻¹ = ((r.toReal + 1) ^ r.toReal⁻¹)⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity)]
      rw [hpow1, hpow2, hpow3]
      have hg : Real.Gamma (1 + r.toReal⁻¹) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have he : (Real.exp 1) ^ r.toReal⁻¹ ≠ 0 :=
        (Real.rpow_pos_of_pos (Real.exp_pos 1) _).ne'
      have hrp : r.toReal ^ r.toReal⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
      have hr1p : (r.toReal + 1) ^ r.toReal⁻¹ ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [hg, he, hrp, hr1p]
  · by_cases hrt : r = ⊤
    · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
      have hqsub : q.toReal - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      have hqpos : q.toReal ≠ 0 := by linarith
      simp only [hqt, hrt, ↓reduceIte]
      field_simp [hqsub, hqpos]
    · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
      have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
      have hqpos : 0 < q.toReal := by linarith
      have hrpos : 0 < r.toReal := by linarith
      simp only [hqt, hrt, ↓reduceIte]
      have hexp : Real.exp (q.toReal⁻¹ - r.toReal⁻¹) =
          Real.exp q.toReal⁻¹ / Real.exp r.toReal⁻¹ := Real.exp_sub _ _
      have hexpr : (Real.exp 1 * r.toReal) ^ r.toReal⁻¹ =
          Real.exp r.toReal⁻¹ * r.toReal ^ r.toReal⁻¹ := by
        rw [Real.mul_rpow (Real.exp_pos 1).le hrpos.le,
          Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      have hg0 : 0 < Real.Gamma (1 + r.toReal⁻¹) := Real.Gamma_pos_of_pos (by positivity)
      obtain ⟨hqsub, hg1, hg2, hg3⟩ := gamma_lorentz_pos hq hr hqt hrt
      have hgam : (Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1)) /
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)))) ^ r.toReal⁻¹ =
          ((Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
            Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹)⁻¹ := by
        rw [← inv_div (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)))
          (Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))),
          Real.inv_rpow (by positivity)]
      rw [hexp, hexpr, hgam]
      have hgp : (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
          Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹ ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hrp : r.toReal ^ r.toReal⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
      field_simp [hqsub.ne', hqpos.ne', hg0.ne', hgp, hrp]

end Papers.arxiv_2303_04728
