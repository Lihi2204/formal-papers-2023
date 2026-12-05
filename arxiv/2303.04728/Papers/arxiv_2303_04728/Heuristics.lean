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

public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2303_04728.Defs
public import TauCeti.Probability.Distributions.GeneralizedNormal.Cdf
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.Probability.Cdf.Density

/-!
# Maximum Entropy Heuristics, Transfer Identity, and General-`p` Lorentz Conjecture

Formalizes the maximum-entropy heuristic framework from Section 4 and the general-`p` conjecture
and remark from Section 2 of *A probabilistic approach to Lorentz balls* (`arXiv:2303.04728`):

- **Empirical coordinate measure and transfer lemma**: `empiricalCoordMeasure`, `transferWeight`,
  `setIntegral_quantile_rpow_mul_transferWeight_eq`, and
  `mem_normalizedPosLorentzBall_iff_empiricalMeasure_mem`, translating membership in the
  positive-orthant normalized Lorentz ball $\widetilde{\mathbb{D}}_{q,p,+}^n$ into the quantile
  energy constraint on $L_x = n^{-1} \sum_{i=1}^n \delta_{x_i}$.
- **Signed measure variational kernel lemma**: `signedMeasure_eq_add_dirac_of_ker_subset` (and its
  `SignedMeasure.toC0DualCLM` variant `signedMeasure_eq_add_dirac_of_ker_subset_toC0DualCLM`),
  showing that if every $g \in C([0, 1], \mathbb{R})$ with $g(0) = 0$ and $\int g\,d\mu_1 = 0$
  also satisfies $\int g\,d\mu_2 = 0$, then $\mu_2 = \alpha \mu_1 + \beta \delta_0$.
- **General-`p` empirical convergence conjecture and boundary-ODE benchmarks**:
  `lorentzODEInterval`, `lorentzODEUpperFilter`, `IsLorentzODEBoundarySol`,
  `LorentzEmpiricalConvergenceConjecture`, `pGaussianDensity`, `pGaussianMeasure`, `pGaussianCDF`,
  `pGaussianCDF_satisfies_lorentzODE` (case $p = q \in [1, \infty)$), `qOneCDF`, and
  `qOneCDF_satisfies_lorentzODE` (case $p = 1$, $1 < q < \infty$).

## Main declarations

- `Papers.arxiv_2303_04728.empiricalCoordMeasure`
- `Papers.arxiv_2303_04728.transferWeight`
- `Papers.arxiv_2303_04728.mem_normalizedPosLorentzBall_iff_empiricalMeasure_mem`
- `Papers.arxiv_2303_04728.signedMeasure_eq_add_dirac_of_ker_subset`
- `Papers.arxiv_2303_04728.IsLorentzODEBoundarySol`
- `Papers.arxiv_2303_04728.LorentzEmpiricalConvergenceConjecture`
- `Papers.arxiv_2303_04728.pGaussianDensity`
- `Papers.arxiv_2303_04728.pGaussianMeasure`
- `Papers.arxiv_2303_04728.pGaussianCDF`
- `Papers.arxiv_2303_04728.pGaussianCDF_satisfies_lorentzODE`
- `Papers.arxiv_2303_04728.qOneCDF`
- `Papers.arxiv_2303_04728.qOneCDF_satisfies_lorentzODE`

## Source correspondence

- `lem:transfer` (Section 4): `transferWeight`, `empiricalCoordMeasure`,
  `mem_normalizedPosLorentzBall_iff_empiricalMeasure_mem`.
- `lem:variation` (Section 4): `signedMeasure_eq_add_dirac_of_ker_subset`,
  `signedMeasure_eq_add_dirac_of_ker_subset_toC0DualCLM`.
- `conj:allp` (Section 2): `IsLorentzODEBoundarySol`, `LorentzEmpiricalConvergenceConjecture`.
- Remark following `conj:allp` (Section 2, line 383): `pGaussianDensity`, `pGaussianMeasure`,
  `pGaussianCDF`, `pGaussianCDF_satisfies_lorentzODE`, `qOneCDF`, `qOneCDF_satisfies_lorentzODE`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction ZeroAtInfty

namespace Papers.arxiv_2303_04728

/-! ### 1. Empirical Coordinate Measure and Transfer Lemma -/

/-- Empirical coordinate measure $L_x = n^{-1} \sum_{i=1}^n \delta_{x_i}$ on $\mathbb{R}$. -/
def empiricalCoordMeasure {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Measure ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun i : Fin n ↦ x i) : Measure ℝ)

theorem empiricalCoordMeasure_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    empiricalCoordMeasure x =
      (TauCeti.Probability.empiricalFiniteMeasure (fun i : Fin n ↦ x i) : Measure ℝ) := rfl

theorem isProbabilityMeasure_empiricalCoordMeasure {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : IsProbabilityMeasure (empiricalCoordMeasure x) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [empiricalCoordMeasure_def]
  exact inferInstance

/-- Piecewise-constant weight $J_n(t)$ on $(0, 1]$:
$\sum_{i=1}^n (1 - (i - 1)/n)^{p/q - 1} \mathbf{1}_{((i - 1)/n, i/n]}(t)$ (0-indexed). -/
def transferWeight (q p : ℝ≥0∞) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k : Fin n,
    (Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n)).indicator
      (fun _ ↦ (1 - (k : ℝ) / n) ^ (p.toReal * invExp q - 1)) t

theorem transferWeight_def (q p : ℝ≥0∞) (n : ℕ) (t : ℝ) :
    transferWeight q p n t =
      ∑ k : Fin n,
        (Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n)).indicator
          (fun _ ↦ (1 - (k : ℝ) / n) ^ (p.toReal * invExp q - 1)) t := rfl

private lemma cdf_empiricalCoordMeasure {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    cdf (empiricalCoordMeasure x) s =
      (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x i ≤ s).card : ℝ) := by
  have hprob := isProbabilityMeasure_empiricalCoordMeasure hn x
  rw [cdf_eq_real, empiricalCoordMeasure_def, measureReal_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply measurableSet_Iic, Fintype.card_fin]
  have hsum :
      ∑ i : Fin n, (Set.Iic s).indicator (1 : ℝ → ℝ≥0∞) (x i) =
        (((Finset.univ.filter fun i : Fin n ↦ x i ≤ s).card : ℕ) : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ≤ s
    · simp [hi]
    · simp [hi]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma quantile_empiricalCoordMeasure_eq_orderStatistic {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) {t : ℝ}
    (ht01 : t ∈ Set.Ioo (0 : ℝ) 1)
    (htk : t ∈ Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n)) :
    (empiricalCoordMeasure x).quantile t = TauCeti.orderStatistic k (fun i ↦ x i) := by
  have hprob := isProbabilityMeasure_empiricalCoordMeasure hn x
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine eq_of_forall_ge_iff fun s ↦ ?_
  rw [Measure.quantile_le_iff _ ht01.1 ht01.2, cdf_empiricalCoordMeasure hn x s,
    TauCeti.orderStatistic_le_iff]
  have hmul : t ≤ (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x i ≤ s).card : ℝ) ↔
      t * n ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≤ s).card : ℝ) := by
    rw [mul_comm (n : ℝ)⁻¹, ← div_eq_mul_inv, le_div_iff₀ hn0]
  rw [hmul]
  have hk_lt : (k : ℝ) < t * n := by
    have := (div_lt_iff₀ hn0).mp htk.1
    linarith
  have hk_le : t * n ≤ ((k : ℕ) + 1 : ℝ) := by
    have := (le_div_iff₀ hn0).mp htk.2
    linarith
  constructor
  · intro hle
    exact Nat.cast_lt.mp (hk_lt.trans_le hle)
  · intro hlt
    have hsucc : ((k : ℕ) + 1 : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ x i ≤ s).card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact hk_le.trans hsucc

private lemma transferWeight_eq_on_Ioc {q p : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n) (k : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n)) :
    transferWeight q p n t = (1 - (k : ℝ) / n) ^ (p.toReal * invExp q - 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [transferWeight_def, Finset.sum_eq_single k]
  · simp [Set.indicator_of_mem ht]
  · intro j _ hjk
    have hdisj :
        Disjoint (Set.Ioc ((j : ℝ) / n) (((j : ℕ) + 1 : ℝ) / n))
          (Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n)) := by
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · refine Set.Ioc_disjoint_Ioc_of_le ?_
        gcongr
        exact_mod_cast Nat.succ_le_of_lt hlt
      · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
        gcongr
        exact_mod_cast Nat.succ_le_of_lt hlt
    have hnot : t ∉ Set.Ioc ((j : ℝ) / n) (((j : ℕ) + 1 : ℝ) / n) :=
      Set.disjoint_right.mp hdisj ht
    simp [Set.indicator_of_notMem hnot]
  · intro hkmem
    exact False.elim (hkmem (Finset.mem_univ k))

/-- Exact integral representation of the normalized Lorentz $p$-energy via the empirical
coordinate quantile function and `transferWeight`. -/
theorem setIntegral_quantile_rpow_mul_transferWeight_eq
    (q p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 ≤ x i) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
        (empiricalCoordMeasure x).quantile t ^ p.toReal * transferWeight q p n t =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (((i : ℕ) + 1 : ℝ) / n) ^ (p.toReal * invExp q - 1) *
          nonIncreasingAbsRearr x i ^ p.toReal := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let piece : Fin n → Set ℝ := fun k ↦
    Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n)
  have hmeas : ∀ k : Fin n, MeasurableSet (piece k) :=
    fun _ ↦ measurableSet_Ioo.inter measurableSet_Ioc
  have hdisj : Pairwise (fun j k ↦ Disjoint (piece j) (piece k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro t htj htk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have hle : (((j : ℕ) + 1 : ℝ) / n) ≤ (k : ℝ) / n := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [htj.2.2, htk.2.1]
    · have hle : (((k : ℕ) + 1 : ℝ) / n) ≤ (j : ℝ) / n := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [htk.2.2, htj.2.1]
  have hunion : (⋃ k : Fin n, piece k) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_iUnion, piece, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨k, ht01, _⟩; exact ht01
    · rintro ⟨ht0, ht1⟩
      have htn0 : 0 < t * n := mul_pos ht0 hn0
      have htn1 : t * n < n := by linarith [mul_lt_mul_of_pos_right ht1 hn0]
      have hceil_pos : 0 < Nat.ceil (t * n) := Nat.ceil_pos.mpr htn0
      have hceil_le : Nat.ceil (t * n) ≤ n := Nat.ceil_le.mpr htn1.le
      let k : Fin n := ⟨Nat.ceil (t * n) - 1, by omega⟩
      have hk1 : (k : ℕ) + 1 = Nat.ceil (t * n) := Nat.sub_add_cancel hceil_pos
      refine ⟨k, ⟨ht0, ht1⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ hn0]
        by_contra hle
        push Not at hle
        have := Nat.ceil_le.mpr hle
        omega
      · rw [le_div_iff₀ hn0]
        have hle := Nat.le_ceil (t * n)
        have hcast : ((k : ℕ) + 1 : ℝ) = (Nat.ceil (t * n) : ℝ) := by exact_mod_cast hk1
        linarith
  have hpiece_vol (k : Fin n) : volume (piece k) = ENNReal.ofReal (n : ℝ)⁻¹ := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    have hk_le_one : ((k : ℕ) + 1 : ℝ) / n ≤ 1 := by
      rw [div_le_one hn0]
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hsub1 : Set.Ioo ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n) ⊆ piece k := fun t ht ↦
      ⟨⟨hk_nonneg.trans_lt ht.1, ht.2.trans_le hk_le_one⟩, ht.1, ht.2.le⟩
    have hsub2 : piece k ⊆ Set.Ioc ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n) :=
      Set.inter_subset_right
    have hdiff : ((k : ℕ) + 1 : ℝ) / n - (k : ℝ) / n = (n : ℝ)⁻¹ := by
      field_simp [hn0.ne']; ring
    apply le_antisymm
    · exact (measure_mono hsub2).trans (by rw [Real.volume_Ioc, hdiff])
    · exact (by rw [Real.volume_Ioo, hdiff] :
        ENNReal.ofReal (n : ℝ)⁻¹ =
          volume (Set.Ioo ((k : ℝ) / n) (((k : ℕ) + 1 : ℝ) / n))).trans_le
        (measure_mono hsub1)
  have hpiece_int (k : Fin n) :
      IntegrableOn
        (fun t ↦ (empiricalCoordMeasure x).quantile t ^ p.toReal * transferWeight q p n t)
        (piece k) volume := by
    let c : ℝ := TauCeti.orderStatistic k (fun i ↦ x i) ^ p.toReal *
      (1 - (k : ℝ) / n) ^ (p.toReal * invExp q - 1)
    have hcongr : Set.EqOn
        (fun t ↦ (empiricalCoordMeasure x).quantile t ^ p.toReal * transferWeight q p n t)
        (fun _ ↦ c) (piece k) := fun t ht ↦ by
      dsimp only
      rw [quantile_empiricalCoordMeasure_eq_orderStatistic hn x k ht.1 ht.2,
        transferWeight_eq_on_Ioc hn k ht.2]
    have hfin : volume (piece k) < ⊤ := by rw [hpiece_vol k]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (hs := hfin.ne) (C := c)).congr_fun hcongr.symm (hmeas k)
  rw [← hunion, integral_iUnion_fintype hmeas hdisj hpiece_int]
  have hsum_k :
      (∑ k : Fin n, ∫ t in piece k,
        (empiricalCoordMeasure x).quantile t ^ p.toReal * transferWeight q p n t) =
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (1 - (k : ℝ) / n) ^ (p.toReal * invExp q - 1) *
          TauCeti.orderStatistic k (fun i ↦ x i) ^ p.toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let c : ℝ := TauCeti.orderStatistic k (fun i ↦ x i) ^ p.toReal *
      (1 - (k : ℝ) / n) ^ (p.toReal * invExp q - 1)
    have hcongr : Set.EqOn
        (fun t ↦ (empiricalCoordMeasure x).quantile t ^ p.toReal * transferWeight q p n t)
        (fun _ ↦ c) (piece k) := fun t ht ↦ by
      dsimp only
      rw [quantile_empiricalCoordMeasure_eq_orderStatistic hn x k ht.1 ht.2,
        transferWeight_eq_on_Ioc hn k ht.2]
    rw [setIntegral_congr_fun (hmeas k) hcongr, setIntegral_const, smul_eq_mul,
      measureReal_def, hpiece_vol k, ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hsum_k]
  congr 1
  refine Finset.sum_equiv (Fin.revPerm : Equiv.Perm (Fin n)) (fun _ ↦ by simp) fun k _ ↦ ?_
  have hrev_val : (((Fin.revPerm k : ℕ) + 1 : ℝ) / n) = 1 - (k : ℝ) / n := by
    have hk_lt : (k : ℕ) < n := k.isLt
    have hrev_nat : ((Fin.revPerm k : ℕ) + 1 : ℝ) = ((n - (k : ℕ) : ℕ) : ℝ) := by
      exact_mod_cast (by simp [Fin.revPerm, Fin.val_rev]; omega : (Fin.revPerm k : ℕ) + 1 = n - k)
    rw [hrev_nat, Nat.cast_sub hk_lt.le]
    field_simp [hn0.ne']
  have hrearr : nonIncreasingAbsRearr x (Fin.revPerm k) =
      TauCeti.orderStatistic k (fun i ↦ x i) := by
    rw [nonIncreasingAbsRearr_def, Fin.revPerm_apply, Fin.rev_rev]
    congr 1
    ext i
    exact abs_of_nonneg (hx i)
  rw [hrev_val, hrearr]

/-- **Transfer Lemma**: for `x ∈ ℝ_+^n` (`1 ≤ n`, `q < ∞`, `0 < p < ∞`), `x` lies in the
positive-orthant normalized Lorentz ball $\widetilde{\mathbb{D}}_{q,p,+}^n$ if and only if the
quantile energy constraint $\int_0^1 Q_{L_x}(t)^p J_n(t)\,dt \le 1$ holds for the empirical
coordinate measure $L_x = n^{-1} \sum_{i=1}^n \delta_{x_i}$. -/
theorem mem_normalizedPosLorentzBall_iff_empiricalMeasure_mem
    {q p : ℝ≥0∞} (hq : q ≠ ⊤) (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 ≤ x i) :
    x ∈ normalizedPosLorentzBall q p n ↔
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (empiricalCoordMeasure x).quantile t ^ p.toReal * transferWeight q p n t ≤ 1 := by
  rw [mem_normalizedPosLorentzBall_iff, and_iff_left hx,
    mem_normalizedLorentzBall_iff_sum_div hq hp0 hp hn,
    setIntegral_quantile_rpow_mul_transferWeight_eq q p hn hx]

/-! ### 2. Variational Signed-Measure Kernel Lemma -/

private lemma linearMap_eq_smul_add_smul_of_ker_inter_subset {V : Type*}
    [AddCommGroup V] [Module ℝ V] (L₀ L₁ L₂ : V →ₗ[ℝ] ℝ)
    (hker : ∀ g : V, L₀ g = 0 → L₁ g = 0 → L₂ g = 0) :
    ∃ α β : ℝ, L₂ = α • L₁ + β • L₀ := by
  by_cases h1 : ∃ g₁ : V, L₀ g₁ = 0 ∧ L₁ g₁ ≠ 0
  · obtain ⟨g₁, hg₁0, hg₁1⟩ := h1
    let α : ℝ := L₂ g₁ / L₁ g₁
    have h_on_ker : ∀ g : V, L₀ g = 0 → L₂ g = α * L₁ g := fun g hg0 ↦ by
      let h : V := g - (L₁ g / L₁ g₁) • g₁
      have hh0 : L₀ h = 0 := by simp [h, hg0, hg₁0]
      have hh1 : L₁ h = 0 := by
        simp [h, smul_eq_mul, div_mul_cancel₀ _ hg₁1]
      have hh2 := hker h hh0 hh1
      simp only [h, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hh2
      rw [hh2]
      simp only [α]
      ring
    by_cases h0 : ∃ g₀ : V, L₀ g₀ ≠ 0
    · obtain ⟨g₀, hg₀⟩ := h0
      let β : ℝ := (L₂ g₀ - α * L₁ g₀) / L₀ g₀
      refine ⟨α, β, ?_⟩
      ext g
      let h : V := g - (L₀ g / L₀ g₀) • g₀
      have hh0 : L₀ h = 0 := by
        simp [h, smul_eq_mul, div_mul_cancel₀ _ hg₀]
      have hh := h_on_ker h hh0
      simp only [h, map_sub, map_smul, smul_eq_mul] at hh
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have heq : L₂ g = α * L₁ g + (L₀ g / L₀ g₀) * (L₂ g₀ - α * L₁ g₀) := by linarith
      rw [heq]
      simp only [β]
      ring
    · push Not at h0
      refine ⟨α, 0, ?_⟩
      ext g
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero]
      exact h_on_ker g (h0 g)
  · push Not at h1
    by_cases h0 : ∃ g₀ : V, L₀ g₀ ≠ 0
    · obtain ⟨g₀, hg₀⟩ := h0
      let β : ℝ := L₂ g₀ / L₀ g₀
      refine ⟨0, β, ?_⟩
      ext g
      let h : V := g - (L₀ g / L₀ g₀) • g₀
      have hh0 : L₀ h = 0 := by
        simp [h, smul_eq_mul, div_mul_cancel₀ _ hg₀]
      have hh1 : L₁ h = 0 := h1 h hh0
      have hh2 := hker h hh0 hh1
      simp only [h, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hh2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, zero_add]
      rw [hh2]
      simp only [β]
      ring
    · push Not at h0
      refine ⟨0, 0, ?_⟩
      ext g
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero]
      exact hker g (h0 g) (h1 g (h0 g))

private lemma signedMeasure_integral_continuousMap_eq_zero_iff
    (ν : SignedMeasure (Set.Icc (0 : ℝ) 1)) :
    (∀ g : C(Set.Icc (0 : ℝ) 1, ℝ), ∫ᵛ x, g x ∂•ν = 0) ↔ ν = 0 := by
  refine ⟨fun h ↦ ?_, fun h g ↦ by simp [h]⟩
  have : ν.variation.InnerRegular := inferInstance
  have : ν.variation.Regular := inferInstance
  refine VectorMeasure.eq_zero_of_integral_eq_zero_on_continuousMap ν fun g ↦ ?_
  have hmul : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
  rw [hmul]
  exact h g

/-- **Variational Kernel Lemma**: if two finite signed measures `μ₁, μ₂` on `[0, 1]` satisfy
the condition that every `g ∈ C([0, 1], ℝ)` with `g(0) = 0` and `∫ g dμ₁ = 0` also satisfies
`∫ g dμ₂ = 0`, then `μ₂ = α • μ₁ + β • δ₀` for some scalars `α, β : ℝ`. -/
theorem signedMeasure_eq_add_dirac_of_ker_subset
    (μ₁ μ₂ : SignedMeasure (Set.Icc (0 : ℝ) 1))
    (hker : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ),
      g ⟨0, by norm_num⟩ = 0 → ∫ᵛ x, g x ∂•μ₁ = 0 → ∫ᵛ x, g x ∂•μ₂ = 0) :
    ∃ α β : ℝ, μ₂ = α • μ₁ + β • (Measure.dirac ⟨0, by norm_num⟩).toSignedMeasure := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hmul : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
  let mkDual (μ : SignedMeasure (Set.Icc (0 : ℝ) 1)) : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ :=
    μ.integralContinuousMap.toLinearMap
  have hmk (μ : SignedMeasure (Set.Icc (0 : ℝ) 1)) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      mkDual μ g = ∫ᵛ x, g x ∂•μ := by
    simp [mkDual, VectorMeasure.integralContinuousMap_apply, hmul]
  let L₀ : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x₀).toLinearMap
  obtain ⟨α, β, hlin⟩ := linearMap_eq_smul_add_smul_of_ker_inter_subset
    L₀ (mkDual μ₁) (mkDual μ₂) fun g hg0 hg1 ↦ by
      rw [hmk]
      exact hker g hg0 (by simpa [hmk] using hg1)
  refine ⟨α, β, ?_⟩
  let δ₀ : SignedMeasure (Set.Icc (0 : ℝ) 1) := (Measure.dirac x₀).toSignedMeasure
  let ν : SignedMeasure (Set.Icc (0 : ℝ) 1) := μ₂ - (α • μ₁ + β • δ₀)
  suffices h0 : ν = 0 from sub_eq_zero.mp h0
  rw [← signedMeasure_integral_continuousMap_eq_zero_iff ν]
  intro g
  have hδ : mkDual δ₀ g = g x₀ := by
    rw [hmk, ← hmul]
    simp [δ₀]
  have h2 : VectorMeasure.Integrable μ₂ (fun x ↦ g x) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hadd : VectorMeasure.Integrable (α • μ₁ + β • δ₀) (fun x ↦ g x) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heval := congrArg (fun L : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ ↦ L g) hlin
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, L₀] at heval
  have hL₀ : (ContinuousMap.evalCLM ℝ x₀).toLinearMap g = g x₀ := rfl
  rw [hL₀] at heval
  have hcomp :
      mkDual (α • μ₁ + β • δ₀) g = α * mkDual μ₁ g + β * mkDual δ₀ g := by
    change (α • μ₁ + β • δ₀).integralContinuousMap g = _
    rw [VectorMeasure.integralContinuousMap_add, VectorMeasure.integralContinuousMap_smul,
      VectorMeasure.integralContinuousMap_smul]
    simp [mkDual]
  calc ∫ᵛ x, g x ∂•ν
      = ∫ᵛ x, g x ∂•μ₂ - ∫ᵛ x, g x ∂•(α • μ₁ + β • δ₀) :=
        VectorMeasure.integral_sub_vectorMeasure h2 hadd
    _ = mkDual μ₂ g - mkDual (α • μ₁ + β • δ₀) g := by rw [hmk, hmk]
    _ = (α * mkDual μ₁ g + β * g x₀) - (α * mkDual μ₁ g + β * g x₀) := by
        rw [heval, hcomp, hδ]
    _ = 0 := sub_self _

/-- `SignedMeasure.toC0DualCLM` variant of `signedMeasure_eq_add_dirac_of_ker_subset`. -/
theorem signedMeasure_eq_add_dirac_of_ker_subset_toC0DualCLM
    (μ₁ μ₂ : SignedMeasure (Set.Icc (0 : ℝ) 1))
    (hker : ∀ g : C₀(Set.Icc (0 : ℝ) 1, ℝ),
      g ⟨0, by norm_num⟩ = 0 → μ₁.toC0DualCLM g = 0 → μ₂.toC0DualCLM g = 0) :
    ∃ α β : ℝ, μ₂ = α • μ₁ + β • (Measure.dirac ⟨0, by norm_num⟩).toSignedMeasure := by
  refine signedMeasure_eq_add_dirac_of_ker_subset μ₁ μ₂ fun g hg0 hg1 ↦ ?_
  let g₀ : C₀(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨g, (HasCompactSupport.of_compactSpace g).is_zero_at_infty⟩
  have hmul : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
  have h1 : μ₁.toC0DualCLM g₀ = 0 := by
    rw [SignedMeasure.toC0DualCLM_eq_integral_mul, hmul]
    exact hg1
  have h2 := hker g₀ hg0 h1
  rw [SignedMeasure.toC0DualCLM_eq_integral_mul, hmul] at h2
  exact h2

/-! ### 3. General-`p` Empirical Convergence Conjecture and Boundary-ODE Benchmarks -/

/-- Support interval `(0, r)` in `ℝ` for `r : ℝ≥0∞` (`(0, ∞)` when `r = ⊤` and `(0, r.toReal)` when
`r < ⊤`). -/
def lorentzODEInterval (r : ℝ≥0∞) : Set ℝ :=
  if r = ⊤ then Set.Ioi 0 else Set.Ioo 0 r.toReal

theorem lorentzODEInterval_def (r : ℝ≥0∞) :
    lorentzODEInterval r = if r = ⊤ then Set.Ioi 0 else Set.Ioo 0 r.toReal := rfl

@[simp]
theorem lorentzODEInterval_top : lorentzODEInterval ⊤ = Set.Ioi 0 := by
  simp [lorentzODEInterval_def]

theorem lorentzODEInterval_of_ne_top {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    lorentzODEInterval r = Set.Ioo 0 r.toReal := by
  simp [lorentzODEInterval_def, hr]

/-- Approach filter $x \uparrow r$ in `ℝ` (`atTop` when `r = ⊤` and `𝓝[<] r.toReal` when
`r < ⊤`). -/
def lorentzODEUpperFilter (r : ℝ≥0∞) : Filter ℝ :=
  if r = ⊤ then Filter.atTop else 𝓝[<] r.toReal

theorem lorentzODEUpperFilter_def (r : ℝ≥0∞) :
    lorentzODEUpperFilter r = if r = ⊤ then Filter.atTop else 𝓝[<] r.toReal := rfl

@[simp]
theorem lorentzODEUpperFilter_top : lorentzODEUpperFilter ⊤ = Filter.atTop := by
  simp [lorentzODEUpperFilter_def]

theorem lorentzODEUpperFilter_of_ne_top {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    lorentzODEUpperFilter r = 𝓝[<] r.toReal := by
  simp [lorentzODEUpperFilter_def, hr]

/-- Boundary-value ODE condition for $(r, G)$ on $[0, \infty)$:
$G(0) = 0$, $G$ is continuous and right-differentiable on $[0, \infty)$ with $G'_+(0) > 0$ and
$G' \ge 0$, $G(x) < 1$ on $(0, r)$, $G(x) = 1$ for $x \ge r$ (when $r < \infty$),
$\lim_{x \uparrow r} G(x) = 1$, $\lim_{x \uparrow r} G'(x) = 0$, and on $(0, r)$ the function $G$
is twice differentiable satisfying $G''(x) = -G'(x)(1 - G(x))^{p/q - 1} x^{p - 1}$. -/
def IsLorentzODEBoundarySol (p q r : ℝ≥0∞) (G : ℝ → ℝ) : Prop :=
  0 < r ∧
  G 0 = 0 ∧
  ContinuousOn G (Set.Ici 0) ∧
  (∀ x ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ G (Set.Ici 0) x) ∧
  0 < derivWithin G (Set.Ici 0) 0 ∧
  (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ derivWithin G (Set.Ici 0) x) ∧
  (∀ x ∈ lorentzODEInterval r, G x < 1) ∧
  (r ≠ ⊤ → ∀ x, r.toReal ≤ x → G x = 1) ∧
  Filter.Tendsto G (lorentzODEUpperFilter r) (𝓝 1) ∧
  DifferentiableOn ℝ (deriv G) (lorentzODEInterval r) ∧
  (∀ x ∈ lorentzODEInterval r,
    deriv (deriv G) x =
      -deriv G x * (1 - G x) ^ (p.toReal / q.toReal - 1) * x ^ (p.toReal - 1)) ∧
  Filter.Tendsto (deriv G) (lorentzODEUpperFilter r) (𝓝 0)

theorem isLorentzODEBoundarySol_def (p q r : ℝ≥0∞) (G : ℝ → ℝ) :
    IsLorentzODEBoundarySol p q r G ↔
      0 < r ∧
      G 0 = 0 ∧
      ContinuousOn G (Set.Ici 0) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ G (Set.Ici 0) x) ∧
      0 < derivWithin G (Set.Ici 0) 0 ∧
      (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ derivWithin G (Set.Ici 0) x) ∧
      (∀ x ∈ lorentzODEInterval r, G x < 1) ∧
      (r ≠ ⊤ → ∀ x, r.toReal ≤ x → G x = 1) ∧
      Filter.Tendsto G (lorentzODEUpperFilter r) (𝓝 1) ∧
      DifferentiableOn ℝ (deriv G) (lorentzODEInterval r) ∧
      (∀ x ∈ lorentzODEInterval r,
        deriv (deriv G) x =
          -deriv G x * (1 - G x) ^ (p.toReal / q.toReal - 1) * x ^ (p.toReal - 1)) ∧
      Filter.Tendsto (deriv G) (lorentzODEUpperFilter r) (𝓝 0) := Iff.rfl

/-- **General-`p` Lorentz Empirical Convergence Conjecture** (`arXiv:2303.04728`, Section 2):
for every $1 \le p \le q < \infty$, there exists a unique critical boundary-ODE solution $(r, G)$
on $[0, \infty)$ (with $r = \infty \iff p = q$) such that the symmetric probability measure
$\nu_{q,p}$ with Lebesgue density $f_{q,p}(x) = \frac{1}{2} G'(|x|)$ is the weak limit in
probability of the empirical measure of a uniformly distributed random vector on
$\widetilde{\mathbb{D}}_{q,p}^n$. -/
def LorentzEmpiricalConvergenceConjecture : Prop :=
  ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → q ≠ ⊤ →
    ∃ r : ℝ≥0∞, ∃ G : ℝ → ℝ,
      IsLorentzODEBoundarySol p q r G ∧
      (∀ r' : ℝ≥0∞, ∀ G' : ℝ → ℝ,
        IsLorentzODEBoundarySol p q r' G' → r' = r ∧ Set.EqOn G' G (Set.Ici 0)) ∧
      (r = ⊤ ↔ p = q) ∧
      let fDens : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * derivWithin G (Set.Ici 0) |x|
      let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (fDens x))
      IsProbabilityMeasure ν ∧
      ν.IsNegInvariant ∧
      ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun n : ℕ ↦ normalizedLorentzUniformMeasure q p n
            {x | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂ν|})
          Filter.atTop (𝓝 0)

theorem lorentzEmpiricalConvergenceConjecture_def :
    LorentzEmpiricalConvergenceConjecture ↔
      ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → q ≠ ⊤ →
        ∃ r : ℝ≥0∞, ∃ G : ℝ → ℝ,
          IsLorentzODEBoundarySol p q r G ∧
          (∀ r' : ℝ≥0∞, ∀ G' : ℝ → ℝ,
            IsLorentzODEBoundarySol p q r' G' → r' = r ∧ Set.EqOn G' G (Set.Ici 0)) ∧
          (r = ⊤ ↔ p = q) ∧
          let fDens : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * derivWithin G (Set.Ici 0) |x|
          let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (fDens x))
          IsProbabilityMeasure ν ∧
          ν.IsNegInvariant ∧
          ∀ f : ℝ →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
            Filter.Tendsto
              (fun n : ℕ ↦ normalizedLorentzUniformMeasure q p n
                {x | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂ν|})
              Filter.atTop (𝓝 0) := Iff.rfl

/-! #### Benchmark (a): `p`-Gaussian distribution for `p = q` -/

/-- The `p`-Gaussian density $f_p(x) = \frac{1}{2 p^{1/p} \Gamma(1 + 1/p)} e^{-|x|^p / p}$ for
$1 \le p < \infty$. -/
def pGaussianDensity (p x : ℝ) : ℝ :=
  (2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹ * Real.exp (-|x| ^ p / p)

theorem pGaussianDensity_def (p x : ℝ) :
    pGaussianDensity p x =
      (2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹ * Real.exp (-|x| ^ p / p) := rfl

/-- The `p`-Gaussian probability measure on $\mathbb{R}$, matching `generalizedNormalMeasure` with
location `0`, scale `p^(1/p)`, and shape `p`. -/
def pGaussianMeasure (p : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedNormalMeasure 0 (p ^ p⁻¹) p

theorem pGaussianMeasure_def (p : ℝ) :
    pGaussianMeasure p = TauCeti.Probability.generalizedNormalMeasure 0 (p ^ p⁻¹) p := rfl

/-- Symmetric `p`-Gaussian cumulative function $G(x) = 2\,\Phi_p(x) - 1 = \int_0^x 2 f_p(t)\,dt$
on $\mathbb{R}$. -/
def pGaussianCDF (p x : ℝ) : ℝ :=
  2 * ProbabilityTheory.cdf (pGaussianMeasure p) x - 1

theorem pGaussianCDF_def (p x : ℝ) :
    pGaussianCDF p x = 2 * ProbabilityTheory.cdf (pGaussianMeasure p) x - 1 := rfl

theorem pGaussianDensity_eq_generalizedNormalPDFReal {p : ℝ} (hp : 0 < p) (x : ℝ) :
    pGaussianDensity p x = TauCeti.Probability.generalizedNormalPDFReal 0 (p ^ p⁻¹) p x := by
  have hs : 0 < p ^ p⁻¹ := Real.rpow_pos_of_pos hp _
  rw [pGaussianDensity_def, TauCeti.Probability.generalizedNormalPDFReal_of_pos hs hp]
  have hgam : Real.Gamma (1 + p⁻¹) = p⁻¹ * Real.Gamma p⁻¹ := by
    rw [add_comm, Real.Gamma_add_one (inv_pos.mpr hp).ne']
  have hgam_pos : 0 < Real.Gamma p⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hp)
  have hconst : (2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹ =
      p / (2 * p ^ p⁻¹ * Real.Gamma p⁻¹) := by
    rw [hgam]
    field_simp [hp.ne', hs.ne', hgam_pos.ne']
  have hexp : -|(x - 0) / p ^ p⁻¹| ^ p = -|x| ^ p / p := by
    rw [sub_zero, abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg x) hs.le,
      ← Real.rpow_mul hp.le, inv_mul_cancel₀ hp.ne', Real.rpow_one, neg_div]
  rw [hconst, hexp]

theorem pGaussianMeasure_eq_withDensity {p : ℝ} (hp : 0 < p) :
    pGaussianMeasure p = volume.withDensity fun x ↦ ENNReal.ofReal (pGaussianDensity p x) := by
  rw [pGaussianMeasure_def, TauCeti.Probability.generalizedNormalMeasure_eq_withDensity]
  congr 1
  ext x
  rw [TauCeti.Probability.generalizedNormalPDF_eq_ofReal,
    pGaussianDensity_eq_generalizedNormalPDFReal hp x]

theorem isProbabilityMeasure_pGaussianMeasure {p : ℝ} (hp : 0 < p) :
    IsProbabilityMeasure (pGaussianMeasure p) := by
  rw [pGaussianMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure
    (Real.rpow_pos_of_pos hp _) hp 0

theorem isNegInvariant_pGaussianMeasure {p : ℝ} (hp : 0 < p) :
    (pGaussianMeasure p).IsNegInvariant := by
  refine ⟨?_⟩
  change (pGaussianMeasure p).map (fun x : ℝ ↦ -x) = pGaussianMeasure p
  rw [pGaussianMeasure_eq_withDensity hp]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding _ s]
  simp [pGaussianDensity_def]

theorem continuous_pGaussianDensity {p : ℝ} (hp : 0 < p) : Continuous (pGaussianDensity p) := by
  have hfun : pGaussianDensity p = fun x ↦
      (2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹ * Real.exp (-|x| ^ p / p) := rfl
  rw [hfun]
  exact continuous_const.mul
    (Real.continuous_exp.comp ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).neg.div_const p))

theorem pGaussianDensity_pos {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 < pGaussianDensity p x := by
  rw [pGaussianDensity_eq_generalizedNormalPDFReal hp x]
  exact TauCeti.Probability.generalizedNormalPDFReal_pos (Real.rpow_pos_of_pos hp _) hp 0 x

theorem pGaussianCDF_zero {p : ℝ} (hp : 0 < p) : pGaussianCDF p 0 = 0 := by
  have hs : 0 < p ^ p⁻¹ := Real.rpow_pos_of_pos hp _
  rw [pGaussianCDF_def, pGaussianMeasure_def,
    TauCeti.Probability.cdf_generalizedNormalMeasure_eq hs hp]
  simp

theorem hasDerivAt_pGaussianCDF {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (pGaussianCDF p) (2 * pGaussianDensity p x) x := by
  have hprob := isProbabilityMeasure_pGaussianMeasure hp
  have hc : HasDerivAt (cdf (pGaussianMeasure p)) (pGaussianDensity p x) x :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
      (pGaussianMeasure_eq_withDensity hp) (continuous_pGaussianDensity hp).measurable.aemeasurable
      (ae_of_all _ fun t ↦ (pGaussianDensity_pos hp t).le)
      (continuous_pGaussianDensity hp).continuousAt
  have hfun : pGaussianCDF p = fun t ↦ 2 * cdf (pGaussianMeasure p) t - 1 := rfl
  rw [hfun]
  exact (hc.const_mul 2).sub_const 1

theorem deriv_pGaussianCDF {p : ℝ} (hp : 0 < p) (x : ℝ) :
    deriv (pGaussianCDF p) x = 2 * pGaussianDensity p x :=
  (hasDerivAt_pGaussianCDF hp x).deriv

theorem pGaussianDensity_eq_half_deriv_pGaussianCDF {p : ℝ} (hp : 0 < p) (x : ℝ) :
    pGaussianDensity p x = (1 / 2 : ℝ) * deriv (pGaussianCDF p) |x| := by
  rw [deriv_pGaussianCDF hp |x|]
  simp [pGaussianDensity_def]

theorem pGaussianCDF_lt_one {p : ℝ} (hp : 0 < p) (x : ℝ) : pGaussianCDF p x < 1 := by
  have hs : 0 < p ^ p⁻¹ := Real.rpow_pos_of_pos hp _
  have hsm := TauCeti.Probability.strictMono_cdf_generalizedNormalMeasure (m := 0) hs hp
  have hlt : cdf (pGaussianMeasure p) x < 1 :=
    (hsm (by linarith : x < x + 1)).trans_le (cdf_le_one _ _)
  rw [pGaussianCDF_def]
  linarith

theorem tendsto_pGaussianCDF_atTop {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (pGaussianCDF p) Filter.atTop (𝓝 1) := by
  have hprob := isProbabilityMeasure_pGaussianMeasure hp
  have hfun : pGaussianCDF p = fun x ↦ 2 * cdf (pGaussianMeasure p) x - 1 := rfl
  rw [hfun]
  have hlim : Filter.Tendsto (fun x ↦ 2 * cdf (pGaussianMeasure p) x - 1)
      Filter.atTop (𝓝 (2 * 1 - 1)) :=
    ((tendsto_cdf_atTop (pGaussianMeasure p)).const_mul 2).sub_const 1
  rwa [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hlim

theorem tendsto_deriv_pGaussianCDF_atTop {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (deriv (pGaussianCDF p)) Filter.atTop (𝓝 0) := by
  have hfun : deriv (pGaussianCDF p) = fun x ↦
      2 * ((2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹ * Real.exp (-|x| ^ p / p)) :=
    funext fun x ↦ by rw [deriv_pGaussianCDF hp x, pGaussianDensity_def]
  rw [hfun]
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ p) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hp
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-|x| ^ p / p)) Filter.atTop (𝓝 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ ↦ -|x| ^ p / p) Filter.atTop Filter.atBot := by
      have habs : Filter.Tendsto (fun x : ℝ ↦ |x| ^ p) Filter.atTop Filter.atTop :=
        hrpow.comp tendsto_abs_atTop_atTop
      have hdiv : Filter.Tendsto (fun x : ℝ ↦ |x| ^ p / p) Filter.atTop Filter.atTop := by
        simpa [div_eq_mul_inv] using habs.atTop_mul_const (inv_pos.mpr hp)
      have hcomp := tendsto_neg_atTop_atBot.comp hdiv
      simpa [Function.comp_def, neg_div] using hcomp
    exact Real.tendsto_exp_atBot.comp hneg
  have hmul := hexp.const_mul (2 * (2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹)
  simpa [mul_assoc] using hmul

theorem hasDerivAt_deriv_pGaussianCDF {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (pGaussianCDF p)) (-deriv (pGaussianCDF p) x * x ^ (p - 1)) x := by
  let c : ℝ := 2 * (2 * p ^ p⁻¹ * Real.Gamma (1 + p⁻¹))⁻¹
  have hEq : (deriv (pGaussianCDF p)) =ᶠ[𝓝 x] fun t : ℝ ↦ c * Real.exp (-t ^ p / p) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [deriv_pGaussianCDF hp t, pGaussianDensity_def, abs_of_pos ht]
    dsimp only [c]
    ring
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have harg : HasDerivAt (fun t : ℝ ↦ -t ^ p / p) (-(p * x ^ (p - 1)) / p) x :=
    (hpow.neg).div_const p
  have hexp : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-t ^ p / p))
      (c * (Real.exp (-x ^ p / p) * (-(p * x ^ (p - 1)) / p))) x :=
    (harg.exp).const_mul c
  refine (hexp.congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [deriv_pGaussianCDF hp x, pGaussianDensity_def, abs_of_pos hx]
  dsimp only [c]
  field_simp [hp.ne']

/-- **Remark (case $p = q$)**: for $1 \le p < \infty$, the symmetric $p$-Gaussian CDF
`pGaussianCDF p.toReal` solves the critical boundary-value ODE of
`LorentzEmpiricalConvergenceConjecture` on $(0, \infty)$ with $\lim_{x \to \infty} G(x) = 1$
and $\lim_{x \to \infty} G'(x) = 0$. -/
theorem pGaussianCDF_satisfies_lorentzODE {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    IsLorentzODEBoundarySol p p ⊤ (pGaussianCDF p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp
  refine ⟨by simp, pGaussianCDF_zero hp_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (TauCeti.Probability.continuous_cdf_generalizedNormalMeasure
      (Real.rpow_pos_of_pos hp_pos _) hp_pos).const_mul 2 |>.sub continuous_const |>.continuousOn
  · intro x _
    exact (hasDerivAt_pGaussianCDF hp_pos x).differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_pGaussianCDF hp_pos 0).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0))]
    exact mul_pos two_pos (pGaussianDensity_pos hp_pos 0)
  · intro x hx
    rw [(hasDerivAt_pGaussianCDF hp_pos x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 x hx)]
    exact mul_nonneg zero_le_two (pGaussianDensity_pos hp_pos x).le
  · intro x _
    exact pGaussianCDF_lt_one hp_pos x
  · intro hne
    exact False.elim (hne rfl)
  · simpa using tendsto_pGaussianCDF_atTop hp_pos
  · intro x hx
    rw [lorentzODEInterval_top] at hx
    exact (hasDerivAt_deriv_pGaussianCDF hp_pos hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [lorentzODEInterval_top] at hx
    have hdiv : p.toReal / p.toReal - 1 = 0 := by
      rw [div_self hp_pos.ne', sub_self]
    rw [hdiv, Real.rpow_zero, mul_one]
    exact (hasDerivAt_deriv_pGaussianCDF hp_pos hx).deriv
  · simpa using tendsto_deriv_pGaussianCDF_atTop hp_pos

/-! #### Benchmark (b): `p = 1`, `1 < q < ∞` (`qOneCDF`) -/

/-- Exact cumulative function $G(x) = 1 - (\max(1 - (q - 1) x, 0))^{q / (q - 1)}$ corresponding
to $1 - G_q^{-1}(x)$ for $p = 1$, $1 < q < \infty$. -/
def qOneCDF (q : ℝ≥0∞) (x : ℝ) : ℝ :=
  1 - (max (1 - (q.toReal - 1) * x) 0) ^ (q.toReal / (q.toReal - 1))

theorem qOneCDF_def (q : ℝ≥0∞) (x : ℝ) :
    qOneCDF q x =
      1 - (max (1 - (q.toReal - 1) * x) 0) ^ (q.toReal / (q.toReal - 1)) := rfl

theorem qOneCDF_zero (q : ℝ≥0∞) : qOneCDF q 0 = 0 := by
  simp [qOneCDF_def]

theorem qOneCDF_eq_sub_rpow {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) {x : ℝ}
    (hx : x ≤ (q.toReal - 1)⁻¹) :
    qOneCDF q x = 1 - (1 - (q.toReal - 1) * x) ^ (q.toReal / (q.toReal - 1)) := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hnn : 0 ≤ 1 - (q.toReal - 1) * x := by
    have := mul_le_mul_of_nonneg_left hx hc.le
    rw [mul_inv_cancel₀ hc.ne'] at this
    linarith
  rw [qOneCDF_def, max_eq_left hnn]

theorem qOneCDF_eq_one_of_le {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) {x : ℝ}
    (hx : (q.toReal - 1)⁻¹ ≤ x) : qOneCDF q x = 1 := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hnp : 1 - (q.toReal - 1) * x ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hx hc.le
    rw [mul_inv_cancel₀ hc.ne'] at this
    linarith
  have hexp : q.toReal / (q.toReal - 1) ≠ 0 := (div_pos (by linarith) hc).ne'
  rw [qOneCDF_def, max_eq_right hnp, Real.zero_rpow hexp, sub_zero]

theorem qOneCDF_lt_one {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) {x : ℝ}
    (hx : x < (q.toReal - 1)⁻¹) : qOneCDF q x < 1 := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hpos : 0 < 1 - (q.toReal - 1) * x := by
    have := mul_lt_mul_of_pos_left hx hc
    rw [mul_inv_cancel₀ hc.ne'] at this
    linarith
  rw [qOneCDF_eq_sub_rpow hq1 hq hx.le]
  linarith [Real.rpow_pos_of_pos hpos (q.toReal / (q.toReal - 1))]

theorem qOneCDF_comp_limitOrderCurve {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤)
    {u : ℝ} (hu0 : 0 ≤ u) :
    qOneCDF q (limitOrderCurve q u) = 1 - u := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  rw [limitOrderCurve_of_ne_top hq]
  have hinner : 1 - (q.toReal - 1) * ((q.toReal - 1)⁻¹ * (1 - u ^ (1 - invExp q))) =
      u ^ (1 - invExp q) := by
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    ring
  have hexp : 1 - invExp q = (q.toReal - 1) / q.toReal := by
    rw [invExp_eq_inv_toReal]
    field_simp [(by linarith : q.toReal ≠ 0)]
  have hexp_mul : (q.toReal - 1) / q.toReal * (q.toReal / (q.toReal - 1)) = 1 := by
    field_simp [(by linarith : q.toReal ≠ 0), hc.ne']
  have hnn : 0 ≤ u ^ (1 - invExp q) := Real.rpow_nonneg hu0 _
  rw [qOneCDF_def, hinner, max_eq_left hnn, ← Real.rpow_mul hu0, hexp, hexp_mul, Real.rpow_one]

theorem limitOrderCurve_one_sub_qOneCDF {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤)
    {x : ℝ} (hxr : x ≤ (q.toReal - 1)⁻¹) :
    limitOrderCurve q (1 - qOneCDF q x) = x := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hnn : 0 ≤ 1 - (q.toReal - 1) * x := by
    have := mul_le_mul_of_nonneg_left hxr hc.le
    rw [mul_inv_cancel₀ hc.ne'] at this
    linarith
  have hexp : 1 - invExp q = (q.toReal - 1) / q.toReal := by
    rw [invExp_eq_inv_toReal]
    field_simp [(by linarith : q.toReal ≠ 0)]
  have hexp_mul : q.toReal / (q.toReal - 1) * ((q.toReal - 1) / q.toReal) = 1 := by
    field_simp [(by linarith : q.toReal ≠ 0), hc.ne']
  rw [qOneCDF_eq_sub_rpow hq1 hq hxr, sub_sub_cancel, limitOrderCurve_of_ne_top hq,
    ← Real.rpow_mul hnn, hexp, hexp_mul, Real.rpow_one]
  field_simp [hc.ne']
  ring

private lemma hasDerivAt_max_zero_rpow {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ α) (α * (max t 0) ^ (α - 1)) t := by
  have hα0 : α ≠ 0 := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hcont_f : Continuous (fun s : ℝ ↦ (max s 0) ^ α) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
  have hcont_g : Continuous (fun s : ℝ ↦ α * (max s 0) ^ (α - 1)) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα1.le)
  have hne : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt (fun u : ℝ ↦ (max u 0) ^ α) (α * (max s 0) ^ (α - 1)) s := fun s hs ↦ by
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have hev : (fun u : ℝ ↦ (max u 0) ^ α) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs_neg] with u hu
        rw [max_eq_right hu.le, Real.zero_rpow hα0]
      rw [max_eq_right hs_neg.le, Real.zero_rpow hα1.ne', mul_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun u : ℝ ↦ (max u 0) ^ α) =ᶠ[𝓝 s] fun u ↦ u ^ α := by
        filter_upwards [Ioi_mem_nhds hs_pos] with u hu
        rw [max_eq_left hu.le]
      rw [max_eq_left hs_pos.le]
      exact (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).congr_of_eventuallyEq hev
  rcases eq_or_ne t 0 with rfl | ht
  · exact hasDerivAt_of_hasDerivAt_of_ne hne hcont_f.continuousAt hcont_g.continuousAt
  · exact hne t ht

theorem hasDerivAt_qOneCDF {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) (x : ℝ) :
    HasDerivAt (qOneCDF q)
      (if x ≤ (q.toReal - 1)⁻¹ then q.toReal * (1 - (q.toReal - 1) * x) ^ (q.toReal - 1)⁻¹
      else 0) x := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hα : 1 < q.toReal / (q.toReal - 1) := (one_lt_div hc).mpr (by linarith)
  have hα1 : q.toReal / (q.toReal - 1) - 1 = (q.toReal - 1)⁻¹ := by
    field_simp [hc.ne']; ring
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (q.toReal - 1) * t) (-(q.toReal - 1)) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul (q.toReal - 1))
    refine h1.congr_deriv ?_
    ring
  have hcomp := (hasDerivAt_max_zero_rpow hα (1 - (q.toReal - 1) * x)).comp x hlin
  have hsub := (hasDerivAt_const x (1 : ℝ)).sub hcomp
  refine hsub.congr_deriv ?_
  rw [zero_sub, hα1]
  by_cases hx : x ≤ (q.toReal - 1)⁻¹
  · have hnn : 0 ≤ 1 - (q.toReal - 1) * x := by
      have := mul_le_mul_of_nonneg_left hx hc.le
      rw [mul_inv_cancel₀ hc.ne'] at this
      linarith
    rw [ite_eq_left hx, max_eq_left hnn]
    field_simp [hc.ne']
  · have hnp : 1 - (q.toReal - 1) * x ≤ 0 := by
      have := mul_lt_mul_of_pos_left (not_le.mp hx) hc
      rw [mul_inv_cancel₀ hc.ne'] at this
      linarith
    rw [ite_eq_right hx, max_eq_right hnp, Real.zero_rpow (inv_pos.mpr hc).ne']
    ring

theorem hasDerivAt_qOneCDF_of_nonneg {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) {x : ℝ}
    (hx : 0 ≤ x) :
    HasDerivAt (qOneCDF q) (2 * limitingDensity q x) x := by
  refine (hasDerivAt_qOneCDF hq1 hq x).congr_deriv ?_
  rw [limitingDensity_def, ite_eq_right hq, abs_of_nonneg hx]
  split_ifs
  · ring
  · ring

theorem limitingDensity_eq_half_deriv_qOneCDF {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) (x : ℝ) :
    limitingDensity q x = (1 / 2 : ℝ) * deriv (qOneCDF q) |x| := by
  rw [(hasDerivAt_qOneCDF_of_nonneg hq1 hq (abs_nonneg x)).deriv, limitingDensity_def,
    ite_eq_right hq, limitingDensity_def, ite_eq_right hq, abs_abs]
  ring

theorem hasDerivAt_deriv_qOneCDF {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (q.toReal - 1)⁻¹) :
    HasDerivAt (deriv (qOneCDF q))
      (-deriv (qOneCDF q) x * (1 - qOneCDF q x) ^ (1 / q.toReal - 1)) x := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hpos : 0 < 1 - (q.toReal - 1) * x := by
    have := mul_lt_mul_of_pos_left hx.2 hc
    rw [mul_inv_cancel₀ hc.ne'] at this
    linarith
  have hev : deriv (qOneCDF q) =ᶠ[𝓝 x]
      fun t : ℝ ↦ q.toReal * (1 - (q.toReal - 1) * t) ^ (q.toReal - 1)⁻¹ := by
    filter_upwards [Iio_mem_nhds hx.2] with t ht
    rw [(hasDerivAt_qOneCDF hq1 hq t).deriv, ite_eq_left ht.le]
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - (q.toReal - 1) * t) (-(q.toReal - 1)) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul (q.toReal - 1))
    refine h1.congr_deriv ?_
    ring
  have hpow := (Real.hasDerivAt_rpow_const (p := (q.toReal - 1)⁻¹) (Or.inl hpos.ne')).comp x hlin
  have hmul := hpow.const_mul q.toReal
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hasDerivAt_qOneCDF hq1 hq x).deriv, ite_eq_left hx.2.le,
    qOneCDF_eq_sub_rpow hq1 hq hx.2.le, sub_sub_cancel, ← Real.rpow_mul hpos.le]
  have hexp : q.toReal / (q.toReal - 1) * (1 / q.toReal - 1) = -1 := by
    field_simp [(by linarith : q.toReal ≠ 0), hc.ne']
    ring
  rw [hexp, Real.rpow_sub_one hpos.ne', Real.rpow_neg_one]
  field_simp [hc.ne']

theorem tendsto_deriv_qOneCDF_nhdsLT {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) :
    Filter.Tendsto (deriv (qOneCDF q)) (𝓝[<] (q.toReal - 1)⁻¹) (𝓝 0) := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hcont : Continuous (fun t : ℝ ↦
      q.toReal * (max (1 - (q.toReal - 1) * t) 0) ^ (q.toReal - 1)⁻¹) :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).max
      continuous_const |>.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hc).le)
  have hev : deriv (qOneCDF q) =ᶠ[𝓝[<] (q.toReal - 1)⁻¹]
      fun t : ℝ ↦ q.toReal * (max (1 - (q.toReal - 1) * t) 0) ^ (q.toReal - 1)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < (q.toReal - 1)⁻¹)
    rw [(hasDerivAt_qOneCDF hq1 hq t).deriv, ite_eq_left ht.le]
    have hnn : 0 ≤ 1 - (q.toReal - 1) * t := by
      have := mul_le_mul_of_nonneg_left ht.le hc.le
      rw [mul_inv_cancel₀ hc.ne'] at this
      linarith
    rw [max_eq_left hnn]
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ q.toReal * (max (1 - (q.toReal - 1) * t) 0) ^ (q.toReal - 1)⁻¹)
      (𝓝[<] (q.toReal - 1)⁻¹) (𝓝 0) := by
    have h0 :
        q.toReal * (max (1 - (q.toReal - 1) * (q.toReal - 1)⁻¹) 0) ^ (q.toReal - 1)⁻¹ = 0 := by
      rw [mul_inv_cancel₀ hc.ne', sub_self, max_self, Real.zero_rpow (inv_pos.mpr hc).ne',
        mul_zero]
    have htend := (hcont.continuousAt (x := (q.toReal - 1)⁻¹)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (q.toReal - 1)⁻¹))
    rwa [h0] at htend
  exact hlim.congr' hev.symm

/-- **Remark (case $p = 1$, $1 < q < \infty$)**: `qOneCDF q` solves the critical boundary-value
ODE of `LorentzEmpiricalConvergenceConjecture` on $(0, (q - 1)^{-1})$ with
$G'(x) = 2 \cdot \mathrm{limitingDensity}\ q\ x$ for $x \ge 0$ and
$r_{1,q} = (q - 1)^{-1} < \infty$. -/
theorem qOneCDF_satisfies_lorentzODE {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) :
    IsLorentzODEBoundarySol 1 q (ENNReal.ofReal (q.toReal - 1)⁻¹) (qOneCDF q) := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hq1
  have hc : 0 < q.toReal - 1 := sub_pos.mpr hq_real
  have hr_pos : 0 < (q.toReal - 1)⁻¹ := inv_pos.mpr hc
  let r : ℝ≥0∞ := ENNReal.ofReal (q.toReal - 1)⁻¹
  have hr_ne : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_toReal : r.toReal = (q.toReal - 1)⁻¹ := ENNReal.toReal_ofReal hr_pos.le
  have hfun : qOneCDF q = fun x ↦
      1 - (max (1 - (q.toReal - 1) * x) 0) ^ (q.toReal / (q.toReal - 1)) := rfl
  have hcont_G : Continuous (qOneCDF q) := by
    rw [hfun]
    exact continuous_const.sub ((continuous_const.sub (continuous_const.mul continuous_id)).max
      continuous_const |>.rpow_const fun _ ↦ Or.inr (div_pos (by linarith) hc).le)
  refine ⟨ENNReal.ofReal_pos.mpr hr_pos, qOneCDF_zero q, hcont_G.continuousOn, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hasDerivAt_qOneCDF_of_nonneg hq1 hq hx).differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_qOneCDF_of_nonneg hq1 hq le_rfl).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)),
      limitingDensity_def, ite_eq_right hq, abs_zero, mul_zero, ite_eq_left hr_pos.le]
    norm_num
    linarith
  · intro x hx
    rw [(hasDerivAt_qOneCDF_of_nonneg hq1 hq hx).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 x hx)]
    exact mul_nonneg zero_le_two (limitingDensity_nonneg hq1 x)
  · intro x hx
    rw [lorentzODEInterval_of_ne_top hr_ne, hr_toReal] at hx
    exact qOneCDF_lt_one hq1 hq hx.2
  · intro _ x hx
    rw [hr_toReal] at hx
    exact qOneCDF_eq_one_of_le hq1 hq hx
  · rw [lorentzODEUpperFilter_of_ne_top hr_ne, hr_toReal]
    have h1 : qOneCDF q (q.toReal - 1)⁻¹ = 1 := qOneCDF_eq_one_of_le hq1 hq le_rfl
    have htend := (hcont_G.continuousAt (x := (q.toReal - 1)⁻¹)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (q.toReal - 1)⁻¹))
    rwa [h1] at htend
  · intro x hx
    rw [lorentzODEInterval_of_ne_top hr_ne, hr_toReal] at hx
    exact (hasDerivAt_deriv_qOneCDF hq1 hq hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [lorentzODEInterval_of_ne_top hr_ne, hr_toReal] at hx
    simpa using (hasDerivAt_deriv_qOneCDF hq1 hq hx).deriv
  · rw [lorentzODEUpperFilter_of_ne_top hr_ne, hr_toReal]
    exact tendsto_deriv_qOneCDF_nhdsLT hq1 hq

/-- The `p`-Gaussian measure equals `volume.withDensity` of `(1 / 2) * G'(|x|)` for
`G = pGaussianCDF p`. -/
theorem pGaussianMeasure_eq_withDensity_half_deriv {p : ℝ} (hp : 0 < p) :
    pGaussianMeasure p =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * derivWithin (pGaussianCDF p) (Set.Ici 0) |x|)) := by
  rw [pGaussianMeasure_eq_withDensity hp]
  congr 1
  ext x
  rw [(hasDerivAt_pGaussianCDF hp |x|).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 |x| (abs_nonneg x)),
    deriv_pGaussianCDF hp |x| |>.symm, ← pGaussianDensity_eq_half_deriv_pGaussianCDF hp x]

/-- For $1 < q < \infty$, the limiting measure $\nu_{q,1}$ equals `volume.withDensity` of
`(1 / 2) * G'(|x|)` for `G = qOneCDF q`. -/
theorem limitingMeasure_eq_withDensity_half_deriv {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ⊤) :
    limitingMeasure q =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * derivWithin (qOneCDF q) (Set.Ici 0) |x|)) := by
  rw [limitingMeasure_def]
  congr 1
  ext x
  rw [(hasDerivAt_qOneCDF_of_nonneg hq1 hq (abs_nonneg x)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 |x| (abs_nonneg x)),
    (hasDerivAt_qOneCDF_of_nonneg hq1 hq (abs_nonneg x)).deriv.symm,
    ← limitingDensity_eq_half_deriv_qOneCDF hq1 hq x]

end Papers.arxiv_2303_04728
