module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v3), https://arxiv.org/abs/2310.05351v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2310_05351.Setup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Asymptotic Convergence of Spherical UFM Cross-Entropy to HardMax (`arXiv:2310.05351v3`)

This module formalizes the zero-temperature (`τ → 0⁺`) convergence of global minimizers of the
spherical Unconstrained Features Model (UFM) Cross-Entropy loss to global minimizers of the
HardMax margin objective (`arXiv:2310.05351v3`, Section 3.1, Appendix A, and Appendix C.1):

1. **LogSumExp approximation (`logSumExp_bounds`, `tendsto_mul_logSumExp`)**:
   two-sided bounds
   `max_i x_i ≤ τ * Finset.univ.logSumExp (fun i ↦ x i / τ) ≤ max_i x_i + τ * log n`
   and convergence to `max_i x_i` as `τ → 0⁺`.
2. **Rescaled objective and negative-correlation domain (`l0Loss`, `whMinus`)**:
   equivalence between `whMinus d K n` and `hardMaxLoss W H ≤ 0`, and monotonicity equivalence
   between `IsCEMinimizer τ W H` and global minimization of `l0Loss · · τ` for `τ > 0`.
3. **Uniform convergence on `whMinus` (`l0Loss_sub_hardMaxLoss_bounds`,
   `tendstoUniformlyOn_l0Loss_whMinus`)**: quantitative `O(τ log(n K (K - 1)))` uniform error
   bound and uniform convergence of `l0Loss · · τ` to `hardMaxLoss` on `whMinus d K n` as `τ → 0⁺`.
4. **Optimality of negative correlation (`exists_tau_zero_ceMinimizer_mem_whMinus`)**:
   existence of a temperature threshold `τ₀ > 0` such that for all `0 < τ < τ₀`, every global
   Cross-Entropy minimizer belongs to `whMinus d K n` (covering both `d = 1` and `2 ≤ d`).
5. **Convergence to HardMax (`ceMinimizerOuterLimit`, `nonempty_ceMinimizerOuterLimit`,
   `clusterPt_ceMinimizer_isHardMaxMinimizer`, `ceMinimizerOuterLimit_subset_hardMaxMinimizer`,
   `limsup_ceMinimizer_subset_hardMaxMinimizer`)**: nonemptiness of the Painlevé–Kuratowski
   outer limit as `τ → 0⁺` and proof that every cluster point and outer limit point of global
   Cross-Entropy minimizers is a global minimizer of `hardMaxLoss`.

## Main declarations

* `Papers.arxiv_2310_05351.logSumExp_bounds`,
  `Papers.arxiv_2310_05351.tendsto_mul_logSumExp`.
* `Papers.arxiv_2310_05351.l0Loss`, `Papers.arxiv_2310_05351.whMinus`,
  `Papers.arxiv_2310_05351.mem_whMinus_iff_hardMaxLoss_nonpos`,
  `Papers.arxiv_2310_05351.isCEMinimizer_iff_l0Loss`.
* `Papers.arxiv_2310_05351.l0Loss_sub_hardMaxLoss_bounds`,
  `Papers.arxiv_2310_05351.tendstoUniformlyOn_l0Loss_whMinus`.
* `Papers.arxiv_2310_05351.exists_tau_zero_ceMinimizer_mem_whMinus`.
* `Papers.arxiv_2310_05351.ceMinimizerOuterLimit`,
  `Papers.arxiv_2310_05351.nonempty_ceMinimizerOuterLimit`,
  `Papers.arxiv_2310_05351.clusterPt_ceMinimizer_isHardMaxMinimizer`,
  `Papers.arxiv_2310_05351.ceMinimizerOuterLimit_subset_hardMaxMinimizer`,
  `Papers.arxiv_2310_05351.limsup_ceMinimizer_subset_hardMaxMinimizer`.

## Source correspondence

* Appendix A: `logSumExp_bounds`, `tendsto_mul_logSumExp`.
* Appendix C.1: `l0Loss`,
  `whMinus`, `l0Loss_sub_hardMaxLoss_bounds`, `tendstoUniformlyOn_l0Loss_whMinus`.
* Appendix C.1:
  `exists_tau_zero_ceMinimizer_mem_whMinus`.
* Section 3.1 & Appendix C.1:
  `ceMinimizerOuterLimit`, `nonempty_ceMinimizerOuterLimit`,
  `clusterPt_ceMinimizer_isHardMaxMinimizer`, `ceMinimizerOuterLimit_subset_hardMaxMinimizer`,
  `limsup_ceMinimizer_subset_hardMaxMinimizer`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_05351

/-! ### 1. LogSumExp Smooth Approximation of Maximum -/

private lemma sup'_div_eq_sup'_div {n : ℕ} (hs : (Finset.univ : Finset (Fin n)).Nonempty)
    (x : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Finset.univ.sup' hs (fun i : Fin n ↦ x i / τ) = (Finset.univ.sup' hs x) / τ := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun i hi ↦
      div_le_div_of_nonneg_right (Finset.le_sup' x hi) hτ.le
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs x
    rw [hmax]
    exact Finset.le_sup' (fun i : Fin n ↦ x i / τ) hi₀

/-- Two-sided sandwich inequality for temperature-scaled `Finset.logSumExp`:
`max_i x_i ≤ τ * Finset.univ.logSumExp (fun i ↦ x i / τ) ≤ max_i x_i + τ * log n`
for `1 ≤ n` and `0 < τ`. -/
theorem logSumExp_bounds {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let m := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
    m ≤ τ * Finset.univ.logSumExp (fun i : Fin n ↦ x i / τ) ∧
      τ * Finset.univ.logSumExp (fun i : Fin n ↦ x i / τ) ≤ m + τ * Real.log n := by
  intro m
  let hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup' hs (fun i : Fin n ↦ x i / τ) = m / τ :=
    sup'_div_eq_sup'_div hs x hτ
  have hlb_div : m / τ ≤ Finset.univ.logSumExp (fun i : Fin n ↦ x i / τ) := by
    rw [← hsup]
    exact Finset.sup'_le_logSumExp hs (fun i : Fin n ↦ x i / τ)
  have hub_div : Finset.univ.logSumExp (fun i : Fin n ↦ x i / τ) ≤ m / τ + Real.log n := by
    have h := Finset.logSumExp_le_sup'_add_log_card hs (fun i : Fin n ↦ x i / τ)
    simpa [hsup, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hlb_div hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at h
  · have h := mul_le_mul_of_nonneg_left hub_div hτ.le
    rwa [mul_add, mul_div_cancel₀ _ hτ.ne'] at h

/-- As `τ → 0⁺`, `τ * Finset.univ.logSumExp (fun i ↦ x i / τ)` converges to `max_i x_i`
when `1 ≤ n`. -/
theorem tendsto_mul_logSumExp {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    Tendsto (fun τ ↦ τ * Finset.univ.logSumExp (fun i : Fin n ↦ x i / τ)) (𝓝[>] 0)
      (𝓝 (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x)) := by
  let m := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun τ : ℝ ↦ m + τ * Real.log n) ?_ ?_ ?_
  · have hcont : Continuous (fun τ : ℝ ↦ m + τ * Real.log n) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa [m] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact (logSumExp_bounds hn x hτ).1
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact (logSumExp_bounds hn x hτ).2

/-! ### 2. Rescaled Objective and Negative-Correlation Domain -/

/-- Temperature-rescaled logarithmic Cross-Entropy objective
`L₀(W, H, τ) = τ * log (∑ k, ∑ i, ceSampleLoss W (H k i) k τ)`. -/
noncomputable def l0Loss {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) (τ : ℝ) : ℝ :=
  τ * Real.log (∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ)

/-- Definitional unfolding of `l0Loss`. -/
theorem l0Loss_def {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) (τ : ℝ) :
    l0Loss W H τ = τ * Real.log (∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ) :=
  rfl

/-- Negative-correlation domain `WH⁻` of pairs `(W, H)` where every incorrect logit margin
`⟪w_{k'} - w_k, h_{k,i}⟫` (`k' ≠ k`) is nonpositive. -/
def whMinus (d K n : ℕ) : Set (OB d K × FeatureOB d K n) :=
  {p | ∀ (k : Fin K) (i : Fin n) (k' : Fin K), k' ≠ k →
    ⟪(p.1 k' : EuclideanSpace ℝ (Fin d)) - (p.1 k : EuclideanSpace ℝ (Fin d)),
      (p.2 k i : EuclideanSpace ℝ (Fin d))⟫ ≤ 0}

/-- Membership characterization for `whMinus`. -/
@[simp, grind =]
theorem mem_whMinus_iff {d K n : ℕ} {W : OB d K} {H : FeatureOB d K n} :
    (W, H) ∈ whMinus d K n ↔
      ∀ (k : Fin K) (i : Fin n) (k' : Fin K), k' ≠ k →
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (H k i : EuclideanSpace ℝ (Fin d))⟫ ≤ 0 :=
  Iff.rfl

/-- For `1 ≤ n` and `2 ≤ K`, `(W, H) ∈ whMinus d K n` if and only if `hardMaxLoss W H ≤ 0`. -/
theorem mem_whMinus_iff_hardMaxLoss_nonpos {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) :
    (W, H) ∈ whMinus d K n ↔ hardMaxLoss W H ≤ 0 :=
  (hardMaxLoss_le_iff hn hK W H).symm

private lemma sum_ceSampleLoss_pos {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) (τ : ℝ) :
    0 < ∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hi : 0 < ∑ i : Fin n, ceSampleLoss W (H k₀ i) k₀ τ :=
    lt_of_lt_of_le (ceSampleLoss_pos hK W (H k₀ i₀) k₀ τ)
      (Finset.single_le_sum (f := fun i ↦ ceSampleLoss W (H k₀ i) k₀ τ)
        (fun i _ ↦ (ceSampleLoss_pos hK W (H k₀ i) k₀ τ).le) (Finset.mem_univ i₀))
  exact lt_of_lt_of_le hi
    (Finset.single_le_sum (f := fun k ↦ ∑ i : Fin n, ceSampleLoss W (H k i) k τ)
      (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ (ceSampleLoss_pos hK W (H k i) k τ).le)
      (Finset.mem_univ k₀))

/-- For `1 ≤ n`, `2 ≤ K`, and `0 < τ`, minimizing `ufmCELoss · · τ` is equivalent to
minimizing `l0Loss · · τ`. -/
theorem isCEMinimizer_iff_l0Loss {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    {τ : ℝ} (hτ : 0 < τ) (W : OB d K) (H : FeatureOB d K n) :
    IsCEMinimizer τ W H ↔
      ∀ (W' : OB d K) (H' : FeatureOB d K n), l0Loss W H τ ≤ l0Loss W' H' τ := by
  have hnK : (0 : ℝ) < (n * K : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hn (by omega))
  simp only [isCEMinimizer_iff, ufmCELoss_def, l0Loss_def]
  refine forall₂_congr fun W' H' ↦ ?_
  have h1 : 0 < ∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ :=
    sum_ceSampleLoss_pos hn hK W H τ
  have h2 : 0 < ∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W' (H' k i) k τ :=
    sum_ceSampleLoss_pos hn hK W' H' τ
  rw [mul_le_mul_iff_of_pos_left (inv_pos.mpr hnK),
    ← Real.log_le_log_iff h1 h2,
    mul_le_mul_iff_of_pos_left hτ]

/-! ### 3. Uniform Convergence on the Negative-Correlation Domain -/

private lemma log_one_add_le_self {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

private lemma div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have heq : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by
    field_simp [hpos.ne']
    ring
  linarith

private lemma l0Loss_eq_zero_of_degenerate {d K n : ℕ} (hdeg : n = 0 ∨ K < 2)
    (W : OB d K) (H : FeatureOB d K n) (τ : ℝ) :
    l0Loss W H τ = 0 := by
  rw [l0Loss_def]
  rcases hdeg with rfl | hK
  · simp
  · rcases eq_or_ne K 0 with rfl | hK0
    · simp
    · have hK1 : K = 1 := by omega
      subst hK1
      have hce : ∀ i : Fin n, ceSampleLoss W (H 0 i) 0 τ = 0 := fun i ↦ by
        rw [ceSampleLoss_eq_log_one_add_sum_erase]
        have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := rfl
        rw [herase, Finset.sum_empty, add_zero, Real.log_one]
      simp [hce]

private lemma hardMaxLoss_eq_zero_of_degenerate {d K n : ℕ} (hdeg : n = 0 ∨ K < 2)
    (W : OB d K) (H : FeatureOB d K n) :
    hardMaxLoss W H = 0 := by
  rw [hardMaxLoss_def]
  rcases hdeg with rfl | hK
  · rw [Set.range_eq_empty, Real.sSup_empty]
  · rcases eq_or_ne K 0 with rfl | hK0
    · rw [Set.range_eq_empty, Real.sSup_empty]
    · have hK1 : K = 1 := by omega
      subst hK1
      have hsample : ∀ p : Fin 1 × Fin n, sampleHardMax W (H p.1 p.2) p.1 = 0 := fun p ↦ by
        have hk0 : p.1 = 0 := Subsingleton.elim _ _
        rw [sampleHardMax_def, hk0]
        have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := rfl
        rw [herase, Finset.coe_empty, Set.image_empty, Real.sSup_empty]
      simp_rw [hsample]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [Set.range_eq_empty, Real.sSup_empty]
      · have hne : Nonempty (Fin 1 × Fin n) := ⟨(0, ⟨0, Nat.pos_of_ne_zero hn0⟩)⟩
        simp

/-- Quantitative uniform convergence bounds for `l0Loss W H τ - hardMaxLoss W H` on
`whMinus d K n` when `1 ≤ n`, `2 ≤ K`, and `0 < τ`. -/
theorem l0Loss_sub_hardMaxLoss_bounds {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    {τ : ℝ} (hτ : 0 < τ) {W : OB d K} {H : FeatureOB d K n}
    (hWH : (W, H) ∈ whMinus d K n) :
    (hardMaxLoss W H - τ * Real.log K ≤ l0Loss W H τ ∧
      l0Loss W H τ ≤ hardMaxLoss W H + τ * Real.log ((n * K * (K - 1) : ℕ) : ℝ)) ∧
      |l0Loss W H τ - hardMaxLoss W H| ≤ τ * Real.log ((n * K * (K - 1) : ℕ) : ℝ) := by
  let α : Fin K → Fin n → Fin K → ℝ := fun k i k' ↦
    ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (H k i : EuclideanSpace ℝ (Fin d))⟫
  let S : Fin K → Fin n → ℝ := fun k i ↦
    ∑ k' ∈ Finset.univ.erase k, Real.exp (α k i k' / τ)
  let E : ℝ := ∑ k : Fin K, ∑ i : Fin n, S k i
  let L : ℝ := ∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ
  let M : ℝ := hardMaxLoss W H
  have hS_pos : ∀ k i, 0 < S k i := fun k i ↦ by
    obtain ⟨k', hk'⟩ := erase_fin_nonempty hK k
    exact lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum (f := fun j ↦ Real.exp (α k i j / τ))
        (fun _ _ ↦ (Real.exp_pos _).le) hk')
  have hS_le : ∀ k i, S k i ≤ ((K - 1 : ℕ) : ℝ) := fun k i ↦ by
    calc S k i ≤ ∑ _ ∈ Finset.univ.erase k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k' hk' ↦ ?_
          have hα : α k i k' ≤ 0 := hWH k i k' (Finset.mem_erase.1 hk').1
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hα hτ.le)
      _ = ((K - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1S_le_K : ∀ k i, 1 + S k i ≤ (K : ℝ) := fun k i ↦ by
    have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ K))
    linarith [hS_le k i]
  have hS_div_le : ∀ k i, S k i / (K : ℝ) ≤ ceSampleLoss W (H k i) k τ := fun k i ↦ by
    rw [ceSampleLoss_eq_log_one_add_sum_erase]
    change S k i / (K : ℝ) ≤ Real.log (1 + S k i)
    have h1 : S k i / (K : ℝ) ≤ S k i / (1 + S k i) :=
      div_le_div_of_nonneg_left (hS_pos k i).le (by linarith [hS_pos k i]) (h1S_le_K k i)
    exact h1.trans (div_one_add_le_log_one_add (by linarith [hS_pos k i]))
  have hce_le_S : ∀ k i, ceSampleLoss W (H k i) k τ ≤ S k i := fun k i ↦ by
    rw [ceSampleLoss_eq_log_one_add_sum_erase]
    exact log_one_add_le_self (by linarith [hS_pos k i])
  have hE_div_le_L : E / (K : ℝ) ≤ L := by
    calc E / (K : ℝ) = ∑ k : Fin K, ∑ i : Fin n, S k i / (K : ℝ) := by
          simp only [E, Finset.sum_div]
      _ ≤ L := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hS_div_le k i
  have hL_le_E : L ≤ E :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hce_le_S k i
  have hexp_le_E : Real.exp (M / τ) ≤ E := by
    obtain ⟨k₀, i₀, k₀', hk₀', hM⟩ := exists_eq_hardMaxLoss hn hK W H
    have hM_eq : M = α k₀ i₀ k₀' := hM
    have hk₀'_mem : k₀' ∈ Finset.univ.erase k₀ := Finset.mem_erase.2 ⟨hk₀', Finset.mem_univ k₀'⟩
    have h1 : Real.exp (M / τ) ≤ S k₀ i₀ := by
      change Real.exp (M / τ) ≤ ∑ j ∈ Finset.univ.erase k₀, Real.exp (α k₀ i₀ j / τ)
      rw [hM_eq]
      exact Finset.single_le_sum (f := fun j ↦ Real.exp (α k₀ i₀ j / τ))
        (fun _ _ ↦ (Real.exp_pos _).le) hk₀'_mem
    have h2 : S k₀ i₀ ≤ ∑ i : Fin n, S k₀ i :=
      Finset.single_le_sum (f := fun i ↦ S k₀ i) (fun i _ ↦ (hS_pos k₀ i).le) (Finset.mem_univ i₀)
    have h3 : ∑ i : Fin n, S k₀ i ≤ E :=
      Finset.single_le_sum (f := fun k ↦ ∑ i : Fin n, S k i)
        (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ (hS_pos k i).le) (Finset.mem_univ k₀)
    exact h1.trans (h2.trans h3)
  have hE_le : E ≤ ((n * K * (K - 1) : ℕ) : ℝ) * Real.exp (M / τ) := by
    have hS_ub : ∀ k i, S k i ≤ ((K - 1 : ℕ) : ℝ) * Real.exp (M / τ) := fun k i ↦ by
      calc S k i ≤ ∑ _ ∈ Finset.univ.erase k, Real.exp (M / τ) := by
            refine Finset.sum_le_sum fun k' hk' ↦ Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right ?_ hτ.le)
            exact (hardMaxLoss_le_iff hn hK W H).1 le_rfl k i k' (Finset.mem_erase.1 hk').1
        _ = ((K - 1 : ℕ) : ℝ) * Real.exp (M / τ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc E ≤ ∑ _ : Fin K, ∑ _ : Fin n, ((K - 1 : ℕ) : ℝ) * Real.exp (M / τ) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hS_ub k i
      _ = ((n * K * (K - 1) : ℕ) : ℝ) * Real.exp (M / τ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := sum_ceSampleLoss_pos hn hK W H τ
  have hdiv_pos : 0 < Real.exp (M / τ) / (K : ℝ) := div_pos (Real.exp_pos _) hK_pos
  have hdiv_le_L : Real.exp (M / τ) / (K : ℝ) ≤ L :=
    (div_le_div_of_nonneg_right hexp_le_E hK_pos.le).trans hE_div_le_L
  have hlog_lb : M / τ - Real.log K ≤ Real.log L := by
    have h := Real.log_le_log hdiv_pos hdiv_le_L
    rwa [Real.log_div (Real.exp_pos _).ne' hK_pos.ne', Real.log_exp] at h
  have hlb : M - τ * Real.log K ≤ τ * Real.log L := by
    have h := mul_le_mul_of_nonneg_left hlog_lb hτ.le
    rwa [mul_sub, mul_div_cancel₀ _ hτ.ne'] at h
  have hN_ne : ((n * K * (K - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  have hlog_ub : Real.log L ≤ Real.log ((n * K * (K - 1) : ℕ) : ℝ) + M / τ := by
    have h := Real.log_le_log hL_pos (hL_le_E.trans hE_le)
    rwa [Real.log_mul hN_ne (Real.exp_pos _).ne', Real.log_exp] at h
  have hub : τ * Real.log L ≤ M + τ * Real.log ((n * K * (K - 1) : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_ub hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne', add_comm] at h
    exact h
  have hK_le_N : (K : ℝ) ≤ ((n * K * (K - 1) : ℕ) : ℝ) := by
    have hnat : K ≤ n * K * (K - 1) := by
      calc K = 1 * K * 1 := by ring
        _ ≤ n * K * (K - 1) := Nat.mul_le_mul (Nat.mul_le_mul hn le_rfl) (by omega)
    exact_mod_cast hnat
  have hlogK_le : Real.log K ≤ Real.log ((n * K * (K - 1) : ℕ) : ℝ) :=
    Real.log_le_log hK_pos hK_le_N
  have habs : |τ * Real.log L - M| ≤ τ * Real.log ((n * K * (K - 1) : ℕ) : ℝ) := by
    rw [abs_le]
    have hmulK : τ * Real.log K ≤ τ * Real.log ((n * K * (K - 1) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogK_le hτ.le
    constructor <;> linarith
  exact ⟨⟨hlb, hub⟩, habs⟩

/-- Uniform convergence of `l0Loss · · τ` to `hardMaxLoss` on `whMinus d K n` as `τ → 0⁺`. -/
theorem tendstoUniformlyOn_l0Loss_whMinus {d K n : ℕ} :
    TendstoUniformlyOn (fun τ (p : OB d K × FeatureOB d K n) ↦ l0Loss p.1 p.2 τ)
      (fun p ↦ hardMaxLoss p.1 p.2) (𝓝[>] 0) (whMinus d K n) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hdeg : n = 0 ∨ K < 2
  · filter_upwards with τ p _
    rw [l0Loss_eq_zero_of_degenerate hdeg, hardMaxLoss_eq_zero_of_degenerate hdeg, dist_self]
    exact hε
  · push Not at hdeg
    rcases hdeg with ⟨hn0, hK⟩
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let C : ℝ := Real.log ((n * K * (K - 1) : ℕ) : ℝ)
    have hN2 : 2 ≤ n * K * (K - 1) := by
      calc 2 = 1 * 2 * 1 := by ring
        _ ≤ n * K * (K - 1) := Nat.mul_le_mul (Nat.mul_le_mul hn hK) (by omega)
    have hC_pos : 0 < C := by
      have h2_le : (2 : ℝ) ≤ ((n * K * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hN2
      exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos h2_le)
    have hδ_pos : 0 < ε / C := div_pos hε hC_pos
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with τ hτ p hp
    rw [Real.dist_eq, abs_sub_comm]
    have hbound := (l0Loss_sub_hardMaxLoss_bounds hn hK hτ.1 hp).2
    have hmul : τ * C < ε := (lt_div_iff₀ hC_pos).1 hτ.2
    exact lt_of_le_of_lt hbound hmul

/-! ### 4. Optimality of Negative Correlation for Small Temperature -/

private lemma sum_ceSampleLoss_selfDual_le {d K : ℕ} (n : ℕ) (W₀ : OB d K)
    {M : ℝ} (hM : ∀ k k' : Fin K, k' ≠ k →
      ⟪(W₀ k' : EuclideanSpace ℝ (Fin d)), (W₀ k : EuclideanSpace ℝ (Fin d))⟫ ≤ M)
    {τ : ℝ} (hτ : 0 < τ) :
    ∑ k : Fin K, ∑ _i : Fin n, ceSampleLoss W₀ (W₀ k) k τ ≤
      ((n * K * (K - 1) : ℕ) : ℝ) * Real.exp ((M - 1) / τ) := by
  have hterm : ∀ k : Fin K,
      ceSampleLoss W₀ (W₀ k) k τ ≤ ((K - 1 : ℕ) : ℝ) * Real.exp ((M - 1) / τ) := fun k ↦ by
    rw [ceSampleLoss_eq_log_one_add_sum_erase]
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        Real.exp (⟪(W₀ j : EuclideanSpace ℝ (Fin d)) - (W₀ k : EuclideanSpace ℝ (Fin d)),
          (W₀ k : EuclideanSpace ℝ (Fin d))⟫ / τ) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hlog := log_one_add_le_self (x := ∑ j ∈ Finset.univ.erase k,
      Real.exp (⟪(W₀ j : EuclideanSpace ℝ (Fin d)) - (W₀ k : EuclideanSpace ℝ (Fin d)),
        (W₀ k : EuclideanSpace ℝ (Fin d))⟫ / τ)) (by linarith)
    have hsum_le : ∑ j ∈ Finset.univ.erase k,
        Real.exp (⟪(W₀ j : EuclideanSpace ℝ (Fin d)) - (W₀ k : EuclideanSpace ℝ (Fin d)),
          (W₀ k : EuclideanSpace ℝ (Fin d))⟫ / τ) ≤
        ((K - 1 : ℕ) : ℝ) * Real.exp ((M - 1) / τ) := by
      calc ∑ j ∈ Finset.univ.erase k,
            Real.exp (⟪(W₀ j : EuclideanSpace ℝ (Fin d)) - (W₀ k : EuclideanSpace ℝ (Fin d)),
              (W₀ k : EuclideanSpace ℝ (Fin d))⟫ / τ)
          ≤ ∑ _ ∈ Finset.univ.erase k, Real.exp ((M - 1) / τ) := by
            refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right ?_ hτ.le)
            rw [inner_sub_left, ob_inner_self_eq_one]
            linarith [hM k j (Finset.mem_erase.1 hj).1]
        _ = ((K - 1 : ℕ) : ℝ) * Real.exp ((M - 1) / τ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hlog.trans hsum_le
  calc ∑ k : Fin K, ∑ _ : Fin n, ceSampleLoss W₀ (W₀ k) k τ
      ≤ ∑ _ : Fin K, ∑ _ : Fin n, ((K - 1 : ℕ) : ℝ) * Real.exp ((M - 1) / τ) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun _ _ ↦ hterm k
    _ = ((n * K * (K - 1) : ℕ) : ℝ) * Real.exp ((M - 1) / τ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma sum_ceSampleLoss_notMem_whMinus_ge {d K n : ℕ} (hK : 2 ≤ K)
    {W' : OB d K} {H' : FeatureOB d K n} (hnot : (W', H') ∉ whMinus d K n)
    {τ : ℝ} (_hτ : 0 < τ) :
    ∃ (k : Fin K) (i : Fin n) (k' : Fin K), k' ≠ k ∧
      0 < ⟪(W' k' : EuclideanSpace ℝ (Fin d)) - (W' k : EuclideanSpace ℝ (Fin d)),
        (H' k i : EuclideanSpace ℝ (Fin d))⟫ ∧
      Real.log (1 + Real.exp
        (⟪(W' k' : EuclideanSpace ℝ (Fin d)) - (W' k : EuclideanSpace ℝ (Fin d)),
          (H' k i : EuclideanSpace ℝ (Fin d))⟫ / τ)) ≤
        ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ := by
  rw [mem_whMinus_iff] at hnot
  push Not at hnot
  obtain ⟨k, i, k', hk', hpos⟩ := hnot
  refine ⟨k, i, k', hk', hpos, ?_⟩
  have hk'_mem : k' ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩
  have hterm : Real.log (1 + Real.exp
      (⟪(W' k' : EuclideanSpace ℝ (Fin d)) - (W' k : EuclideanSpace ℝ (Fin d)),
        (H' k i : EuclideanSpace ℝ (Fin d))⟫ / τ)) ≤
      ceSampleLoss W' (H' k i) k τ := by
    rw [ceSampleLoss_eq_log_one_add_sum_erase]
    refine Real.log_le_log (by positivity) ?_
    gcongr
    exact Finset.single_le_sum
      (f := fun j ↦ Real.exp
        (⟪(W' j : EuclideanSpace ℝ (Fin d)) - (W' k : EuclideanSpace ℝ (Fin d)),
          (H' k i : EuclideanSpace ℝ (Fin d))⟫ / τ))
      (fun _ _ ↦ (Real.exp_pos _).le) hk'_mem
  have hrow : ceSampleLoss W' (H' k i) k τ ≤ ∑ i₁ : Fin n, ceSampleLoss W' (H' k i₁) k τ :=
    Finset.single_le_sum (f := fun i₁ ↦ ceSampleLoss W' (H' k i₁) k τ)
      (fun i₁ _ ↦ (ceSampleLoss_pos hK W' (H' k i₁) k τ).le) (Finset.mem_univ i)
  have htotal : ∑ i₁ : Fin n, ceSampleLoss W' (H' k i₁) k τ ≤
      ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ :=
    Finset.single_le_sum (f := fun k₁ ↦ ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ)
      (fun k₁ _ ↦ Finset.sum_nonneg fun i₁ _ ↦ (ceSampleLoss_pos hK W' (H' k₁ i₁) k₁ τ).le)
      (Finset.mem_univ k)
  exact hterm.trans (hrow.trans htotal)

private lemma exists_circle_ob_strict_margin {d K : ℕ} (hd2 : 2 ≤ d) (hK : 2 ≤ K) :
    ∃ (W₀ : OB d K) (M : ℝ), M < 1 ∧
      ∀ k k' : Fin K, k' ≠ k →
        ⟪(W₀ k' : EuclideanSpace ℝ (Fin d)), (W₀ k : EuclideanSpace ℝ (Fin d))⟫ ≤ M := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, hd2⟩ 1
  have he₀₀ : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply]
  have he₁₀ : ⟪e₁, e₀⟫ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply]
  have hinner_comb : ∀ a b c e : ℝ, ⟪a • e₀ + b • e₁, c • e₀ + e • e₁⟫ = a * c + b * e := by
    intro a b c e
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₀₀, he₁₁, he₀₁, he₁₀]
    ring
  let θ : Fin K → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (K : ℝ)
  let W₀ : OB d K := fun k ↦
    ⟨Real.cos (θ k) • e₀ + Real.sin (θ k) • e₁, by
      rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        hinner_comb]
      have hcs : Real.cos (θ k) * Real.cos (θ k) + Real.sin (θ k) * Real.sin (θ k) = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq (θ k)
      rw [hcs, Real.sqrt_one]⟩
  let P : Finset (Fin K × Fin K) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hP : P.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, hK⟩), by simp [P]⟩
  let M : ℝ := P.sup' hP
    (fun p ↦ ⟪(W₀ p.2 : EuclideanSpace ℝ (Fin d)), (W₀ p.1 : EuclideanSpace ℝ (Fin d))⟫)
  obtain ⟨⟨k₁, k₂⟩, hk₁₂_mem, hM_eq⟩ := Finset.exists_mem_eq_sup' hP
    (fun p ↦ ⟪(W₀ p.2 : EuclideanSpace ℝ (Fin d)), (W₀ p.1 : EuclideanSpace ℝ (Fin d))⟫)
  have hk₁₂ : k₁ ≠ k₂ := (Finset.mem_filter.1 hk₁₂_mem).2
  have hM_cos : M = Real.cos (θ k₂ - θ k₁) := by
    have hM1 : M = ⟪(W₀ k₂ : EuclideanSpace ℝ (Fin d)), (W₀ k₁ : EuclideanSpace ℝ (Fin d))⟫ :=
      hM_eq
    rw [hM1]
    change ⟪Real.cos (θ k₂) • e₀ + Real.sin (θ k₂) • e₁,
      Real.cos (θ k₁) • e₀ + Real.sin (θ k₁) • e₁⟫ = Real.cos (θ k₂ - θ k₁)
    rw [hinner_comb, Real.cos_sub]
  have hM_lt : M < 1 := by
    rw [hM_cos]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos1 ↦ ?_
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (θ k₂ - θ k₁)).1 hcos1
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hreal : ((m * (K : ℤ) : ℤ) : ℝ) = (((k₂ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) := by
      push_cast
      have hθ : θ k₂ - θ k₁ = (((k₂ : ℝ) - (k₁ : ℝ)) / (K : ℝ)) * (2 * Real.pi) := by
        simp only [θ]
        ring
      rw [hθ] at hm
      have hm' : (m : ℝ) = ((k₂ : ℝ) - (k₁ : ℝ)) / (K : ℝ) := mul_right_cancel₀ hpi_ne hm
      exact (eq_div_iff hK_ne).1 hm'
    have hint : m * (K : ℤ) = (k₂ : ℤ) - (k₁ : ℤ) := Int.cast_injective hreal
    have hk1_lt : (k₁ : ℤ) < K := Int.ofNat_lt.mpr k₁.2
    have hk2_lt : (k₂ : ℤ) < K := Int.ofNat_lt.mpr k₂.2
    have hk1_nn : (0 : ℤ) ≤ k₁ := Int.natCast_nonneg _
    have hk2_nn : (0 : ℤ) ≤ k₂ := Int.natCast_nonneg _
    have hne_int : (k₁ : ℤ) ≠ (k₂ : ℤ) := fun h ↦ hk₁₂ (Fin.ext (Int.ofNat.inj h))
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have : m * (K : ℤ) ≤ -1 * (K : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · omega
    · have : 1 * (K : ℤ) ≤ m * (K : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  refine ⟨W₀, M, hM_lt, fun k k' hk' ↦ ?_⟩
  exact Finset.le_sup'
    (f := fun p : Fin K × Fin K ↦
      ⟪(W₀ p.2 : EuclideanSpace ℝ (Fin d)), (W₀ p.1 : EuclideanSpace ℝ (Fin d))⟫)
    (Finset.mem_filter.2 ⟨Finset.mem_univ (k, k'), hk'.symm⟩)

/-- For all `1 ≤ d`, `2 ≤ K`, and `1 ≤ n`, there exists `τ₀ > 0` such that for every `τ` with
`0 < τ < τ₀`, every global Cross-Entropy minimizer lies in `whMinus d K n`. -/
theorem exists_tau_zero_ceMinimizer_mem_whMinus {d K n : ℕ}
    (hd : 1 ≤ d) (hK : 2 ≤ K) (hn : 1 ≤ n) :
    ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ ∧ τ < τ₀ →
      ∀ (W : OB d K) (H : FeatureOB d K n),
        IsCEMinimizer τ W H → (W, H) ∈ whMinus d K n := by
  have hnK_pos : (0 : ℝ) < (n * K : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hn (by omega))
  let N : ℝ := ((n * K * (K - 1) : ℕ) : ℝ)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨2 / (N + 1), by positivity, fun τ ⟨hτ_pos, hτ_lt⟩ W' H' hmin ↦ ?_⟩
    by_contra hnot
    obtain ⟨k, i, k', _, hpos, hge⟩ := sum_ceSampleLoss_notMem_whMinus_ge hK hnot hτ_pos
    have hinner_eq_two :
        ⟪(W' k' : EuclideanSpace ℝ (Fin 1)) - (W' k : EuclideanSpace ℝ (Fin 1)),
          (H' k i : EuclideanSpace ℝ (Fin 1))⟫ = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one] at hpos ⊢
      rcases fin_one_sphere_coord (W' k') with ha | ha <;>
        rcases fin_one_sphere_coord (W' k) with hb | hb <;>
        rcases fin_one_sphere_coord (H' k i) with hc | hc <;>
        simp only [PiLp.sub_apply, ha, hb, hc, RCLike.inner_apply, conj_trivial] at hpos ⊢ <;>
        linarith
    rw [hinner_eq_two] at hge
    have hlt_ce : 2 / τ < ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ := by
      have h1 : 2 / τ < Real.log (1 + Real.exp (2 / τ)) := by
        have hlt : Real.exp (2 / τ) < 1 + Real.exp (2 / τ) := lt_one_add _
        have hlog := Real.log_lt_log (Real.exp_pos (2 / τ)) hlt
        rwa [Real.log_exp] at hlog
      exact h1.trans_le hge
    let W₀ : OB 1 K := fun _ ↦ stdUnitVec (le_refl 1)
    let H₀ : FeatureOB 1 K n := fun k _ ↦ W₀ k
    have hM : ∀ k k' : Fin K, k' ≠ k →
        ⟪(W₀ k' : EuclideanSpace ℝ (Fin 1)), (W₀ k : EuclideanSpace ℝ (Fin 1))⟫ ≤ 1 :=
      fun k k' _ ↦ by simp [W₀]
    have hW₀_le : ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W₀ (H₀ k₁ i₁) k₁ τ ≤ N := by
      have h := sum_ceSampleLoss_selfDual_le n W₀ hM hτ_pos
      simpa [H₀, N] using h
    have hmin_sum :
        ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ ≤
          ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W₀ (H₀ k₁ i₁) k₁ τ := by
      have h := hmin W₀ H₀
      rw [ufmCELoss_def, ufmCELoss_def, mul_le_mul_iff_of_pos_left (inv_pos.mpr hnK_pos)] at h
      exact h
    have h2_lt : N + 1 < 2 / τ := by
      have hN_pos : 0 < N + 1 := by positivity
      have hmul : τ * (N + 1) < 2 := (lt_div_iff₀ hN_pos).1 hτ_lt
      rw [lt_div_iff₀ hτ_pos, mul_comm]
      exact hmul
    linarith
  · obtain ⟨W₀, M, hM_lt, hM⟩ := exists_circle_ob_strict_margin hd2 hK
    let δ : ℝ := 1 - M
    have hδ_pos : 0 < δ := sub_pos.mpr hM_lt
    refine ⟨δ * Real.log 2 / (N + 1), by positivity, fun τ ⟨hτ_pos, hτ_lt⟩ W' H' hmin ↦ ?_⟩
    by_contra hnot
    obtain ⟨k, i, k', _, hpos, hge⟩ := sum_ceSampleLoss_notMem_whMinus_ge hK hnot hτ_pos
    have hlog2_lt :
        Real.log 2 < ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ := by
      have hexp1 : 1 < Real.exp
          (⟪(W' k' : EuclideanSpace ℝ (Fin d)) - (W' k : EuclideanSpace ℝ (Fin d)),
            (H' k i : EuclideanSpace ℝ (Fin d))⟫ / τ) :=
        Real.one_lt_exp_iff.2 (div_pos hpos hτ_pos)
      have h1 : Real.log 2 < Real.log (1 + Real.exp
          (⟪(W' k' : EuclideanSpace ℝ (Fin d)) - (W' k : EuclideanSpace ℝ (Fin d)),
            (H' k i : EuclideanSpace ℝ (Fin d))⟫ / τ)) :=
        Real.log_lt_log two_pos (by linarith)
      exact h1.trans_le hge
    let H₀ : FeatureOB d K n := fun k₁ _ ↦ W₀ k₁
    have hexp_lt : Real.exp ((M - 1) / τ) < τ / δ := by
      have hdiv_pos : 0 < δ / τ := div_pos hδ_pos hτ_pos
      have hadd : δ / τ < Real.exp (δ / τ) := by linarith [Real.add_one_le_exp (δ / τ)]
      have hneg : (M - 1) / τ = -(δ / τ) := by simp only [δ]; ring
      rw [hneg, Real.exp_neg]
      simpa [inv_div] using inv_strictAnti₀ hdiv_pos hadd
    have hW₀_le :
        ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W₀ (H₀ k₁ i₁) k₁ τ ≤ N * (τ / δ) := by
      have h1 := sum_ceSampleLoss_selfDual_le n W₀ hM hτ_pos
      have h2 : N * Real.exp ((M - 1) / τ) ≤ N * (τ / δ) :=
        mul_le_mul_of_nonneg_left hexp_lt.le (by positivity)
      exact h1.trans h2
    have hmin_sum :
        ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W' (H' k₁ i₁) k₁ τ ≤
          ∑ k₁ : Fin K, ∑ i₁ : Fin n, ceSampleLoss W₀ (H₀ k₁ i₁) k₁ τ := by
      have h := hmin W₀ H₀
      rw [ufmCELoss_def, ufmCELoss_def, mul_le_mul_iff_of_pos_left (inv_pos.mpr hnK_pos)] at h
      exact h
    have hN_mul_lt : N * (τ / δ) < Real.log 2 := by
      have hN1_pos : 0 < N + 1 := by positivity
      have hmul : τ * (N + 1) < δ * Real.log 2 := (lt_div_iff₀ hN1_pos).1 hτ_lt
      have hN_le : N * τ ≤ (N + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ_pos.le
      have h1 : N * τ < δ * Real.log 2 := lt_of_le_of_lt hN_le (by linarith)
      calc N * (τ / δ) = (N * τ) / δ := by ring
        _ < (δ * Real.log 2) / δ := div_lt_div_of_pos_right h1 hδ_pos
        _ = Real.log 2 := mul_div_cancel_left₀ _ hδ_pos.ne'
    linarith

/-! ### 5. Convergence of Global CE Minimizers to HardMax Minimizers -/

/-- Any cluster point of global Cross-Entropy minimizers as `τ → 0⁺` is a global minimizer of
`hardMaxLoss`. -/
theorem clusterPt_ceMinimizer_isHardMaxMinimizer {d K n : ℕ}
    (hd : 1 ≤ d) (hK : 2 ≤ K) (hn : 1 ≤ n)
    (p : OB d K × FeatureOB d K n)
    (hp : ∀ ε > 0, ∀ δ > 0,
      ∃ τ ∈ Set.Ioo 0 δ, ∃ q : OB d K × FeatureOB d K n,
        IsCEMinimizer τ q.1 q.2 ∧ dist q p < ε) :
    IsHardMaxMinimizer p.1 p.2 := by
  obtain ⟨τ₀, hτ₀_pos, hτ₀⟩ := exists_tau_zero_ceMinimizer_mem_whMinus hd hK hn
  have hclosed : IsClosed (whMinus d K n) := by
    have heq : whMinus d K n =
        (fun q : OB d K × FeatureOB d K n ↦ hardMaxLoss q.1 q.2) ⁻¹' Set.Iic 0 := by
      ext q
      exact mem_whMinus_iff_hardMaxLoss_nonpos hn hK q.1 q.2
    rw [heq]
    exact isClosed_Iic.preimage (continuous_hardMaxLoss hn hK)
  have hp_mem : p ∈ whMinus d K n := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ, hτ_mem, q, hq_min, hqp⟩ := hp ε hε τ₀ hτ₀_pos
    exact ⟨q, hτ₀ τ hτ_mem q.1 q.2 hq_min, by rw [dist_comm]; exact hqp⟩
  intro W' H'
  by_cases hW'H' : (W', H') ∈ whMinus d K n
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨ε, hε_pos, hε⟩ :=
      (Metric.continuous_iff.1 (continuous_hardMaxLoss hn hK)) p (η / 3) (by positivity)
    let C : ℝ := Real.log ((n * K * (K - 1) : ℕ) : ℝ)
    have hN2 : 2 ≤ n * K * (K - 1) := by
      calc 2 = 1 * 2 * 1 := by ring
        _ ≤ n * K * (K - 1) := Nat.mul_le_mul (Nat.mul_le_mul hn hK) (by omega)
    have hC_pos : 0 < C := by
      have h2_le : (2 : ℝ) ≤ ((n * K * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hN2
      exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos h2_le)
    let δ : ℝ := min τ₀ ((η / 3) / C)
    have hδ_pos : 0 < δ := lt_min hτ₀_pos (div_pos (by positivity) hC_pos)
    obtain ⟨τ, hτ_mem, q, hq_min, hqp⟩ := hp ε hε_pos δ hδ_pos
    have hτ_pos : 0 < τ := hτ_mem.1
    have hτ_lt_τ₀ : τ < τ₀ := lt_of_lt_of_le hτ_mem.2 (min_le_left _ _)
    have hτ_lt_eta : τ < (η / 3) / C := lt_of_lt_of_le hτ_mem.2 (min_le_right _ _)
    have hτC : τ * C < η / 3 := (lt_div_iff₀ hC_pos).1 hτ_lt_eta
    have hq_mem : q ∈ whMinus d K n := hτ₀ τ ⟨hτ_pos, hτ_lt_τ₀⟩ q.1 q.2 hq_min
    have hl0_le : l0Loss q.1 q.2 τ ≤ l0Loss W' H' τ :=
      (isCEMinimizer_iff_l0Loss hn hK hτ_pos q.1 q.2).1 hq_min W' H'
    have hq_abs := (l0Loss_sub_hardMaxLoss_bounds hn hK hτ_pos hq_mem).2
    have hW'_abs := (l0Loss_sub_hardMaxLoss_bounds hn hK hτ_pos hW'H').2
    have hpq_diff : |hardMaxLoss q.1 q.2 - hardMaxLoss p.1 p.2| < η / 3 := by
      simpa [Real.dist_eq] using hε q hqp
    rw [abs_lt] at hpq_diff
    rw [abs_le] at hq_abs hW'_abs
    linarith
  · have hp0 : hardMaxLoss p.1 p.2 ≤ 0 :=
      (mem_whMinus_iff_hardMaxLoss_nonpos hn hK p.1 p.2).1 hp_mem
    have hq0 : 0 < hardMaxLoss W' H' :=
      lt_of_not_ge fun h ↦ hW'H' ((mem_whMinus_iff_hardMaxLoss_nonpos hn hK W' H').2 h)
    exact hp0.trans hq0.le

/-- Painlevé–Kuratowski outer limit `limsup_{τ → 0⁺} argmin L(W, H, τ)` defined as the nested
intersection `⋂ δ > 0, closure (⋃ τ ∈ (0, δ), {p | IsCEMinimizer τ p.1 p.2})`. -/
def ceMinimizerOuterLimit (d K n : ℕ) : Set (OB d K × FeatureOB d K n) :=
  ⋂ (δ : ℝ) (_ : 0 < δ),
    closure (⋃ τ ∈ Set.Ioo (0 : ℝ) δ,
      {p : OB d K × FeatureOB d K n | IsCEMinimizer τ p.1 p.2})

/-- Definitional unfolding of `ceMinimizerOuterLimit`. -/
theorem ceMinimizerOuterLimit_def (d K n : ℕ) :
    ceMinimizerOuterLimit d K n =
      ⋂ (δ : ℝ) (_ : 0 < δ),
        closure (⋃ τ ∈ Set.Ioo (0 : ℝ) δ,
          {p : OB d K × FeatureOB d K n | IsCEMinimizer τ p.1 p.2}) :=
  rfl

/-- Metric neighborhood characterization of `ceMinimizerOuterLimit`. -/
theorem mem_ceMinimizerOuterLimit_iff {d K n : ℕ} {p : OB d K × FeatureOB d K n} :
    p ∈ ceMinimizerOuterLimit d K n ↔
      ∀ ε > 0, ∀ δ > 0,
        ∃ τ ∈ Set.Ioo (0 : ℝ) δ, ∃ q : OB d K × FeatureOB d K n,
          IsCEMinimizer τ q.1 q.2 ∧ dist q p < ε := by
  simp only [ceMinimizerOuterLimit_def, Set.mem_iInter, Metric.mem_closure_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun h ε hε δ hδ ↦ ?_, fun h δ hδ ε hε ↦ ?_⟩
  · obtain ⟨q, ⟨τ, hτ, hq⟩, hpq⟩ := h δ hδ ε hε
    exact ⟨τ, hτ, q, hq, by rwa [dist_comm]⟩
  · obtain ⟨τ, hτ, q, hq, hqp⟩ := h ε hε δ hδ
    exact ⟨q, ⟨τ, hτ, hq⟩, by rwa [dist_comm]⟩

/-- Nonemptiness of the Painlevé–Kuratowski outer limit `ceMinimizerOuterLimit d K n` when
`1 ≤ d`. -/
theorem nonempty_ceMinimizerOuterLimit {d K n : ℕ}
    (hd : 1 ≤ d) :
    (ceMinimizerOuterLimit d K n).Nonempty := by
  let S : {δ : ℝ // 0 < δ} → Set (OB d K × FeatureOB d K n) := fun δ ↦
    closure (⋃ τ ∈ Set.Ioo (0 : ℝ) δ.1,
      {p : OB d K × FeatureOB d K n | IsCEMinimizer τ p.1 p.2})
  have hdir : Directed (· ⊇ ·) S := by
    intro δ₁ δ₂
    refine ⟨⟨min δ₁.1 δ₂.1, lt_min δ₁.2 δ₂.2⟩, ?_, ?_⟩
    · refine closure_mono (Set.biUnion_mono (fun _ h ↦ ?_) fun _ _ ↦ Subset.rfl)
      exact ⟨h.1, lt_of_lt_of_le h.2 (min_le_left _ _)⟩
    · refine closure_mono (Set.biUnion_mono (fun _ h ↦ ?_) fun _ _ ↦ Subset.rfl)
      exact ⟨h.1, lt_of_lt_of_le h.2 (min_le_right _ _)⟩
  have hne : ∀ δ : {δ : ℝ // 0 < δ}, (S δ).Nonempty := by
    intro δ
    obtain ⟨W, H, hmin⟩ := exists_isCEMinimizer hd (half_pos δ.2).ne'
    refine ⟨(W, H), subset_closure ?_⟩
    exact Set.mem_biUnion ⟨half_pos δ.2, half_lt_self δ.2⟩ hmin
  have hcomp : ∀ δ : {δ : ℝ // 0 < δ}, IsCompact (S δ) := fun _ ↦ isClosed_closure.isCompact
  have hclosed : ∀ δ : {δ : ℝ // 0 < δ}, IsClosed (S δ) := fun _ ↦ isClosed_closure
  have hiInter := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hne hcomp hclosed
  obtain ⟨p, hp⟩ := hiInter
  refine ⟨p, ?_⟩
  rw [ceMinimizerOuterLimit_def, Set.mem_iInter]
  intro δ
  rw [Set.mem_iInter]
  intro hδ
  exact Set.mem_iInter.1 hp ⟨δ, hδ⟩

/-- Every point of the Painlevé–Kuratowski outer limit `ceMinimizerOuterLimit d K n` is a global
minimizer of `hardMaxLoss` (`1 ≤ d`, `2 ≤ K`, `1 ≤ n`). -/
theorem ceMinimizerOuterLimit_subset_hardMaxMinimizer {d K n : ℕ}
    (hd : 1 ≤ d) (hK : 2 ≤ K) (hn : 1 ≤ n) :
    ceMinimizerOuterLimit d K n ⊆
      {p : OB d K × FeatureOB d K n | IsHardMaxMinimizer p.1 p.2} := by
  intro p hp
  exact clusterPt_ceMinimizer_isHardMaxMinimizer hd hK hn p
    (mem_ceMinimizerOuterLimit_iff.1 hp)

/-- The outer limit (`Filter.limsup` as `τ → 0⁺`) of the set of global Cross-Entropy minimizers
is contained in the set of global minimizers of `hardMaxLoss`. -/
theorem limsup_ceMinimizer_subset_hardMaxMinimizer {d K n : ℕ} :
    Filter.limsup
        (fun τ : ℝ ↦ {p : OB d K × FeatureOB d K n | IsCEMinimizer τ p.1 p.2})
        (𝓝[>] 0) ⊆
      {p : OB d K × FeatureOB d K n | IsHardMaxMinimizer p.1 p.2} := by
  intro p hp
  change IsHardMaxMinimizer p.1 p.2
  by_cases hdeg : n = 0 ∨ K < 2
  · intro W' H'
    rw [hardMaxLoss_eq_zero_of_degenerate hdeg, hardMaxLoss_eq_zero_of_degenerate hdeg]
  · push Not at hdeg
    rcases hdeg with ⟨hn0, hK⟩
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hd0 : d = 0
    · subst hd0
      exfalso
      have hk0 : Fin K := ⟨0, by omega⟩
      have hnorm : ‖(p.1 hk0 : EuclideanSpace ℝ (Fin 0))‖ = 1 := ob_norm_eq_one p.1 hk0
      have hzero : (p.1 hk0 : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
      refine ceMinimizerOuterLimit_subset_hardMaxMinimizer hd hK hn
        (mem_ceMinimizerOuterLimit_iff.2 fun ε hε δ hδ ↦ ?_)
      by_contra hnone
      push Not at hnone
      have hsub : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          {q : OB d K × FeatureOB d K n | IsCEMinimizer τ q.1 q.2} ⊆ (Metric.ball p ε)ᶜ := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ q hq hball
        exact absurd (Metric.mem_ball.1 hball) (not_lt.2 (hnone τ hτ q hq))
      have hlim_sub :
          Filter.limsup
              (fun τ : ℝ ↦ {q : OB d K × FeatureOB d K n | IsCEMinimizer τ q.1 q.2})
              (𝓝[>] 0) ⊆
            (Metric.ball p ε)ᶜ :=
        sInf_le hsub
      exact hlim_sub hp (Metric.mem_ball_self hε)

end Papers.arxiv_2310_05351
