module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2304_04249.Convergence
public import Papers.arxiv_2304_04249.Moments
public import Papers.arxiv_2304_04249.UniformMoments

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Large-N Asymptotics, Moderate-N Variance, and Single-Epoch Simplifications

Formalization of Sections 3.2–3.3, the Table 2 large-$N$ column, the $\alpha = 1$,
$\alpha \to 1$, and single-epoch simplifications, and the Section 4 correction-term bounds of
Ashwin K Seshadri, *"Convergent estimators of variance of a spatial mean in the presence of
missing observations"* (`arXiv:2304.04249v1`), proved under standard Lean axioms.

## Main declarations

- **Section 3.2 (large-$N$ limits & Table 2)**: `tendsto_descFactorial_sub_div_pow`,
  `tendsto_uniformDenomPowCoeff`, `tendsto_leading_weightedDenominator_pow_coeff`,
  `tendsto_integral_uniform_weightedDenominator_pow`,
  `tendsto_integral_uniform_weightedDenominator_table2`, `paperEq33MiddleExpr`,
  `eq_p33_leading_eq_N_mul_paperEq33MiddleExpr`, `tendsto_paperEq33MiddleExpr`,
  `paperEq33MiddleExpr_counterexample`, `uniform_weightedNumerator_mul_pow_sub_mul_alpha_pow`,
  `tendsto_integral_uniform_weightedNumerator_mul_pow_sub`, `tendsto_sq_mul_uniformDiagCoeff_top`,
  `tendsto_sq_mul_uniformDiagCoeff_lt`, `tendsto_sq_mul_uniformOffDiagCoeff_top`,
  `tendsto_sq_mul_uniformOffDiagCoeff_lt`,
  `tendsto_integral_uniform_weightedNumerator_sq_mul_pow_sub`,
  `secondOrderVarMomentFormula_largeN_limit_eq`,
  `secondOrderVarMomentFormula_largeN_eq_inv_sq_mul_variance`, and
  `tendsto_variance_secondOrderTaylor_sub_inv_sq_mul_variance`.
- **Section 3.3 (moderate-$N$ variance)**: `moderateNVarianceRepaired`, `paperEq38Formula`,
  `variance_secondOrderTaylor_uniformWeight_eq`, `moderateNVarianceRepaired_const_field_eq_zero`,
  `moderateNVarianceRepaired_sub_paperEq38Formula`, `paperEq38Formula_counterexample`, and
  `standardized_deviation_sq_eq`.
- **Simplifications & Section 4 bounds**: `moderateNVarianceRepaired_alpha_one`, `nearOneApprox`,
  `paperNearOneExpanded`, `nearOneApprox_eq_repaired`, `nearOneApprox_paper_counterexample`,
  `singleEpochVarianceRepaired`, `paperEq43Formula`, `variance_secondOrderTaylor_singleEpoch_eq`,
  `singleEpochVarianceRepaired_const_eq_zero`, `singleEpochVarianceRepaired_sub_paperEq43Formula`,
  `paperEq43Formula_counterexample`, `singleEpoch_leading_approx_eq`,
  `tendsto_N_mul_singleEpochVarianceRepaired`,
  `tendsto_N_mul_variance_secondOrderTaylor_singleEpoch`,
  `singleEpochVarianceRepaired_eq_mul_spatialVariance`,
  `singleEpochVarianceRepaired_relError_le`, `eq38_correction_bounds`,
  `tendsto_eq38_correction_atTop`, `tendsto_eq38_correction_near_one`, and
  `asymptotics_four_site_witness`.

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`, lines 432–454
  and 938–1105): Table 2 large-$N$ column, Section 3.2 (Eqs. (38)–(41)),
  Section 3.3 (Eq. (42)), Simplifications (Eqs. (43)–(50)), and
  Section 4 single-epoch error and correction bounds.

## Formalization Notes

- **Section 3.2, Eq. (38) (line 952)**: `paperEq33MiddleExpr` omits the leading factor $N$
  in the numerator ($1/N$ times true term; $1/4 \ne 1/2$ at $N = 2, l = 2, \alpha = 1$; limit $0$).
- **Section 3.3, Eq. (42) (line 997)**: `paperEq38Formula` misstates the $1/N^2, 1/N^3$
  coefficients of $-(N^{-1}\sum_i \mathbf{E}[r_i])^2$ ($-3/32 \ne 0$ at $N = 2, \alpha = 2/3$,
  $r_i \equiv 1$).
- **Simplifications, $\alpha \to 1$ (Eq. (46), line 1037)**: `paperNearOneExpanded` writes $1/N$
  instead of $1/N^2$ on $\sum_i (\mathbf{E}[r_i])^2$ ($1/2 \ne 1/4$ at $N = 2, \alpha = 2/3,
  r_i \equiv 1$).
- **Simplifications, Eq. (47) (lines 1047–1050)**: `paperEq43Formula` disagrees with
  `singleEpochVarianceRepaired` at $O(1/N^4)$ ($5/32 \ne 0$ at $N = 2, \alpha = 2/3, r_i \equiv 1$).
-/

public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Finset Matrix Topology unitInterval

section Helpers

private lemma descFactorial_cast_eq_prod (n k : ℕ) :
    (n.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_sub hkn]; ring
    · have hlt : n < k := Nat.lt_of_not_le hkn
      rw [Nat.sub_eq_zero_of_le hlt.le,
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)]
      simp

private lemma descFactorial_sub_div_pow_eq_prod {N c k : ℕ} (hN : 1 ≤ N) (hcN : c ≤ N) :
    ((N - c).descFactorial k : ℝ) / (N : ℝ) ^ k =
      ∏ j ∈ Finset.range k, (1 - ((c : ℝ) + j) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [descFactorial_cast_eq_prod, Nat.cast_sub hcN,
    show (N : ℝ) ^ k = ∏ _j ∈ Finset.range k, (N : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hN0]; ring

private lemma sum_split_diag_offDiag {α : Type*} (u : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ u, ∑ j ∈ u, f i j = (∑ i ∈ u, f i i) + ∑ p ∈ u.offDiag, f p.1 p.2 := by
  classical
  rw [← Finset.sum_product' u u f, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag u), Finset.diag, Finset.sum_map]; rfl

private lemma abs_integral_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {M : ℝ} (hX : MemLp X 2 μ)
    (hM : ∫ ω, X ω ^ 2 ∂μ ≤ M) :
    |∫ ω, X ω ∂μ| ≤ M + 1 := by
  have hvar : 0 ≤ variance X μ := variance_nonneg X μ
  rw [variance_eq_sub hX] at hvar
  change 0 ≤ (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 at hvar
  have hsq : |∫ ω, X ω ∂μ| ^ 2 ≤ M := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (∫ ω, X ω ∂μ), sq_nonneg (|∫ ω, X ω ∂μ| - 1 / 2)]

private lemma abs_integral_mul_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {M : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hMX : ∫ ω, X ω ^ 2 ∂μ ≤ M) (hMY : ∫ ω, Y ω ^ 2 ∂μ ≤ M) :
    |∫ ω, X ω * Y ω ∂μ| ≤ M := by
  have hint_xy : Integrable (fun ω ↦ X ω * Y ω) μ := hX.integrable_mul hY
  have hint_sq : Integrable (fun ω ↦ (X ω ^ 2 + Y ω ^ 2) / 2) μ :=
    (hX.integrable_sq.add hY.integrable_sq).div_const 2
  have hle : (fun ω ↦ |X ω * Y ω|) ≤ᵐ[μ] fun ω ↦ (X ω ^ 2 + Y ω ^ 2) / 2 :=
    ae_of_all _ fun ω ↦ by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (X ω - Y ω), sq_nonneg (X ω + Y ω)]
  calc
    |∫ ω, X ω * Y ω ∂μ| ≤ ∫ ω, |X ω * Y ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (X ω ^ 2 + Y ω ^ 2) / 2 ∂μ := integral_mono_ae hint_xy.abs hint_sq hle
    _ = ((∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ)) / 2 := by
        rw [integral_div, integral_add hX.integrable_sq hY.integrable_sq]
    _ ≤ (M + M) / 2 := by linarith
    _ = M := by ring

private lemma abs_uniform_avg_le {N : ℕ} (hN : 1 ≤ N) {f : Fin N → ℝ} {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |(1 / (N : ℝ)) * ∑ i : Fin N, f i| ≤ C := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)]
  calc
    (1 / (N : ℝ)) * |∑ i : Fin N, f i| ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |f i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
    _ = C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN0]

private lemma tendsto_zero_of_bdd_mul_tendsto_zero {u v : ℕ → ℝ} {C : ℝ}
    (hu : ∀ᶠ N : ℕ in atTop, |u N| ≤ C) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ u N * v N) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun N : ℕ ↦ |u N * v N|) atTop (𝓝 0) :=
    squeeze_zero' (g := fun N ↦ max C 0 * |v N|) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hu.mono fun N hN ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hN.trans (le_max_left C 0)) (abs_nonneg _))
      (by simpa using (tendsto_const_nhds (x := max C 0)).mul hv.abs)
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hnorm

private lemma tendsto_inv_pow_atTop_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) ^ d) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) ^ d) atTop (𝓝 ((0 : ℝ) ^ d)) :=
    (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0)).pow d
  rw [zero_pow (by omega)] at hpow
  simpa [one_div, inv_pow] using hpow

end Helpers

/-! ### Section 3.2: Large-N approximations and Table 2 limits -/

section LargeNApproximations

/-- For fixed `c k : ℕ`, the normalized falling factorial `((N - c).descFactorial k : ℝ) / N^k`
converges to `1` as `N → ∞`. -/
theorem tendsto_descFactorial_sub_div_pow (c k : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - c).descFactorial k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
  have hev : (fun N : ℕ ↦ ((N - c).descFactorial k : ℝ) / (N : ℝ) ^ k) =ᶠ[atTop]
      fun N ↦ ∏ j ∈ Finset.range k, (1 - ((c : ℝ) + j) / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max 1 c)] with N hN
    exact descFactorial_sub_div_pow_eq_prod (le_trans (le_max_left 1 c) hN)
      (le_trans (le_max_right 1 c) hN)
  refine Tendsto.congr' hev.symm ?_
  have hprod : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range k, (1 - ((c : ℝ) + j) / (N : ℝ)))
      atTop (𝓝 (∏ _j ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range k) fun j _ ↦ ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ((c : ℝ) + j))
  simpa using hprod

/-- Large-`N` limit of `uniformDenomPowCoeff N l m` for `m ≤ l`: the leading coefficient `m = l`
converges to `1`, while every lower-order coefficient `m < l` converges to `0`. -/
theorem tendsto_uniformDenomPowCoeff {l m : ℕ} (hm : m ≤ l) :
    Tendsto (fun N : ℕ ↦ uniformDenomPowCoeff N l m) atTop
      (𝓝 (if m = l then (1 : ℝ) else 0)) := by
  rcases eq_or_lt_of_le hm with rfl | hml
  · simp only [↓reduceIte, uniformDenomPowCoeff_def, Nat.stirlingSecond_self, Nat.cast_one,
      mul_one, one_div, inv_mul_eq_div]
    simpa using tendsto_descFactorial_sub_div_pow 0 m
  · rw [ite_eq_right_iff.mpr fun h ↦ (hml.ne h).elim]
    have hev : (fun N : ℕ ↦ uniformDenomPowCoeff N l m) =ᶠ[atTop]
        fun N ↦ (Nat.stirlingSecond l m : ℝ) * (((N.descFactorial m : ℝ) / (N : ℝ) ^ m) *
          (1 / (N : ℝ) ^ (l - m))) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hl : m + (l - m) = l := Nat.add_sub_cancel' hml.le
      rw [uniformDenomPowCoeff_def]; nth_rw 1 [← hl]; rw [pow_add]; field_simp [hN0]
    refine Tendsto.congr' hev.symm ?_
    have hfac : Tendsto (fun N : ℕ ↦ (N.descFactorial m : ℝ) / (N : ℝ) ^ m) atTop (𝓝 1) := by
      simpa using tendsto_descFactorial_sub_div_pow 0 m
    simpa using (tendsto_const_nhds (x := (Nat.stirlingSecond l m : ℝ))).mul
      (hfac.mul (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ l - m)))

/-- Large-`N` convergence of the leading (`m = l`) term `((N.descFactorial l : ℝ) / N^l) * α^l`
to `α^l`. -/
theorem tendsto_leading_weightedDenominator_pow_coeff (l : ℕ) (α : ℝ) :
    Tendsto (fun N : ℕ ↦ ((N.descFactorial l : ℝ) / (N : ℝ) ^ l) * α ^ l) atTop (𝓝 (α ^ l)) := by
  simpa using (tendsto_descFactorial_sub_div_pow 0 l).mul_const (α ^ l)

/-- Large-`N` convergence $\mathbf{E}[S_N^l] \to \alpha^l$ for any family of independent
Bernoulli indicators under uniform weights. -/
theorem tendsto_integral_uniform_weightedDenominator_pow {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {α : ℝ} (s : ∀ N, Fin N → Ω N → ℝ) (hs_indep : ∀ N, iIndepFun (s N) (μ N))
    (hs : ∀ N i, IsBernoulliIndicator (μ N) α (s N i)) (l : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ l ∂(μ N))
      atTop (𝓝 (α ^ l)) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  · have hl : 1 ≤ l := Nat.pos_of_ne_zero hl0
    have hev : (fun N : ℕ ↦
        ∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ l ∂(μ N)) =ᶠ[atTop]
        fun N ↦ ∑ m ∈ Finset.Icc 1 l, uniformDenomPowCoeff N l m * α ^ m := by
      filter_upwards [eventually_ge_atTop l] with N hN
      rw [integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial (hs_indep N) (hs N) hl,
        Fintype.card_fin, min_eq_left hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [uniformDenomPowCoeff_def]; ring
    refine Tendsto.congr' hev.symm ?_
    have hsum : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 l, uniformDenomPowCoeff N l m * α ^ m)
        atTop (𝓝 (∑ m ∈ Finset.Icc 1 l, (if m = l then (1 : ℝ) else 0) * α ^ m)) :=
      tendsto_finsetSum (Finset.Icc 1 l) fun m hm ↦
        (tendsto_uniformDenomPowCoeff (Finset.mem_Icc.mp hm).2).mul_const (α ^ m)
    have hlim : ∑ m ∈ Finset.Icc 1 l, (if m = l then (1 : ℝ) else 0) * α ^ m = α ^ l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [hml]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hl, le_rfl⟩))
    rwa [hlim] at hsum

/-- Table 2 large-`N` limits $\mathbf{E}[S_N^2] \to \alpha^2$, $\mathbf{E}[S_N^3] \to \alpha^3$,
and $\mathbf{E}[S_N^4] \to \alpha^4$. -/
theorem tendsto_integral_uniform_weightedDenominator_table2 {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {α : ℝ} (s : ∀ N, Fin N → Ω N → ℝ) (hs_indep : ∀ N, iIndepFun (s N) (μ N))
    (hs : ∀ N i, IsBernoulliIndicator (μ N) α (s N i)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ 2 ∂(μ N))
        atTop (𝓝 (α ^ 2)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ 3 ∂(μ N))
        atTop (𝓝 (α ^ 3)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ 4 ∂(μ N))
        atTop (𝓝 (α ^ 4)) :=
  ⟨tendsto_integral_uniform_weightedDenominator_pow μ s hs_indep hs 2,
   tendsto_integral_uniform_weightedDenominator_pow μ s hs_indep hs 3,
   tendsto_integral_uniform_weightedDenominator_pow μ s hs_indep hs 4⟩

/-- Literal middle expression $\frac{(N - 1)\cdots(N - l + 1)}{N^l} \alpha^l$ written in the
source manuscript's large-$N$ denominator-power equation (missing the leading factor $N$). -/
noncomputable def paperEq33MiddleExpr (N l : ℕ) (α : ℝ) : ℝ :=
  ((∏ j ∈ Finset.Ico 1 l, ((N : ℝ) - j)) / (N : ℝ) ^ l) * α ^ l

/-- Definitional equation for `paperEq33MiddleExpr`. -/
theorem paperEq33MiddleExpr_def (N l : ℕ) (α : ℝ) :
    paperEq33MiddleExpr N l α = ((∏ j ∈ Finset.Ico 1 l, ((N : ℝ) - j)) / (N : ℝ) ^ l) * α ^ l := by
  rfl

/-- Exact discrepancy factor: the true leading term equals `N * paperEq33MiddleExpr N l α` for
all `l ≥ 1`. -/
theorem eq_p33_leading_eq_N_mul_paperEq33MiddleExpr {N l : ℕ} (hl : 1 ≤ l) (α : ℝ) :
    ((N.descFactorial l : ℝ) / (N : ℝ) ^ l) * α ^ l = (N : ℝ) * paperEq33MiddleExpr N l α := by
  rw [paperEq33MiddleExpr_def, descFactorial_cast_eq_prod]
  have hsplit : Finset.range l = insert 0 (Finset.Ico 1 l) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_insert (by simp)]; simp only [Nat.cast_zero, sub_zero]; ring

/-- For `l ≥ 1`, `paperEq33MiddleExpr N l α` converges to `0` (not `α^l`) as `N → ∞`. -/
theorem tendsto_paperEq33MiddleExpr {l : ℕ} (hl : 1 ≤ l) (α : ℝ) :
    Tendsto (fun N : ℕ ↦ paperEq33MiddleExpr N l α) atTop (𝓝 0) := by
  have hev : (fun N : ℕ ↦ paperEq33MiddleExpr N l α) =ᶠ[atTop]
      fun N ↦ (1 / (N : ℝ)) * (((N.descFactorial l : ℝ) / (N : ℝ) ^ l) * α ^ l) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_p33_leading_eq_N_mul_paperEq33MiddleExpr hl α]; field_simp [hN0]
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0)).mul
      (tendsto_leading_weightedDenominator_pow_coeff l α)

/-- Explicit counterexample at `N = 2, l = 2, α = 1`: `paperEq33MiddleExpr 2 2 1 = 1/4 ≠ 1/2`. -/
theorem paperEq33MiddleExpr_counterexample :
    paperEq33MiddleExpr 2 2 1 = (1 / 4 : ℝ) ∧
      (((2 : ℕ).descFactorial 2 : ℝ) / (2 : ℝ) ^ 2) * (1 : ℝ) ^ 2 = (1 / 2 : ℝ) ∧
      paperEq33MiddleExpr 2 2 1 ≠
        (((2 : ℕ).descFactorial 2 : ℝ) / (2 : ℝ) ^ 2) * (1 : ℝ) ^ 2 := by
  have h1 : paperEq33MiddleExpr 2 2 1 = (1 / 4 : ℝ) := by
    rw [paperEq33MiddleExpr_def, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]
    norm_num
  have h2 : (((2 : ℕ).descFactorial 2 : ℝ) / (2 : ℝ) ^ 2) * (1 : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Exact factorization $\mathbf{E}[R S^l] - \mathbf{E}[R] \alpha^l =
\bigl(N^{-1} \sum_i \mathbf{E}[r_i]\bigr) (\mathbf{E}[S^{l+1}] - \alpha^{l+1})$. -/
theorem uniform_weightedNumerator_mul_pow_sub_mul_alpha_pow {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, Integrable (r i) μ) (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (l : ℕ) :
    (∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ) -
        (∫ ω, weightedNumerator (uniformWeight ι) s r ω ∂μ) * α ^ l =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, r i ω ∂μ) *
        ((∫ ω, weightedDenominator (uniformWeight ι) s ω ^ (l + 1) ∂μ) - α ^ (l + 1)) := by
  rw [integral_uniform_weightedNumerator_mul_pow_eq_mean_mul hs_indep hs hr hrs l,
    integral_uniform_weightedNumerator hs_indep hs hr hrs]; ring

/-- Large-`N` convergence $\mathbf{E}[R_N S_N^l] - \mathbf{E}[R_N] \alpha^l \to 0$ under
uniformly bounded first field moments $|\mathbf{E}[r_{N,i}]| \le M$. -/
theorem tendsto_integral_uniform_weightedNumerator_mul_pow_sub {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {α M : ℝ} (s r : ∀ N, Fin N → Ω N → ℝ) (hs_indep : ∀ N, iIndepFun (s N) (μ N))
    (hs : ∀ N i, IsBernoulliIndicator (μ N) α (s N i)) (hr : ∀ N i, Integrable (r N i) (μ N))
    (hrs : ∀ N, IndepFun (fun ω i ↦ r N i ω) (fun ω i ↦ s N i ω) (μ N))
    (hbound : ∀ N i, |∫ ω, r N i ω ∂(μ N)| ≤ M) (l : ℕ) :
    Tendsto (fun N : ℕ ↦
        (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω *
            weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ l ∂(μ N)) -
          (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω ∂(μ N)) * α ^ l)
      atTop (𝓝 0) := by
  have hev : (fun N : ℕ ↦
      (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω *
          weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ l ∂(μ N)) -
        (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω ∂(μ N)) * α ^ l) =ᶠ[atTop]
      fun N ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, r N i ω ∂(μ N)) *
        ((∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ (l + 1) ∂(μ N)) -
          α ^ (l + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    simpa [Fintype.card_fin] using uniform_weightedNumerator_mul_pow_sub_mul_alpha_pow
      (hs_indep N) (hs N) (hr N) (hrs N) l
  refine Tendsto.congr' hev.symm ?_
  have hbdd : ∀ᶠ N : ℕ in atTop, |(N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, r N i ω ∂(μ N)| ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa [one_div] using abs_uniform_avg_le hN (hbound N)
  have hS : Tendsto (fun N : ℕ ↦
      (∫ ω, weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ (l + 1) ∂(μ N)) - α ^ (l + 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_integral_uniform_weightedDenominator_pow μ s hs_indep hs (l + 1)).sub_const
      (α ^ (l + 1))
  exact tendsto_zero_of_bdd_mul_tendsto_zero hbdd hS

/-- Leading diagonal coefficient limit: `N^2 * uniformDiagCoeff N l (l + 1) → 1` as `N → ∞`. -/
theorem tendsto_sq_mul_uniformDiagCoeff_top (l : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformDiagCoeff N l (l + 1)) atTop (𝓝 1) := by
  have hev : (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformDiagCoeff N l (l + 1)) =ᶠ[atTop]
      fun N ↦ ((N - 1).descFactorial l : ℝ) / (N : ℝ) ^ l := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [uniformDiagCoeff_def, Nat.stirlingSecond_self, Nat.add_sub_cancel, Nat.cast_one, mul_one,
      pow_add]; field_simp [hN0]
  exact Tendsto.congr' hev.symm (tendsto_descFactorial_sub_div_pow 1 l)

/-- Sub-leading diagonal coefficient decay: `N^2 * uniformDiagCoeff N l m → 0` for `m ≤ l`. -/
theorem tendsto_sq_mul_uniformDiagCoeff_lt {l m : ℕ} (hm : m ≤ l) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformDiagCoeff N l m) atTop (𝓝 0) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [uniformDiagCoeff_def, Nat.stirlingSecond_succ_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hev : (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformDiagCoeff N l m) =ᶠ[atTop]
        fun N ↦ (Nat.stirlingSecond (l + 1) m : ℝ) *
          ((((N - 1).descFactorial (m - 1) : ℝ) / (N : ℝ) ^ (m - 1)) *
            (1 / (N : ℝ) ^ (l + 1 - m))) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : 2 + (m - 1) + (l + 1 - m) = l + 2 := by omega
      rw [uniformDiagCoeff_def]; nth_rw 1 [← hexp]; rw [pow_add, pow_add]; field_simp [hN0]
    refine Tendsto.congr' hev.symm ?_
    simpa using (tendsto_const_nhds (x := (Nat.stirlingSecond (l + 1) m : ℝ))).mul
      ((tendsto_descFactorial_sub_div_pow 1 (m - 1)).mul
        (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ l + 1 - m)))

/-- Leading off-diagonal coefficient limit: `N^2 * uniformOffDiagCoeff N l (l + 2) → 1`. -/
theorem tendsto_sq_mul_uniformOffDiagCoeff_top (l : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformOffDiagCoeff N l (l + 2)) atTop (𝓝 1) := by
  have hev : (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformOffDiagCoeff N l (l + 2)) =ᶠ[atTop]
      fun N ↦ ((N - 2).descFactorial l : ℝ) / (N : ℝ) ^ l := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [uniformOffDiagCoeff_def, Nat.stirlingSecond_self,
      Nat.stirlingSecond_eq_zero_of_lt (by omega : l + 1 < l + 2), Nat.cast_one, Nat.cast_zero,
      sub_zero, mul_one, Nat.add_sub_cancel, pow_add]; field_simp [hN0]
  exact Tendsto.congr' hev.symm (tendsto_descFactorial_sub_div_pow 2 l)

/-- Sub-leading off-diagonal coefficient decay: `N^2 * uniformOffDiagCoeff N l m → 0` for
`m ≤ l + 1`. -/
theorem tendsto_sq_mul_uniformOffDiagCoeff_lt {l m : ℕ} (hm : m ≤ l + 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformOffDiagCoeff N l m) atTop (𝓝 0) := by
  rcases lt_or_ge m 2 with hm2 | hm2
  · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
  · have hev : (fun N : ℕ ↦ (N : ℝ) ^ 2 * uniformOffDiagCoeff N l m) =ᶠ[atTop]
        fun N ↦ ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
          ((((N - 2).descFactorial (m - 2) : ℝ) / (N : ℝ) ^ (m - 2)) *
            (1 / (N : ℝ) ^ (l + 2 - m))) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : 2 + (m - 2) + (l + 2 - m) = l + 2 := by omega
      rw [uniformOffDiagCoeff_def]; nth_rw 1 [← hexp]; rw [pow_add, pow_add]; field_simp [hN0]
    refine Tendsto.congr' hev.symm ?_
    simpa using (tendsto_const_nhds (x := (Nat.stirlingSecond (l + 2) m : ℝ) -
      (Nat.stirlingSecond (l + 1) m : ℝ))).mul
        ((tendsto_descFactorial_sub_div_pow 2 (m - 2)).mul
          (tendsto_inv_pow_atTop_zero (by omega : 1 ≤ l + 2 - m)))

/-- Large-`N` convergence $\mathbf{E}[R_N^2 S_N^l] - \mathbf{E}[R_N^2] \alpha^l \to 0$ under
uniformly bounded second moments $\mathbf{E}[r_{N,i}^2] \le M$. -/
theorem tendsto_integral_uniform_weightedNumerator_sq_mul_pow_sub {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {α M : ℝ} (s r : ∀ N, Fin N → Ω N → ℝ) (hs_indep : ∀ N, iIndepFun (s N) (μ N))
    (hs : ∀ N i, IsBernoulliIndicator (μ N) α (s N i)) (hr : ∀ N i, MemLp (r N i) 2 (μ N))
    (hrs : ∀ N, IndepFun (fun ω i ↦ r N i ω) (fun ω i ↦ s N i ω) (μ N))
    (hbound : ∀ N i, ∫ ω, r N i ω ^ 2 ∂(μ N) ≤ M) (l : ℕ) :
    Tendsto (fun N : ℕ ↦
        (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω ^ 2 *
            weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ l ∂(μ N)) -
          (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω ^ 2 ∂(μ N)) * α ^ l)
      atTop (𝓝 0) := by
  let diagSum : ℕ → ℝ := fun N ↦ (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∫ ω, r N i ω ^ 2 ∂(μ N)
  let offSum : ℕ → ℝ := fun N ↦
    (1 / (N : ℝ) ^ 2) * ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ∫ ω, r N p.1 ω * r N p.2 ω ∂(μ N)
  let diagCoeffDiff : ℕ → ℝ := fun N ↦
    (∑ m ∈ Finset.Icc 1 (l + 1), (N : ℝ) ^ 2 * uniformDiagCoeff N l m * α ^ m) - α ^ (l + 1)
  let offCoeffDiff : ℕ → ℝ := fun N ↦
    (∑ m ∈ Finset.Icc 2 (l + 2), (N : ℝ) ^ 2 * uniformOffDiagCoeff N l m * α ^ m) - α ^ (l + 2)
  have hev : (fun N : ℕ ↦
      (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω ^ 2 *
          weightedDenominator (uniformWeight (Fin N)) (s N) ω ^ l ∂(μ N)) -
        (∫ ω, weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω ^ 2 ∂(μ N)) * α ^ l) =ᶠ[atTop]
      fun N ↦ diagSum N * diagCoeffDiff N + offSum N * offCoeffDiff N := by
    filter_upwards [eventually_ge_atTop (max 1 (l + 2))] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left 1 (l + 2)) hN
    have hNl : l + 2 ≤ N := le_trans (le_max_right 1 (l + 2)) hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
    rw [integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling_descFactorial
      (hs_indep N) (hs N) (hr N) (hrs N) l,
      integral_uniform_weightedNumerator_sq (hs_indep N) (hs N) (hr N) (hrs N)]
    simp only [Fintype.card_fin, min_eq_left (by omega : l + 1 ≤ N), min_eq_left hNl]
    have hdiag_eq :
        (1 / (N : ℝ) ^ (l + 2)) * (∑ i : Fin N, ∫ ω, r N i ω ^ 2 ∂(μ N)) *
            ∑ m ∈ Finset.Icc 1 (l + 1), (Nat.stirlingSecond (l + 1) m : ℝ) *
              ((N - 1).descFactorial (m - 1) : ℝ) * α ^ m =
          diagSum N * ∑ m ∈ Finset.Icc 1 (l + 1),
            (N : ℝ) ^ 2 * uniformDiagCoeff N l m * α ^ m := by
      calc (1 / (N : ℝ) ^ (l + 2)) * (∑ i : Fin N, ∫ ω, r N i ω ^ 2 ∂(μ N)) *
            ∑ m ∈ Finset.Icc 1 (l + 1), (Nat.stirlingSecond (l + 1) m : ℝ) *
              ((N - 1).descFactorial (m - 1) : ℝ) * α ^ m
          = (diagSum N * (1 / (N : ℝ) ^ l)) * ∑ m ∈ Finset.Icc 1 (l + 1),
              (Nat.stirlingSecond (l + 1) m : ℝ) *
                ((N - 1).descFactorial (m - 1) : ℝ) * α ^ m := by
              simp only [diagSum]; field_simp [hN0]; ring
        _ = diagSum N * ∑ m ∈ Finset.Icc 1 (l + 1),
              (N : ℝ) ^ 2 * uniformDiagCoeff N l m * α ^ m := by
              rw [mul_assoc, Finset.mul_sum]; refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
              rw [uniformDiagCoeff_def]; field_simp [hN0]; ring
    have hoff_eq :
        (1 / (N : ℝ) ^ (l + 2)) * (∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
            ∫ ω, r N p.1 ω * r N p.2 ω ∂(μ N)) *
            ∑ m ∈ Finset.Icc 2 (l + 2), ((N - 2).descFactorial (m - 2) : ℝ) *
              ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) * α ^ m =
          offSum N * ∑ m ∈ Finset.Icc 2 (l + 2),
            (N : ℝ) ^ 2 * uniformOffDiagCoeff N l m * α ^ m := by
      calc (1 / (N : ℝ) ^ (l + 2)) * (∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
            ∫ ω, r N p.1 ω * r N p.2 ω ∂(μ N)) *
            ∑ m ∈ Finset.Icc 2 (l + 2), ((N - 2).descFactorial (m - 2) : ℝ) *
              ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) * α ^ m
          = (offSum N * (1 / (N : ℝ) ^ l)) * ∑ m ∈ Finset.Icc 2 (l + 2),
              ((N - 2).descFactorial (m - 2) : ℝ) *
                ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
                  α ^ m := by
              simp only [offSum]; field_simp [hN0]; ring
        _ = offSum N * ∑ m ∈ Finset.Icc 2 (l + 2),
              (N : ℝ) ^ 2 * uniformOffDiagCoeff N l m * α ^ m := by
              rw [mul_assoc, Finset.mul_sum]; refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
              rw [uniformOffDiagCoeff_def]; field_simp [hN0]; ring
    rw [hdiag_eq, hoff_eq]; simp only [diagSum, offSum, diagCoeffDiff, offCoeffDiff]; ring
  refine Tendsto.congr' hev.symm ?_
  have hdiag_bdd : ∀ᶠ N : ℕ in atTop, |diagSum N| ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0 : 0 ≤ M := (integral_nonneg fun ω ↦ sq_nonneg (r N ⟨0, hN⟩ ω)).trans
      (hbound N ⟨0, hN⟩)
    rw [abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _))]
    calc diagSum N ≤ (1 / (N : ℝ) ^ 2) * ∑ _i : Fin N, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbound N i) (by positivity)
      _ = M / (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN0]
      _ ≤ M / 1 := div_le_div_of_nonneg_left hM0 one_pos (by exact_mod_cast hN)
      _ = M := div_one M
  have hoff_bdd : ∀ᶠ N : ℕ in atTop, |offSum N| ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0 : 0 ≤ M := (integral_nonneg fun ω ↦ sq_nonneg (r N ⟨0, hN⟩ ω)).trans
      (hbound N ⟨0, hN⟩)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)]
    calc (1 / (N : ℝ) ^ 2) * |∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          ∫ ω, r N p.1 ω * r N p.2 ω ∂(μ N)|
        ≤ (1 / (N : ℝ) ^ 2) * ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
            |∫ ω, r N p.1 ω * r N p.2 ω ∂(μ N)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ) ^ 2) * ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
            abs_integral_mul_le_of_sq_le (hr N p.1) (hr N p.2) (hbound N p.1) (hbound N p.2))
            (by positivity)
      _ ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hle_r : ((N * N - N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 :=
            by exact_mod_cast ((Nat.sub_le (N * N) N).trans_eq (sq N).symm)
          exact mul_le_mul_of_nonneg_right hle_r hM0
      _ = M := by field_simp [hN0]
  have hlim_sum : ∀ a b : ℕ, a ≤ b →
      ∑ m ∈ Finset.Icc a b, (if m = b then (1 : ℝ) else 0) * α ^ m = α ^ b := fun a b hab ↦ by
    rw [Finset.sum_eq_single b]
    · simp
    · intro m _ hml; simp [hml]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  have hdiag_diff : Tendsto diagCoeffDiff atTop (𝓝 0) := by
    have hsum : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 (l + 1),
          (N : ℝ) ^ 2 * uniformDiagCoeff N l m * α ^ m)
        atTop (𝓝 (∑ m ∈ Finset.Icc 1 (l + 1), (if m = l + 1 then (1 : ℝ) else 0) * α ^ m)) :=
      tendsto_finsetSum (Finset.Icc 1 (l + 1)) fun m hm ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | hml
        · simpa using (tendsto_sq_mul_uniformDiagCoeff_top l).mul_const (α ^ (l + 1))
        · rw [ite_eq_right_iff.mpr fun h ↦ (hml.ne h).elim]
          simpa using (tendsto_sq_mul_uniformDiagCoeff_lt (Nat.lt_succ_iff.mp hml)).mul_const _
    rw [hlim_sum 1 (l + 1) (by omega)] at hsum
    simpa [diagCoeffDiff] using hsum.sub_const (α ^ (l + 1))
  have hoff_diff : Tendsto offCoeffDiff atTop (𝓝 0) := by
    have hsum : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 2 (l + 2),
          (N : ℝ) ^ 2 * uniformOffDiagCoeff N l m * α ^ m)
        atTop (𝓝 (∑ m ∈ Finset.Icc 2 (l + 2), (if m = l + 2 then (1 : ℝ) else 0) * α ^ m)) :=
      tendsto_finsetSum (Finset.Icc 2 (l + 2)) fun m hm ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | hml
        · simpa using (tendsto_sq_mul_uniformOffDiagCoeff_top l).mul_const (α ^ (l + 2))
        · rw [ite_eq_right_iff.mpr fun h ↦ (hml.ne h).elim]
          simpa using (tendsto_sq_mul_uniformOffDiagCoeff_lt (Nat.lt_succ_iff.mp hml)).mul_const _
    rw [hlim_sum 2 (l + 2) (by omega)] at hsum
    simpa [offCoeffDiff] using hsum.sub_const (α ^ (l + 2))
  simpa using (tendsto_zero_of_bdd_mul_tendsto_zero hdiag_bdd hdiag_diff).add
    (tendsto_zero_of_bdd_mul_tendsto_zero hoff_bdd hoff_diff)

/-- Algebraic large-`N` reduction of `secondOrderVarMomentFormula` to `(1 / α^2) * (mR2 - mR^2)`
when `α ≠ 0`. -/
theorem secondOrderVarMomentFormula_largeN_limit_eq {mR mR2 α : ℝ} (hα : α ≠ 0) :
    secondOrderVarMomentFormula mR α mR2 (α ^ 2) (mR * α) (mR2 * α) (mR * α ^ 2) (α ^ 3)
        (mR2 * α ^ 2) (mR * α ^ 3) (α ^ 4) =
      (1 / α ^ 2) * (mR2 - mR ^ 2) := by
  rw [secondOrderVarMomentFormula_def]; field_simp [hα]; ring

/-- Probabilistic form of the large-`N` variance reduction to `(1 / α^2) * variance R μ`. -/
theorem secondOrderVarMomentFormula_largeN_eq_inv_sq_mul_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → ℝ} (hR : MemLp R 2 μ) {α : ℝ} (hα : α ≠ 0) :
    secondOrderVarMomentFormula (∫ ω, R ω ∂μ) α (∫ ω, R ω ^ 2 ∂μ) (α ^ 2)
        ((∫ ω, R ω ∂μ) * α) ((∫ ω, R ω ^ 2 ∂μ) * α) ((∫ ω, R ω ∂μ) * α ^ 2) (α ^ 3)
        ((∫ ω, R ω ^ 2 ∂μ) * α ^ 2) ((∫ ω, R ω ∂μ) * α ^ 3) (α ^ 4) =
      (1 / α ^ 2) * variance R μ := by
  rw [secondOrderVarMomentFormula_largeN_limit_eq hα, variance_eq_sub hR]; rfl

/-- Large-`N` convergence of the second-order Taylor variance to `(1 / α^2) * variance R_N` under
uniformly bounded second field moments $\mathbf{E}[r_{N,i}^2] \le M$ and `0 < α`. -/
theorem tendsto_variance_secondOrderTaylor_sub_inv_sq_mul_variance {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {α M : ℝ} (hα : 0 < α) (s r : ∀ N, Fin N → Ω N → ℝ) (hs_indep : ∀ N, iIndepFun (s N) (μ N))
    (hs : ∀ N i, IsBernoulliIndicator (μ N) α (s N i)) (hr : ∀ N i, MemLp (r N i) 2 (μ N))
    (hrs : ∀ N, IndepFun (fun ω i ↦ r N i ω) (fun ω i ↦ s N i ω) (μ N))
    (hbound : ∀ N i, ∫ ω, r N i ω ^ 2 ∂(μ N) ≤ M) :
    Tendsto (fun N : ℕ ↦
        variance (fun ω ↦ secondOrderTaylor
            (∫ ω', weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω' ∂(μ N))
            (∫ ω', weightedDenominator (uniformWeight (Fin N)) (s N) ω' ∂(μ N))
            (weightedNumerator (uniformWeight (Fin N)) (s N) (r N) ω)
            (weightedDenominator (uniformWeight (Fin N)) (s N) ω)) (μ N) -
          (1 / α ^ 2) * variance (weightedNumerator (uniformWeight (Fin N)) (s N) (r N)) (μ N))
      atTop (𝓝 0) := by
  let R : ∀ N, Ω N → ℝ := fun N ↦ weightedNumerator (uniformWeight (Fin N)) (s N) (r N)
  let S : ∀ N, Ω N → ℝ := fun N ↦ weightedDenominator (uniformWeight (Fin N)) (s N)
  let mR : ℕ → ℝ := fun N ↦ ∫ ω, R N ω ∂(μ N)
  let dR2S : ℕ → ℕ → ℝ := fun k N ↦
    (∫ ω, R N ω ^ 2 * S N ω ^ k ∂(μ N)) - (∫ ω, R N ω ^ 2 ∂(μ N)) * α ^ k
  let dRS : ℕ → ℕ → ℝ := fun k N ↦ (∫ ω, R N ω * S N ω ^ k ∂(μ N)) - mR N * α ^ k
  let dS : ℕ → ℕ → ℝ := fun k N ↦ (∫ ω, S N ω ^ k ∂(μ N)) - α ^ k
  have hmR_bdd : ∀ᶠ N : ℕ in atTop, |mR N| ≤ M + 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hmReq : mR N = α * ((1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, r N i ω ∂(μ N)) := by
      have h := integral_uniform_weightedNumerator (hs_indep N) (hs N)
        (fun i ↦ (hr N i).integrable one_le_two) (hrs N)
      simp only [Fintype.card_fin] at h; simpa [mR, R] using h.trans (by ring)
    have havg := abs_uniform_avg_le hN fun i ↦ abs_integral_le_of_sq_le (hr N i) (hbound N i)
    rw [hmReq, abs_mul, abs_of_pos hα]
    exact (mul_le_mul (hs N ⟨0, hN⟩).alpha_le_one havg (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hS2_bdd : ∀ᶠ N : ℕ in atTop, |∫ ω, S N ω ^ 2 ∂(μ N)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hle1 : ∀ᵐ ω ∂(μ N), S N ω ^ 2 ≤ 1 := by
      filter_upwards [weightedDenominator_mem_Icc_ae (uniformWeight_nonneg (Fin N))
        (sum_uniformWeight (Fin N)) (hs N)] with ω hω
      nlinarith [hω.1, hω.2]
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mono_ae ((memLp_weightedDenominator (hs N) 2).integrable_sq)
      (integrable_const 1) hle1).trans_eq (by simp)
  have hdRS_sum_bdd : ∀ᶠ N : ℕ in atTop, |(∫ ω, R N ω * S N ω ∂(μ N)) + mR N * α| ≤
      2 * (M + 1) := by
    filter_upwards [eventually_ge_atTop 1, hmR_bdd] with N hN hmN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hαle : α ≤ 1 := (hs N ⟨0, hN⟩).alpha_le_one
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hRS_eq : ∫ ω, R N ω * S N ω ∂(μ N) =
        (α * (1 / (N : ℝ)) + α ^ 2 * (((N : ℝ) - 1) / (N : ℝ))) *
          ((1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, r N i ω ∂(μ N)) := by
      have h := integral_uniform_weightedNumerator_mul_weightedDenominator (hs_indep N) (hs N)
        (fun i ↦ (hr N i).integrable one_le_two) (hrs N)
      simp only [Fintype.card_fin] at h; change ∫ ω, R N ω * S N ω ∂(μ N) = _
      rw [h]; field_simp [hN0]
    have hc1 : |α * (1 / (N : ℝ)) + α ^ 2 * (((N : ℝ) - 1) / (N : ℝ))| ≤ 1 := by
      have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hc0 : 0 ≤ α * (1 / (N : ℝ)) + α ^ 2 * (((N : ℝ) - 1) / (N : ℝ)) := by
        have : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr hN1r; positivity
      rw [abs_of_nonneg hc0]
      have h1 : α * (1 / (N : ℝ)) ≤ 1 * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hαle (by positivity)
      have h2 : α ^ 2 * (((N : ℝ) - 1) / (N : ℝ)) ≤ 1 * (((N : ℝ) - 1) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hα.le])
          (div_nonneg (sub_nonneg.mpr hN1r) (by positivity))
      calc α * (1 / (N : ℝ)) + α ^ 2 * (((N : ℝ) - 1) / (N : ℝ))
          ≤ 1 / (N : ℝ) + ((N : ℝ) - 1) / (N : ℝ) := by linarith
        _ = 1 := by field_simp [hN0]; ring
    have hmRS : |∫ ω, R N ω * S N ω ∂(μ N)| ≤ M + 1 := by
      rw [hRS_eq, abs_mul]
      exact (mul_le_mul hc1 (abs_uniform_avg_le hN fun i ↦
        abs_integral_le_of_sq_le (hr N i) (hbound N i)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    have hmα : |mR N * α| ≤ M + 1 := by rw [abs_mul, abs_of_pos hα]; nlinarith [abs_nonneg (mR N)]
    exact (abs_add_le _ _).trans (by linarith)
  have hev : (fun N : ℕ ↦
      variance (fun ω ↦ secondOrderTaylor (mR N) (∫ ω', S N ω' ∂(μ N)) (R N ω) (S N ω)) (μ N) -
        (1 / α ^ 2) * variance (R N) (μ N)) =ᶠ[atTop]
      fun N ↦
        (1 / α ^ 4) * dR2S 2 N -
          (1 / α ^ 4) * ((∫ ω, R N ω * S N ω ∂(μ N)) + mR N * α) * dRS 1 N -
          (4 / α ^ 3) * dR2S 1 N - 2 * (mR N / α ^ 5) * dRS 3 N +
          2 * (mR N / α ^ 5) * ((∫ ω, S N ω ^ 2 ∂(μ N)) * dRS 1 N + (mR N * α) * dS 2 N) +
          8 * (mR N / α ^ 4) * dRS 2 N - 8 * (mR N / α ^ 3) * dRS 1 N +
          (mR N ^ 2 / α ^ 6) * dS 4 N -
          (mR N ^ 2 / α ^ 6) * ((∫ ω, S N ω ^ 2 ∂(μ N)) + α ^ 2) * dS 2 N -
          4 * (mR N ^ 2 / α ^ 5) * dS 3 N + 4 * (mR N ^ 2 / α ^ 4) * dS 2 N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hR2 : MemLp (R N) 2 (μ N) := memLp_weightedNumerator (hs N) (hr N)
    have hSinf : MemLp (S N) ∞ (μ N) := memLp_weightedDenominator (hs N) ∞
    have hmS : ∫ ω, S N ω ∂(μ N) = α := integral_uniform_weightedDenominator (hs N)
    rw [variance_secondOrderTaylor_eq hR2 hSinf rfl rfl (hmS.symm ▸ hα.ne'), hmS,
      ← secondOrderVarMomentFormula_largeN_eq_inv_sq_mul_variance hR2 hα.ne',
      secondOrderVarMomentFormula_def, secondOrderVarMomentFormula_def]
    simp only [dR2S, dRS, dS, mR, pow_one]; ring
  refine Tendsto.congr' hev.symm ?_
  have hR2S_t : ∀ k : ℕ, Tendsto (dR2S k) atTop (𝓝 0) := fun k ↦
    tendsto_integral_uniform_weightedNumerator_sq_mul_pow_sub μ s r hs_indep hs hr hrs hbound k
  have hRS_t : ∀ k : ℕ, Tendsto (dRS k) atTop (𝓝 0) := fun k ↦
    tendsto_integral_uniform_weightedNumerator_mul_pow_sub μ s r hs_indep hs
      (fun N i ↦ (hr N i).integrable one_le_two) hrs
      (fun N i ↦ abs_integral_le_of_sq_le (hr N i) (hbound N i)) k
  have hS_t : ∀ k : ℕ, Tendsto (dS k) atTop (𝓝 0) := fun k ↦ by
    simpa [dS, S, sub_self] using
      (tendsto_integral_uniform_weightedDenominator_pow μ s hs_indep hs k).sub_const (α ^ k)
  have hmR_mul_bdd : ∀ (c : ℝ) (k : ℕ),
      ∀ᶠ N : ℕ in atTop, |c * (mR N / α ^ k)| ≤ |c / α ^ k| * (M + 1) := fun c k ↦ by
    filter_upwards [hmR_bdd] with N hN
    rw [show c * (mR N / α ^ k) = (c / α ^ k) * mR N by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  have hmR2_mul_bdd : ∀ (c : ℝ) (k : ℕ),
      ∀ᶠ N : ℕ in atTop, |c * (mR N ^ 2 / α ^ k)| ≤ |c / α ^ k| * (M + 1) ^ 2 := fun c k ↦ by
    filter_upwards [hmR_bdd] with N hN
    rw [show c * (mR N ^ 2 / α ^ k) = (c / α ^ k) * mR N ^ 2 by ring, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hN 2) (abs_nonneg _)
  have h1 : Tendsto (fun N : ℕ ↦ (1 / α ^ 4) * dR2S 2 N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hR2S_t 2).const_mul (1 / α ^ 4)
  have h2 : Tendsto (fun N : ℕ ↦
      (1 / α ^ 4) * ((∫ ω, R N ω * S N ω ∂(μ N)) + mR N * α) * dRS 1 N) atTop (𝓝 0) := by
    refine tendsto_zero_of_bdd_mul_tendsto_zero (C := |1 / α ^ 4| * (2 * (M + 1))) ?_ (hRS_t 1)
    filter_upwards [hdRS_sum_bdd] with N hN
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  have h3 : Tendsto (fun N : ℕ ↦ (4 / α ^ 3) * dR2S 1 N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hR2S_t 1).const_mul (4 / α ^ 3)
  have h5a : Tendsto (fun N : ℕ ↦ (∫ ω, S N ω ^ 2 ∂(μ N)) * dRS 1 N) atTop (𝓝 0) :=
    tendsto_zero_of_bdd_mul_tendsto_zero hS2_bdd (hRS_t 1)
  have h5b : Tendsto (fun N : ℕ ↦ (mR N * α) * dS 2 N) atTop (𝓝 0) := by
    refine tendsto_zero_of_bdd_mul_tendsto_zero (C := (M + 1) * |α|) ?_ (hS_t 2)
    filter_upwards [hmR_bdd] with N hN
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
  have h5_inner : Tendsto (fun N : ℕ ↦
      (∫ ω, S N ω ^ 2 ∂(μ N)) * dRS 1 N + (mR N * α) * dS 2 N) atTop (𝓝 0) := by
    simpa using h5a.add h5b
  have h9 : Tendsto (fun N : ℕ ↦
      (mR N ^ 2 / α ^ 6) * ((∫ ω, S N ω ^ 2 ∂(μ N)) + α ^ 2) * dS 2 N) atTop (𝓝 0) := by
    refine tendsto_zero_of_bdd_mul_tendsto_zero
      (C := ((M + 1) ^ 2 / α ^ 6) * (1 + α ^ 2)) ?_ (hS_t 2)
    filter_upwards [hmR_bdd, hS2_bdd] with N hN hS2N
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (pow_pos hα 6)]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hN 2)
      (pow_pos hα 6).le) ((abs_add_le _ _).trans
        (add_le_add hS2N (abs_of_pos (pow_pos hα 2)).le)) (abs_nonneg _) (by positivity)
  simpa using (((((((((h1.sub h2).sub h3).sub
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR_mul_bdd 2 5) (hRS_t 3))).add
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR_mul_bdd 2 5) h5_inner)).add
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR_mul_bdd 8 4) (hRS_t 2))).sub
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR_mul_bdd 8 3) (hRS_t 1))).add
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR2_mul_bdd 1 6) (hS_t 4))).sub h9).sub
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR2_mul_bdd 4 5) (hS_t 3))).add
    (tendsto_zero_of_bdd_mul_tendsto_zero (hmR2_mul_bdd 4 4) (hS_t 2))

end LargeNApproximations

/-! ### Section 3.3: Moderate-N variance and standardized deviation -/

section ModerateN

/-- Exact moderate-`N` second-order Taylor variance formula under uniform weights, expressed in
terms of $N = |\iota|$, reporting probability $\alpha$, $\sum_i \mathbf{E}[r_i]$,
$\sum_i \mathbf{E}[r_i^2]$, and $\sum_{i \ne j} \mathbf{E}[r_i r_j]$. -/
noncomputable def moderateNVarianceRepaired (N : ℕ) (α sumEr sumEr2 sumErOff : ℝ) : ℝ :=
  (1 / α) * (1 + (1 / (N : ℝ)) * ((α - 1) / α) +
      (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α)) * (1 / (N : ℝ) ^ 2) * sumEr2 +
  (1 + (3 / (N : ℝ)) * ((α - 1) / α) +
      (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α)) * (1 / (N : ℝ) ^ 2) * sumErOff -
  (1 + (2 / (N : ℝ)) * ((α - 1) / α) + (3 / (N : ℝ) ^ 2) * ((α - 1) / α) ^ 2 +
      (1 / (N : ℝ) ^ 3) * ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2) *
    ((1 / (N : ℝ)) * sumEr) ^ 2

/-- Definitional equation for `moderateNVarianceRepaired`. -/
theorem moderateNVarianceRepaired_def (N : ℕ) (α sumEr sumEr2 sumErOff : ℝ) :
    moderateNVarianceRepaired N α sumEr sumEr2 sumErOff =
      (1 / α) * (1 + (1 / (N : ℝ)) * ((α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α)) * (1 / (N : ℝ) ^ 2) * sumEr2 +
      (1 + (3 / (N : ℝ)) * ((α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α)) * (1 / (N : ℝ) ^ 2) * sumErOff -
      (1 + (2 / (N : ℝ)) * ((α - 1) / α) + (3 / (N : ℝ) ^ 2) * ((α - 1) / α) ^ 2 +
        (1 / (N : ℝ) ^ 3) * ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2) *
        ((1 / (N : ℝ)) * sumEr) ^ 2 := by rfl

/-- Literal moderate-`N` variance expression from Section 3.3 of the source manuscript. -/
noncomputable def paperEq38Formula (N : ℕ) (α sumEr sumEr2 sumErOff : ℝ) : ℝ :=
  (1 / α) * (1 + (1 / (N : ℝ)) * ((α - 1) / α) +
      (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α)) * (1 / (N : ℝ) ^ 2) * sumEr2 +
  (1 + (3 / (N : ℝ)) * ((α - 1) / α) +
      (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α)) * (1 / (N : ℝ) ^ 2) * sumErOff -
  (1 + (2 / (N : ℝ)) * ((α - 1) / α) -
      (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((3 * α - 1) / α) +
      (1 / (N : ℝ) ^ 3) * (6 * ((α - 1) / α) ^ 2 + (1 / α ^ 2) * ((α - 1) / α))) *
    ((1 / (N : ℝ)) * sumEr) ^ 2

/-- Definitional equation for `paperEq38Formula`. -/
theorem paperEq38Formula_def (N : ℕ) (α sumEr sumEr2 sumErOff : ℝ) :
    paperEq38Formula N α sumEr sumEr2 sumErOff =
      (1 / α) * (1 + (1 / (N : ℝ)) * ((α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α)) * (1 / (N : ℝ) ^ 2) * sumEr2 +
      (1 + (3 / (N : ℝ)) * ((α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α)) * (1 / (N : ℝ) ^ 2) * sumErOff -
      (1 + (2 / (N : ℝ)) * ((α - 1) / α) -
        (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((3 * α - 1) / α) +
        (1 / (N : ℝ) ^ 3) * (6 * ((α - 1) / α) ^ 2 + (1 / α ^ 2) * ((α - 1) / α))) *
        ((1 / (N : ℝ)) * sumEr) ^ 2 := by rfl

/-- Exact variance of `secondOrderTaylor` under uniform weights for any nonempty finite site set,
reporting probability `α ≠ 0`, independent Bernoulli indicators `s`, and square-integrable field `r`
independent of `s`. -/
theorem variance_secondOrderTaylor_uniformWeight_eq {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ≠ 0)
    {s r : ι → Ω → ℝ} (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hr : ∀ i, MemLp (r i) 2 μ) (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) :
    variance (fun ω ↦ secondOrderTaylor
        (∫ ω', weightedNumerator (uniformWeight ι) s r ω' ∂μ)
        (∫ ω', weightedDenominator (uniformWeight ι) s ω' ∂μ)
        (weightedNumerator (uniformWeight ι) s r ω)
        (weightedDenominator (uniformWeight ι) s ω)) μ =
      moderateNVarianceRepaired (Fintype.card ι) α
        (∑ i : ι, ∫ ω, r i ω ∂μ) (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ)
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
  have hR : MemLp (weightedNumerator (uniformWeight ι) s r) 2 μ := memLp_weightedNumerator hs hr
  have hS : MemLp (weightedDenominator (uniformWeight ι) s) ∞ μ :=
    memLp_weightedDenominator hs ∞
  have hr1 : ∀ i, Integrable (r i) μ := fun i ↦ (hr i).integrable one_le_two
  have hmS : ∫ ω, weightedDenominator (uniformWeight ι) s ω ∂μ = α :=
    integral_uniform_weightedDenominator hs
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [variance_secondOrderTaylor_eq hR hS rfl rfl (hmS.symm ▸ hα), hmS,
    integral_uniform_weightedNumerator hs_indep hs hr1 hrs,
    integral_uniform_weightedNumerator_sq hs_indep hs hr hrs,
    (integral_uniform_weightedDenominator_sq hs_indep hs).2,
    integral_uniform_weightedNumerator_mul_weightedDenominator hs_indep hs hr1 hrs,
    integral_uniform_weightedNumerator_sq_mul_weightedDenominator hs_indep hs hr hrs,
    integral_uniform_weightedNumerator_mul_weightedDenominator_sq hs_indep hs hr1 hrs,
    integral_uniform_weightedDenominator_pow_three hs_indep hs,
    integral_uniform_weightedNumerator_sq_mul_weightedDenominator_sq hs_indep hs hr hrs,
    integral_uniform_weightedNumerator_mul_weightedDenominator_pow_three hs_indep hs hr1 hrs,
    integral_uniform_weightedDenominator_pow_four hs_indep hs,
    secondOrderVarMomentFormula_def, moderateNVarianceRepaired_def]
  field_simp [hα, hN0]; ring

/-- `moderateNVarianceRepaired` vanishes identically on any spatially constant field $r_i \equiv c$
for $N \ge 1$ and $\alpha \neq 0$. -/
theorem moderateNVarianceRepaired_const_field_eq_zero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α ≠ 0)
    (c : ℝ) :
    moderateNVarianceRepaired N α ((N : ℝ) * c) ((N : ℝ) * c ^ 2)
        ((N : ℝ) * ((N : ℝ) - 1) * c ^ 2) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [moderateNVarianceRepaired_def]; field_simp [hα, hN0]; ring

/-- Exact algebraic discrepancy between `moderateNVarianceRepaired` and `paperEq38Formula` for
$N \ge 1$ and $\alpha \neq 0$. -/
theorem moderateNVarianceRepaired_sub_paperEq38Formula {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α ≠ 0)
    (sumEr sumEr2 sumErOff : ℝ) :
    moderateNVarianceRepaired N α sumEr sumEr2 sumErOff -
        paperEq38Formula N α sumEr sumEr2 sumErOff =
      -(((1 / (N : ℝ) ^ 2) * ((α - 1) * (6 * α - 4) / α ^ 2) +
          (1 / (N : ℝ) ^ 3) * (2 * (1 - α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 3)) *
        ((1 / (N : ℝ)) * sumEr) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [moderateNVarianceRepaired_def, paperEq38Formula_def]; field_simp [hα, hN0]; ring

/-- Standing-assumption-compliant counterexample to `paperEq38Formula`: on `Fin 2 → Bool` with
$\alpha = 2/3 > 1/2$ and constant field $r_i \equiv 1$, true variance is `0`, whereas
`paperEq38Formula` gives `-3 / 32 ≠ 0`. -/
theorem paperEq38Formula_counterexample :
    let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    let μ := bernoulliHomMeasure (Fin 2) p
    let s : Fin 2 → (Fin 2 → Bool) → ℝ := boolIndicator
    let r : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 1
    IsProbabilityMeasure μ ∧ (1 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 1 ∧
      iIndepFun s μ ∧ IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      (∀ i, IsBernoulliIndicator μ (p : ℝ) (s i)) ∧ (∀ i, MemLp (r i) 2 μ) ∧
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator (uniformWeight (Fin 2)) s r ω' ∂μ)
          (∫ ω', weightedDenominator (uniformWeight (Fin 2)) s ω' ∂μ)
          (weightedNumerator (uniformWeight (Fin 2)) s r ω)
          (weightedDenominator (uniformWeight (Fin 2)) s ω)) μ = 0 ∧
      paperEq38Formula 2 (p : ℝ) (∑ i : Fin 2, ∫ ω, r i ω ∂μ)
          (∑ i : Fin 2, ∫ ω, r i ω ^ 2 ∂μ)
          (∑ q ∈ (Finset.univ : Finset (Fin 2)).offDiag, ∫ ω, r q.1 ω * r q.2 ω ∂μ) =
        (-3 / 32 : ℝ) ∧
      (-3 / 32 : ℝ) ≠ 0 := by
  intro p μ s r
  have hp : (p : ℝ) = 2 / 3 := rfl
  have hs_ind := iIndepFun_boolIndicator (Fin 2) p
  have hs_bern := fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i
  have hr_mem : ∀ i, MemLp (r i) 2 μ := fun _ ↦ memLp_const 1
  have hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ :=
    indepFun_const_left (fun _ : Fin 2 ↦ (1 : ℝ)) _
  have hcard2 : (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)).card = 2 := by decide
  refine ⟨inferInstance, by norm_num [hp], by norm_num [hp], hs_ind, hrs, hs_bern, hr_mem,
    ?_, ?_, by norm_num⟩
  · rw [variance_secondOrderTaylor_uniformWeight_eq (by norm_num [hp]) hs_ind hs_bern hr_mem hrs]
    simp only [r, integral_const, probReal_univ, one_smul, one_pow, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hcard2, nsmul_eq_mul]
    have hc := moderateNVarianceRepaired_const_field_eq_zero (N := 2) (by norm_num)
      (by norm_num [hp] : (p : ℝ) ≠ 0) 1
    norm_num [hp] at hc; exact hc
  · rw [paperEq38Formula_def]; simp only [r, integral_const, probReal_univ, one_smul, one_pow,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard2, nsmul_eq_mul, hp]
    norm_num

/-- Squared standardized deviation of $S$ from $2\alpha$ under uniform weights equals
$N \left|\frac{\alpha - 1}{\alpha}\right|^{-1} = N \frac{\alpha}{1 - \alpha}$ for $0 < \alpha < 1$.
-/
theorem standardized_deviation_sq_eq {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hα0 : 0 < α) (hα1 : α < 1) :
    ((2 * α - α) / Real.sqrt (variance (weightedDenominator (uniformWeight ι) s) μ)) ^ 2 =
      (Fintype.card ι : ℝ) * |(α - 1) / α|⁻¹ := by
  rw [standardized_deviation_uniformWeight hs_indep hs hα0 hα1]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [Real.sq_sqrt (by positivity)]
  have habs : |(α - 1) / α| = (1 - α) / α := by
    rw [abs_div, abs_of_pos hα0, abs_of_nonpos (by linarith), neg_sub]
  rw [habs, inv_div]

end ModerateN

/-! ### Simplifications (`α = 1`, `α → 1`, single epoch, Eq. (47)) and Section 4 -/

section SimplificationsAndSection4

private lemma sum_variance_and_cov_offDiag {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ι → Ω → ℝ} (hr : ∀ i, MemLp (r i) 2 μ) :
    (∑ i : ι, variance (r i) μ =
        (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ) - ∑ i : ι, (∫ ω, r i ω ∂μ) ^ 2) ∧
      (∑ p ∈ (Finset.univ : Finset ι).offDiag, covariance (r p.1) (r p.2) μ =
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) -
          ∑ p ∈ (Finset.univ : Finset ι).offDiag,
            (∫ ω, r p.1 ω ∂μ) * ∫ ω, r p.2 ω ∂μ) ∧
      ((∑ i : ι, ∫ ω, r i ω ∂μ) ^ 2 =
        (∑ i : ι, (∫ ω, r i ω ∂μ) ^ 2) +
          ∑ p ∈ (Finset.univ : Finset ι).offDiag, (∫ ω, r p.1 ω ∂μ) * ∫ ω, r p.2 ω ∂μ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [fun i ↦ variance_eq_sub (hr i), Pi.pow_apply, Finset.sum_sub_distrib]
  · simp_rw [fun p : ι × ι ↦ covariance_eq_sub (hr p.1) (hr p.2), Pi.mul_apply,
      Finset.sum_sub_distrib]
  · rw [sq, Finset.sum_mul_sum, sum_split_diag_offDiag Finset.univ
      (fun i j ↦ (∫ ω, r i ω ∂μ) * ∫ ω, r j ω ∂μ)]
    simp_rw [← sq]

/-- At $\alpha = 1$, `moderateNVarianceRepaired` reduces to the point-wise variance and pair-wise
covariance sum $\frac{1}{N^2} \sum_i \sigma_i^2 + \frac{1}{N^2} \sum_{i \ne j} \sigma_{ij}$,
and equivalently to the covariance quadratic form $\beta^T \Sigma \beta$ with uniform weights
$\beta = \mathrm{uniformWeight}\;\iota$. -/
theorem moderateNVarianceRepaired_alpha_one {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ι → Ω → ℝ}
    (hr : ∀ i, MemLp (r i) 2 μ) :
    moderateNVarianceRepaired (Fintype.card ι) 1
        (∑ i : ι, ∫ ω, r i ω ∂μ) (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ)
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) =
      (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, variance (r i) μ) +
        (1 / (Fintype.card ι : ℝ) ^ 2) *
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, covariance (r p.1) (r p.2) μ) ∧
      moderateNVarianceRepaired (Fintype.card ι) 1
          (∑ i : ι, ∫ ω, r i ω ∂μ) (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ)
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) =
        dotProduct (uniformWeight ι)
          ((Matrix.of fun i j ↦ covariance (r i) (r j) μ) *ᵥ uniformWeight ι) := by
  obtain ⟨hvar, hcov, hsq⟩ := sum_variance_and_cov_offDiag hr
  have h1 :
      moderateNVarianceRepaired (Fintype.card ι) 1
          (∑ i : ι, ∫ ω, r i ω ∂μ) (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ)
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) =
        (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, variance (r i) μ) +
          (1 / (Fintype.card ι : ℝ) ^ 2) *
            (∑ p ∈ (Finset.univ : Finset ι).offDiag, covariance (r p.1) (r p.2) μ) := by
    rw [moderateNVarianceRepaired_def, hvar, hcov]
    simp only [sub_self, zero_div, mul_zero, zero_mul, add_zero, div_one, one_mul]
    rw [mul_pow, hsq]; ring
  have hquad :
      dotProduct (uniformWeight ι)
          ((Matrix.of fun i j ↦ covariance (r i) (r j) μ) *ᵥ uniformWeight ι) =
        (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, variance (r i) μ) +
          (1 / (Fintype.card ι : ℝ) ^ 2) *
            (∑ p ∈ (Finset.univ : Finset ι).offDiag, covariance (r p.1) (r p.2) μ) := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.of_apply, uniformWeight_apply]
    have hsplit : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ *
          ∑ j : ι, covariance (r i) (r j) μ * (Fintype.card ι : ℝ)⁻¹ =
        (1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i : ι, ∑ j : ι, covariance (r i) (r j) μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div, sq]; ring
    rw [hsplit, sum_split_diag_offDiag Finset.univ (fun i j ↦ covariance (r i) (r j) μ)]
    have hself : ∑ i : ι, covariance (r i) (r i) μ = ∑ i : ι, variance (r i) μ :=
      Finset.sum_congr rfl fun i _ ↦ covariance_self (hr i).aemeasurable
    rw [hself, mul_add]
  exact ⟨h1, h1.trans hquad.symm⟩

/-- First-order $\alpha \to 1$ variance approximation before substituting point-wise variances and
covariances. -/
noncomputable def nearOneApprox (N : ℕ) (α sumEr sumEr2 sumErOff : ℝ) : ℝ :=
  (1 / α) * (1 / (N : ℝ) ^ 2) * sumEr2 + (1 / (N : ℝ) ^ 2) * sumErOff -
    ((1 / (N : ℝ)) * sumEr) ^ 2

/-- Definitional equation for `nearOneApprox`. -/
theorem nearOneApprox_def (N : ℕ) (α sumEr sumEr2 sumErOff : ℝ) :
    nearOneApprox N α sumEr sumEr2 sumErOff =
      (1 / α) * (1 / (N : ℝ) ^ 2) * sumEr2 + (1 / (N : ℝ) ^ 2) * sumErOff -
        ((1 / (N : ℝ)) * sumEr) ^ 2 := by rfl

/-- Literal expanded $\alpha \to 1$ formula stated in the source manuscript (writing $1/N$ instead
of $1/N^2$ in the last term). -/
noncomputable def paperNearOneExpanded (N : ℕ) (α sumVar sumCovOff sumMeanSq : ℝ) : ℝ :=
  (1 / α) * (1 / (N : ℝ) ^ 2) * sumVar + (1 / (N : ℝ) ^ 2) * sumCovOff +
    ((1 - α) / α) * (1 / (N : ℝ)) * sumMeanSq

/-- Definitional equation for `paperNearOneExpanded`. -/
theorem paperNearOneExpanded_def (N : ℕ) (α sumVar sumCovOff sumMeanSq : ℝ) :
    paperNearOneExpanded N α sumVar sumCovOff sumMeanSq =
      (1 / α) * (1 / (N : ℝ) ^ 2) * sumVar + (1 / (N : ℝ) ^ 2) * sumCovOff +
        ((1 - α) / α) * (1 / (N : ℝ)) * sumMeanSq := by rfl

/-- Repaired expansion of `nearOneApprox` in terms of point-wise variances, off-diagonal
covariances, and $\frac{1 - \alpha}{\alpha} \frac{1}{N^2} \sum_i (\mathbf{E}[r_i])^2$. -/
theorem nearOneApprox_eq_repaired {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ≠ 0) {r : ι → Ω → ℝ}
    (hr : ∀ i, MemLp (r i) 2 μ) :
    nearOneApprox (Fintype.card ι) α (∑ i : ι, ∫ ω, r i ω ∂μ) (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ)
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) =
      (1 / α) * (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, variance (r i) μ) +
        (1 / (Fintype.card ι : ℝ) ^ 2) *
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, covariance (r p.1) (r p.2) μ) +
        ((1 - α) / α) * (1 / (Fintype.card ι : ℝ) ^ 2) * (∑ i : ι, (∫ ω, r i ω ∂μ) ^ 2) := by
  obtain ⟨hvar, hcov, hsq⟩ := sum_variance_and_cov_offDiag hr
  rw [nearOneApprox_def, hvar, hcov, mul_pow, hsq]; field_simp [hα]; ring

/-- Counterexample showing `paperNearOneExpanded` disagrees with `nearOneApprox` due to the
`1 / N` vs `1 / N^2` factor: on `Fin 2 → Bool` with `α = 2/3` and `r_i ≡ 1`, `nearOneApprox`
equals `1/4` while `paperNearOneExpanded` equals `1/2`. -/
theorem nearOneApprox_paper_counterexample :
    let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    let μ := bernoulliHomMeasure (Fin 2) p
    let r : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ _ ↦ 1
    nearOneApprox 2 (p : ℝ) (∑ i : Fin 2, ∫ ω, r i ω ∂μ) (∑ i : Fin 2, ∫ ω, r i ω ^ 2 ∂μ)
        (∑ q ∈ (Finset.univ : Finset (Fin 2)).offDiag, ∫ ω, r q.1 ω * r q.2 ω ∂μ) =
      (1 / 4 : ℝ) ∧
    paperNearOneExpanded 2 (p : ℝ) (∑ i : Fin 2, variance (r i) μ)
        (∑ q ∈ (Finset.univ : Finset (Fin 2)).offDiag, covariance (r q.1) (r q.2) μ)
        (∑ i : Fin 2, (∫ ω, r i ω ∂μ) ^ 2) =
      (1 / 2 : ℝ) ∧
    (1 / 4 : ℝ) ≠ 1 / 2 := by
  intro p μ r
  have hp : (p : ℝ) = 2 / 3 := rfl
  have hcard2 : (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)).card = 2 := by decide
  have hvar0 : ∀ i : Fin 2, variance (r i) μ = 0 := fun i ↦ by
    rw [variance_eq_sub (memLp_const 1)]
    change (∫ _ : Fin 2 → Bool, (1 : ℝ) ^ 2 ∂μ) - (∫ _ : Fin 2 → Bool, (1 : ℝ) ∂μ) ^ 2 = 0; simp
  have hcov0 : ∀ q : Fin 2 × Fin 2, covariance (r q.1) (r q.2) μ = 0 := fun q ↦ by
    rw [covariance_eq_sub (memLp_const 1) (memLp_const 1)]
    change (∫ _ : Fin 2 → Bool, (1 : ℝ) * 1 ∂μ) -
      (∫ _ : Fin 2 → Bool, (1 : ℝ) ∂μ) * (∫ _ : Fin 2 → Bool, (1 : ℝ) ∂μ) = 0; simp
  refine ⟨?_, ?_, by norm_num⟩
  · rw [nearOneApprox_def]; simp only [r, integral_const, probReal_univ, one_smul, one_pow,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard2, nsmul_eq_mul, hp]
    norm_num
  · rw [paperNearOneExpanded_def]
    simp only [hvar0, hcov0, Finset.sum_const_zero, mul_zero, zero_add]
    simp only [r, integral_const, probReal_univ, one_smul, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp]; norm_num

/-- Repaired single-epoch second-order Taylor variance formula under uniform weights, obtained by
specializing `moderateNVarianceRepaired` to deterministic fields. -/
noncomputable def singleEpochVarianceRepaired (N : ℕ) (α sumR2 sumROff : ℝ) : ℝ :=
  ((1 - α) / α) * (1 / (N : ℝ) ^ 2) *
      (1 + (1 / (N : ℝ)) * ((2 * α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((3 * α ^ 2 - 5 * α + 1) / α ^ 2) -
        (1 / (N : ℝ) ^ 3) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumR2 -
    ((1 - α) / α) * (1 / (N : ℝ) ^ 3) *
      (1 + (1 / (N : ℝ)) * ((3 * α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumROff

/-- Definitional equation for `singleEpochVarianceRepaired`. -/
theorem singleEpochVarianceRepaired_def (N : ℕ) (α sumR2 sumROff : ℝ) :
    singleEpochVarianceRepaired N α sumR2 sumROff =
      ((1 - α) / α) * (1 / (N : ℝ) ^ 2) * (1 + (1 / (N : ℝ)) * ((2 * α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((3 * α ^ 2 - 5 * α + 1) / α ^ 2) -
        (1 / (N : ℝ) ^ 3) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumR2 -
      ((1 - α) / α) * (1 / (N : ℝ) ^ 3) * (1 + (1 / (N : ℝ)) * ((3 * α - 1) / α) +
        (1 / (N : ℝ) ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumROff := by rfl

/-- Literal single-epoch variance expression from the Simplifications section of the manuscript. -/
noncomputable def paperEq43Formula (N : ℕ) (α sumR2 sumROff : ℝ) : ℝ :=
  ((1 - α) / α) * (1 / (N : ℝ) ^ 2) *
      (1 + (1 / (N : ℝ)) * ((2 * α - 1) / α) -
        (1 / (N : ℝ) ^ 2) * ((α ^ 2 + α - 1) / α ^ 2) +
        (1 / (N : ℝ) ^ 3) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumR2 -
    ((1 - α) / α) * (1 / (N : ℝ) ^ 3) *
      (1 + (1 / (N : ℝ)) * ((7 * α - 5) / α) -
        (1 / (N : ℝ) ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumROff

/-- Definitional equation for `paperEq43Formula`. -/
theorem paperEq43Formula_def (N : ℕ) (α sumR2 sumROff : ℝ) :
    paperEq43Formula N α sumR2 sumROff =
      ((1 - α) / α) * (1 / (N : ℝ) ^ 2) * (1 + (1 / (N : ℝ)) * ((2 * α - 1) / α) -
        (1 / (N : ℝ) ^ 2) * ((α ^ 2 + α - 1) / α ^ 2) +
        (1 / (N : ℝ) ^ 3) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumR2 -
      ((1 - α) / α) * (1 / (N : ℝ) ^ 3) * (1 + (1 / (N : ℝ)) * ((7 * α - 5) / α) -
        (1 / (N : ℝ) ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumROff := by rfl

private lemma moderateNVarianceRepaired_eq_singleEpochVarianceRepaired {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα : α ≠ 0) {sumEr sumR2 sumROff : ℝ} (hsq : sumEr ^ 2 = sumR2 + sumROff) :
    moderateNVarianceRepaired N α sumEr sumR2 sumROff =
      singleEpochVarianceRepaired N α sumR2 sumROff := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [moderateNVarianceRepaired_def, singleEpochVarianceRepaired_def,
    show ((1 / (N : ℝ)) * sumEr) ^ 2 = (1 / (N : ℝ) ^ 2) * (sumR2 + sumROff) by rw [← hsq]; ring]
  field_simp [hα, hN0]; ring

/-- Exact single-epoch second-order Taylor variance under uniform weights for a deterministic
spatial field `r : ι → ℝ`. -/
theorem variance_secondOrderTaylor_singleEpoch_eq {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ≠ 0)
    {s : ι → Ω → ℝ} (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (r : ι → ℝ) :
    variance (fun ω ↦ secondOrderTaylor
        (∫ ω', weightedNumerator (uniformWeight ι) s (fun i _ ↦ r i) ω' ∂μ)
        (∫ ω', weightedDenominator (uniformWeight ι) s ω' ∂μ)
        (weightedNumerator (uniformWeight ι) s (fun i _ ↦ r i) ω)
        (weightedDenominator (uniformWeight ι) s ω)) μ =
      singleEpochVarianceRepaired (Fintype.card ι) α
        (∑ i : ι, r i ^ 2) (∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2) := by
  rw [variance_secondOrderTaylor_uniformWeight_eq hα hs_indep hs
    (fun i ↦ memLp_const (r i)) (indepFun_const_left r _)]
  simp only [integral_const, probReal_univ, one_smul]
  refine moderateNVarianceRepaired_eq_singleEpochVarianceRepaired Fintype.card_pos hα ?_
  rw [sq, Finset.sum_mul_sum, sum_split_diag_offDiag Finset.univ (fun i j ↦ r i * r j)]
  simp_rw [← sq]

/-- `singleEpochVarianceRepaired` vanishes identically on any spatially constant deterministic field
$r_i \equiv c$ for $N \ge 1$ and $\alpha \neq 0$. -/
theorem singleEpochVarianceRepaired_const_eq_zero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α ≠ 0)
    (c : ℝ) :
    singleEpochVarianceRepaired N α ((N : ℝ) * c ^ 2) ((N : ℝ) * ((N : ℝ) - 1) * c ^ 2) = 0 := by
  rw [← moderateNVarianceRepaired_eq_singleEpochVarianceRepaired hN hα (sumEr := (N : ℝ) * c)
    (by ring)]
  exact moderateNVarianceRepaired_const_field_eq_zero hN hα c

/-- Exact algebraic discrepancy between `singleEpochVarianceRepaired` and `paperEq43Formula` for
$N \ge 1$ and $\alpha \neq 0$. -/
theorem singleEpochVarianceRepaired_sub_paperEq43Formula {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα : α ≠ 0) (sumR2 sumROff : ℝ) :
    singleEpochVarianceRepaired N α sumR2 sumROff - paperEq43Formula N α sumR2 sumROff =
      ((1 - α) / α) * (1 / (N : ℝ) ^ 4) *
          (4 * (α - 1) / α - (2 / (N : ℝ)) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumR2 -
        ((1 - α) / α) * (1 / (N : ℝ) ^ 4) *
          (4 * (1 - α) / α + (2 / (N : ℝ)) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * sumROff := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [singleEpochVarianceRepaired_def, paperEq43Formula_def]; field_simp [hα, hN0]; ring

/-- Standing-assumption-compliant counterexample to `paperEq43Formula`: on `Fin 2 → Bool` with
$\alpha = 2/3 > 1/2$ and constant field $r_i \equiv 1$, true variance is `0`, whereas
`paperEq43Formula` gives `5 / 32 ≠ 0`. -/
theorem paperEq43Formula_counterexample :
    let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    let μ := bernoulliHomMeasure (Fin 2) p
    let s : Fin 2 → (Fin 2 → Bool) → ℝ := boolIndicator
    let r : Fin 2 → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ ∧ (1 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 1 ∧
      iIndepFun s μ ∧ (∀ i, IsBernoulliIndicator μ (p : ℝ) (s i)) ∧
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator (uniformWeight (Fin 2)) s (fun i _ ↦ r i) ω' ∂μ)
          (∫ ω', weightedDenominator (uniformWeight (Fin 2)) s ω' ∂μ)
          (weightedNumerator (uniformWeight (Fin 2)) s (fun i _ ↦ r i) ω)
          (weightedDenominator (uniformWeight (Fin 2)) s ω)) μ = 0 ∧
      paperEq43Formula 2 (p : ℝ) (∑ i : Fin 2, r i ^ 2)
          (∑ q ∈ (Finset.univ : Finset (Fin 2)).offDiag, r q.1 * r q.2) = (5 / 32 : ℝ) ∧
      (5 / 32 : ℝ) ≠ 0 := by
  intro p μ s r
  have hp : (p : ℝ) = 2 / 3 := rfl
  have hs_ind := iIndepFun_boolIndicator (Fin 2) p
  have hs_bern := fun i ↦ isBernoulliIndicator_boolIndicator (Fin 2) p i
  have hcard2 : (Finset.univ.offDiag : Finset (Fin 2 × Fin 2)).card = 2 := by decide
  refine ⟨inferInstance, by norm_num [hp], by norm_num [hp], hs_ind, hs_bern, ?_, ?_, by norm_num⟩
  · rw [variance_secondOrderTaylor_singleEpoch_eq (by norm_num [hp]) hs_ind hs_bern r]
    simp only [r, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hcard2, nsmul_eq_mul]
    have hc := singleEpochVarianceRepaired_const_eq_zero (N := 2) (by norm_num)
      (by norm_num [hp] : (p : ℝ) ≠ 0) 1
    norm_num [hp] at hc; exact hc
  · rw [paperEq43Formula_def]; simp only [r, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hcard2, nsmul_eq_mul, hp]; norm_num

/-- Exact relation between the leading single-epoch approximation
$\frac{1-\alpha}{\alpha} \frac{1}{N^2}\bigl(\sum_i r_i^2 - \frac{1}{N} \sum_{i \ne j} r_i r_j\bigr)$
and $\frac{1-\alpha}{\alpha} \frac{1}{N} \sigma_s^2$: they differ only by
$\frac{1-\alpha}{\alpha} \frac{1}{N^3} \sum_i r_i^2$. -/
theorem singleEpoch_leading_approx_eq {ι : Type*} [Fintype ι] [Nonempty ι] (α : ℝ) (r : ι → ℝ) :
    ((1 - α) / α) * (1 / (Fintype.card ι : ℝ) ^ 2) *
        ((∑ i : ι, r i ^ 2) - (1 / (Fintype.card ι : ℝ)) *
          ∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2) =
      ((1 - α) / α) * (1 / (Fintype.card ι : ℝ)) * spatialVariance r +
        ((1 - α) / α) * (1 / (Fintype.card ι : ℝ) ^ 3) * ∑ i : ι, r i ^ 2 := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : ∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2 =
      (∑ i : ι, r i) ^ 2 - ∑ i : ι, r i ^ 2 := by
    have h := sum_split_diag_offDiag (Finset.univ : Finset ι) (fun i j ↦ r i * r j)
    rw [← Finset.sum_mul_sum, ← sq] at h; simp_rw [← sq] at h; linarith
  rw [hsplit, spatialVariance_def]; field_simp [hN0]; ring

/-- Section 4 exact factorization of the single-epoch variance `singleEpochVarianceRepaired`
around the Eq. (50) leading formula $\frac{1 - \alpha}{\alpha} \frac{1}{N} \sigma_s^2$:
their ratio is $1 + \frac{1}{N}\frac{3\alpha - 1}{\alpha} +
\frac{1}{N^2}\frac{6\alpha^2 - 6\alpha + 1}{\alpha^2}$ independently of the field $r$. -/
theorem singleEpochVarianceRepaired_eq_mul_spatialVariance {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℝ} (hα : α ≠ 0) (r : ι → ℝ) :
    singleEpochVarianceRepaired (Fintype.card ι) α (∑ i : ι, r i ^ 2)
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2) =
      (1 + (1 / (Fintype.card ι : ℝ)) * ((3 * α - 1) / α) +
          (1 / (Fintype.card ι : ℝ) ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) *
        (((1 - α) / α) * (1 / (Fintype.card ι : ℝ)) * spatialVariance r) := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : ∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2 =
      (∑ i : ι, r i) ^ 2 - ∑ i : ι, r i ^ 2 := by
    have h := sum_split_diag_offDiag (Finset.univ : Finset ι) (fun i j ↦ r i * r j)
    rw [← Finset.sum_mul_sum, ← sq] at h; simp_rw [← sq] at h; linarith
  rw [singleEpochVarianceRepaired_def, hsplit, spatialVariance_def]
  field_simp [hα, hN0]; ring

/-- Section 4 relative-error bound for the Eq. (50) single-epoch approximation
(`manuscript_arXiv.tex`, lines 1085–1094): for $0 < \alpha < 1$ and any non-constant spatial field
($\sigma_s^2 > 0$), the relative error
$|\mathrm{Var}(T_2) - \sigma_{\mathrm{Eq.(50)}}^2| / \sigma_{\mathrm{Eq.(50)}}^2$ is bounded by
$\frac{2}{N \alpha} + \frac{1}{N^2 \alpha^2}$. -/
theorem singleEpochVarianceRepaired_relError_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ι → ℝ} (hr : 0 < spatialVariance r) :
    let N : ℝ := Fintype.card ι
    let eq50 : ℝ := ((1 - α) / α) * (1 / N) * spatialVariance r
    |singleEpochVarianceRepaired (Fintype.card ι) α (∑ i : ι, r i ^ 2)
          (∑ p ∈ (Finset.univ : Finset ι).offDiag, r p.1 * r p.2) - eq50| / eq50 ≤
        2 / (N * α) + 1 / (N ^ 2 * α ^ 2) := by
  intro N eq50
  have hN0 : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have heq50_pos : 0 < eq50 :=
    mul_pos (mul_pos (div_pos (sub_pos.mpr hα1) hα0) (one_div_pos.mpr hN0)) hr
  rw [singleEpochVarianceRepaired_eq_mul_spatialVariance hα0.ne' r]
  have hsub : (1 + (1 / N) * ((3 * α - 1) / α) +
        (1 / N ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * eq50 - eq50 =
      ((1 / N) * ((3 * α - 1) / α) + (1 / N ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)) * eq50 := by
    ring
  rw [hsub, abs_mul, abs_of_pos heq50_pos, mul_div_cancel_right₀ _ heq50_pos.ne']
  have h3α : |3 * α - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h6α : |6 * α ^ 2 - 6 * α + 1| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (α - 1 / 2)], by nlinarith⟩
  calc |((1 / N) * ((3 * α - 1) / α) + (1 / N ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2))|
      ≤ |(1 / N) * ((3 * α - 1) / α)| + |(1 / N ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2)| :=
        abs_add_le _ _
    _ = |3 * α - 1| / (N * α) + |6 * α ^ 2 - 6 * α + 1| / (N ^ 2 * α ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hN0),
          abs_of_pos (one_div_pos.mpr (pow_pos hN0 2)), abs_div, abs_div, abs_of_pos hα0,
          abs_of_pos (pow_pos hα0 2)]; ring
    _ ≤ 2 / (N * α) + 1 / (N ^ 2 * α ^ 2) :=
        add_le_add (div_le_div_of_nonneg_right h3α (by positivity))
          (div_le_div_of_nonneg_right h6α (by positivity))

/-- Large-`N` scaling of `singleEpochVarianceRepaired`: under uniform field bounds
`|r N i| ≤ M`, `N * singleEpochVarianceRepaired N α ... - ((1 - α) / α) * spatialVariance (r N)`
converges to `0`. -/
theorem tendsto_N_mul_singleEpochVarianceRepaired {α M : ℝ} (hα : α ≠ 0) (r : ∀ N, Fin N → ℝ)
    (hbound : ∀ N i, |r N i| ≤ M) :
    Tendsto (fun N : ℕ ↦
        (N : ℝ) * singleEpochVarianceRepaired N α (∑ i : Fin N, r N i ^ 2)
            (∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, r N p.1 * r N p.2) -
          ((1 - α) / α) * spatialVariance (r N))
      atTop (𝓝 0) := by
  let corr : ℕ → ℝ := fun N ↦ ((1 - α) / α) *
    ((1 / (N : ℝ)) * ((3 * α - 1) / α) + (1 / (N : ℝ) ^ 2) * ((6 * α ^ 2 - 6 * α + 1) / α ^ 2))
  have hev : (fun N : ℕ ↦
      (N : ℝ) * singleEpochVarianceRepaired N α (∑ i : Fin N, r N i ^ 2)
          (∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag, r N p.1 * r N p.2) -
        ((1 - α) / α) * spatialVariance (r N)) =ᶠ[atTop]
      fun N ↦ spatialVariance (r N) * corr N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hse := singleEpochVarianceRepaired_eq_mul_spatialVariance hα (r N)
    rw [Fintype.card_fin] at hse; rw [hse]
    dsimp only [corr]; field_simp [hN0]; ring
  refine Tendsto.congr' hev.symm (tendsto_zero_of_bdd_mul_tendsto_zero (C := M ^ 2) ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [abs_of_nonneg (spatialVariance_nonneg _), spatialVariance_def, Fintype.card_fin]
    calc (N : ℝ)⁻¹ * (∑ i : Fin N, r N i ^ 2) - ((N : ℝ)⁻¹ * ∑ i : Fin N, r N i) ^ 2
        ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, r N i ^ 2) := sub_le_self _ (sq_nonneg _)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound N i) 2) (by positivity)
      _ = M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN0]
  · have h1 := tendsto_inv_pow_atTop_zero (d := 1) le_rfl
    have h2 := tendsto_inv_pow_atTop_zero (d := 2) (by norm_num)
    simp only [pow_one, one_div] at h1 h2
    simpa [corr] using ((h1.mul_const ((3 * α - 1) / α)).add
      (h2.mul_const ((6 * α ^ 2 - 6 * α + 1) / α ^ 2))).const_mul ((1 - α) / α)

/-- Large-`N` single-epoch spatial-variance limit on the canonical homogeneous Bernoulli product
space: for any $p \in (0, 1]$ and uniformly bounded deterministic fields $|r_N(i)| \le M$,
$N \mathrm{Var}(T_2) - \frac{1 - p}{p} \sigma_s^2(r_N) \to 0$. -/
theorem tendsto_N_mul_variance_secondOrderTaylor_singleEpoch (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) {M : ℝ} (r : ∀ N, Fin N → ℝ) (hbound : ∀ N i, |r N i| ≤ M) :
    Tendsto (fun N : ℕ ↦
        (N : ℝ) * variance (fun ω ↦ secondOrderTaylor
            (∫ ω', weightedNumerator (uniformWeight (Fin N)) boolIndicator (fun i _ ↦ r N i) ω'
              ∂(bernoulliHomMeasure (Fin N) p))
            (∫ ω', weightedDenominator (uniformWeight (Fin N)) boolIndicator ω'
              ∂(bernoulliHomMeasure (Fin N) p))
            (weightedNumerator (uniformWeight (Fin N)) boolIndicator (fun i _ ↦ r N i) ω)
            (weightedDenominator (uniformWeight (Fin N)) boolIndicator ω))
          (bernoulliHomMeasure (Fin N) p) -
          ((1 - (p : ℝ)) / (p : ℝ)) * spatialVariance (r N))
      atTop (𝓝 0) := by
  refine (tendsto_N_mul_singleEpochVarianceRepaired hp0.ne' r hbound).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [variance_secondOrderTaylor_singleEpoch_eq hp0.ne' (iIndepFun_boolIndicator (Fin N) p)
    (fun i ↦ isBernoulliIndicator_boolIndicator (Fin N) p i) (r N), Fintype.card_fin]

/-- Explicit $O(1/N)$, $O(1/N^2)$, and $O(1/N^3)$ bounds on every correction term in
`moderateNVarianceRepaired` for $N \ge 1$ and $0 < \alpha \le 1$. -/
theorem eq38_correction_bounds {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    |(1 / (N : ℝ)) * ((α - 1) / α)| = (1 - α) / ((N : ℝ) * α) ∧
      |(1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α)| ≤
        (1 - α) / ((N : ℝ) ^ 2 * α ^ 2) ∧
      |(3 / (N : ℝ)) * ((α - 1) / α)| = 3 * ((1 - α) / ((N : ℝ) * α)) ∧
      |(1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α)| ≤
        4 * ((1 - α) / ((N : ℝ) ^ 2 * α ^ 2)) ∧
      |(2 / (N : ℝ)) * ((α - 1) / α)| = 2 * ((1 - α) / ((N : ℝ) * α)) ∧
      |(3 / (N : ℝ) ^ 2) * ((α - 1) / α) ^ 2| ≤ 3 * ((1 - α) / ((N : ℝ) ^ 2 * α ^ 2)) ∧
      |(1 / (N : ℝ) ^ 3) * ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2| ≤
        (1 - α) / ((N : ℝ) ^ 3 * α ^ 3) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have habs_sub : |α - 1| = 1 - α := by rw [abs_of_nonpos (sub_nonpos.mpr hα1), neg_sub]
  have h2α : |2 * α - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h6α : |6 * α - 4| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (1 - α) ^ 2 ≤ 1 - α := by nlinarith
  have hpoly : |6 * α ^ 2 - 6 * α + 1| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (α - 1 / 2)], by nlinarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N), abs_div, abs_of_pos hα0,
      habs_sub]; ring
  · calc |(1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α)|
        = ((1 - α) / ((N : ℝ) ^ 2 * α ^ 2)) * |2 * α - 1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ) ^ 2),
              abs_div, abs_div, abs_of_pos hα0, habs_sub]; ring
      _ ≤ (1 - α) / ((N : ℝ) ^ 2 * α ^ 2) := by
            simpa using mul_le_mul_of_nonneg_left h2α (by positivity)
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / N), abs_div, abs_of_pos hα0,
      habs_sub]; ring
  · calc |(1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α)|
        = ((1 - α) / ((N : ℝ) ^ 2 * α ^ 2)) * |6 * α - 4| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ) ^ 2),
              abs_div, abs_div, abs_of_pos hα0, habs_sub]; ring
      _ ≤ 4 * ((1 - α) / ((N : ℝ) ^ 2 * α ^ 2)) := by
            simpa [mul_comm] using mul_le_mul_of_nonneg_left h6α (by positivity)
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / N), abs_div, abs_of_pos hα0,
      habs_sub]; ring
  · calc |(3 / (N : ℝ) ^ 2) * ((α - 1) / α) ^ 2|
        = 3 * ((1 - α) ^ 2 / ((N : ℝ) ^ 2 * α ^ 2)) := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (N : ℝ) ^ 2),
              abs_pow, abs_div, abs_of_pos hα0, habs_sub]; ring
      _ ≤ 3 * ((1 - α) / ((N : ℝ) ^ 2 * α ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by positivity)) (by norm_num)
  · calc |(1 / (N : ℝ) ^ 3) * ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2|
        = ((1 - α) / ((N : ℝ) ^ 3 * α ^ 3)) * |6 * α ^ 2 - 6 * α + 1| := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ) ^ 3),
              abs_div, abs_of_pos hα0, abs_of_pos (pow_pos hα0 2), abs_of_nonneg h1α]; ring
      _ ≤ (1 - α) / ((N : ℝ) ^ 3 * α ^ 3) := by
            simpa using mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Every correction term in `moderateNVarianceRepaired` vanishes as `N → ∞` for fixed `α`. -/
theorem tendsto_eq38_correction_atTop (α : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ((α - 1) / α)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (3 / (N : ℝ)) * ((α - 1) / α)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (2 / (N : ℝ)) * ((α - 1) / α)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (3 / (N : ℝ) ^ 2) * ((α - 1) / α) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ 3) * ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2)
        atTop (𝓝 0) := by
  have hc : ∀ (d : ℕ) (_ : 1 ≤ d) (c : ℝ),
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ) ^ d) * c) atTop (𝓝 0) := fun d hd c ↦ by
    simpa only [zero_mul] using (tendsto_inv_pow_atTop_zero hd).mul_const c
  refine ⟨by simpa only [pow_one] using hc 1 le_rfl _,
    by simpa only [mul_assoc] using hc 2 (by norm_num) _,
    (hc 1 le_rfl (3 * ((α - 1) / α))).congr (fun N ↦ by ring),
    by simpa only [mul_assoc] using hc 2 (by norm_num) _,
    (hc 1 le_rfl (2 * ((α - 1) / α))).congr (fun N ↦ by ring),
    (hc 2 (by norm_num) (3 * ((α - 1) / α) ^ 2)).congr (fun N ↦ by ring),
    (hc 3 (by norm_num) (((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2)).congr
      (fun N ↦ by ring)⟩

/-- Every correction term in `moderateNVarianceRepaired` vanishes as `α → 1` for any fixed `N`. -/
theorem tendsto_eq38_correction_near_one (N : ℕ) :
    Tendsto (fun α : ℝ ↦ (1 / (N : ℝ)) * ((α - 1) / α)) (𝓝 1) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((2 * α - 1) / α))
        (𝓝 1) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ (3 / (N : ℝ)) * ((α - 1) / α)) (𝓝 1) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ (1 / (N : ℝ) ^ 2) * ((α - 1) / α) * ((6 * α - 4) / α))
        (𝓝 1) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ (2 / (N : ℝ)) * ((α - 1) / α)) (𝓝 1) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ (3 / (N : ℝ) ^ 2) * ((α - 1) / α) ^ 2) (𝓝 1) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ (1 / (N : ℝ) ^ 3) * ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2)
        (𝓝 1) (𝓝 0) := by
  have hc : ∀ a b : ℝ, ContinuousAt (fun α : ℝ ↦ (a * α - b) / α) 1 := fun _ _ ↦ by
    fun_prop (discharger := norm_num)
  have h7 : ContinuousAt (fun α : ℝ ↦ ((1 - α) / α) * (6 * α ^ 2 - 6 * α + 1) / α ^ 2) 1 := by
    fun_prop (discharger := norm_num)
  exact ⟨by simpa using (hc 1 1).tendsto.const_mul (1 / (N : ℝ)),
    by simpa [mul_assoc] using ((hc 1 1).mul (hc 2 1)).tendsto.const_mul ((N : ℝ) ^ 2)⁻¹,
    by simpa using (hc 1 1).tendsto.const_mul (3 / (N : ℝ)),
    by simpa [mul_assoc] using ((hc 1 1).mul (hc 6 4)).tendsto.const_mul ((N : ℝ) ^ 2)⁻¹,
    by simpa using (hc 1 1).tendsto.const_mul (2 / (N : ℝ)),
    by simpa using ((hc 1 1).pow 2).tendsto.const_mul (3 / (N : ℝ) ^ 2),
    by simpa [mul_div_assoc, mul_assoc] using h7.tendsto.const_mul ((N : ℝ) ^ 3)⁻¹⟩

/-- Intended-domain 4-site witness on `Fin 4 → Bool` with `p = 2 / 3 > 1 / 2` and non-constant
deterministic field `r i = i + 1`: verifies all main asymptotic and moderate-`N` hypotheses,
`spatialVariance = 5 / 4 > 0`, exact variance `425 / 2048`, and squared standardized deviation `8`.
-/
theorem asymptotics_four_site_witness :
    let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    let μ := bernoulliHomMeasure (Fin 4) p
    let β := uniformWeight (Fin 4)
    let s : Fin 4 → (Fin 4 → Bool) → ℝ := boolIndicator
    let rDet : Fin 4 → ℝ := fun i ↦ (i : ℝ) + 1
    let r : Fin 4 → (Fin 4 → Bool) → ℝ := fun i _ ↦ rDet i
    Nontrivial (Fin 4) ∧ IsProbabilityMeasure μ ∧
      (1 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 1 ∧ (p : ℝ) ≠ 0 ∧
      (∀ i, 0 < β i) ∧ ∑ i, β i = 1 ∧
      iIndepFun s μ ∧ (∀ i, IsBernoulliIndicator μ (p : ℝ) (s i)) ∧
      (∀ i, MemLp (r i) 2 μ) ∧ IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ ∧
      spatialVariance rDet = (5 / 4 : ℝ) ∧ (0 : ℝ) < spatialVariance rDet ∧
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator β s r ω' ∂μ)
          (∫ ω', weightedDenominator β s ω' ∂μ)
          (weightedNumerator β s r ω) (weightedDenominator β s ω)) μ =
        moderateNVarianceRepaired 4 (p : ℝ) (∑ i : Fin 4, ∫ ω, r i ω ∂μ)
          (∑ i : Fin 4, ∫ ω, r i ω ^ 2 ∂μ)
          (∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, ∫ ω, r q.1 ω * r q.2 ω ∂μ) ∧
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator β s r ω' ∂μ)
          (∫ ω', weightedDenominator β s ω' ∂μ)
          (weightedNumerator β s r ω) (weightedDenominator β s ω)) μ =
        singleEpochVarianceRepaired 4 (p : ℝ) (∑ i : Fin 4, rDet i ^ 2)
          (∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, rDet q.1 * rDet q.2) ∧
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator β s r ω' ∂μ)
          (∫ ω', weightedDenominator β s ω' ∂μ)
          (weightedNumerator β s r ω) (weightedDenominator β s ω)) μ = (425 / 2048 : ℝ) ∧
      ((2 * (p : ℝ) - (p : ℝ)) / Real.sqrt (variance (weightedDenominator β s) μ)) ^ 2 = 8 := by
  intro p μ β s rDet r
  have hp : (p : ℝ) = 2 / 3 := rfl
  have hs_ind := iIndepFun_boolIndicator (Fin 4) p
  have hs_bern := fun i ↦ isBernoulliIndicator_boolIndicator (Fin 4) p i
  have hr_mem : ∀ i, MemLp (r i) 2 μ := fun i ↦ memLp_const (rDet i)
  have hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ := indepFun_const_left rDet _
  have hsum_r : ∑ i : Fin 4, rDet i = 10 := by simp only [rDet, Fin.sum_univ_four]; norm_num
  have hsum_r2 : ∑ i : Fin 4, rDet i ^ 2 = 30 := by simp only [rDet, Fin.sum_univ_four]; norm_num
  have hsum_roff : ∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, rDet q.1 * rDet q.2 = 70 := by
    have h := sum_split_diag_offDiag (Finset.univ : Finset (Fin 4)) (fun i j ↦ rDet i * rDet j)
    rw [← Finset.sum_mul_sum, ← sq, hsum_r] at h; simp_rw [← sq, hsum_r2] at h; linarith
  have hsv : spatialVariance rDet = (5 / 4 : ℝ) := by
    rw [spatialVariance_def, Fintype.card_fin, hsum_r, hsum_r2]; norm_num
  have hmod :
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator β s r ω' ∂μ) (∫ ω', weightedDenominator β s ω' ∂μ)
          (weightedNumerator β s r ω) (weightedDenominator β s ω)) μ =
        moderateNVarianceRepaired 4 (p : ℝ) (∑ i : Fin 4, ∫ ω, r i ω ∂μ)
          (∑ i : Fin 4, ∫ ω, r i ω ^ 2 ∂μ)
          (∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, ∫ ω, r q.1 ω * r q.2 ω ∂μ) := by
    dsimp only [β]
    exact variance_secondOrderTaylor_uniformWeight_eq (by norm_num [hp]) hs_ind hs_bern hr_mem hrs
  have hse :
      variance (fun ω ↦ secondOrderTaylor
          (∫ ω', weightedNumerator β s r ω' ∂μ) (∫ ω', weightedDenominator β s ω' ∂μ)
          (weightedNumerator β s r ω) (weightedDenominator β s ω)) μ =
        singleEpochVarianceRepaired 4 (p : ℝ) (∑ i : Fin 4, rDet i ^ 2)
          (∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag, rDet q.1 * rDet q.2) := by
    dsimp only [β, r]
    exact variance_secondOrderTaylor_singleEpoch_eq (by norm_num [hp]) hs_ind hs_bern rDet
  exact ⟨inferInstance, inferInstance, by norm_num [hp], by norm_num [hp], by norm_num [hp],
    fun i ↦ uniformWeight_pos (Fin 4) i, sum_uniformWeight (Fin 4), hs_ind, hs_bern, hr_mem,
    hrs, hsv, by rw [hsv]; norm_num, hmod, hse,
    by rw [hse, singleEpochVarianceRepaired_def, hsum_r2, hsum_roff, hp]; norm_num,
    by rw [standardized_deviation_sq_eq hs_ind hs_bern (by norm_num [hp]) (by norm_num [hp]),
      Fintype.card_fin, hp]; norm_num⟩

end SimplificationsAndSection4

end Papers.arxiv_2304_04249
