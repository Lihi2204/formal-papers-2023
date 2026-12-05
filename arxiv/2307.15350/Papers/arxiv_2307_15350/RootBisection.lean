module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import PaperLib.Analysis.Polynomial.Norm
public import Papers.arxiv_2307_15350.RealRoots

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Instances.Matrix
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Lagrange Root Bounds, Mahler Separation, and Grid-Bisection Root Isolation

Numerical polynomial root isolation for `arXiv:2307.15350v1`
(`arXiv_version.tex`, Section 4.2):

## Main declarations

- **Lagrange bound**: `lagrangeBound`, `lagrangeBound_def`, `one_le_lagrangeBound`,
  `lagrangeBound_pos`, `abs_le_lagrangeBound`, `mem_Ioo_neg_lagrangeBound_add_one`,
  `tendsto_lagrangeBound`, `lagrangeBound_missing_const_counterexample`.
- **Mahler root separation**: `realRootSepBound`, `realRootSepBound_def`, `realRootSepBound_pos`,
  `realRootSepBound_le_norm_sub`, `realRootSepBound_le_abs_sub`, `tendsto_realRootSepBound`,
  `rump_unsigned_discr_neg_counterexample`.
- **Grid-bisection root isolation**: `bisectStep`, `bisectStep_def`, `bisectStep_apply`,
  `bisectApprox`, `bisectApprox_def`, `bisectApprox_zero`, `bisectApprox_succ`,
  `bisectApprox_mem_Ioo_and_abs_sub_le`, `abs_bisectApprox_sub_le`,
  `abs_bisectApprox_sub_le_div_pow`, `gridPoint`, `gridPoint_def`, `gridPoint_zero`,
  `gridPoint_self`, `gridPoint_strictMono`, `gridSubintervalApprox`, `gridSubintervalApprox_def`,
  `gridRootApprox`, `gridRootApprox_def`, `gridBisectStepCount`, `gridBisectStepCount_def`,
  `gridRootApprox_spec_of_subset_Icc`, `gridRootApprox_spec`, `gridRootApprox_lagrange_mahler`,
  `exists_grid_numIntervals_of_sep`.

## Source correspondence

- Section 4.2 (lines 564–578): `lagrangeBound`, `abs_le_lagrangeBound`,
  `lagrangeBound_missing_const_counterexample`, `realRootSepBound`, `realRootSepBound_pos`,
  `realRootSepBound_le_abs_sub`, `tendsto_realRootSepBound`,
  `rump_unsigned_discr_neg_counterexample`, `bisectStep`, `bisectApprox`,
  `abs_bisectApprox_sub_le`, `gridRootApprox`, `gridBisectStepCount`, `gridRootApprox_spec`,
  `gridRootApprox_lagrange_mahler`.

## Formalization Notes

1. **Section 4.2 (line 568)**: the Lagrange bound omits `u = 0`, witnessed by `X - C 5` and
   `X ^ 2 - C 4` (`lagrangeBound_missing_const_counterexample`); repaired in
   `abs_le_lagrangeBound`.
2. **Section 4.2 (lines 569–571)**: Rump's root-separation formula omits `|·|` around `D(P)`,
   giving negative values on `X ^ 4 - 1` (`rump_unsigned_discr_neg_counterexample`);
   repaired in `realRootSepBound` and `gridRootApprox_spec`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Metric Topology
open Polynomial

/-! ### Lagrange Bound and Mahler Separation -/

section LagrangeAndMahler

/-- Lagrange's root magnitude bound `max 1 (∑ u < deg P, |coeff u P / leadingCoeff P|)`. -/
def lagrangeBound (P : ℝ[X]) : ℝ :=
  max 1 (∑ u ∈ Finset.range P.natDegree, |P.coeff u / P.leadingCoeff|)

/-- Unfolding equation for `lagrangeBound`. -/
theorem lagrangeBound_def (P : ℝ[X]) :
    lagrangeBound P =
      max 1 (∑ u ∈ Finset.range P.natDegree, |P.coeff u / P.leadingCoeff|) := rfl

/-- `lagrangeBound` is at least `1`. -/
theorem one_le_lagrangeBound (P : ℝ[X]) : 1 ≤ lagrangeBound P := le_max_left _ _

/-- `lagrangeBound` is strictly positive. -/
theorem lagrangeBound_pos (P : ℝ[X]) : 0 < lagrangeBound P :=
  lt_of_lt_of_le zero_lt_one (one_le_lagrangeBound P)

/-- **Lagrange's root bound**: every real root `r` of a nonzero polynomial `P : ℝ[X]` satisfies
`|r| ≤ lagrangeBound P`. -/
theorem abs_le_lagrangeBound {P : ℝ[X]} (hP : P ≠ 0) {r : ℝ} (hr : P.IsRoot r) :
    |r| ≤ lagrangeBound P := by
  by_cases hr1 : |r| ≤ 1
  · exact hr1.trans (one_le_lagrangeBound P)
  · rw [not_le] at hr1
    have hr_ne : r ≠ 0 := fun h ↦ by rw [h, abs_zero] at hr1; linarith
    have hd_pos : 0 < P.natDegree := by
      by_contra h0
      have hd0 := Nat.eq_zero_of_not_pos h0
      have h0_eval := hr.eq_zero
      rw [eq_C_of_natDegree_eq_zero hd0, eval_C] at h0_eval
      exact hP (by rw [eq_C_of_natDegree_eq_zero hd0, h0_eval, C_0])
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hsum : (∑ u ∈ Finset.range P.natDegree, P.coeff u * r ^ u) +
        P.leadingCoeff * r ^ P.natDegree = 0 := by
      have hev := hr.eq_zero
      rwa [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at hev
    have hdiv : r = -∑ u ∈ Finset.range P.natDegree,
        (P.coeff u / P.leadingCoeff) / r ^ (P.natDegree - 1 - u) := by
      have hrpow_ne := mul_ne_zero hlc (pow_ne_zero (P.natDegree - 1) hr_ne)
      have hpow_split : r ^ P.natDegree = r * r ^ (P.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
      have hterm : ∀ u ∈ Finset.range P.natDegree,
          (P.coeff u * r ^ u) / (P.leadingCoeff * r ^ (P.natDegree - 1)) =
            (P.coeff u / P.leadingCoeff) / r ^ (P.natDegree - 1 - u) := fun u hu ↦ by
        have hsplit : r ^ (P.natDegree - 1) = r ^ u * r ^ (P.natDegree - 1 - u) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hu))]
        rw [hsplit]; field_simp [hr_ne, hlc]
      have hzero : (∑ u ∈ Finset.range P.natDegree,
          (P.coeff u * r ^ u) / (P.leadingCoeff * r ^ (P.natDegree - 1))) + r = 0 := by
        rw [← Finset.sum_div]
        calc (∑ u ∈ Finset.range P.natDegree, P.coeff u * r ^ u) /
              (P.leadingCoeff * r ^ (P.natDegree - 1)) + r
            = ((∑ u ∈ Finset.range P.natDegree, P.coeff u * r ^ u) +
                P.leadingCoeff * r ^ P.natDegree) / (P.leadingCoeff * r ^ (P.natDegree - 1)) := by
              rw [hpow_split]; field_simp [hrpow_ne]
          _ = 0 := by rw [hsum, zero_div]
      rw [Finset.sum_congr rfl hterm] at hzero
      linarith
    calc |r| = |-(∑ u ∈ Finset.range P.natDegree,
            (P.coeff u / P.leadingCoeff) / r ^ (P.natDegree - 1 - u))| := congrArg abs hdiv
      _ ≤ ∑ u ∈ Finset.range P.natDegree,
            |(P.coeff u / P.leadingCoeff) / r ^ (P.natDegree - 1 - u)| :=
          (abs_neg _).trans_le (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ u ∈ Finset.range P.natDegree, |P.coeff u / P.leadingCoeff| :=
          Finset.sum_le_sum fun u _ ↦ by
            rw [abs_div, abs_pow]; exact div_le_self (abs_nonneg _) (one_le_pow₀ hr1.le)
      _ ≤ lagrangeBound P := le_max_right _ _

/-- Every real root of a nonzero `P : ℝ[X]` lies in
`(-(lagrangeBound P + 1), lagrangeBound P + 1)`. -/
theorem mem_Ioo_neg_lagrangeBound_add_one {P : ℝ[X]} (hP : P ≠ 0) {r : ℝ} (hr : P.IsRoot r) :
    r ∈ Set.Ioo (-(lagrangeBound P + 1)) (lagrangeBound P + 1) := by
  have h := abs_le.mp (abs_le_lagrangeBound hP hr)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Coefficientwise convergence of polynomials of degree at most `m` to a nonzero polynomial `P`
of degree `m` along filter `l` implies convergence of `lagrangeBound`. -/
theorem tendsto_lagrangeBound {ι : Type*} {l : Filter ι} {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree = m) (hP : P ≠ 0) {P_n : ι → ℝ[X]} (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u))) :
    Tendsto (fun n ↦ lagrangeBound (P_n n)) l (𝓝 (lagrangeBound P)) := by
  have hpm : P.coeff m ≠ 0 := hm ▸ leadingCoeff_ne_zero.mpr hP
  have hsum := tendsto_finsetSum (Finset.range m) fun u hu ↦
    ((htend u (Finset.mem_range.mp hu).le).div (htend m le_rfl) hpm).abs
  have hEq : (fun n ↦ lagrangeBound (P_n n)) =ᶠ[l]
      fun n ↦ max (1 : ℝ) (∑ u ∈ Finset.range m, |(P_n n).coeff u / (P_n n).coeff m|) := by
    filter_upwards [eventually_natDegree_eq_of_tendsto_coeff hm hP hdeg htend] with n ⟨hn_deg, _⟩
    simp [lagrangeBound_def, hn_deg, leadingCoeff]
  have hP_eq : lagrangeBound P =
      max (1 : ℝ) (∑ u ∈ Finset.range m, |P.coeff u / P.coeff m|) := by
    simp [lagrangeBound_def, hm, leadingCoeff]
  rw [hP_eq]
  exact (tendsto_const_nhds.max hsum).congr' hEq.symm

/-- **Counterexample to omitting the constant `u = 0` term in the Lagrange bound**:
both `X - C 5` (degree 1) and `X ^ 2 - C 4` (degree 2) have real roots outside the truncated
bound `max 1 (∑ u ∈ Finset.Ico 1 P.natDegree, |P.coeff u / P.leadingCoeff|)`. -/
theorem lagrangeBound_missing_const_counterexample :
    let P₁ : ℝ[X] := X - C 5
    let P₂ : ℝ[X] := X ^ 2 - C 4
    (P₁.IsRoot 5 ∧
        max (1 : ℝ) (∑ u ∈ Finset.Ico 1 P₁.natDegree, |P₁.coeff u / P₁.leadingCoeff|) < 5) ∧
      (P₂.IsRoot 2 ∧ P₂.IsRoot (-2) ∧
        max (1 : ℝ) (∑ u ∈ Finset.Ico 1 P₂.natDegree, |P₂.coeff u / P₂.leadingCoeff|) < 2) := by
  intro P₁ P₂
  have h1deg : P₁.natDegree = 1 := by dsimp [P₁]; compute_degree!
  have h2deg : P₂.natDegree = 2 := by dsimp [P₂]; compute_degree!
  have h2lead : P₂.leadingCoeff = 1 := by rw [leadingCoeff, h2deg]; simp [P₂]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  refine ⟨⟨by simp [P₁], ?_⟩, ⟨by simp [P₂]; norm_num, by simp [P₂]; norm_num, ?_⟩⟩
  · rw [h1deg]; simp
  · rw [h2deg, h2lead, hIco, Finset.sum_singleton]; simp [P₂]

/-- Mahler-based root separation lower bound on `ℝ[X]`. -/
def realRootSepBound (P : ℝ[X]) : ℝ :=
  if P.natDegree ≤ 1 then 1
  else √3 * √|P.discr| /
    ((P.natDegree : ℝ) ^ (((P.natDegree : ℝ) + 2) / 2) * (P.l1Norm ^ (P.natDegree - 1)))

/-- Unfolding equation for `realRootSepBound`. -/
theorem realRootSepBound_def (P : ℝ[X]) :
    realRootSepBound P =
      if P.natDegree ≤ 1 then 1
      else √3 * √|P.discr| /
        ((P.natDegree : ℝ) ^ (((P.natDegree : ℝ) + 2) / 2) * (P.l1Norm ^ (P.natDegree - 1))) :=
  rfl

/-- For a nonzero separable real polynomial, `realRootSepBound` is strictly positive. -/
theorem realRootSepBound_pos {P : ℝ[X]} (hP : P ≠ 0) (hsep : P.Separable) :
    0 < realRootSepBound P := by
  rw [realRootSepBound_def]
  split_ifs with hdeg
  · exact zero_lt_one
  · have hdeg2 : 2 ≤ P.natDegree := Nat.lt_of_not_ge hdeg
    have hdiscr := (discr_ne_zero_iff hP).mpr hsep
    have hl1 := lt_of_le_of_ne P.l1Norm_nonneg (Ne.symm (mt (l1Norm_eq_zero_iff P).mp hP))
    have hdeg_pos : (0 : ℝ) < P.natDegree := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_two hdeg2
    positivity

/-- Mahler's root separation bound holds for all distinct complex roots of a nonzero real
polynomial `P`. -/
theorem realRootSepBound_le_norm_sub {P : ℝ[X]} (hP : P ≠ 0) {z w : ℂ}
    (hz : aeval z P = 0) (hw : aeval w P = 0) (hzw : z ≠ w) :
    realRootSepBound P ≤ ‖z - w‖ := by
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPℂ : Pℂ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
  have hPℂ_deg : Pℂ.natDegree = P.natDegree := natDegree_map _
  by_cases hdeg : P.natDegree ≤ 1
  · exfalso
    have hcard : Pℂ.roots.toFinset.card ≤ 1 := (Multiset.toFinset_card_le Pℂ.roots).trans
      ((Polynomial.card_roots' Pℂ).trans (hPℂ_deg.le.trans hdeg))
    have h2 : 2 ≤ Pℂ.roots.toFinset.card := by
      rw [← Finset.card_pair hzw]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hPℂ).mpr (by simpa [Pℂ, IsRoot.def] using hz)),
         Finset.singleton_subset_iff.mpr
          (Multiset.mem_toFinset.mpr ((mem_roots hPℂ).mpr (by simpa [Pℂ, IsRoot.def] using hw)))⟩)
    omega
  · have hdeg2 : 2 ≤ P.natDegree := Nat.lt_of_not_ge hdeg
    have hmahler := mahler_root_separation_le_of_mem_rootSet hPℂ hdeg2 hPℂ_deg
      ((mem_rootSet_of_ne hPℂ).mpr (by simpa [Pℂ, eval_map_algebraMap] using hz))
      ((mem_rootSet_of_ne hPℂ).mpr (by simpa [Pℂ, eval_map_algebraMap] using hw)) hzw
    have hdiscr : ‖Pℂ.discr‖ = |P.discr| := by
      rw [discr_map_of_natDegree_eq (algebraMap ℝ ℂ) hPℂ_deg, Complex.coe_algebraMap,
        Complex.norm_real, Real.norm_eq_abs]
    have hl1_eq : Pℂ.l1Norm = P.l1Norm := l1Norm_map P (algebraMap ℝ ℂ) fun x ↦ by
      rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
    have hM_le : Pℂ.mahlerMeasure ≤ P.l1Norm :=
      (mahlerMeasure_le_l2Norm Pℂ).trans ((l2Norm_le_l1Norm Pℂ).trans_eq hl1_eq)
    have hM_pos := mahlerMeasure_pos_of_ne_zero hPℂ
    have hinv_le := (inv_le_inv₀ (pow_pos (hM_pos.trans_le hM_le) (P.natDegree - 1))
      (pow_pos hM_pos (P.natDegree - 1))).mpr (pow_le_pow_left₀ hM_pos.le hM_le _)
    have hdeg_pos : (0 : ℝ) < (P.natDegree : ℝ) ^ (((P.natDegree : ℝ) + 2) / 2) := by
      have : (0 : ℝ) < P.natDegree := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_two hdeg2
      positivity
    rw [realRootSepBound_def, ite_eq_right hdeg]
    calc √3 * √|P.discr| /
          ((P.natDegree : ℝ) ^ (((P.natDegree : ℝ) + 2) / 2) * (P.l1Norm ^ (P.natDegree - 1)))
        = √3 * √‖Pℂ.discr‖ * ((P.natDegree : ℝ) ^ (((P.natDegree : ℝ) + 2) / 2))⁻¹ *
            (P.l1Norm ^ (P.natDegree - 1))⁻¹ := by rw [hdiscr]; ring
      _ ≤ √3 * √‖Pℂ.discr‖ * ((P.natDegree : ℝ) ^ (((P.natDegree : ℝ) + 2) / 2))⁻¹ *
            (Pℂ.mahlerMeasure ^ (P.natDegree - 1))⁻¹ := by gcongr
      _ ≤ ‖z - w‖ := hmahler

/-- Mahler's root separation bound holds for all distinct real roots of a nonzero real
polynomial `P`. -/
theorem realRootSepBound_le_abs_sub {P : ℝ[X]} (hP : P ≠ 0) {r₁ r₂ : ℝ}
    (h₁ : P.IsRoot r₁) (h₂ : P.IsRoot r₂) (hne : r₁ ≠ r₂) :
    realRootSepBound P ≤ |r₁ - r₂| := by
  have hz : aeval (r₁ : ℂ) P = 0 := by
    have h : (algebraMap ℝ ℂ) (P.eval₂ (RingHom.id ℝ) r₁) = 0 := by
      rw [eval₂_id, h₁.eq_zero, map_zero]
    rw [hom_eval₂, RingHom.comp_id] at h
    rwa [aeval_def, ← Complex.coe_algebraMap]
  have hw : aeval (r₂ : ℂ) P = 0 := by
    have h : (algebraMap ℝ ℂ) (P.eval₂ (RingHom.id ℝ) r₂) = 0 := by
      rw [eval₂_id, h₂.eq_zero, map_zero]
    rw [hom_eval₂, RingHom.comp_id] at h
    rwa [aeval_def, ← Complex.coe_algebraMap]
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    realRootSepBound_le_norm_sub hP hz hw (Complex.ofReal_injective.ne hne)

private lemma tendsto_resultant {ι : Type*} {l : Filter ι} {d₁ d₂ : ℕ}
    {P Q : ℝ[X]} {P_n Q_n : ι → ℝ[X]}
    (hP : ∀ u ≤ d₁, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u)))
    (hQ : ∀ v ≤ d₂, Tendsto (fun n ↦ (Q_n n).coeff v) l (𝓝 (Q.coeff v))) :
    Tendsto (fun n ↦ Polynomial.resultant (P_n n) (Q_n n) d₁ d₂) l
      (𝓝 (Polynomial.resultant P Q d₁ d₂)) := by
  simp only [Polynomial.resultant]
  let toMat : (Fin (d₁ + d₂) → Fin (d₁ + d₂) → ℝ) →
      Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ := Matrix.of
  have hcont : Continuous fun X ↦ (toMat X).det :=
    (continuous_id.matrix_det).comp
      (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i))
  refine hcont.continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]; intro i
  rw [tendsto_pi_nhds]; intro j
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs with h
    · exact hQ _ (by rw [Set.mem_Icc] at h; omega)
    · exact tendsto_const_nhds
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs with h
    · exact hP _ (by rw [Set.mem_Icc] at h; omega)
    · exact tendsto_const_nhds

/-- Coefficientwise convergence of polynomials of degree at most `m` to a nonzero polynomial `P`
of degree `m` along filter `l` implies convergence of `realRootSepBound`. -/
theorem tendsto_realRootSepBound {ι : Type*} {l : Filter ι} {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree = m) (hP : P ≠ 0) {P_n : ι → ℝ[X]} (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u))) :
    Tendsto (fun n ↦ realRootSepBound (P_n n)) l (𝓝 (realRootSepBound P)) := by
  have hev := eventually_natDegree_eq_of_tendsto_coeff hm hP hdeg htend
  by_cases hm1 : m ≤ 1
  · rw [show realRootSepBound P = 1 by simp [realRootSepBound_def, hm, hm1]]
    exact tendsto_const_nhds.congr' (hev.mono fun n ⟨hn_deg, _⟩ ↦ by
      simp [realRootSepBound_def, hn_deg, hm1])
  · have hm2 : 2 ≤ m := Nat.lt_of_not_ge hm1
    have hpm : P.coeff m ≠ 0 := hm ▸ leadingCoeff_ne_zero.mpr hP
    have hres_tend := tendsto_resultant (d₁ := m) (d₂ := m - 1)
      (P := P) (Q := P.derivative) (P_n := P_n) (Q_n := fun n ↦ (P_n n).derivative)
      htend fun k hk ↦ by
        have hk1 : k + 1 ≤ m := by omega
        simpa only [coeff_derivative] using (htend (k + 1) hk1).mul_const ((k : ℝ) + 1)
    have hdiscr_eq : ∀ f : ℝ[X], f.natDegree = m → f ≠ 0 →
        f.discr = ((-1 : ℝ) ^ (m * (m - 1) / 2)) *
          resultant f f.derivative m (m - 1) / f.coeff m := fun f hf_deg hf_ne ↦ by
      have hf_pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (hf_deg ▸ by omega)
      have hr := resultant_deriv hf_pos
      rw [hf_deg, leadingCoeff, hf_deg] at hr
      have hsq : ((-1 : ℝ) ^ (m * (m - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [hr]; symm
      calc ((-1 : ℝ) ^ (m * (m - 1) / 2) *
            ((-1 : ℝ) ^ (m * (m - 1) / 2) * f.coeff m * f.discr)) / f.coeff m
          = ((-1 : ℝ) ^ (m * (m - 1) / 2)) ^ 2 * f.discr * (f.coeff m / f.coeff m) := by ring
        _ = f.discr := by rw [hsq, one_mul, div_self (hf_deg ▸ leadingCoeff_ne_zero.mpr hf_ne),
            mul_one]
    have hdiscr_tend : Tendsto (fun n ↦ (P_n n).discr) l (𝓝 P.discr) := by
      rw [hdiscr_eq P hm hP]
      exact ((tendsto_const_nhds.mul hres_tend).div (htend m le_rfl) hpm).congr'
        (hev.mono fun n ⟨hn_deg, hn_ne⟩ ↦ (hdiscr_eq (P_n n) hn_deg hn_ne).symm)
    have hl1_tend : Tendsto (fun n ↦ (P_n n).l1Norm) l (𝓝 P.l1Norm) := by
      have hl1_eq : ∀ f : ℝ[X], f.natDegree ≤ m →
          f.l1Norm = ∑ k ∈ Finset.range (m + 1), |f.coeff k| := fun f hf ↦ by
        simpa [Real.norm_eq_abs] using f.l1Norm_eq_sum_of_support_subset fun k hk ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hf))
      rw [hl1_eq P hm.le]
      simp_rw [fun n ↦ hl1_eq (P_n n) (hdeg n)]
      exact tendsto_finsetSum _ fun k hk ↦
        (htend k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).abs
    have hdenom_ne : (m : ℝ) ^ (((m : ℝ) + 2) / 2) * (P.l1Norm ^ (m - 1)) ≠ 0 :=
      mul_ne_zero
        (Real.rpow_pos_of_pos (by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_two hm2) _).ne'
        (pow_ne_zero _ (mt (l1Norm_eq_zero_iff P).mp hP))
    have hfrac_tend :=
      ((tendsto_const_nhds (x := √3)).mul (hdiscr_tend.abs.sqrt)).div
        ((tendsto_const_nhds (x := (m : ℝ) ^ (((m : ℝ) + 2) / 2))).mul
          (hl1_tend.pow (m - 1))) hdenom_ne
    rw [realRootSepBound_def, hm, ite_eq_right hm1]
    exact hfrac_tend.congr' (hev.mono fun n ⟨hn_deg, _⟩ ↦ by
      dsimp only; rw [realRootSepBound_def, hn_deg, ite_eq_right hm1]; rfl)

/-- **Counterexample to omitting `|·|` on the discriminant in root-separation bounds**:
`X ^ 4 - 1 : ℝ[X]` is separable with two distinct real roots `±1`, yet its discriminant is
`-256 < 0`, so any positive scalar multiple of `P.discr` without absolute value is negative. -/
theorem rump_unsigned_discr_neg_counterexample :
    let P : ℝ[X] := X ^ 4 - 1
    P ≠ 0 ∧ P.Separable ∧ P.IsRoot 1 ∧ P.IsRoot (-1) ∧
      P.discr = -256 ∧ ∀ c : ℝ, 0 < c → c * P.discr < 0 := by
  intro P
  have hmon : (X ^ 4 - C (1 : ℝ) : ℝ[X]).Monic := monic_X_pow_sub_C (1 : ℝ) (by norm_num)
  rw [C_1] at hmon
  have hdiscr_C : (X ^ 4 - C (1 : ℝ) : ℝ[X]).discr = -256 := by rw [discr_X_pow_sub_C]; norm_num
  have hdiscr : P.discr = -256 := by dsimp [P]; rw [← C_1]; exact hdiscr_C
  have hsep : P.Separable := (discr_ne_zero_iff hmon.ne_zero).mp (by rw [hdiscr]; norm_num)
  refine ⟨hmon.ne_zero, hsep, by simp [P], by simp [P]; norm_num, hdiscr, fun c hc ↦ ?_⟩
  rw [hdiscr]; nlinarith

end LagrangeAndMahler

/-! ### Grid-Bisection Approximation -/

section BisectionApproximation

/-- One bisection step on `[a, b]` for a real function `f`: keeps `[a, m]` if `f a * f m ≤ 0`,
and `[m, b]` otherwise, where `m = (a + b) / 2`. -/
def bisectStep (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2
  if f ab.1 * f m ≤ 0 then (ab.1, m) else (m, ab.2)

/-- Unfolding equation for `bisectStep`. -/
theorem bisectStep_def (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectStep f ab =
      let m := (ab.1 + ab.2) / 2
      if f ab.1 * f m ≤ 0 then (ab.1, m) else (m, ab.2) := rfl

/-- Evaluation lemma for `bisectStep` on an explicit pair `(a, b)`. -/
@[simp, grind =]
theorem bisectStep_apply (f : ℝ → ℝ) (a b : ℝ) :
    bisectStep f (a, b) =
      let m := (a + b) / 2
      if f a * f m ≤ 0 then (a, m) else (m, b) := rfl

/-- Bisection midpoint approximation after `c` steps starting from `[a, b]`. -/
def bisectApprox (f : ℝ → ℝ) (a b : ℝ) (c : ℕ) : ℝ :=
  let p := (bisectStep f)^[c] (a, b)
  (p.1 + p.2) / 2

/-- Unfolding equation for `bisectApprox`. -/
theorem bisectApprox_def (f : ℝ → ℝ) (a b : ℝ) (c : ℕ) :
    bisectApprox f a b c =
      let p := (bisectStep f)^[c] (a, b)
      (p.1 + p.2) / 2 := rfl

/-- Zero steps of `bisectApprox` return the initial midpoint `(a + b) / 2`. -/
@[simp, grind =]
theorem bisectApprox_zero (f : ℝ → ℝ) (a b : ℝ) : bisectApprox f a b 0 = (a + b) / 2 := rfl

/-- Step recurrence for `bisectApprox`. -/
theorem bisectApprox_succ (f : ℝ → ℝ) (a b : ℝ) (c : ℕ) :
    bisectApprox f a b (c + 1) =
      let ab' := bisectStep f (a, b)
      bisectApprox f ab'.1 ab'.2 c := by
  simp only [bisectApprox_def, Function.iterate_succ_apply]

private lemma mul_pos_of_continuousOn_ne_zero {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hne : ∀ x ∈ Set.Icc u v, f x ≠ 0) :
    0 < f u * f v := by
  have hfu := hne u ⟨le_rfl, huv⟩
  have hfv := hne v ⟨huv, le_rfl⟩
  by_contra hle
  have hlt : f u * f v < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hfu hfv)
  obtain ⟨c, hc_mem, hc_zero⟩ : ∃ c ∈ Set.Icc u v, f c = 0 := by
    rcases lt_or_gt_of_ne hfu with hu_neg | hu_pos
    · have hv_pos : 0 < f v := by
        rcases lt_or_gt_of_ne hfv with hv_neg | hv_pos
        · exfalso; linarith [mul_pos_of_neg_of_neg hu_neg hv_neg]
        · exact hv_pos
      exact intermediate_value_Icc huv hcont ⟨hu_neg.le, hv_pos.le⟩
    · have hv_neg : f v < 0 := by
        rcases lt_or_gt_of_ne hfv with hv_neg | hv_pos
        · exact hv_neg
        · exfalso; linarith [mul_pos hu_pos hv_pos]
      exact intermediate_value_Icc' huv hcont ⟨hv_neg.le, hu_pos.le⟩
  exact hne c hc_mem hc_zero

private lemma bisectStep_iterate_inv {f : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b < 0)
    (hr_mem : r ∈ Set.Ioo a b) (hr : f r = 0)
    (huniq : ∀ x ∈ Set.Icc a b, f x = 0 → x = r) (c : ℕ) :
    let p := (bisectStep f)^[c] (a, b)
    a ≤ p.1 ∧ p.1 < r ∧ r ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 = (b - a) / 2 ^ c := by
  have hleft : ∀ x ∈ Set.Ico a r, 0 < f a * f x := fun x hx ↦
    mul_pos_of_continuousOn_ne_zero hx.1
      (hcont.mono (Set.Icc_subset_Icc_right (hx.2.le.trans hr_mem.2.le)))
      fun y hy hy0 ↦ (ne_of_lt (lt_of_le_of_lt hy.2 hx.2))
        (huniq y ⟨hy.1, hy.2.trans (hx.2.le.trans hr_mem.2.le)⟩ hy0)
  have hfb : f b ≠ 0 := fun h ↦ by simp [h] at hsign
  have hright : ∀ x ∈ Set.Ioc r b, f a * f x < 0 := fun x hx ↦ by
    have hxb : 0 < f x * f b := mul_pos_of_continuousOn_ne_zero hx.2
      (hcont.mono (Set.Icc_subset_Icc_left (hr_mem.1.le.trans hx.1.le)))
      fun y hy hy0 ↦ (ne_of_gt (lt_of_lt_of_le hx.1 hy.1))
        (huniq y ⟨hr_mem.1.le.trans (hx.1.le.trans hy.1), hy.2⟩ hy0)
    have hsq : (f a * f x) * (f b) ^ 2 = (f a * f b) * (f x * f b) := by ring
    nlinarith [sq_pos_of_ne_zero hfb]
  have hfa : f a ≠ 0 := fun h ↦ by simp [h] at hsign
  induction c with
  | zero =>
    refine ⟨le_rfl, hr_mem.1, hr_mem.2.le, le_rfl, by simp⟩
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    set p := (bisectStep f)^[c] (a, b)
    rcases ih with ⟨hap, hpr, hrp, hpb, hlen⟩
    set m := (p.1 + p.2) / 2
    have hpm_len : m - p.1 = (b - a) / 2 ^ (c + 1) := by
      rw [pow_succ, ← div_div, ← hlen]; dsimp [m]; ring
    have hmp_len : p.2 - m = (b - a) / 2 ^ (c + 1) := by
      rw [pow_succ, ← div_div, ← hlen]; dsimp [m]; ring
    have hp1_left : 0 < f a * f p.1 := hleft p.1 ⟨hap, hpr⟩
    rcases lt_trichotomy m r with hmr | rfl | hrm
    · have hm_left : 0 < f a * f m := hleft m ⟨by linarith, hmr⟩
      have hprod : 0 < f p.1 * f m := by
        have hsq : (f a) ^ 2 * (f p.1 * f m) = (f a * f p.1) * (f a * f m) := by ring
        nlinarith [sq_pos_of_ne_zero hfa]
      rw [bisectStep_apply, ite_eq_right (not_le.mpr hprod)]
      exact ⟨by linarith, hmr, hrp, hpb, hmp_len⟩
    · rw [bisectStep_apply]
      dsimp only
      rw [ite_eq_left (by change f p.1 * f m ≤ 0; rw [hr, mul_zero])]
      exact ⟨hap, hpr, le_rfl, hr_mem.2.le, hpm_len⟩
    · have hm_right : f a * f m < 0 := hright m ⟨hrm, by linarith⟩
      have hprod : f p.1 * f m < 0 := by
        have hsq : (f a) ^ 2 * (f p.1 * f m) = (f a * f p.1) * (f a * f m) := by ring
        nlinarith [sq_pos_of_ne_zero hfa]
      rw [bisectStep_apply, ite_eq_left hprod.le]
      exact ⟨hap, hpr, hrm.le, by linarith, hpm_len⟩

/-- **Single-interval bisection containment and error bound**: if `f` is continuous on `[a, b]`
with `f a * f b < 0` and has a unique root `r ∈ (a, b)` in `[a, b]`, then after `c` steps
`bisectApprox f a b c ∈ (a, b)` and `|bisectApprox f a b c - r| ≤ (b - a) / 2 ^ (c + 1)`. -/
theorem bisectApprox_mem_Ioo_and_abs_sub_le {f : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b < 0)
    (hr_mem : r ∈ Set.Ioo a b) (hr : f r = 0)
    (huniq : ∀ x ∈ Set.Icc a b, f x = 0 → x = r) (c : ℕ) :
    bisectApprox f a b c ∈ Set.Ioo a b ∧ |bisectApprox f a b c - r| ≤ (b - a) / 2 ^ (c + 1) := by
  obtain ⟨hap, hpr, hrp, hpb, hlen⟩ := bisectStep_iterate_inv hcont hsign hr_mem hr huniq c
  set p := (bisectStep f)^[c] (a, b)
  have hp_lt : p.1 < p.2 := lt_of_lt_of_le hpr hrp
  refine ⟨⟨by dsimp [bisectApprox]; linarith, by dsimp [bisectApprox]; linarith⟩, ?_⟩
  rw [bisectApprox_def, abs_le]
  have hhalf : (p.2 - p.1) / 2 = (b - a) / 2 ^ (c + 1) := by rw [hlen, pow_succ]; ring
  constructor <;> linarith

/-- **Single-interval bisection error bound** at precision `(b - a) / 2 ^ (c + 1)`. -/
theorem abs_bisectApprox_sub_le {f : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b < 0)
    (hr_mem : r ∈ Set.Ioo a b) (hr : f r = 0)
    (huniq : ∀ x ∈ Set.Icc a b, f x = 0 → x = r) (c : ℕ) :
    |bisectApprox f a b c - r| ≤ (b - a) / 2 ^ (c + 1) :=
  (bisectApprox_mem_Ioo_and_abs_sub_le hcont hsign hr_mem hr huniq c).2

/-- **Single-interval bisection error bound** at precision `(b - a) / 2 ^ c`. -/
theorem abs_bisectApprox_sub_le_div_pow {f : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b < 0)
    (hr_mem : r ∈ Set.Ioo a b) (hr : f r = 0)
    (huniq : ∀ x ∈ Set.Icc a b, f x = 0 → x = r) (c : ℕ) :
    |bisectApprox f a b c - r| ≤ (b - a) / 2 ^ c :=
  (abs_bisectApprox_sub_le hcont hsign hr_mem hr huniq c).trans
    (div_le_div_of_nonneg_left (by linarith [hr_mem.1, hr_mem.2]) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ c)))

/-- The `k`-th uniform grid point in `[-R, R]` partitioned into `M` subintervals. -/
def gridPoint (R : ℝ) (M k : ℕ) : ℝ := -R + (k : ℝ) * (2 * R / M)

/-- Unfolding equation for `gridPoint`. -/
theorem gridPoint_def (R : ℝ) (M k : ℕ) :
    gridPoint R M k = -R + (k : ℝ) * (2 * R / M) := rfl

/-- The initial grid point `gridPoint R M 0` equals `-R`. -/
@[simp, grind =]
theorem gridPoint_zero (R : ℝ) (M : ℕ) : gridPoint R M 0 = -R := by simp [gridPoint_def]

/-- For `0 < M`, the final grid point `gridPoint R M M` equals `R`. -/
theorem gridPoint_self (R : ℝ) {M : ℕ} (hM : 0 < M) : gridPoint R M M = R := by
  rw [gridPoint_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM']; ring

/-- For `0 < R` and `0 < M`, `gridPoint R M` is strictly increasing. -/
theorem gridPoint_strictMono {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    StrictMono (gridPoint R M) := fun i j hij ↦ by
  rw [gridPoint_def, gridPoint_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i : ℝ) < j)
    (by positivity : 0 < 2 * R / M)]

private lemma gridPoint_succ_sub (R : ℝ) (M k : ℕ) :
    gridPoint R M (k + 1) - gridPoint R M k = 2 * R / M := by
  simp only [gridPoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Root approximation on the `k`-th grid subinterval `[gridPoint R M k, gridPoint R M (k + 1)]`.
-/
def gridSubintervalApprox (P : ℝ[X]) (R : ℝ) (M c k : ℕ) : Option ℝ :=
  let a := gridPoint R M k
  let b := gridPoint R M (k + 1)
  if P.eval a = 0 then some a
  else if P.eval a * P.eval b < 0 then some (bisectApprox P.eval a b c)
  else none

/-- Unfolding equation for `gridSubintervalApprox`. -/
theorem gridSubintervalApprox_def (P : ℝ[X]) (R : ℝ) (M c k : ℕ) :
    gridSubintervalApprox P R M c k =
      let a := gridPoint R M k
      let b := gridPoint R M (k + 1)
      if P.eval a = 0 then some a
      else if P.eval a * P.eval b < 0 then some (bisectApprox P.eval a b c)
      else none := rfl

/-- Ordered list of grid-bisection root approximations on `[-R, R]` with `M` subintervals and `c`
bisection steps per sign-change interval. -/
def gridRootApprox (P : ℝ[X]) (R : ℝ) (M c : ℕ) : List ℝ :=
  (List.range M).filterMap (gridSubintervalApprox P R M c) ++
    if P.eval R = 0 then [R] else []

/-- Unfolding equation for `gridRootApprox`. -/
theorem gridRootApprox_def (P : ℝ[X]) (R : ℝ) (M c : ℕ) :
    gridRootApprox P R M c =
      (List.range M).filterMap (gridSubintervalApprox P R M c) ++
        if P.eval R = 0 then [R] else [] := rfl

/-- Total number of bisection steps executed by `gridRootApprox P R M c` across all strict
sign-change subintervals. -/
def gridBisectStepCount (P : ℝ[X]) (R : ℝ) (M c : ℕ) : ℕ :=
  ((List.range M).countP fun k ↦
    let a := gridPoint R M k
    let b := gridPoint R M (k + 1)
    P.eval a ≠ 0 ∧ P.eval a * P.eval b < 0) * c

/-- Unfolding equation for `gridBisectStepCount`. -/
theorem gridBisectStepCount_def (P : ℝ[X]) (R : ℝ) (M c : ℕ) :
    gridBisectStepCount P R M c =
      ((List.range M).countP fun k ↦
        let a := gridPoint R M k
        let b := gridPoint R M (k + 1)
        P.eval a ≠ 0 ∧ P.eval a * P.eval b < 0) * c := rfl

private lemma eval_mul_eval_lt_zero_of_simple_unique_root {P : ℝ[X]} {a b r : ℝ}
    (hr_mem : r ∈ Set.Ioo a b) (hr : P.IsRoot r) (hderiv : P.derivative.eval r ≠ 0)
    (huniq : ∀ x ∈ Set.Icc a b, P.IsRoot x → x = r) :
    P.eval a * P.eval b < 0 := by
  wlog hs : 0 < P.derivative.eval r generalizing P
  · have hs_neg : 0 < (-P).derivative.eval r := by
      simp only [derivative_neg, eval_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp hs) hderiv
    simpa using this (by simpa using hr) (by simpa using hderiv)
      (fun x hx hrx ↦ huniq x hx (by simpa using hrx)) hs_neg
  have hlim : Tendsto (fun x ↦ P.eval x / (x - r)) (𝓝[≠] r) (𝓝 (P.derivative.eval r)) := by
    refine (P.hasDerivAt r).tendsto_slope.congr fun x ↦ ?_
    rw [slope_def_field, hr.eq_zero, sub_zero]
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds hs))
  let η := min (δ / 2) (min ((r - a) / 2) ((b - r) / 2))
  have hη : 0 < η := lt_min (half_pos hδ)
    (lt_min (half_pos (sub_pos.mpr hr_mem.1)) (half_pos (sub_pos.mpr hr_mem.2)))
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη_lt_ra : η < r - a :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hr_mem.1)))
  have hη_lt_br : η < b - r :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hr_mem.2)))
  have hx₁_div : 0 < P.eval (r - η) / ((r - η) - r) := hδ_prop
    ⟨by rw [mem_ball, Real.dist_eq]; simpa [abs_neg, abs_of_pos hη] using hη_lt_δ, by simp [hη.ne']⟩
  have hx₂_div : 0 < P.eval (r + η) / ((r + η) - r) := hδ_prop
    ⟨by rw [mem_ball, Real.dist_eq]; simpa [abs_of_pos hη] using hη_lt_δ, by simp [hη.ne']⟩
  have hx₁_neg : P.eval (r - η) < 0 := by
    by_contra hle
    exact absurd (div_nonpos_of_nonneg_of_nonpos (not_lt.mp hle) (by linarith)) (not_le.mpr hx₁_div)
  have hx₂_pos : 0 < P.eval (r + η) := by
    by_contra hle
    exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by linarith)) (not_le.mpr hx₂_div)
  have hPa_neg : P.eval a < 0 := by
    by_contra hle
    obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' (by linarith : a ≤ r - η)
      P.continuous.continuousOn ⟨hx₁_neg.le, not_lt.mp hle⟩
    linarith [hc_mem.2, huniq c ⟨hc_mem.1, hc_mem.2.trans (by linarith [hr_mem.2])⟩ hc_zero]
  have hPb_pos : 0 < P.eval b := by
    by_contra hle
    obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' (by linarith : r + η ≤ b)
      P.continuous.continuousOn ⟨not_lt.mp hle, hx₂_pos.le⟩
    linarith [hc_mem.1, huniq c ⟨(by linarith [hr_mem.1] : a ≤ r + η).trans hc_mem.1,
      hc_mem.2⟩ hc_zero]
  exact mul_neg_of_neg_of_pos hPa_neg hPb_pos

private lemma filterMap_sortedLT_of_mem_Ico {xs : List ℕ} (hxs : xs.SortedLT)
    {g : ℕ → ℝ} (hg : Monotone g) {f : ℕ → Option ℝ}
    (hf : ∀ k ∈ xs, ∀ y, f k = some y → g k ≤ y ∧ y < g (k + 1)) :
    (xs.filterMap f).SortedLT := by
  induction xs with
  | nil => exact List.sortedLT_nil
  | cons k t ih =>
    have hkt : (∀ k' ∈ t, k < k') ∧ t.SortedLT := by simpa [List.sortedLT_cons] using hxs
    have iht := ih hkt.2 fun k' hk' y hy ↦ hf k' (List.mem_cons_of_mem k hk') y hy
    cases hfk : f k with
    | none => simpa [List.filterMap_cons, hfk] using iht
    | some y =>
      simp only [List.filterMap_cons, hfk, List.sortedLT_cons]
      refine ⟨fun y' hy' ↦ ?_, iht⟩
      obtain ⟨k', hk', hfk'⟩ := List.mem_filterMap.mp hy'
      exact lt_of_lt_of_le (hf k List.mem_cons_self y hfk).2
        ((hg (hkt.1 k' hk')).trans (hf k' (List.mem_cons_of_mem k hk') y' hfk').1)

private lemma filterMap_forall₂ {α : Type*} (xs : List α) (f g : α → Option ℝ)
    (R : ℝ → ℝ → Prop)
    (h : ∀ a ∈ xs, (f a = none ∧ g a = none) ∨ ∃ x y, f a = some x ∧ g a = some y ∧ R x y) :
    List.Forall₂ R (xs.filterMap f) (xs.filterMap g) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rcases h a List.mem_cons_self with ⟨hf, hg⟩ | ⟨x, y, hf, hg, hR⟩
    · simp only [List.filterMap_cons, hf, hg]
      exact ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    · simp only [List.filterMap_cons, hf, hg]
      exact List.Forall₂.cons hR (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma countP_le_length_filterMap {α : Type*} (xs : List α) (p : α → Bool)
    (f : α → Option ℝ) (h : ∀ a ∈ xs, p a = true → (f a).isSome = true) :
    xs.countP p ≤ (xs.filterMap f).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    cases hfa : f a with
    | none =>
      have hpa : p a = false := Bool.eq_false_iff.mpr fun hp ↦ by
        have := h a List.mem_cons_self hp; simp [hfa] at this
      simp [hpa, hfa, iht]
    | some y =>
      simp only [List.countP_cons, List.filterMap_cons, hfa, List.length_cons]
      split_ifs <;> omega

private lemma exists_gridPoint_interval {R : ℝ} {M : ℕ} (hM : 0 < M) {x : ℝ}
    (hx : x ∈ Set.Ico (-R) R) :
    ∃ k < M, x ∈ Set.Ico (gridPoint R M k) (gridPoint R M (k + 1)) := by
  let S : Finset ℕ := (Finset.range M).filter fun k ↦ gridPoint R M (k + 1) ≤ x
  by_cases hS : S.Nonempty
  · let k₀ := S.max' hS
    have hk₀_mem := Finset.mem_filter.mp (S.max'_mem hS)
    have hk₀_lt : k₀ < M := Finset.mem_range.mp hk₀_mem.1
    have hk₀1_lt_M : k₀ + 1 < M := by
      by_contra hge
      have hM_eq : k₀ + 1 = M := by omega
      linarith [(gridPoint_self R hM) ▸ hM_eq ▸ hk₀_mem.2, hx.2]
    have hnot : ¬ gridPoint R M (k₀ + 1 + 1) ≤ x := fun hle ↦
      Nat.not_succ_le_self k₀
        (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀1_lt_M, hle⟩))
    exact ⟨k₀ + 1, hk₀1_lt_M, hk₀_mem.2, lt_of_not_ge hnot⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hlt1 : x < gridPoint R M 1 := by
      by_contra hge
      have hmem : (0 : ℕ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, not_lt.mp hge⟩
      rw [hS] at hmem; exact Finset.notMem_empty 0 hmem
    exact ⟨0, hM, (gridPoint_zero R M).symm ▸ hx.1, hlt1⟩

/-- **Grid-bisection root isolation theorem on `[-R, R]`**: if `P : ℝ[X]` has only simple real
roots, all lying in `[-R, R]` (`0 < R`), and the grid mesh `2 * R / M` (`0 < M`) is strictly less
than `Δ` where distinct real roots are at distance at least `Δ`, then:
1. `gridRootApprox P R M c` is strictly increasing,
2. `(gridRootApprox P R M c).length = (sortedRealRoots P).length`,
3. every entry `u` approximates `(sortedRealRoots P)[u]` within `(2 * R / M) / 2 ^ (c + 1)`, and
4. total bisection steps are at most `(sortedRealRoots P).length * c ≤ P.natDegree * c`. -/
theorem gridRootApprox_spec_of_subset_Icc {P : ℝ[X]}
    (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0)
    {R Δ : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (hroots : ∀ r : ℝ, P.IsRoot r → r ∈ Set.Icc (-R) R)
    (hsep : ∀ r₁ r₂ : ℝ, P.IsRoot r₁ → P.IsRoot r₂ → r₁ ≠ r₂ → Δ ≤ |r₁ - r₂|)
    (hstep : 2 * R / M < Δ) (c : ℕ) :
    (gridRootApprox P R M c).SortedLT ∧
      (gridRootApprox P R M c).length = (sortedRealRoots P).length ∧
      (∀ (u : ℕ) (hu : u < (sortedRealRoots P).length)
        (hu' : u < (gridRootApprox P R M c).length),
        |(gridRootApprox P R M c)[u]'hu' - (sortedRealRoots P)[u]'hu| ≤
          (2 * R / M) / 2 ^ (c + 1)) ∧
      (gridBisectStepCount P R M c ≤ (sortedRealRoots P).length * c ∧
        (sortedRealRoots P).length * c ≤ P.natDegree * c) := by
  classical
  have hP : P ≠ 0 := fun h ↦ hsimple 0 (by simp [h]) (by simp [h])
  have hgrid_mono : StrictMono (gridPoint R M) := gridPoint_strictMono hR hM
  have hsub_uniq : ∀ k : ℕ, ∀ x ∈ Set.Icc (gridPoint R M k) (gridPoint R M (k + 1)),
      ∀ y ∈ Set.Icc (gridPoint R M k) (gridPoint R M (k + 1)),
      P.IsRoot x → P.IsRoot y → x = y := fun k x hx y hy hrx hry ↦ by
    by_contra hne
    have hxy : |x - y| ≤ gridPoint R M (k + 1) - gridPoint R M k :=
      abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    rw [gridPoint_succ_sub] at hxy
    linarith [hsep x y hrx hry hne]
  let gridRoot : ℕ → Option ℝ := fun k ↦
    if h : ∃ r ∈ Set.Ico (gridPoint R M k) (gridPoint R M (k + 1)), P.IsRoot r
    then some h.choose else none
  have hmatch : ∀ k ∈ List.range M,
      (gridRoot k = none ∧ gridSubintervalApprox P R M c k = none) ∨
      ∃ r y, gridRoot k = some r ∧ gridSubintervalApprox P R M c k = some y ∧
        r ∈ Set.Ico (gridPoint R M k) (gridPoint R M (k + 1)) ∧
        y ∈ Set.Ico (gridPoint R M k) (gridPoint R M (k + 1)) ∧
        |y - r| ≤ (2 * R / M) / 2 ^ (c + 1) := by
    intro k _
    set a := gridPoint R M k
    set b := gridPoint R M (k + 1)
    have hab : a < b := hgrid_mono (Nat.lt_succ_self k)
    have hba : b - a = 2 * R / M := gridPoint_succ_sub R M k
    by_cases hex : ∃ r ∈ Set.Ico a b, P.IsRoot r
    · right
      let r := hex.choose
      have hr_mem : r ∈ Set.Ico a b := hex.choose_spec.1
      have hr_root : P.IsRoot r := hex.choose_spec.2
      have hroot_eq : gridRoot k = some r := by dsimp [gridRoot]; rw [dite_eq_left hex]
      by_cases hra : r = a
      · have hPa : P.eval a = 0 := hra ▸ hr_root.eq_zero
        refine ⟨r, a, hroot_eq, by simp [gridSubintervalApprox_def, a, hPa],
          hr_mem, ⟨le_rfl, hab⟩, by rw [hra, sub_self, abs_zero]; positivity⟩
      · have hr_Ioo : r ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hr_mem.1 (Ne.symm hra), hr_mem.2⟩
        have hPa : P.eval a ≠ 0 := fun h ↦ hra (hsub_uniq k r (Set.Ico_subset_Icc_self hr_mem)
          a ⟨le_rfl, hab.le⟩ hr_root h)
        have hPb : P.eval b ≠ 0 := fun h ↦ hr_Ioo.2.ne (hsub_uniq k r
          (Set.Ioo_subset_Icc_self hr_Ioo) b ⟨hab.le, le_rfl⟩ hr_root h)
        have hsign : P.eval a * P.eval b < 0 :=
          eval_mul_eval_lt_zero_of_simple_unique_root hr_Ioo hr_root (hsimple r hr_root)
            fun x hx hrx ↦ hsub_uniq k x hx r (Set.Ioo_subset_Icc_self hr_Ioo) hrx hr_root
        have hbis := bisectApprox_mem_Ioo_and_abs_sub_le P.continuous.continuousOn hsign hr_Ioo
          hr_root.eq_zero (fun x hx hfx ↦ hsub_uniq k x hx r (Set.Ioo_subset_Icc_self hr_Ioo)
            hfx hr_root) c
        refine ⟨r, bisectApprox P.eval a b c, hroot_eq,
          by simp [gridSubintervalApprox_def, a, b, hPa, hsign], hr_mem,
          Set.Ioo_subset_Ico_self hbis.1, hba ▸ hbis.2⟩
    · left
      have hPa : P.eval a ≠ 0 := fun h ↦ hex ⟨a, ⟨le_rfl, hab⟩, h⟩
      have hnot_sign : ¬ (P.eval a * P.eval b < 0) := by
        by_cases hPb : P.eval b = 0
        · simp [hPb]
        · exact not_lt.mpr (mul_pos_of_continuousOn_ne_zero hab.le P.continuous.continuousOn
            fun x hx hx0 ↦ if hxb : x = b then hPb (hxb ▸ hx0)
              else hex ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩, hx0⟩).le
      exact ⟨by dsimp [gridRoot]; rw [dite_eq_right hex],
        by simp [gridSubintervalApprox_def, a, b, hPa, hnot_sign]⟩
  let tailRoot : List ℝ := if P.eval R = 0 then [R] else []
  have hpref_mem : ∀ f : ℕ → Option ℝ,
      (∀ k ∈ List.range M, ∀ y, f k = some y →
        y ∈ Set.Ico (gridPoint R M k) (gridPoint R M (k + 1))) →
      ((List.range M).filterMap f).SortedLT ∧ ∀ y ∈ (List.range M).filterMap f, y < R := by
    intro f hf
    refine ⟨filterMap_sortedLT_of_mem_Ico (List.sortedLT_range M) hgrid_mono.monotone hf,
      fun y hy ↦ ?_⟩
    obtain ⟨k, hk, hfk⟩ := List.mem_filterMap.mp hy
    have hk_le : k + 1 ≤ M := Finset.mem_range.mp (by simpa using hk)
    exact (hf k hk y hfk).2.trans_le ((hgrid_mono.monotone hk_le).trans_eq (gridPoint_self R hM))
  have hroot_pref := hpref_mem gridRoot fun k hk r hr ↦ by
    rcases hmatch k hk with ⟨hn, _⟩ | ⟨r', _, hr', _, hr'_mem, -⟩
    · simp [hn] at hr
    · rw [hr'] at hr; obtain rfl := Option.some.inj hr; exact hr'_mem
  have happrox_pref := hpref_mem (gridSubintervalApprox P R M c) fun k hk y hy ↦ by
    rcases hmatch k hk with ⟨_, hn⟩ | ⟨_, y', _, hy', _, hy'_mem, -⟩
    · simp [hn] at hy
    · rw [hy'] at hy; obtain rfl := Option.some.inj hy; exact hy'_mem
  have htail_sorted : tailRoot.SortedLT := by
    dsimp [tailRoot]; split_ifs
    · exact List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _)
    · exact List.sortedLT_nil
  have happend_sorted : ∀ {l : List ℝ}, l.SortedLT → (∀ x ∈ l, x < R) →
      (l ++ tailRoot).SortedLT := fun hl hxR ↦ by
    rw [List.sortedLT_append]
    refine ⟨hl, htail_sorted, fun x hx b hb ↦ ?_⟩
    dsimp [tailRoot] at hb; split_ifs at hb with hPR
    · obtain rfl := List.mem_singleton.mp hb; exact hxR x hx
    · exact (List.not_mem_nil hb).elim
  have hrootList_eq : (List.range M).filterMap gridRoot ++ tailRoot = sortedRealRoots P := by
    refine sortedRealRoots_eq_iff_sortedLT_and_mem (happend_sorted hroot_pref.1 hroot_pref.2)
      fun x ↦ ?_
    rw [mem_roots hP]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases List.mem_append.mp hx with hx_pref | hx_tail
      · obtain ⟨k, _, hxk⟩ := List.mem_filterMap.mp hx_pref
        dsimp only [gridRoot] at hxk
        split_ifs at hxk with hex
        obtain rfl := Option.some.inj hxk; exact hex.choose_spec.2
      · dsimp [tailRoot] at hx_tail; split_ifs at hx_tail with hPR
        · rcases List.mem_singleton.mp hx_tail with rfl; exact hPR
        · exact (List.not_mem_nil hx_tail).elim
    · have hx_Icc := hroots x hx
      by_cases hxR : x = R
      · refine List.mem_append.mpr (Or.inr ?_)
        have hPR : P.eval R = 0 := hxR ▸ hx.eq_zero
        simp [tailRoot, hPR, hxR]
      · obtain ⟨k, hk_lt, hkx⟩ :=
          exists_gridPoint_interval hM ⟨hx_Icc.1, lt_of_le_of_ne hx_Icc.2 hxR⟩
        refine List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr
          ⟨k, List.mem_range.mpr hk_lt, ?_⟩))
        have hex : ∃ r ∈ Set.Ico (gridPoint R M k) (gridPoint R M (k + 1)), P.IsRoot r :=
          ⟨x, hkx, hx⟩
        dsimp only [gridRoot]
        rw [dite_eq_left hex]
        exact congrArg some (hsub_uniq k hex.choose (Set.Ico_subset_Icc_self hex.choose_spec.1)
          x (Set.Ico_subset_Icc_self hkx) hex.choose_spec.2 hx)
  have hforall₂_pref : List.Forall₂ (fun y r ↦ |y - r| ≤ (2 * R / M) / 2 ^ (c + 1))
      ((List.range M).filterMap (gridSubintervalApprox P R M c))
      ((List.range M).filterMap gridRoot) :=
    filterMap_forall₂ _ _ _ _ fun k hk ↦ by
      rcases hmatch k hk with ⟨hr, ha⟩ | ⟨r, y, hr, ha, _, _, hdist⟩
      · exact Or.inl ⟨ha, hr⟩
      · exact Or.inr ⟨y, r, ha, hr, hdist⟩
  have hforall₂_tail : List.Forall₂ (fun y r ↦ |y - r| ≤ (2 * R / M) / 2 ^ (c + 1))
      tailRoot tailRoot := by
    dsimp [tailRoot]; split_ifs
    · exact List.Forall₂.cons (by rw [sub_self, abs_zero]; positivity) List.Forall₂.nil
    · exact List.Forall₂.nil
  have hforall₂ : List.Forall₂ (fun y r ↦ |y - r| ≤ (2 * R / M) / 2 ^ (c + 1))
      (gridRootApprox P R M c) (sortedRealRoots P) :=
    hrootList_eq ▸ List.rel_append hforall₂_pref hforall₂_tail
  have hlen : (gridRootApprox P R M c).length = (sortedRealRoots P).length := hforall₂.length_eq
  refine ⟨happend_sorted happrox_pref.1 happrox_pref.2, hlen,
    fun u hu hu' ↦ hforall₂.get hu' hu, ?_,
    Nat.mul_le_mul_right c (length_sortedRealRoots_le_natDegree P)⟩
  rw [gridBisectStepCount_def]
  refine Nat.mul_le_mul_right c
    ((countP_le_length_filterMap (List.range M) _ _ fun k _ hk ↦ ?_).trans
      ((List.sublist_append_left _ _).length_le.trans_eq hlen))
  simp only [decide_eq_true_eq] at hk
  rw [gridSubintervalApprox_def]
  dsimp only
  rw [ite_eq_right hk.1, ite_eq_left hk.2]
  rfl

/-- **Grid-bisection root isolation theorem on `(-R, R)`**: if `P : ℝ[X]` has only simple real
roots, all lying in `(-R, R)` with `0 ≤ R`, and the grid mesh `2 * R / M` (`0 < M`) is strictly
less than `Δ` where distinct real roots are separated by at least `Δ`, then:
1. `(gridRootApprox P R M c).length = (sortedRealRoots P).length`,
2. every entry `u` satisfies
   `|(gridRootApprox P R M c)[u] - (sortedRealRoots P)[u]| ≤ (2 * R / M) / 2 ^ c`,
3. total bisection steps are at most `(sortedRealRoots P).length * c ≤ P.natDegree * c`. -/
theorem gridRootApprox_spec {P : ℝ[X]}
    (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0)
    {R Δ : ℝ} (hR : 0 ≤ R) {M : ℕ} (hM : 0 < M)
    (hroots : ∀ r : ℝ, P.IsRoot r → r ∈ Set.Ioo (-R) R)
    (hsep : ∀ r₁ r₂ : ℝ, P.IsRoot r₁ → P.IsRoot r₂ → r₁ ≠ r₂ → Δ ≤ |r₁ - r₂|)
    (hstep : 2 * R / M < Δ) (c : ℕ) :
    (gridRootApprox P R M c).length = (sortedRealRoots P).length ∧
      (∀ (u : ℕ) (hu : u < (sortedRealRoots P).length)
        (hu' : u < (gridRootApprox P R M c).length),
        |(gridRootApprox P R M c)[u]'hu' - (sortedRealRoots P)[u]'hu| ≤ (2 * R / M) / 2 ^ c) ∧
      (gridBisectStepCount P R M c ≤ (sortedRealRoots P).length * c ∧
        (sortedRealRoots P).length * c ≤ P.natDegree * c) := by
  have hP : P ≠ 0 := fun h ↦ hsimple 0 (by simp [h]) (by simp [h])
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hno : ∀ r : ℝ, ¬ P.IsRoot r := fun r hr ↦ by have h := hroots r hr; simp at h
    have hsort : sortedRealRoots P = [] := by
      by_contra hne
      exact hno _ ((mem_sortedRealRoots hP).mp (List.getElem_mem (List.length_pos_of_ne_nil hne)))
    have h0 : P.eval 0 ≠ 0 := hno 0
    have hgrid : gridRootApprox P 0 M c = [] := by
      rw [gridRootApprox_def, ite_eq_right h0]
      have hfilt : (List.range M).filterMap (gridSubintervalApprox P 0 M c) = [] :=
        List.filterMap_eq_nil_iff.mpr fun k _ ↦ by
          rw [gridSubintervalApprox_def]
          dsimp only
          simp only [gridPoint_def, neg_zero, mul_zero, zero_add, zero_div]
          rw [ite_eq_right h0, ite_eq_right (not_lt.mpr (mul_self_nonneg (P.eval 0)))]
      simp [hfilt]
    have hcnt : gridBisectStepCount P 0 M c = 0 := by
      rw [gridBisectStepCount_def]
      have hz : (List.range M).countP (fun k ↦
          P.eval (gridPoint 0 M k) ≠ 0 ∧
            P.eval (gridPoint 0 M k) * P.eval (gridPoint 0 M (k + 1)) < 0) = 0 :=
        List.countP_eq_zero.mpr fun k _ ↦ by
          simp only [gridPoint_def, neg_zero, mul_zero, zero_add, zero_div, decide_eq_true_eq,
            not_and, not_lt]
          exact fun _ ↦ mul_self_nonneg (P.eval 0)
      rw [hz, zero_mul]
    rw [hgrid, hsort, hcnt]
    simp
  · obtain ⟨_, hlen, hdist, hsteps⟩ := gridRootApprox_spec_of_subset_Icc hsimple hR_pos hM
      (fun r hr ↦ Set.Ioo_subset_Icc_self (hroots r hr)) hsep hstep c
    refine ⟨hlen, fun u hu hu' ↦ (hdist u hu hu').trans ?_, hsteps⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ c))

/-- **End-to-end grid-bisection isolation via Lagrange and Mahler bounds**: for any separable
real polynomial `P` with `R = lagrangeBound P + 1`, `Δ = realRootSepBound P`, and any `M > 0`
satisfying `2 * R / M < Δ`, `gridRootApprox P R M c` matches `sortedRealRoots P` in length,
approximates each root within `(2 * R / M) / 2 ^ c` (and `≤ 1 / 2 ^ c` when `2 * R / M ≤ 1`),
and performs at most `(sortedRealRoots P).length * c ≤ P.natDegree * c` bisections. -/
theorem gridRootApprox_lagrange_mahler {P : ℝ[X]} (hsep : P.Separable) {M : ℕ} (hM : 0 < M)
    (hstep : 2 * (lagrangeBound P + 1) / M < realRootSepBound P) (c : ℕ) :
    (gridRootApprox P (lagrangeBound P + 1) M c).length = (sortedRealRoots P).length ∧
      (∀ (u : ℕ) (hu : u < (sortedRealRoots P).length)
        (hu' : u < (gridRootApprox P (lagrangeBound P + 1) M c).length),
        |(gridRootApprox P (lagrangeBound P + 1) M c)[u]'hu' - (sortedRealRoots P)[u]'hu| ≤
          (2 * (lagrangeBound P + 1) / M) / 2 ^ c) ∧
      (gridBisectStepCount P (lagrangeBound P + 1) M c ≤ (sortedRealRoots P).length * c ∧
        (sortedRealRoots P).length * c ≤ P.natDegree * c) := by
  have hP : P ≠ 0 := hsep.ne_zero
  have hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0 := fun r hr ↦ by
    simpa using hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by simpa [IsRoot.def] using hr)
  exact gridRootApprox_spec hsimple (add_pos (lagrangeBound_pos P) zero_lt_one).le hM
    (fun r hr ↦ mem_Ioo_neg_lagrangeBound_add_one hP hr)
    (fun r₁ r₂ h₁ h₂ hne ↦ realRootSepBound_le_abs_sub hP h₁ h₂ hne) hstep c

/-- For any nonnegative `R` and positive `Δ`, there exists a positive integer `M` with
`2 * R / M < min Δ 1`. -/
theorem exists_grid_numIntervals_of_sep {R Δ : ℝ} (hR : 0 ≤ R) (hΔ : 0 < Δ) :
    ∃ M : ℕ, 0 < M ∧ 2 * R / M < min Δ 1 := by
  have hmin : 0 < min Δ 1 := lt_min hΔ zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * R / min Δ 1)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.cast_zero] at hM; linarith [div_nonneg (mul_nonneg two_pos.le hR) hmin.le]
  refine ⟨M, hM_pos, (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr ?_⟩
  linarith [(div_lt_iff₀ hmin).mp hM]

end BisectionApproximation

end Papers.arxiv_2307_15350
