module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2302_10573.HessianAndCalculus

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Extrema
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convexity Regions, Errata Counterexamples, and Tangent-Space Repair

Formalization of Section 3.1 (`\label{convex_res}`, `MVSK.tex:525-659`) of Andries Steenkamp,
*Convex scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1`.

## Main declarations

- **Lemma 6 & Erratum 2**: `posCoefCond3`, `posCoefCond`,
  `psiPoly_nonnegOn_Icc_iff`, `phiScalar_nonnegOn_portfolioSimplex_iff`,
  `phiScalar_nonnegOn_portfolioCube_iff`, `phiScalar_ae_nonneg_of_posCoefCond`,
  `pos_coef_random_necessity_counterexample`.
- **Convexity & strict convexity**: `pos_of_posCoefCond_case_iv`,
  `mvskHessian_posSemidef_of_ae_phiScalar_nonneg`, `convexOn_scalarizedMvsk_of_posCoefCond`,
  `convexOn_scalarizedMvsk_univ_of_case_ii`, `mvskParetoOptimal_of_isLocalMinOn_of_posCoefCond`,
  `mvskHessian_posDef_of_ae_phiScalar_pos`, `strictConvexOn_scalarizedMvsk_of_ae_phiScalar_pos`,
  `existsUnique_isMinOn_mvskParetoOptimal_of_strictConvex`.
- **Observation 9, Erratum 3 & repair**:
  `convexOn_portfolioSimplex_of_le_hessianPSD`, `observation9_necessity_counterexample`,
  `convexOn_portfolioSimplex_iff_tangent_hessian`.
- **Hyper-parameter regions & witness**: `hatDelta`, `lambdaPlus`,
  `lambdaRegion`, `lambdaPlus_subset_lambdaRegion`, `lambdaRegion_subset_hatDelta`,
  `lambdaRegion_subset_of_Icc_subset`, `joint_strictConvex_pareto_witness`.

## Formalization Notes

- **Erratum 2 (`\label{pos_coef}`, `MVSK.tex:525-526`)**: Random-return necessity fails;
  `pos_coef_random_necessity_counterexample` refutes necessity on `(Bool, fairBoolMeasure)`.
- **Erratum 3 (`\label{covex_lambda}`, `MVSK.tex:600-606`)**: Strict convexity on `Δ^n` does not
  imply global PSD of `H(F_λ)` (`observation9_necessity_counterexample`);
  `convexOn_portfolioSimplex_iff_tangent_hessian` characterizes convexity via `{v | ∑ i, v i = 0}`.
-/

public section

namespace Papers.arxiv_2302_10573

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Conditions (i)-(iv) and Lemma 6 (`pos_coef`) -/

section PosCoefConditions

/-- Four-case condition `(i)-(iv)` (`\label{pos_coef}`, `MVSK.tex:528-532`) for
`6 lam4 y^2 - 3 lam3 y + lam2 ≥ 0` on `[a, b]`. -/
@[expose] def posCoefCond3 (lam2 lam3 lam4 a b : ℝ) : Prop :=
  (lam4 = 0 ∧ 3 * b * lam3 ≤ lam2) ∨
  (0 < lam4 ∧ lam3 ≤ Real.sqrt (8 / 3 * lam2 * lam4)) ∨
  (0 < lam4 ∧ Real.sqrt (8 / 3 * lam2 * lam4) < lam3 ∧
    3 * b * lam3 ≤ lam2 + 6 * b ^ 2 * lam4 ∧ 4 * b * lam4 ≤ lam3) ∨
  (0 < lam4 ∧ Real.sqrt (8 / 3 * lam2 * lam4) < lam3 ∧
    3 * a * lam3 ≤ lam2 + 6 * a ^ 2 * lam4 ∧ lam3 ≤ 4 * a * lam4)

/-- Definitional equality for `posCoefCond3`. -/
theorem posCoefCond3_def (lam2 lam3 lam4 a b : ℝ) :
    posCoefCond3 lam2 lam3 lam4 a b =
      ((lam4 = 0 ∧ 3 * b * lam3 ≤ lam2) ∨
      (0 < lam4 ∧ lam3 ≤ Real.sqrt (8 / 3 * lam2 * lam4)) ∨
      (0 < lam4 ∧ Real.sqrt (8 / 3 * lam2 * lam4) < lam3 ∧
        3 * b * lam3 ≤ lam2 + 6 * b ^ 2 * lam4 ∧ 4 * b * lam4 ≤ lam3) ∨
      (0 < lam4 ∧ Real.sqrt (8 / 3 * lam2 * lam4) < lam3 ∧
        3 * a * lam3 ≤ lam2 + 6 * a ^ 2 * lam4 ∧ lam3 ≤ 4 * a * lam4)) := rfl

/-- Condition `(i)-(iv)` (`\label{pos_coef}`, `MVSK.tex:528-532`) for `lam : Fin 4 → ℝ` on `[a, b]`.
-/
@[expose] def posCoefCond (lam : Fin 4 → ℝ) (a b : ℝ) : Prop :=
  posCoefCond3 (lam 1) (lam 2) (lam 3) a b

/-- Definitional equality for `posCoefCond`. -/
theorem posCoefCond_def (lam : Fin 4 → ℝ) (a b : ℝ) :
    posCoefCond lam a b = posCoefCond3 (lam 1) (lam 2) (lam 3) a b := rfl

/-- Characterization of `posCoefCond` in terms of `posCoefCond3`. -/
@[simp]
theorem posCoefCond_iff (lam : Fin 4 → ℝ) (a b : ℝ) :
    posCoefCond lam a b ↔ posCoefCond3 (lam 1) (lam 2) (lam 3) a b := Iff.rfl

private lemma eight_mul_psiPoly (lam : Fin 4 → ℝ) (y : ℝ) :
    8 * lam 3 * psiPoly lam y =
      3 * (4 * lam 3 * y - lam 2) ^ 2 + (8 * lam 1 * lam 3 - 3 * lam 2 ^ 2) := by
  simp only [psiPoly_def]; ring

private lemma le_sqrt_iff_three_sq_le {lam2 lam3 lam4 : ℝ} (h2 : 0 ≤ lam2) (h3 : 0 ≤ lam3)
    (h4 : 0 ≤ lam4) :
    lam3 ≤ Real.sqrt (8 / 3 * lam2 * lam4) ↔ 3 * lam3 ^ 2 ≤ 8 * lam2 * lam4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Real.le_sqrt_of_sq_le (by linarith)⟩
  have hsq := pow_le_pow_left₀ h3 h 2; rw [Real.sq_sqrt (by positivity)] at hsq; linarith

private lemma psiPoly_nonneg_of_case_ii {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2)
    (h3 : 0 < lam 3) (hle : lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)) (y : ℝ) :
    0 ≤ psiPoly lam y := by
  have hdisc := (le_sqrt_iff_three_sq_le h1 h2 h3.le).mp hle
  have hmul : 0 ≤ 8 * lam 3 * psiPoly lam y := by
    rw [eight_mul_psiPoly]; nlinarith [sq_nonneg (4 * lam 3 * y - lam 2)]
  nlinarith

/-- **Univariate Lemma 6 (`\label{pos_coef}`, `MVSK.tex:525-566`)**: for `0 ≤ lam 1, lam 2, lam 3`
and `a ≤ b`, `0 ≤ psiPoly lam y` for all `y ∈ Set.Icc a b` iff `posCoefCond lam a b`. -/
theorem psiPoly_nonnegOn_Icc_iff {lam : Fin 4 → ℝ} {a b : ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2)
    (h3 : 0 ≤ lam 3) (hab : a ≤ b) :
    (∀ y ∈ Set.Icc a b, 0 ≤ psiPoly lam y) ↔ posCoefCond lam a b := by
  rw [posCoefCond_iff, posCoefCond3_def]
  rcases h3.eq_or_lt with h30 | h3pos
  · have h3eq : lam 3 = 0 := h30.symm
    refine ⟨fun hall ↦ Or.inl ⟨h3eq, ?_⟩, ?_⟩
    · have hb := hall b ⟨hab, le_rfl⟩; simp [psiPoly_def, h3eq] at hb; linarith
    · rintro (⟨_, hlin⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩)
      · intro y hy; simp [psiPoly_def, h3eq]; linarith [mul_le_mul_of_nonneg_right hy.2 h2]
      all_goals linarith
  · constructor
    · intro hall
      by_cases hle : lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)
      · exact Or.inr (Or.inl ⟨h3pos, hle⟩)
      · have hlt : Real.sqrt (8 / 3 * lam 1 * lam 3) < lam 2 := lt_of_not_ge hle
        have hdisc : 8 * lam 1 * lam 3 < 3 * lam 2 ^ 2 :=
          lt_of_not_ge fun hge ↦ hle ((le_sqrt_iff_three_sq_le h1 h2 h3pos.le).mpr hge)
        let y₀ : ℝ := lam 2 / (4 * lam 3)
        have hy₀_neg : psiPoly lam y₀ < 0 := by
          have hmul : 8 * lam 3 * psiPoly lam y₀ < 0 := by
            rw [eight_mul_psiPoly, show 4 * lam 3 * y₀ - lam 2 = 0 by
              dsimp [y₀]; field_simp [h3pos.ne']; ring]; linarith
          nlinarith
        have hy₀_not : y₀ ∉ Set.Icc a b := fun hm ↦ hy₀_neg.not_ge (hall y₀ hm)
        simp only [Set.mem_Icc, not_and_or, not_le] at hy₀_not
        rcases hy₀_not with hy₀a | hby₀
        · refine Or.inr (Or.inr (Or.inr ⟨h3pos, hlt, ?_, ?_⟩))
          · have ha := hall a ⟨le_rfl, hab⟩; simp only [psiPoly_def] at ha; linarith
          · dsimp [y₀] at hy₀a; rw [div_lt_iff₀ (by positivity)] at hy₀a; linarith
        · refine Or.inr (Or.inr (Or.inl ⟨h3pos, hlt, ?_, ?_⟩))
          · have hb := hall b ⟨hab, le_rfl⟩; simp only [psiPoly_def] at hb; linarith
          · dsimp [y₀] at hby₀; rw [lt_div_iff₀ (by positivity)] at hby₀; linarith
    · rintro (⟨h0, _⟩ | ⟨hpos, hle⟩ | ⟨hpos, _, hbd, h4b⟩ | ⟨hpos, _, had, h4a⟩)
      · linarith
      · exact fun y _ ↦ psiPoly_nonneg_of_case_ii h1 h2 hpos hle y
      · intro y hy
        have hdiff : psiPoly lam y - psiPoly lam b =
            (b - y) * (3 * lam 2 - 6 * lam 3 * (y + b)) := by simp only [psiPoly_def]; ring
        have hb : 0 ≤ psiPoly lam b := by simp only [psiPoly_def]; linarith
        linarith [mul_nonneg (sub_nonneg.mpr hy.2)
          (by nlinarith [hy.2] : 0 ≤ 3 * lam 2 - 6 * lam 3 * (y + b))]
      · intro y hy
        have hdiff : psiPoly lam y - psiPoly lam a =
            (y - a) * (6 * lam 3 * (y + a) - 3 * lam 2) := by simp only [psiPoly_def]; ring
        have ha : 0 ≤ psiPoly lam a := by simp only [psiPoly_def]; linarith
        linarith [mul_nonneg (sub_nonneg.mpr hy.1)
          (by nlinarith [hy.1] : 0 ≤ 6 * lam 3 * (y + a) - 3 * lam 2)]

private lemma inner_eq_sum_coords {n : ℕ} (r w : EuclideanSpace ℝ (Fin n)) :
    ⟪r, w⟫ = ∑ i : Fin n, r i * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_basis {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪r, (WithLp.toLp 2 (Pi.single i 1 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))⟫ = r i := by
  rw [inner_eq_sum_coords, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp

private lemma basis_mem_portfolioSimplex {n : ℕ} (i : Fin n) :
    (WithLp.toLp 2 (Pi.single i 1 : Fin n → ℝ) :
      EuclideanSpace ℝ (Fin n)) ∈ portfolioSimplex n :=
  ⟨fun j ↦ by change 0 ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) j; by_cases h : j = i <;> simp [h],
   by change ∑ j : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 1; simp⟩

private lemma inner_mem_Icc_of_simplex_bounds {n : ℕ} (r w : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ portfolioSimplex n) {a b : ℝ} (hbnd : ∀ i : Fin n, r i ∈ Set.Icc a b) :
    ⟪r, w⟫ ∈ Set.Icc a b := by
  rw [Set.mem_Icc, inner_eq_sum_coords]
  refine ⟨le_trans ?_ (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hbnd i).1 (hw.1 i)),
    le_trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hbnd i).2 (hw.1 i)) ?_⟩ <;> simp [← Finset.mul_sum, hw.2]

/-- **Deterministic Lemma 6 on `portfolioSimplex n` (`\label{pos_coef}`, `MVSK.tex:525-566`)**:
for a fixed vector `r` (`0 < n`) and `0 ≤ lam 1, lam 2, lam 3`, `0 ≤ phiScalar lam r w` for all
`w ∈ portfolioSimplex n` iff `posCoefCond lam (min_i r i) (max_i r i)`. -/
theorem phiScalar_nonnegOn_portfolioSimplex_iff {n : ℕ} (hn : 0 < n) {lam : Fin 4 → ℝ}
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (r : EuclideanSpace ℝ (Fin n)) :
    (∀ w ∈ portfolioSimplex n, 0 ≤ phiScalar lam r w) ↔
      posCoefCond lam (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r)
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let a := Finset.univ.inf' hne r; let b := Finset.univ.sup' hne r
  have hab : a ≤ b :=
    (Finset.inf'_le r (Finset.mem_univ ⟨0, hn⟩)).trans (Finset.le_sup' r (Finset.mem_univ ⟨0, hn⟩))
  rw [← psiPoly_nonnegOn_Icc_iff h1 h2 h3 hab]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne r
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' hne r
    let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ 1 : Fin n → ℝ)
    let e₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₁ 1 : Fin n → ℝ)
    have he₀ := basis_mem_portfolioSimplex i₀; have he₁ := basis_mem_portfolioSimplex i₁
    have hir₀ : ⟪r, e₀⟫ = a := (inner_basis r i₀).trans hi₀.symm
    have hir₁ : ⟪r, e₁⟫ = b := (inner_basis r i₁).trans hi₁.symm
    rcases hab.eq_or_lt with hEq | hLt
    · rw [show y = a by linarith [hy.1, hy.2], ← hir₀, psiPoly_inner_eq_phiScalar]; exact h e₀ he₀
    · let t : ℝ := (y - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hLt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hLt)).mpr (by linarith [hy.2])
      let u : EuclideanSpace ℝ (Fin n) := (1 - t) • e₀ + t • e₁
      rw [← show ⟪r, u⟫ = y by
          dsimp [u, t]; rw [inner_add_right, inner_smul_right, inner_smul_right, hir₀, hir₁]
          field_simp [(sub_pos.mpr hLt).ne']; ring, psiPoly_inner_eq_phiScalar]
      exact h u ((convex_portfolioSimplex n) he₀ he₁ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t))
  · rw [← psiPoly_inner_eq_phiScalar]
    exact h ⟪r, w⟫ (inner_mem_Icc_of_simplex_bounds r w hw fun i ↦
      ⟨Finset.inf'_le r (Finset.mem_univ i), Finset.le_sup' r (Finset.mem_univ i)⟩)

private lemma inner_mem_Icc_of_mem_portfolioCube {n : ℕ} (r : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ portfolioCube n) :
    ⟪r, w⟫ ∈ Set.Icc (-∑ i : Fin n, |r i|) (∑ i : Fin n, |r i|) := by
  rw [Set.mem_Icc, ← abs_le, inner_eq_sum_coords]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [abs_mul] using Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (mem_portfolioCube_iff_abs.mp hw i) (abs_nonneg (r i))

/-- **Deterministic Lemma 6 on `portfolioCube n` (`\label{pos_coef}`, `MVSK.tex:611-614`)**:
for a fixed vector `r` and `0 ≤ lam 1, lam 2, lam 3`, `0 ≤ phiScalar lam r w` for all
`w ∈ portfolioCube n` iff `posCoefCond lam (-∑ i, |r i|) (∑ i, |r i|)`. -/
theorem phiScalar_nonnegOn_portfolioCube_iff {n : ℕ} {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1)
    (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (r : EuclideanSpace ℝ (Fin n)) :
    (∀ w ∈ portfolioCube n, 0 ≤ phiScalar lam r w) ↔
      posCoefCond lam (-∑ i : Fin n, |r i|) (∑ i : Fin n, |r i|) := by
  let S : ℝ := ∑ i : Fin n, |r i|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← psiPoly_nonnegOn_Icc_iff h1 h2 h3 (by linarith : -S ≤ S)]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ by
    rw [← psiPoly_inner_eq_phiScalar]; exact h ⟪r, w⟫ (inner_mem_Icc_of_mem_portfolioCube r hw)⟩
  let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if 0 ≤ r i then (1 : ℝ) else -1
  have hw₀ : w₀ ∈ portfolioCube n := fun i ↦ by dsimp [w₀]; split_ifs <;> simp
  have hiw₀ : ⟪r, w₀⟫ = S := by
    rw [inner_eq_sum_coords]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [w₀]; split_ifs with hri
    · rw [mul_one, abs_of_nonneg hri]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hri)]
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · rw [show psiPoly lam y = phiScalar lam r 0 by
      simp [show y = 0 by linarith [hy.1, hy.2], psiPoly_def, phiScalar_def]]
    exact h 0 fun _ ↦ by simp
  · let u : EuclideanSpace ℝ (Fin n) := (y / S) • w₀
    have hu : u ∈ portfolioCube n := fun i ↦ by
      rw [mem_Icc, ← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul]
      have hyabs : |y / S| ≤ 1 := by
        rw [abs_div, abs_of_pos hSpos, div_le_one hSpos]; exact abs_le.mpr hy
      simpa using mul_le_mul hyabs (mem_portfolioCube_iff_abs.mp hw₀ i) (abs_nonneg _) zero_le_one
    rw [← show ⟪r, u⟫ = y by dsimp [u]; rw [inner_smul_right, hiw₀, div_mul_cancel₀ y hSpos.ne'],
      psiPoly_inner_eq_phiScalar]
    exact h u hu

/-- Random-variable sufficiency (`⇐`) for `phiScalar ≥ 0` a.e. under uniform a.e. inner-product
bounds `⟪R ω, w⟫ ∈ Set.Icc a b` (`\label{pos_coef}`, `MVSK.tex:525-566`). -/
theorem phiScalar_ae_nonneg_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin 4 → ℝ} {a b : ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hab : a ≤ b) (hcond : posCoefCond lam a b)
    (hbnd : ∀ᵐ ω ∂μ, ∀ w ∈ S, ⟪R ω, w⟫ ∈ Set.Icc a b) :
    ∀ᵐ ω ∂μ, ∀ w ∈ S, 0 ≤ phiScalar lam (R ω) w :=
  hbnd.mono fun _ hω w hw ↦ by
    rw [← psiPoly_inner_eq_phiScalar]
    exact (psiPoly_nonnegOn_Icc_iff h1 h2 h3 hab).mpr hcond _ (hω w hw)

/-- Simplex specialization of `phiScalar_ae_nonneg_of_posCoefCond` under entrywise a.e. bounds
`R ω i ∈ Set.Icc a b`. -/
theorem phiScalar_ae_nonneg_portfolioSimplex_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} {lam : Fin 4 → ℝ} {a b : ℝ}
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (hab : a ≤ b)
    (hcond : posCoefCond lam a b) (hbnd : ∀ᵐ ω ∂μ, ∀ i : Fin n, R ω i ∈ Set.Icc a b) :
    ∀ᵐ ω ∂μ, ∀ w ∈ portfolioSimplex n, 0 ≤ phiScalar lam (R ω) w :=
  phiScalar_ae_nonneg_of_posCoefCond h1 h2 h3 hab hcond <|
    hbnd.mono fun ω hω w hw ↦ inner_mem_Icc_of_simplex_bounds (R ω) w hw hω

/-- Cube specialization of `phiScalar_ae_nonneg_of_posCoefCond` under `∑ i, |R ω i| ≤ B` a.e. -/
theorem phiScalar_ae_nonneg_portfolioCube_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} {lam : Fin 4 → ℝ} {B : ℝ}
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (hB : 0 ≤ B)
    (hcond : posCoefCond lam (-B) B) (hbnd : ∀ᵐ ω ∂μ, ∑ i : Fin n, |R ω i| ≤ B) :
    ∀ᵐ ω ∂μ, ∀ w ∈ portfolioCube n, 0 ≤ phiScalar lam (R ω) w :=
  phiScalar_ae_nonneg_of_posCoefCond h1 h2 h3 (by linarith) hcond <| hbnd.mono fun ω hω w hw ↦
    have hm := inner_mem_Icc_of_mem_portfolioCube (R ω) hw
    ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- **Erratum 2 (`\label{pos_coef}`, `MVSK.tex:525-526`)**: necessity of Lemma 6 fails for
random returns `R`. On `(Bool, fairBoolMeasure)` with `R false = (-1, -1)`, `R true = (1, 1)`,
and `lam = ![5 / 12, 1 / 4, 1 / 4, 1 / 12]`, `⟪R b, w⟫ ∈ [-1, 1]` attains both `±1` and
`0 ≤ phiScalar lam (R b) w` everywhere on `portfolioSimplex 2`, yet `¬ posCoefCond lam (-1) 1`. -/
theorem pos_coef_random_necessity_counterexample :
    let R : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
      WithLp.toLp 2 (if b then ![1, 1] else ![-1, -1])
    let lam : Fin 4 → ℝ := ![5 / 12, 1 / 4, 1 / 4, 1 / 12]
    lam ∈ Multiobjective.stdSimplexSet 4 ∧ (∀ i, 0 < lam i) ∧
      expectedReturn fairBoolMeasure R = 0 ∧
      (∀ b : Bool, ∀ w ∈ portfolioSimplex 2, ⟪R b, w⟫ ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∃ b : Bool, ∃ w ∈ portfolioSimplex 2, ⟪R b, w⟫ = -1) ∧
      (∃ b : Bool, ∃ w ∈ portfolioSimplex 2, ⟪R b, w⟫ = 1) ∧
      (∀ b : Bool, ∀ w ∈ portfolioSimplex 2, 0 ≤ phiScalar lam (R b) w) ∧
      ¬ posCoefCond lam (-1) 1 := by
  intro R lam
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hinner : ∀ b : Bool, ∀ w ∈ portfolioSimplex 2, ⟪R b, w⟫ = if b then 1 else -1 := by
    intro b w hw; have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.2
    rw [inner_eq_sum_coords, Fin.sum_univ_two]; cases b <;> simp [R] <;> linarith
  have he₀ : (WithLp.toLp 2 (Pi.single (0 : Fin 2) 1 : Fin 2 → ℝ) :
      EuclideanSpace ℝ (Fin 2)) ∈ portfolioSimplex 2 := basis_mem_portfolioSimplex 0
  refine ⟨⟨fun i ↦ (hlam_pos i).le, by simp [lam, Fin.sum_univ_four]; norm_num⟩, hlam_pos,
    by ext i; fin_cases i <;> simp [expectedReturn_apply, R],
    fun b w hw ↦ by rw [hinner b w hw]; cases b <;> norm_num,
    ⟨false, _, he₀, hinner false _ he₀⟩, ⟨true, _, he₀, hinner true _ he₀⟩,
    fun b w hw ↦ by rw [← psiPoly_inner_eq_phiScalar, hinner b w hw]; cases b <;>
      norm_num [psiPoly_def, lam],
    fun hc ↦ by
      have hpsi := (psiPoly_nonnegOn_Icc_iff (hlam_pos 1).le (hlam_pos 2).le (hlam_pos 3).le
        (by norm_num : (-1 : ℝ) ≤ 1)).mpr hc (3 / 4) (by norm_num)
      norm_num [psiPoly_def, lam] at hpsi⟩

end PosCoefConditions

/-! ### 2. Observation, Corollary 7 (`cor_convex`), and Strict Convexity -/

section ConvexityAndStrictConvexity

/-- Observation (`MVSK.tex:568-571`): condition (iv) of Lemma 6 forces `0 < a` (`Rtriu > 0`). -/
theorem pos_of_posCoefCond_case_iv {lam : Fin 4 → ℝ} {a : ℝ}
    (h4 : 0 < lam 3 ∧ Real.sqrt (8 / 3 * lam 1 * lam 3) < lam 2 ∧
      3 * a * lam 2 ≤ lam 1 + 6 * a ^ 2 * lam 3 ∧ lam 2 ≤ 4 * a * lam 3) : 0 < a := by
  have hmul : 0 < 4 * a * lam 3 := ((Real.sqrt_nonneg _).trans_lt h4.2.1).trans_le h4.2.2.2
  nlinarith [h4.1]

private lemma aesm_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω} {k : ENNReal}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ) (u : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun ω ↦ ⟪R ω, u⟫) μ := by
  have h0 : MemLp (fun ω ↦ ⟪u, R ω⟫) k μ :=
    hR.continuousLinearMap_comp ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) u)
  simpa only [real_inner_comm] using h0.aestronglyMeasurable

private lemma integrable_inner_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪R ω, v⟫ ^ 2) μ := by
  refine ((hR2.integrable_norm_pow (by decide)).const_mul (‖v‖ ^ 2)).mono
    ((aesm_inner hR2 v).pow 2) (ae_of_all μ fun ω ↦ ?_)
  have hv := abs_real_inner_le_norm (R ω) v
  rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity), mul_comm (‖v‖ ^ 2), ← mul_pow]
  gcongr

private lemma integrable_inner_mul_inner_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR3 : MemLp R 3 μ)
    (u v : EuclideanSpace ℝ (Fin n)) : Integrable (fun ω ↦ ⟪R ω, u⟫ * ⟪R ω, v⟫ ^ 2) μ := by
  refine ((hR3.integrable_norm_pow (by decide)).const_mul (‖u‖ * ‖v‖ ^ 2)).mono
    ((aesm_inner hR3 u).mul ((aesm_inner hR3 v).pow 2)) (ae_of_all μ fun ω ↦ ?_)
  have hu := abs_real_inner_le_norm (R ω) u; have hv := abs_real_inner_le_norm (R ω) v
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_of_nonneg (by positivity)]
  calc |⟪R ω, u⟫| * |⟪R ω, v⟫| ^ 2 ≤ (‖R ω‖ * ‖u‖) * (‖R ω‖ * ‖v‖) ^ 2 := by gcongr
    _ = ‖u‖ * ‖v‖ ^ 2 * ‖R ω‖ ^ 3 := by ring

private lemma integrable_inner2_mul_inner_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR4 : MemLp R 4 μ)
    (u₁ u₂ v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪R ω, u₁⟫ * ⟪R ω, u₂⟫ * ⟪R ω, v⟫ ^ 2) μ := by
  refine ((hR4.integrable_norm_pow (by decide)).const_mul (‖u₁‖ * ‖u₂‖ * ‖v‖ ^ 2)).mono
    (((aesm_inner hR4 u₁).mul (aesm_inner hR4 u₂)).mul ((aesm_inner hR4 v).pow 2))
    (ae_of_all μ fun ω ↦ ?_)
  have h1 := abs_real_inner_le_norm (R ω) u₁; have h2 := abs_real_inner_le_norm (R ω) u₂
  have hv := abs_real_inner_le_norm (R ω) v
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.norm_of_nonneg (by positivity)]
  calc |⟪R ω, u₁⟫| * |⟪R ω, u₂⟫| * |⟪R ω, v⟫| ^ 2
        ≤ (‖R ω‖ * ‖u₁‖) * (‖R ω‖ * ‖u₂‖) * (‖R ω‖ * ‖v‖) ^ 2 := by gcongr
    _ = ‖u₁‖ * ‖u₂‖ * ‖v‖ ^ 2 * ‖R ω‖ ^ 4 := by ring

private lemma integrable_two_phiScalar_mul_inner_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (lam : Fin 4 → ℝ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2) μ := by
  rw [show (fun ω ↦ 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2) = fun ω ↦
      12 * lam 3 * (⟪R ω, w⟫ * ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) -
        6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) + 2 * lam 1 * ⟪R ω, v⟫ ^ 2 by
    ext ω; simp only [phiScalar_def]; ring]
  exact (((integrable_inner2_mul_inner_sq hR4 w w v).const_mul _).sub
    ((integrable_inner_mul_inner_sq hR3 w v).const_mul _)).add
    ((integrable_inner_sq hR2 v).const_mul _)

/-- If `0 ≤ phiScalar lam (R ω) w` almost everywhere, then `mvskHessian R μ lam w` is positive
semidefinite (`MVSK.tex:582`). -/
theorem mvskHessian_posSemidef_of_ae_phiScalar_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) {lam : Fin 4 → ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hphi : ∀ᵐ ω ∂μ, 0 ≤ phiScalar lam (R ω) w) :
    (mvskHessian R μ lam w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (mvskHessian_isHermitian R μ lam w)
    fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hq : star x ⬝ᵥ (mvskHessian R μ lam w *ᵥ x) =
      ∫ ω, 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2 ∂μ := by
    simpa only [star_trivial, v] using dotProduct_mvskHessian_mulVec hR2 hR3 hR4 lam w v
  rw [hq]; exact integral_nonneg_of_ae (hphi.mono fun _ hω ↦ by positivity)

/-- **Corollary 7 (`\label{cor_convex}`, `MVSK.tex:574-584`)**: if `0 ≤ lam 1, lam 2, lam 3`,
`a ≤ b`, `posCoefCond lam a b` holds, and `∀ w ∈ S, ∀ᵐ ω ∂μ, ⟪R ω, w⟫ ∈ Set.Icc a b`, then
`scalarizedMvsk M R μ lam` is convex on the convex set `S`. -/
theorem convexOn_scalarizedMvsk_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} {a b : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2)
    (h3 : 0 ≤ lam 3) (hab : a ≤ b) (hcond : posCoefCond lam a b)
    (hbnd : ∀ w ∈ S, ∀ᵐ ω ∂μ, ⟪R ω, w⟫ ∈ Set.Icc a b) :
    ConvexOn ℝ S (scalarizedMvsk M R μ lam) :=
  convexOn_of_mvskHessian_posSemidef hR2 hR3 hR4 M lam hS fun w hw ↦
    mvskHessian_posSemidef_of_ae_phiScalar_nonneg hR2 hR3 hR4 <| (hbnd w hw).mono fun _ hω ↦ by
      rw [← psiPoly_inner_eq_phiScalar]
      exact (psiPoly_nonnegOn_Icc_iff h1 h2 h3 hab).mpr hcond _ hω

/-- Specialization of Corollary 7 to `portfolioSimplex n` under `R ω i ∈ Set.Icc a b` a.e. -/
theorem convexOn_scalarizedMvsk_portfolioSimplex_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ}
    {a b : ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (hab : a ≤ b)
    (hcond : posCoefCond lam a b) (hbnd : ∀ᵐ ω ∂μ, ∀ i : Fin n, R ω i ∈ Set.Icc a b) :
    ConvexOn ℝ (portfolioSimplex n) (scalarizedMvsk M R μ lam) :=
  convexOn_of_mvskHessian_posSemidef hR2 hR3 hR4 M lam (convex_portfolioSimplex n) fun w hw ↦
    mvskHessian_posSemidef_of_ae_phiScalar_nonneg hR2 hR3 hR4 <|
      (phiScalar_ae_nonneg_portfolioSimplex_of_posCoefCond h1 h2 h3 hab hcond hbnd).mono
        fun _ hω ↦ hω w hw

/-- Specialization of Corollary 7 to `portfolioCube n` under `∑ i, |R ω i| ≤ B` a.e. -/
theorem convexOn_scalarizedMvsk_portfolioCube_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ}
    {B : ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (hB : 0 ≤ B)
    (hcond : posCoefCond lam (-B) B) (hbnd : ∀ᵐ ω ∂μ, ∑ i : Fin n, |R ω i| ≤ B) :
    ConvexOn ℝ (portfolioCube n) (scalarizedMvsk M R μ lam) :=
  convexOn_of_mvskHessian_posSemidef hR2 hR3 hR4 M lam (convex_portfolioCube n) fun w hw ↦
    mvskHessian_posSemidef_of_ae_phiScalar_nonneg hR2 hR3 hR4 <|
      (phiScalar_ae_nonneg_portfolioCube_of_posCoefCond h1 h2 h3 hB hcond hbnd).mono
        fun _ hω ↦ hω w hw

/-- **Unconditional convexity part of Corollary 7 (`MVSK.tex:577`)**: under condition (ii) of
Lemma 6, `scalarizedMvsk M R μ lam` is convex on `Set.univ`. -/
theorem convexOn_scalarizedMvsk_univ_of_case_ii {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1)
    (h2 : 0 ≤ lam 2) (h3 : 0 < lam 3) (hle : lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)) :
    ConvexOn ℝ Set.univ (scalarizedMvsk M R μ lam) :=
  convexOn_of_mvskHessian_posSemidef hR2 hR3 hR4 M lam convex_univ fun _ _ ↦
    mvskHessian_posSemidef_of_ae_phiScalar_nonneg hR2 hR3 hR4 <| ae_of_all μ fun _ ↦ by
      rw [← psiPoly_inner_eq_phiScalar]; exact psiPoly_nonneg_of_case_ii h1 h2 h3 hle _

/-- Local minimizers of `scalarizedMvsk` under `posCoefCond` are global minimizers (`MVSK.tex:641`).
-/
theorem isMinOn_scalarizedMvsk_of_isLocalMinOn_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) {M : EuclideanSpace ℝ (Fin n)} {lam : Fin 4 → ℝ}
    {a b : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))} {wStar : EuclideanSpace ℝ (Fin n)}
    (hS : Convex ℝ S) (hwStar : wStar ∈ S) (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hab : a ≤ b) (hcond : posCoefCond lam a b)
    (hbnd : ∀ w ∈ S, ∀ᵐ ω ∂μ, ⟪R ω, w⟫ ∈ Set.Icc a b)
    (hloc : IsLocalMinOn (scalarizedMvsk M R μ lam) S wStar) :
    IsMinOn (scalarizedMvsk M R μ lam) S wStar :=
  IsMinOn.of_isLocalMinOn_of_convexOn hwStar hloc
    (convexOn_scalarizedMvsk_of_posCoefCond hR2 hR3 hR4 M hS h1 h2 h3 hab hcond hbnd)

/-- Local minimizers of `scalarizedMvsk` with `∀ i, 0 < lam i` and `posCoefCond` are globally
Pareto optimal (`MVSK.tex:641`). -/
theorem mvskParetoOptimal_of_isLocalMinOn_of_posCoefCond {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) {M : EuclideanSpace ℝ (Fin n)} {lam : Fin 4 → ℝ} {a b : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {wStar : EuclideanSpace ℝ (Fin n)} (hS : Convex ℝ S)
    (hwStar : wStar ∈ S) (hlam : ∀ i, 0 < lam i) (hab : a ≤ b) (hcond : posCoefCond lam a b)
    (hbnd : ∀ w ∈ S, ∀ᵐ ω ∂μ, ⟪R ω, w⟫ ∈ Set.Icc a b)
    (hloc : IsLocalMinOn (scalarizedMvsk M R μ lam) S wStar) :
    MvskParetoOptimal S M R μ wStar :=
  scalarizedMvsk_neat_of_pos S M R μ hlam wStar hwStar <|
    isMinOn_scalarizedMvsk_of_isLocalMinOn_of_posCoefCond hR2 hR3 hR4 hS hwStar
      (hlam 1).le (hlam 2).le (hlam 3).le hab hcond hbnd hloc

/-- **Strict-convexity Hessian criterion (`MVSK.tex:589-598`)**: if `(covMatrix R μ).PosDef` and
`0 < phiScalar lam (R ω) w` almost everywhere, then `mvskHessian R μ lam w` is positive definite.
-/
theorem mvskHessian_posDef_of_ae_phiScalar_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (hV : (covMatrix R μ).PosDef) {lam : Fin 4 → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hphi : ∀ᵐ ω ∂μ, 0 < phiScalar lam (R ω) w) :
    (mvskHessian R μ lam w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (mvskHessian_isHermitian R μ lam w) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hnn : 0 ≤ star x ⬝ᵥ (mvskHessian R μ lam w *ᵥ x) := by
    simpa only [star_trivial, v] using (mvskHessian_posSemidef_of_ae_phiScalar_nonneg hR2 hR3 hR4
      (hphi.mono fun _ h ↦ h.le)).dotProduct_mulVec_nonneg x
  refine hnn.lt_of_ne' fun hz ↦ ?_
  have hae_z := (integral_eq_zero_iff_of_nonneg_ae (hphi.mono fun _ hω ↦ by positivity)
    (integrable_two_phiScalar_mul_inner_sq hR2 hR3 hR4 lam w v)).mp (by
      simpa only [star_trivial, v, dotProduct_mvskHessian_mulVec hR2 hR3 hR4 lam w v] using hz)
  have hae_sq : (fun ω ↦ ⟪R ω, v⟫ ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hphi, hae_z] with ω hωp hωz
    exact (mul_eq_zero.mp hωz).resolve_left (by linarith)
  have hvar0 : star x ⬝ᵥ (covMatrix R μ *ᵥ x) = 0 := by
    have hq := momentObj_two_eq_quad hR2 v
    rw [momentObj_eq_integral, integral_eq_zero_of_ae hae_sq] at hq
    simpa only [star_trivial, v] using hq.symm
  exact (hV.dotProduct_mulVec_pos hx).ne' hvar0

/-- **Strict-convexity corollary (`MVSK.tex:588-598`)**: if `(covMatrix R μ).PosDef` and
`∀ w ∈ S, ∀ᵐ ω ∂μ, 0 < phiScalar lam (R ω) w`, then `scalarizedMvsk M R μ lam` is strictly
convex on `S`. -/
theorem strictConvexOn_scalarizedMvsk_of_ae_phiScalar_pos {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (hV : (covMatrix R μ).PosDef)
    (hphi : ∀ w ∈ S, ∀ᵐ ω ∂μ, 0 < phiScalar lam (R ω) w) :
    StrictConvexOn ℝ S (scalarizedMvsk M R μ lam) :=
  strictConvexOn_of_mvskHessian_posDef hR2 hR3 hR4 M lam hS fun w hw ↦
    mvskHessian_posDef_of_ae_phiScalar_pos hR2 hR3 hR4 hV (hphi w hw)

/-- Under strict convexity on a compact nonempty set `S`, `scalarizedMvsk M R μ lam` admits a
unique global minimizer on `S`. -/
theorem existsUnique_isMinOn_scalarizedMvsk_of_strictConvex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (hstrict : StrictConvexOn ℝ S (scalarizedMvsk M R μ lam)) :
    ∃! wStar, wStar ∈ S ∧ IsMinOn (scalarizedMvsk M R μ lam) S wStar := by
  obtain ⟨wStar, hwStar, hmin⟩ := hS_comp.exists_isMinOn hS_ne
    (continuous_iff_continuousAt.mpr fun w ↦
      (hasGradientAt_scalarizedMvsk hR2 hR3 hR4 M lam w).continuousAt).continuousOn
  exact ⟨wStar, ⟨hwStar, hmin⟩, fun y ⟨hy, hymin⟩ ↦ hstrict.eq_of_isMinOn hymin hmin hy hwStar⟩

/-- Under strict convexity on a compact nonempty set `S` and `∀ i, 0 < lam i`, `scalarizedMvsk`
admits a unique global minimizer on `S`, and that point is `MvskParetoOptimal`. -/
theorem existsUnique_isMinOn_mvskParetoOptimal_of_strictConvex {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ}
    (hlam : ∀ i, 0 < lam i) {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S)
    (hS_ne : S.Nonempty) (hstrict : StrictConvexOn ℝ S (scalarizedMvsk M R μ lam)) :
    ∃! wStar, wStar ∈ S ∧ IsMinOn (scalarizedMvsk M R μ lam) S wStar ∧
      MvskParetoOptimal S M R μ wStar := by
  obtain ⟨wStar, ⟨hwStar, hmin⟩, huniq⟩ :=
    existsUnique_isMinOn_scalarizedMvsk_of_strictConvex hR2 hR3 hR4 M lam hS_comp hS_ne hstrict
  exact ⟨wStar, ⟨hwStar, hmin, scalarizedMvsk_neat_of_pos S M R μ hlam wStar hwStar hmin⟩,
    fun y ⟨hy, hymin, _⟩ ↦ huniq y ⟨hy, hymin⟩⟩

end ConvexityAndStrictConvexity

/-! ### 3. Observation 9 (`covex_lambda`), Erratum 3, and Repaired Tangent-Space Theorem -/

section ObservationNineAndRepair

/-- **Sufficient direction (`⇐`) of Observation 9 (`\label{covex_lambda}`, `MVSK.tex:600-606`)**:
if `0 ≤ lam 1, lam 2, lam 3`, `lam 2 ≤ γ`, and `mvskHessian R μ ![lam 0, lam 1, γ, lam 3] w` is
positive semidefinite on `portfolioSimplex n`, then `scalarizedMvsk M R μ lam` is convex on
`portfolioSimplex n`. -/
theorem convexOn_portfolioSimplex_of_le_hessianPSD {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} {γ : ℝ}
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (hle : lam 2 ≤ γ)
    (hpsd : ∀ w ∈ portfolioSimplex n, (mvskHessian R μ ![lam 0, lam 1, γ, lam 3] w).PosSemidef) :
    ConvexOn ℝ (portfolioSimplex n) (scalarizedMvsk M R μ lam) := by
  refine convexOn_of_mvskHessian_posSemidef hR2 hR3 hR4 M lam (convex_portfolioSimplex n)
    fun w hw ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (mvskHessian_isHermitian R μ lam w)
      fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let lam0 : Fin 4 → ℝ := ![lam 0, lam 1, 0, lam 3]
  let lamγ : Fin 4 → ℝ := ![lam 0, lam 1, γ, lam 3]
  have hdot : ∀ l : Fin 4 → ℝ, star x ⬝ᵥ (mvskHessian R μ l w *ᵥ x) =
      ∫ ω, 2 * phiScalar l (R ω) w * ⟪R ω, v⟫ ^ 2 ∂μ := fun l ↦ by
    simpa only [star_trivial, v] using dotProduct_mvskHessian_mulVec hR2 hR3 hR4 l w v
  have h0_nn : 0 ≤ star x ⬝ᵥ (mvskHessian R μ lam0 w *ᵥ x) := by
    rw [hdot lam0]
    exact integral_nonneg fun ω ↦ by
      rw [show phiScalar lam0 (R ω) w = 6 * lam 3 * ⟪R ω, w⟫ ^ 2 + lam 1 by
        simp [phiScalar_def, lam0]]; positivity
  by_cases hγ0 : γ = 0
  · have hlam20 : lam 2 = 0 := le_antisymm (hγ0 ▸ hle) h2
    rwa [show mvskHessian R μ lam w = mvskHessian R μ lam0 w by
      ext i j; simp [mvskHessian_apply, phiScalar_def, lam0, hlam20]]
  · have hγpos : 0 < γ := (h2.trans hle).lt_of_ne' hγ0
    let t : ℝ := lam 2 / γ
    have hid : ∀ ω : Ω, 2 * phiScalar lam (R ω) w * ⟪R ω, v⟫ ^ 2 =
        (1 - t) * (2 * phiScalar lam0 (R ω) w * ⟪R ω, v⟫ ^ 2) +
          t * (2 * phiScalar lamγ (R ω) w * ⟪R ω, v⟫ ^ 2) := fun ω ↦ by
      have htγ : t * γ = lam 2 := div_mul_cancel₀ (lam 2) hγpos.ne'
      simp only [phiScalar_def, lam0, lamγ, Matrix.cons_val_one, Matrix.cons_val]; rw [← htγ]; ring
    have hint0 : Integrable (fun ω ↦ (1 - t) * (2 * phiScalar lam0 (R ω) w * ⟪R ω, v⟫ ^ 2)) μ :=
      (integrable_two_phiScalar_mul_inner_sq hR2 hR3 hR4 lam0 w v).const_mul _
    have hintγ : Integrable (fun ω ↦ t * (2 * phiScalar lamγ (R ω) w * ⟪R ω, v⟫ ^ 2)) μ :=
      (integrable_two_phiScalar_mul_inner_sq hR2 hR3 hR4 lamγ w v).const_mul _
    rw [hdot lam]; simp_rw [hid]
    rw [integral_add hint0 hintγ, integral_const_mul, integral_const_mul, ← hdot lam0, ← hdot lamγ]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hγpos).mpr hle)) h0_nn)
      (mul_nonneg (div_nonneg h2 hγpos.le) ((hpsd w hw).dotProduct_mulVec_nonneg x))

/-- **Erratum 3 (`\label{covex_lambda}`, `MVSK.tex:600-606`)**: necessity in Observation 9 is
false. With `Ω = Fin 4`, uniform `μ = (1/4) • Measure.count`, centered returns
`R = [(1, -1), (-3, -1), (2, 1), (0, 1)]`, `M = 0`, and `lam = ![0, 0, 1, 0]`, we have
`expectedReturn μ R = 0`, `(covMatrix R μ).PosDef`, and `F_λ(w) = (9/2) w₀²` strictly convex on
`portfolioSimplex 2`, yet `uᵀ H(F_λ)(1, 0) u = -45 < 0` for `u = (1, -4)`, and no `γ ≥ lam 2`
makes the Hessian PSD across `portfolioSimplex 2`. -/
theorem observation9_necessity_counterexample :
    let μ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
    let R : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun p ↦
      WithLp.toLp 2 (![![1, -1], ![-3, -1], ![2, 1], ![0, 1]] p)
    let M : EuclideanSpace ℝ (Fin 2) := 0
    let lam : Fin 4 → ℝ := ![0, 0, 1, 0]
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -4]
    lam ∈ Multiobjective.stdSimplexSet 4 ∧ expectedReturn μ R = 0 ∧ (covMatrix R μ).PosDef ∧
      StrictConvexOn ℝ (portfolioSimplex 2) (scalarizedMvsk M R μ lam) ∧ w₀ ∈ portfolioSimplex 2 ∧
      u.ofLp ⬝ᵥ (mvskHessian R μ lam w₀ *ᵥ u.ofLp) = -45 ∧
      ¬ (mvskHessian R μ lam w₀).PosSemidef ∧
      ∀ γ : ℝ, lam 2 ≤ γ →
        ¬ ∀ w ∈ portfolioSimplex 2, (mvskHessian R μ ![lam 0, lam 1, γ, lam 3] w).PosSemidef := by
  intro μ R M lam w₀ u
  have hμ_int : ∀ f : Fin 4 → ℝ, ∫ p, f p ∂μ = (1 / 4 : ℝ) * ∑ p : Fin 4, f p := fun f ↦ by
    rw [integral_smul_measure, integral_count]; simp
  have hV_pd : (covMatrix R μ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; simp [covMatrix_apply, mul_comm]) fun x hx ↦ ?_
    rw [show star x ⬝ᵥ (covMatrix R μ *ᵥ x) = 5 / 2 * x 0 ^ 2 + (x 0 + x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, covMatrix_apply, hμ_int, Fin.sum_univ_two,
        Fin.sum_univ_four, R]; ring]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [hx0, h1])
      rw [hx0]; nlinarith [sq_pos_of_ne_zero hx1]
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1)]
  have hF_eval : ∀ w ∈ portfolioSimplex 2, scalarizedMvsk M R μ lam w = 9 / 2 * w 0 ^ 2 := by
    intro w hw
    have hw1 : w 1 = 1 - w 0 := by
      linarith [show w 0 + w 1 = 1 by simpa [Fin.sum_univ_two] using hw.2]
    simp only [scalarizedMvsk_apply, lam, M, momentObj_eq_integral, hμ_int, Fin.sum_univ_four,
      inner_eq_sum_coords, Fin.sum_univ_two, R, hw1]; norm_num; ring
  have hstrict : StrictConvexOn ℝ (portfolioSimplex 2) (scalarizedMvsk M R μ lam) := by
    refine ⟨convex_portfolioSimplex 2, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    rw [hF_eval (a • x + b • y) ((convex_portfolioSimplex 2) hx hy ha.le hb.le hab),
      hF_eval x hx, hF_eval y hy]
    have hx0y0 : x 0 ≠ y 0 := fun hEq ↦ hxy <| by
      have hx1 : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
      have hy1 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
      ext i; fin_cases i <;> [exact hEq; (dsimp; linarith)]
    have hdiff : a * (9 / 2 * x 0 ^ 2) + b * (9 / 2 * y 0 ^ 2) -
        9 / 2 * (a • x + b • y) 0 ^ 2 = 9 / 2 * a * b * (x 0 - y 0) ^ 2 := by
      have hsub : a * (9 / 2 * x 0 ^ 2) + b * (9 / 2 * y 0 ^ 2) - 9 / 2 * (a * x 0 + b * y 0) ^ 2 =
          9 / 2 * a * b * (x 0 - y 0) ^ 2 +
            9 / 2 * (a * x 0 ^ 2 + b * y 0 ^ 2) * (1 - (a + b)) := by ring
      rw [hab, sub_self, mul_zero, add_zero] at hsub; exact hsub
    have hpos : 0 < 9 / 2 * a * b * (x 0 - y 0) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx0y0))
    simp only [smul_eq_mul]; linarith
  have hw₀ : w₀ ∈ portfolioSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [w₀], by simp [w₀, Fin.sum_univ_two]⟩
  have hquad_gen : ∀ γ : ℝ,
      u.ofLp ⬝ᵥ (mvskHessian R μ ![lam 0, lam 1, γ, lam 3] w₀ *ᵥ u.ofLp) = -45 * γ := fun γ ↦ by
    simp only [dotProduct, Matrix.mulVec, mvskHessian_apply, hμ_int, Fin.sum_univ_two,
      Fin.sum_univ_four, phiScalar_def, inner_eq_sum_coords, lam, R, w₀, u]; norm_num; ring
  have hquad_one : u.ofLp ⬝ᵥ (mvskHessian R μ lam w₀ *ᵥ u.ofLp) = -45 := by
    have heq : ![lam 0, lam 1, (1 : ℝ), lam 3] = lam := by ext i; fin_cases i <;> rfl
    simpa [heq] using hquad_gen 1
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [lam], by simp [lam, Fin.sum_univ_four]⟩,
    by ext i; fin_cases i <;> simp [expectedReturn_apply, hμ_int, Fin.sum_univ_four, R]; norm_num,
    hV_pd, hstrict, hw₀, hquad_one, fun hpsd ↦ by
      have hnn := hpsd.dotProduct_mulVec_nonneg u.ofLp; simp only [star_trivial] at hnn; linarith,
    fun γ hγ hall ↦ by
      have hnn := (hall w₀ hw₀).dotProduct_mulVec_nonneg u.ofLp
      simp only [star_trivial] at hnn; rw [hquad_gen γ] at hnn
      linarith [show (1 : ℝ) ≤ γ by simpa [lam] using hγ]⟩

private lemma deriv_nonneg_of_convexOn_Ioo {g g' g'' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hconv : ConvexOn ℝ (Set.Ioo (-ε) ε) g) (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hg'' : ∀ t, HasDerivAt g' (g'' t) t) : 0 ≤ g'' 0 := by
  have hmono : MonotoneOn (deriv g) (Set.Ioo (-ε) ε) :=
    hconv.monotoneOn_deriv fun t _ ↦ (hg' t).differentiableAt
  rw [show deriv g = g' from funext fun t ↦ (hg' t).deriv] at hmono
  refine ge_of_tendsto (hg'' 0).tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr ht.1).le
    (sub_nonneg.mpr (hmono ⟨by linarith, hε⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1.le))

private lemma continuous_quadratic_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (lam : Fin 4 → ℝ) (w d v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun s : ℝ ↦ v.ofLp ⬝ᵥ (mvskHessian R μ lam (w + s • d) *ᵥ v.ofLp) := by
  let f₀ : Ω → ℝ := fun ω ↦ 2 * lam 1 * ⟪R ω, v⟫ ^ 2 -
    6 * lam 2 * (⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2) + 12 * lam 3 * (⟪R ω, w⟫ * ⟪R ω, w⟫ * ⟪R ω, v⟫ ^ 2)
  let f₁ : Ω → ℝ := fun ω ↦ -6 * lam 2 * (⟪R ω, d⟫ * ⟪R ω, v⟫ ^ 2) +
    24 * lam 3 * (⟪R ω, w⟫ * ⟪R ω, d⟫ * ⟪R ω, v⟫ ^ 2)
  let f₂ : Ω → ℝ := fun ω ↦ 12 * lam 3 * (⟪R ω, d⟫ * ⟪R ω, d⟫ * ⟪R ω, v⟫ ^ 2)
  have hf₀ : Integrable f₀ μ := (((integrable_inner_sq hR2 v).const_mul _).sub
    ((integrable_inner_mul_inner_sq hR3 w v).const_mul _)).add
    ((integrable_inner2_mul_inner_sq hR4 w w v).const_mul _)
  have hf₁ : Integrable f₁ μ := ((integrable_inner_mul_inner_sq hR3 d v).const_mul _).add
    ((integrable_inner2_mul_inner_sq hR4 w d v).const_mul _)
  have hf₂ : Integrable f₂ μ := (integrable_inner2_mul_inner_sq hR4 d d v).const_mul _
  have hpoly : (fun s : ℝ ↦ v.ofLp ⬝ᵥ (mvskHessian R μ lam (w + s • d) *ᵥ v.ofLp)) =
      fun s : ℝ ↦ (∫ ω, f₀ ω ∂μ) + s * (∫ ω, f₁ ω ∂μ) + s ^ 2 * (∫ ω, f₂ ω ∂μ) := by
    ext s; rw [dotProduct_mvskHessian_mulVec hR2 hR3 hR4 lam (w + s • d) v]
    have hid : (fun ω ↦ 2 * phiScalar lam (R ω) (w + s • d) * ⟪R ω, v⟫ ^ 2) =
        fun ω ↦ f₀ ω + s * f₁ ω + s ^ 2 * f₂ ω := by
      ext ω; dsimp [f₀, f₁, f₂]; simp only [phiScalar_def, inner_add_right, inner_smul_right]; ring
    have hf1s : Integrable (fun ω ↦ s * f₁ ω) μ := hf₁.const_mul s
    have hf01 : Integrable (fun ω ↦ f₀ ω + s * f₁ ω) μ := hf₀.add hf1s
    have hf2s : Integrable (fun ω ↦ s ^ 2 * f₂ ω) μ := hf₂.const_mul (s ^ 2)
    rw [hid, integral_add hf01 hf2s, integral_add hf₀ hf1s, integral_const_mul, integral_const_mul]
  rw [hpoly]
  exact (continuous_const.add (continuous_id.mul continuous_const)).add
    ((continuous_id.pow 2).mul continuous_const)

/-- **Repaired Observation 9 (`\label{covex_lambda}`, `MVSK.tex:600-606`)**: `scalarizedMvsk` is
convex on `portfolioSimplex n` iff at every `w ∈ portfolioSimplex n`, `mvskHessian R μ lam w` is
positive semidefinite on the simplex tangent subspace `{v | ∑ i, v i = 0}`. -/
theorem convexOn_portfolioSimplex_iff_tangent_hessian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ) :
    ConvexOn ℝ (portfolioSimplex n) (scalarizedMvsk M R μ lam) ↔
      ∀ w ∈ portfolioSimplex n, ∀ v : EuclideanSpace ℝ (Fin n),
        ∑ i, v i = 0 → 0 ≤ v.ofLp ⬝ᵥ (mvskHessian R μ lam w *ᵥ v.ofLp) := by
  refine ⟨fun hconv w hw v hv ↦ ?_, fun htan ↦ convexOn_of_mvskHessian_dir_nonneg hR2 hR3 hR4 M lam
    (convex_portfolioSimplex n) fun w hw x hx y hy ↦ htan w hw (y - x) <| by
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hy.2, hx.2, sub_self]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show v = 0 by ext i; exact Fin.elim0 i]
  · have hinterior : ∀ u ∈ portfolioSimplex n, (∀ i, 0 < u i) →
        0 ≤ v.ofLp ⬝ᵥ (mvskHessian R μ lam u *ᵥ v.ofLp) := fun u hu hu_pos ↦ by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let umin := Finset.univ.inf' hne fun i ↦ u i
      let vmax := Finset.univ.sup' hne (fun i ↦ |v i|) + 1
      have humin : 0 < umin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hu_pos i
      have hvmax : 0 < vmax := by
        linarith [abs_nonneg (v ⟨0, hn⟩), Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ ⟨0, hn⟩)]
      let ε : ℝ := umin / vmax
      have hε : 0 < ε := div_pos humin hvmax
      have hmem : ∀ t ∈ Set.Ioo (-ε) ε, u + t • v ∈ portfolioSimplex n := fun t ht ↦ by
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hvi : |v i| ≤ vmax :=
            (Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)).trans (le_add_of_nonneg_right
              zero_le_one)
          have htv : |t * v i| ≤ u i := by
            rw [abs_mul]
            exact (mul_le_mul (abs_lt.mpr ht).le hvi (abs_nonneg _) hε.le).trans
              (by rw [div_mul_cancel₀ _ hvmax.ne']; exact Finset.inf'_le _ (Finset.mem_univ i))
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [(abs_le.mp htv).1]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hu.2, hv, mul_zero, add_zero]
      have hline : ConvexOn ℝ (Set.Ioo (-ε) ε)
          (fun t : ℝ ↦ scalarizedMvsk M R μ lam (u + t • v)) := by
        refine ⟨convex_Ioo (-ε) ε, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
        have hcomb : u + (a * t₁ + b * t₂) • v = a • (u + t₁ • v) + b • (u + t₂ • v) := by
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc u i + (a * t₁ + b * t₂) * v i
                = (a + b) * u i + (a * (t₁ * v i) + b * (t₂ * v i)) := by rw [hab]; ring
            _ = _ := by ring
        simp only [smul_eq_mul]; rw [hcomb]
        simpa only [smul_eq_mul] using hconv.2 (hmem t₁ ht₁) (hmem t₂ ht₂) ha hb hab
      simpa only [zero_smul, add_zero] using deriv_nonneg_of_convexOn_Ioo hε hline
        (hasDerivAt_scalarizedMvsk_line hR2 hR3 hR4 M lam u v)
        (hasDerivAt_grad_scalarizedMvsk_line hR2 hR3 hR4 M lam u v)
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ) / n
    have hc_mem : c ∈ portfolioSimplex n := ⟨fun _ ↦ by positivity, by
      change ∑ _ : Fin n, (1 : ℝ) / n = 1
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')⟩
    have hseq : ∀ k : ℕ, 0 ≤ v.ofLp ⬝ᵥ
        (mvskHessian R μ lam (w + ((1 : ℝ) / (k + 2)) • (c - w)) *ᵥ v.ofLp) := fun k ↦ by
      let δ : ℝ := 1 / ((k : ℝ) + 2)
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ < 1 := by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
      have hcomb : w + δ • (c - w) = (1 - δ) • w + δ • c := by
        rw [smul_sub, sub_smul, one_smul]; abel
      refine hinterior _ (hcomb ▸ (convex_portfolioSimplex n) hw hc_mem
        (sub_nonneg.mpr hδ1.le) hδ0.le (sub_add_cancel 1 δ)) fun i ↦ ?_
      rw [hcomb, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linarith [mul_nonneg (sub_nonneg.mpr hδ1.le) (hw.1 i),
        (mul_pos hδ0 (by dsimp [c]; positivity) : 0 < δ * c i)]
    have hδ_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp :=
      (continuous_quadratic_eval hR2 hR3 hR4 lam w (c - w) v).continuousAt.tendsto.comp hδ_lim
    simp only [Function.comp_def, zero_smul, add_zero] at hcomp
    exact ge_of_tendsto hcomp (Eventually.of_forall hseq)

end ObservationNineAndRepair

/-! ### 4. Hyper-Parameter Regions (`conv_doms_3`) and Joint Non-Vacuity Witness -/

section HyperParameterRegions

/-- Reduced 3D hyper-parameter simplex `\hat{Δ} = {(λ₂, λ₃, λ₄) ≥ 0 : λ₂ + λ₃ + λ₄ ≤ 1}`
(`MVSK.tex:627`). -/
@[expose] def hatDelta : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}

/-- Definitional equality for `hatDelta`. -/
theorem hatDelta_def :
    hatDelta = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1} := rfl

/-- Membership characterization for `hatDelta`. -/
@[simp]
theorem mem_hatDelta_iff {p : ℝ × ℝ × ℝ} :
    p ∈ hatDelta ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1 := Iff.rfl

/-- Unconditional convexity region `Λ₊ = {(λ₂, λ₃, λ₄) ∈ \hat{Δ} : (3/8) λ₃² ≤ λ₂ λ₄}`
(`MVSK.tex:628`). -/
@[expose] def lambdaPlus : Set (ℝ × ℝ × ℝ) :=
  {p ∈ hatDelta | (3 / 8 : ℝ) * p.2.1 ^ 2 ≤ p.1 * p.2.2}

/-- Definitional equality for `lambdaPlus`. -/
theorem lambdaPlus_def :
    lambdaPlus = {p : ℝ × ℝ × ℝ | p ∈ hatDelta ∧ (3 / 8 : ℝ) * p.2.1 ^ 2 ≤ p.1 * p.2.2} := rfl

/-- Membership characterization for `lambdaPlus`. -/
@[simp]
theorem mem_lambdaPlus_iff {p : ℝ × ℝ × ℝ} :
    p ∈ lambdaPlus ↔ p ∈ hatDelta ∧ (3 / 8 : ℝ) * p.2.1 ^ 2 ≤ p.1 * p.2.2 := Iff.rfl

/-- Domain-dependent convexity region `Λ(a, b) = {(λ₂, λ₃, λ₄) ∈ \hat{Δ} : posCoefCond3 ... a b}`
(`Λ_Δ` and `Λ_□` in `MVSK.tex:629-630`). -/
@[expose] def lambdaRegion (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ hatDelta | posCoefCond3 p.1 p.2.1 p.2.2 a b}

/-- Definitional equality for `lambdaRegion`. -/
theorem lambdaRegion_def (a b : ℝ) :
    lambdaRegion a b = {p : ℝ × ℝ × ℝ | p ∈ hatDelta ∧ posCoefCond3 p.1 p.2.1 p.2.2 a b} := rfl

/-- Membership characterization for `lambdaRegion`. -/
@[simp]
theorem mem_lambdaRegion_iff {a b : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ lambdaRegion a b ↔ p ∈ hatDelta ∧ posCoefCond3 p.1 p.2.1 p.2.2 a b := Iff.rfl

/-- `Λ₊ ⊆ Λ(a, b)` for all `a, b : ℝ` (`MVSK.tex:622`). -/
theorem lambdaPlus_subset_lambdaRegion (a b : ℝ) : lambdaPlus ⊆ lambdaRegion a b := by
  rintro ⟨l2, l3, l4⟩ ⟨hhat, hquad⟩
  refine ⟨hhat, ?_⟩
  rcases hhat.2.2.1.eq_or_lt with h40 | h4pos
  · have hl3 : l3 = 0 := by
      have h0 : (3 / 8 : ℝ) * l3 ^ 2 ≤ 0 := by rw [← h40, mul_zero] at hquad; exact hquad
      nlinarith [sq_nonneg l3]
    exact Or.inl ⟨h40.symm, by simp [hl3, hhat.1]⟩
  · exact Or.inr (Or.inl ⟨h4pos, (le_sqrt_iff_three_sq_le hhat.1 hhat.2.1 h4pos.le).mpr
      (by linarith)⟩)

/-- `Λ(a, b) ⊆ \hat{Δ}` (`MVSK.tex:622`). -/
theorem lambdaRegion_subset_hatDelta (a b : ℝ) : lambdaRegion a b ⊆ hatDelta := fun _ hp ↦ hp.1

/-- Nesting monotonicity: `[a, b] ⊆ [a', b']` implies `Λ(a', b') ⊆ Λ(a, b)` (`MVSK.tex:659`). -/
theorem lambdaRegion_subset_of_Icc_subset {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    (hab : a ≤ b) : lambdaRegion a' b' ⊆ lambdaRegion a b := by
  rintro ⟨l2, l3, l4⟩ ⟨hhat, hcond⟩
  let lam : Fin 4 → ℝ := ![0, l2, l3, l4]
  have hIcc' := (psiPoly_nonnegOn_Icc_iff (lam := lam) hhat.1 hhat.2.1 hhat.2.2.1
    (ha.trans (hab.trans hb))).mpr hcond
  exact ⟨hhat, (psiPoly_nonnegOn_Icc_iff (lam := lam) hhat.1 hhat.2.1 hhat.2.2.1 hab).mp
    fun y hy ↦ hIcc' y ⟨ha.trans hy.1, hy.2.trans hb⟩⟩

/-- Projection of `lam ∈ stdSimplexSet 4` onto `(lam 1, lam 2, lam 3)` lands in `hatDelta`. -/
theorem mem_hatDelta_of_mem_stdSimplexSet {lam : Fin 4 → ℝ}
    (hlam : lam ∈ Multiobjective.stdSimplexSet 4) : (lam 1, lam 2, lam 3) ∈ hatDelta := by
  have hsum : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by simpa [Fin.sum_univ_four] using hlam.2
  exact ⟨hlam.1 1, hlam.1 2, hlam.1 3, by linarith [hlam.1 0]⟩

/-- **Joint non-vacuity witness (`MVSK.tex:588-598,620-643`)**: on `(Bool × Bool,
fairBoolMeasure.prod fairBoolMeasure)` with `R p = (rademacherBool p.1, rademacherBool p.2)`,
`M = (1, 0)`, and `lam = ![1/4, 1/4, 1/4, 1/4]`, we simultaneously have `E[R] = 0`, `covMatrix R μ
= I ≻ 0`, `lam ∈ Δ⁴`, `lam > 0`, `(lam 1, lam 2, lam 3) ∈ Λ₊`, `StrictConvexOn` on `Δ²` and
`[-1, 1]²`, and unique global Pareto-optimal solutions on both domains. -/
theorem joint_strictConvex_pareto_witness :
    let μ : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
    let R : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun p ↦
      WithLp.toLp 2 ![rademacherBool p.1, rademacherBool p.2]
    let M : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let lam : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    expectedReturn μ R = 0 ∧ (covMatrix R μ).PosDef ∧ lam ∈ Multiobjective.stdSimplexSet 4 ∧
      (∀ i, 0 < lam i) ∧ (lam 1, lam 2, lam 3) ∈ lambdaPlus ∧
      StrictConvexOn ℝ (portfolioSimplex 2) (scalarizedMvsk M R μ lam) ∧
      StrictConvexOn ℝ (portfolioCube 2) (scalarizedMvsk M R μ lam) ∧
      (∃! wStar, wStar ∈ portfolioSimplex 2 ∧
        IsMinOn (scalarizedMvsk M R μ lam) (portfolioSimplex 2) wStar ∧
        MvskParetoOptimal (portfolioSimplex 2) M R μ wStar) ∧
      (∃! wStar, wStar ∈ portfolioCube 2 ∧
        IsMinOn (scalarizedMvsk M R μ lam) (portfolioCube 2) wStar ∧
        MvskParetoOptimal (portfolioCube 2) M R μ wStar) := by
  intro μ R M lam
  have hprod_eval : ∀ f : Bool × Bool → ℝ,
      ∫ p, f p ∂μ = ((f (false, false) + f (false, true)) +
        (f (true, false) + f (true, true))) / 4 := fun f ↦ by
    rw [integral_prod _ Integrable.of_finite]; simp [integral_fairBoolMeasure]; ring
  have hR_lp : ∀ k : ℕ, MemLp R k μ := fun k ↦
    MemLp.of_bound continuous_of_discreteTopology.aestronglyMeasurable 2 (.of_forall fun p ↦ by
      have hsq : ‖R p‖ ^ 2 = 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, R]
        cases p.1 <;> cases p.2 <;> norm_num [rademacherBool_false, rademacherBool_true]
      nlinarith [norm_nonneg (R p)])
  have hR2 := hR_lp 2; have hR3 := hR_lp 3; have hR4 := hR_lp 4
  have hcov_pd : (covMatrix R μ).PosDef := by
    rw [show covMatrix R μ = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [covMatrix_apply, hprod_eval, R] <;> norm_num]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; simp [Matrix.one_apply, eq_comm]) fun x hx ↦ ?_
    rw [show star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 by
      simp [dotProduct, Fin.sum_univ_two, sq]]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [hx0, h1])
      rw [hx0]; nlinarith [sq_pos_of_ne_zero hx1]
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 1)]
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hlam_simp : lam ∈ Multiobjective.stdSimplexSet 4 :=
    ⟨fun i ↦ (hlam_pos i).le, by simp [lam, Fin.sum_univ_four]; norm_num⟩
  have hphi_pos : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ᵐ p ∂μ, 0 < phiScalar lam (R p) w :=
    fun w ↦ ae_of_all μ fun p ↦ by
      rw [← psiPoly_inner_eq_phiScalar]
      have h8 : 0 < 8 * lam 3 * psiPoly lam ⟪R p, w⟫ := by
        rw [eight_mul_psiPoly]
        have hdisc : (0 : ℝ) < 8 * lam 1 * lam 3 - 3 * lam 2 ^ 2 := by norm_num [lam]
        nlinarith [sq_nonneg (4 * lam 3 * ⟪R p, w⟫ - lam 2)]
      nlinarith [hlam_pos 3]
  have hss := strictConvexOn_scalarizedMvsk_of_ae_phiScalar_pos hR2 hR3 hR4 M lam
    (convex_portfolioSimplex 2) hcov_pd fun w _ ↦ hphi_pos w
  have hsc := strictConvexOn_scalarizedMvsk_of_ae_phiScalar_pos hR2 hR3 hR4 M lam
    (convex_portfolioCube 2) hcov_pd fun w _ ↦ hphi_pos w
  exact ⟨by ext i; fin_cases i <;> simp [expectedReturn_apply, hprod_eval, R],
    hcov_pd, hlam_simp, hlam_pos, ⟨mem_hatDelta_of_mem_stdSimplexSet hlam_simp,
      by norm_num [lam]⟩, hss, hsc,
    existsUnique_isMinOn_mvskParetoOptimal_of_strictConvex hR2 hR3 hR4 M hlam_pos
      (isCompact_portfolioSimplex 2) (portfolioSimplex_nonempty_iff.mpr (by decide)) hss,
    existsUnique_isMinOn_mvskParetoOptimal_of_strictConvex hR2 hR3 hR4 M hlam_pos
      (isCompact_portfolioCube 2) (portfolioCube_nonempty 2) hsc⟩

end HyperParameterRegions

end Papers.arxiv_2302_10573

end
