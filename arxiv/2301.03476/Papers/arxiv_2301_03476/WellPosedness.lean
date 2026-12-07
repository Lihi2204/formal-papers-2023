module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v2),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03476.Rates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Well-Posedness, Nonnegativity, and Global Existence for the Mucilage Chemostat System

Local Lipschitz regularity of $F(t, X^+)$, Picard–Lindelöf maximal solutions, nonnegativity,
Gronwall bounds, and global existence/uniqueness for `(S+)` and `(S)` in Charles Pierre and Guy
Vallet, *A mathematical model of marine mucilage, the case of the liga on the Basque coast*
(`arXiv:2301.03476v2`, `hal_2023_01.tex`), proved under standard Lean axioms:
- **Lemma 2**: `posPartLipConst`, `locallyLipschitz_mucilageFieldPosPart`,
  `posPartSolutionOn_eqOn`, `exists_maximal_posPartSolution`.
- **Lemma 3** & **Theorem 1(1)**:
  `mucilageFieldPosPart_nonneg_of_coord_nonpos`, `nonneg_of_isPosPartSolutionOn`,
  `exists_maximal_mucilageSolution`.
- **Lemma 4** (`\label{globale}`, `\eqref{Gronwall}`) & **Theorem 1(2)**: `gronwallConst`,
  `inner_mucilageFieldPosPart_le`, `norm_sq_le_of_isPosPartSolutionOn`, `mucilageSol`,
  `existsUnique_posPartSolutionGlobal`, `existsUnique_mucilageSolutionGlobal`.
-/

public section
namespace Papers.arxiv_2301_03476

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ## 1. Lipschitz Regularity of `mucilageFieldPosPart` (Lemma 2) -/

section FieldLipschitz
variable {P : MucilageParameters} {M t : ℝ}
private lemma growthRateD_posPart_eq (P : MucilageParameters) (t a b : ℝ) :
    growthRateD P t (max a 0) (max b 0) = growthRateD P t a b := by
  simp only [growthRateD_def, auxA_def, max_assoc, max_self]
private lemma consumptionRateN_posPart_eq (P : MucilageParameters) (t a b : ℝ) :
    consumptionRateN P t (max a 0) (max b 0) = consumptionRateN P t a b := by
  simp only [consumptionRateN_def, auxA_def, max_assoc, max_self]
private lemma secretionRateM_posPart_eq (P : MucilageParameters) (t a b : ℝ) :
    secretionRateM P t (max a 0) (max b 0) = secretionRateM P t a b := by
  simp only [secretionRateM_def, auxA_def, max_assoc, max_self]
private lemma consumptionRateC_posPart_eq (P : MucilageParameters) (t a b : ℝ) :
    consumptionRateC P t (max a 0) (max b 0) = consumptionRateC P t a b := by
  simp only [consumptionRateC_def, consumptionRateN_def, consumptionRateM_def, auxA_def,
    max_assoc, max_self]
private lemma abs_monod_posPart_sub_le {V K x₁ x₂ M : ℝ} (hM : 0 < M) (hV_pos : 0 < V)
    (hV_lt : V < M) (hK : 1 / M < K) :
    |V * (max x₁ 0 / (K + max x₁ 0)) - V * (max x₂ 0 / (K + max x₂ 0))| ≤ M ^ 2 * |x₁ - x₂| := by
  set u₁ := max x₁ 0; set u₂ := max x₂ 0; have hK_pos : 0 < K := (one_div_pos.mpr hM).trans hK
  have hd₁ : 0 < K + u₁ := add_pos_of_pos_of_nonneg hK_pos (le_max_right x₁ 0)
  have hd₂ : 0 < K + u₂ := add_pos_of_pos_of_nonneg hK_pos (le_max_right x₂ 0)
  rw [show V * (u₁ / (K + u₁)) - V * (u₂ / (K + u₂)) =
      V * K * (u₁ - u₂) / ((K + u₁) * (K + u₂)) by field_simp [hd₁.ne', hd₂.ne']; ring,
    abs_div, abs_mul, abs_mul, abs_of_pos hV_pos, abs_of_pos hK_pos, abs_of_pos (mul_pos hd₁ hd₂)]
  have hden : K * K ≤ (K + u₁) * (K + u₂) := mul_le_mul (by linarith [le_max_right x₁ 0])
    (by linarith [le_max_right x₂ 0]) hK_pos.le hd₁.le
  have hinvK : 1 / K ≤ M := by
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hM) hK.le
  exact ((div_le_div_of_nonneg_left (by positivity) (mul_pos hK_pos hK_pos) hden).trans_eq
    (by field_simp [hK_pos.ne'] : V * K * |u₁ - u₂| / (K * K) = V * (1 / K) * |u₁ - u₂|)).trans
    ((mul_le_mul (mul_le_mul hV_lt.le hinvK (by positivity) hM.le) (abs_posPart_sub_le x₁ x₂)
      (abs_nonneg _) (by positivity)).trans_eq (by ring))
/-- Global Lipschitz bound for `N ↦ uptakeN P t (max N 0)` uniformly for $t \ge 0$. -/
theorem abs_uptakeN_posPart_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (N₁ N₂ : ℝ) :
    |uptakeN P t (max N₁ 0) - uptakeN P t (max N₂ 0)| ≤ M ^ 2 * |N₁ - N₂| := by
  rw [uptakeN_def, uptakeN_def]; exact abs_monod_posPart_sub_le hP.bound_pos
    (hP.VNmax_pos ht) (hP.VNmax_mem ht).2 (hP.KN_mem ht).1
/-- Global Lipschitz bound for `C ↦ uptakeC P t (max C 0)` uniformly for $t \ge 0$. -/
theorem abs_uptakeC_posPart_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (C₁ C₂ : ℝ) :
    |uptakeC P t (max C₁ 0) - uptakeC P t (max C₂ 0)| ≤ M ^ 2 * |C₁ - C₂| := by
  rw [uptakeC_def, uptakeC_def]; exact abs_monod_posPart_sub_le hP.bound_pos
    (hP.VCmax_pos ht) (hP.VCmax_mem ht).2 (hP.KC_mem ht).1
private lemma abs_auxA_growth_sub_le (hP : P.HasBounds M) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |auxA P.QCMin QC₁ P.QNMin QN₁ - auxA P.QCMin QC₂ P.QNMin QN₂| ≤
      M * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  simpa only [sub_self, abs_zero, add_zero, mul_zero, zero_div, zero_add, one_div, div_inv_eq_mul,
    mul_comm _ M] using abs_auxA_sub_auxA_le (δ := 1 / M) hP.inv_bound_pos hP.QCMin_mem.1.le
    hP.QCMin_mem.1.le hP.QNMin_mem.1.le hP.QNMin_mem.1.le (b₁ := QC₁) (d₁ := QN₁) (b₂ := QC₂)
    (d₂ := QN₂)
private lemma abs_auxA_secretion_sub_le (hP : P.HasBounds M) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |auxA P.QCMin QC₁ (P.α * max QN₁ 0) QC₁ - auxA P.QCMin QC₂ (P.α * max QN₂ 0) QC₂| ≤
      2 * M ^ 2 * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  have h := abs_auxA_sub_auxA_same_le (δ := 1 / M) hP.inv_bound_pos hP.QCMin_mem.1.le
    hP.QCMin_mem.1.le (b₁ := QC₁) (c₁ := P.α * max QN₁ 0) (b₂ := QC₂) (c₂ := P.α * max QN₂ 0)
  simp only [sub_self, abs_zero, zero_add, one_div, div_inv_eq_mul] at h
  have hα : |P.α * max QN₁ 0 - P.α * max QN₂ 0| ≤ M * |QN₁ - QN₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos hP.α_pos]
    exact mul_le_mul hP.α_mem.2.le (abs_posPart_sub_le QN₁ QN₂) (abs_nonneg _) hP.bound_pos.le
  nlinarith [le_mul_of_one_le_left (abs_nonneg (QC₁ - QC₂)) hP.one_lt_bound.le,
    abs_nonneg (QC₁ - QC₂), abs_nonneg (QN₁ - QN₂), hP.bound_pos]
private lemma abs_mul_auxA_le {r A₁ A₂ C : ℝ} (hr0 : 0 < r) (hrM : r < M) (hA : |A₁ - A₂| ≤ C) :
    |r * A₁ - r * A₂| ≤ M * C := by
  rw [← mul_sub, abs_mul, abs_of_pos hr0]
  exact mul_le_mul hrM.le hA (abs_nonneg _) (hr0.trans hrM).le
/-- Global Lipschitz bound for `growthRateD P t` in $(Q_C, Q_N)$ uniformly for $t \ge 0$. -/
theorem abs_growthRateD_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |growthRateD P t QC₁ QN₁ - growthRateD P t QC₂ QN₂| ≤
      M ^ 2 * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  rw [growthRateD_def, growthRateD_def]; exact (abs_mul_auxA_le (hP.μD_pos ht) (hP.μD_mem ht).2
    (abs_auxA_growth_sub_le hP QC₁ QN₁ QC₂ QN₂)).trans_eq (by ring)
/-- Global Lipschitz bound for `consumptionRateN P t` in $(Q_C, Q_N)$ uniformly for $t \ge 0$. -/
theorem abs_consumptionRateN_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |consumptionRateN P t QC₁ QN₁ - consumptionRateN P t QC₂ QN₂| ≤
      M ^ 2 * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  rw [consumptionRateN_def, consumptionRateN_def]; exact (abs_mul_auxA_le (hP.θD_pos ht)
    (hP.θD_mem ht).2 (abs_auxA_growth_sub_le hP QC₁ QN₁ QC₂ QN₂)).trans_eq (by ring)
/-- Global Lipschitz bound for `secretionRateM P t` in $(Q_C, Q_N)$ uniformly for $t \ge 0$. -/
theorem abs_secretionRateM_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |secretionRateM P t QC₁ QN₁ - secretionRateM P t QC₂ QN₂| ≤
      2 * M ^ 3 * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  rw [secretionRateM_def, secretionRateM_def]; exact (abs_mul_auxA_le (hP.μM_pos ht)
    (hP.μM_mem ht).2 (abs_auxA_secretion_sub_le hP QC₁ QN₁ QC₂ QN₂)).trans_eq (by ring)
/-- Global Lipschitz bound for `consumptionRateM P t` in $(Q_C, Q_N)$ uniformly for $t \ge 0$. -/
theorem abs_consumptionRateM_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |consumptionRateM P t QC₁ QN₁ - consumptionRateM P t QC₂ QN₂| ≤
      2 * M ^ 3 * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  rw [consumptionRateM_def, consumptionRateM_def]; exact (abs_mul_auxA_le (hP.θM_pos ht)
    (hP.θM_mem ht).2 (abs_auxA_secretion_sub_le hP QC₁ QN₁ QC₂ QN₂)).trans_eq (by ring)
/-- Global Lipschitz bound for `consumptionRateC P t` in $(Q_C, Q_N)$ uniformly for $t \ge 0$. -/
theorem abs_consumptionRateC_sub_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC₁ QN₁ QC₂ QN₂ : ℝ) :
    |consumptionRateC P t QC₁ QN₁ - consumptionRateC P t QC₂ QN₂| ≤
      3 * M ^ 3 * (|QC₁ - QC₂| + |QN₁ - QN₂|) := by
  rw [consumptionRateC_def, consumptionRateC_def,
    show P.α * consumptionRateN P t QC₁ QN₁ + consumptionRateM P t QC₁ QN₁ -
      (P.α * consumptionRateN P t QC₂ QN₂ + consumptionRateM P t QC₂ QN₂) =
      P.α * (consumptionRateN P t QC₁ QN₁ - consumptionRateN P t QC₂ QN₂) +
      (consumptionRateM P t QC₁ QN₁ - consumptionRateM P t QC₂ QN₂) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hP.α_pos]
  nlinarith [mul_le_mul hP.α_mem.2.le (abs_consumptionRateN_sub_le hP ht QC₁ QN₁ QC₂ QN₂)
    (abs_nonneg _) hP.bound_pos.le, abs_consumptionRateM_sub_le hP ht QC₁ QN₁ QC₂ QN₂]
/-- Explicit spatial Lipschitz constant $(24 + 12 R^+) (M^+)^3$ for `mucilageFieldPosPart P t` on
the hypercube $[-R, R]^6$ and closed Euclidean ball $\overline{B}(0, R)$. -/
noncomputable def posPartLipConst (M R : ℝ) : ℝ≥0 := ((24 + 12 * max R 0) * max M 0 ^ 3).toNNReal
theorem posPartLipConst_def (M R : ℝ) :
    posPartLipConst M R = ((24 + 12 * max R 0) * max M 0 ^ 3).toNNReal := by rfl
/-- Real coercion formula for `posPartLipConst M R` when $0 \le M$ and $0 \le R$. -/
theorem posPartLipConst_coe {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    (posPartLipConst M R : ℝ) = (24 + 12 * R) * M ^ 3 := by
  rw [posPartLipConst_def, max_eq_left hM, max_eq_left hR, Real.coe_toNNReal _ (by positivity)]
private lemma abs_lin_posPart_sub_le {k c x₁ x₂ U Nrm : ℝ} (hk_nn : 0 ≤ k)
    (hk_le : k * Nrm ≤ c * U) (hx : |x₁ - x₂| ≤ Nrm) :
    |k * (max x₁ 0 - max x₂ 0)| ≤ c * U := by
  rw [abs_mul, abs_of_nonneg hk_nn]
  exact (mul_le_mul_of_nonneg_left ((abs_posPart_sub_le x₁ x₂).trans hx) hk_nn).trans hk_le
private lemma abs_rate_posPart_sub_le (x₁ : ℝ) {f₁ f₂ x₂ c R M Nrm : ℝ}
    (hf₁_nn : 0 ≤ f₁) (hf₁_le : f₁ ≤ M ^ 3) (hf_sub : |f₁ - f₂| ≤ c * (M ^ 3 * Nrm))
    (hx_sub : |x₁ - x₂| ≤ Nrm) (hR : 0 ≤ R) (hx₂ : x₂ ≤ R) :
    |f₁ * max x₁ 0 - f₂ * max x₂ 0| ≤ M ^ 3 * Nrm + c * (R * (M ^ 3 * Nrm)) := by
  rw [show f₁ * max x₁ 0 - f₂ * max x₂ 0 =
    f₁ * (max x₁ 0 - max x₂ 0) + (f₁ - f₂) * max x₂ 0 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hf₁_nn, abs_of_nonneg (le_max_right x₂ 0)]
  exact add_le_add (mul_le_mul hf₁_le ((abs_posPart_sub_le x₁ x₂).trans hx_sub) (abs_nonneg _)
    (hf₁_nn.trans hf₁_le)) ((mul_le_mul hf_sub (max_le hx₂ hR) (le_max_right x₂ 0)
      ((abs_nonneg _).trans hf_sub)).trans_eq
      (show c * (M ^ 3 * Nrm) * R = c * (R * (M ^ 3 * Nrm)) by ring))
private lemma abs_mucilageFieldPosPart_coord_sub_le {R : ℝ} (hP : P.HasBounds M) (ht : 0 ≤ t)
    {X Y : EuclideanSpace ℝ (Fin 6)} (hX : X ∈ ODE.boxCube (Fin 6) (-R) R)
    (hY : Y ∈ ODE.boxCube (Fin 6) (-R) R) (i : Fin 6) :
    |mucilageFieldPosPart P t X i - mucilageFieldPosPart P t Y i| ≤
      (8 + 4 * R) * M ^ 3 * ‖X - Y‖ := by
  rw [ODE.mem_boxCube_iff] at hX hY; have hR : 0 ≤ R := by linarith [(hX 0).1, (hX 0).2]
  have h1M := hP.one_lt_bound.le; have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ h1M (by omega)
  have hM3 : M ≤ M ^ 3 := by simpa using pow_le_pow_right₀ h1M (by omega : 1 ≤ 3)
  have hc (j : Fin 6) : |X j - Y j| ≤ ‖X - Y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) j
  set Nrm := ‖X - Y‖; have hNrm : 0 ≤ Nrm := norm_nonneg _
  set U := M ^ 3 * Nrm; set V := R * U; have hU : 0 ≤ U := by positivity
  have hV : 0 ≤ V := by positivity
  have hMN : M * Nrm ≤ 1 * U := by simpa using mul_le_mul_of_nonneg_right hM3 hNrm
  have hM2N : M ^ 2 * Nrm ≤ U := mul_le_mul_of_nonneg_right hM23 hNrm
  have ha := fun j ↦ abs_lin_posPart_sub_le hP.a_pos.le
    ((mul_le_mul_of_nonneg_right hP.a_mem.2.le hNrm).trans hMN) (hc j)
  have huN : |uptakeN P t (max (X 0) 0) - uptakeN P t (max (Y 0) 0)| ≤ 1 * U := by
    simpa using ((abs_uptakeN_posPart_sub_le hP ht (X 0) (Y 0)).trans
      (mul_le_mul_of_nonneg_left (hc 0) (sq_nonneg M))).trans hM2N
  have huC : |uptakeC P t (max (X 1) 0) - uptakeC P t (max (Y 1) 0)| ≤ 1 * U := by
    simpa using ((abs_uptakeC_posPart_sub_le hP ht (X 1) (Y 1)).trans
      (mul_le_mul_of_nonneg_left (hc 1) (sq_nonneg M))).trans hM2N
  have hg_sub : |growthRateD P t (X 3) (X 2) - growthRateD P t (Y 3) (Y 2)| ≤ 2 * U :=
    (((abs_growthRateD_sub_le hP ht (X 3) (X 2) (Y 3) (Y 2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc 3) (hc 2)) (sq_nonneg M))).trans_eq
      (show M ^ 2 * (Nrm + Nrm) = 2 * (M ^ 2 * Nrm) by ring)).trans (by linarith)
  have hg := fun j ↦ abs_rate_posPart_sub_le (X j) (growthRateD_nonneg hP ht (X 3) (X 2))
    (((growthRateD_le hP ht (X 3) (X 2)).trans (hP.μD_mem ht).2.le).trans hM3) hg_sub (hc j) hR
    (hY j).2
  have h01 {p uX uY : ℝ} (j : Fin 6) (hu0 : 0 ≤ uX) (huM : uX ≤ M) (hu : |uX - uY| ≤ 1 * U) :
      |P.a * (p - max (X j) 0) - uX * max (X 4) 0 -
        (P.a * (p - max (Y j) 0) - uY * max (Y 4) 0)| ≤ 8 * U + 4 * V := by
    rw [show P.a * (p - max (X j) 0) - uX * max (X 4) 0 -
        (P.a * (p - max (Y j) 0) - uY * max (Y 4) 0) =
        -(P.a * (max (X j) 0 - max (Y j) 0)) - (uX * max (X 4) 0 - uY * max (Y 4) 0) by ring]
    linarith [(abs_sub _ _).trans (add_le_add ((abs_neg _).trans_le (ha j))
      (abs_rate_posPart_sub_le (X 4) hu0 (huM.trans hM3) hu (hc 4) hR (hY 4).2))]
  have h23 {uX uY cX cY : ℝ} (j : Fin 6) (hu : |uX - uY| ≤ 1 * U) (hc' : |cX - cY| ≤ 6 * U) :
      |uX - cX - growthRateD P t (X 3) (X 2) * max (X j) 0 -
        (uY - cY - growthRateD P t (Y 3) (Y 2) * max (Y j) 0)| ≤ 8 * U + 4 * V := by
    rw [show uX - cX - growthRateD P t (X 3) (X 2) * max (X j) 0 -
        (uY - cY - growthRateD P t (Y 3) (Y 2) * max (Y j) 0) = (uX - uY) - (cX - cY) -
        (growthRateD P t (X 3) (X 2) * max (X j) 0 -
          growthRateD P t (Y 3) (Y 2) * max (Y j) 0) by ring]
    linarith [(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hu hc')) (hg j))]
  rw [show (8 + 4 * R) * M ^ 3 * Nrm = 8 * U + 4 * V by dsimp [U, V]; ring]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    mucilageFieldPosPart_apply, mucilageField_apply_0, mucilageField_apply_1,
    mucilageField_apply_2, mucilageField_apply_3, mucilageField_apply_4, mucilageField_apply_5,
    posPartVec_apply, consumptionRateN_posPart_eq, consumptionRateC_posPart_eq,
    growthRateD_posPart_eq, secretionRateM_posPart_eq]
  · exact h01 0 (uptakeN_nonneg hP ht (le_max_right _ _))
      ((uptakeN_le hP ht (le_max_right _ _)).trans (hP.VNmax_mem ht).2.le) huN
  · exact h01 1 (uptakeC_nonneg hP ht (le_max_right _ _))
      ((uptakeC_le hP ht (le_max_right _ _)).trans (hP.VCmax_mem ht).2.le) huC
  · exact h23 2 huN ((((abs_consumptionRateN_sub_le hP ht (X 3) (X 2) (Y 3) (Y 2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc 3) (hc 2)) (sq_nonneg M))).trans_eq
      (show M ^ 2 * (Nrm + Nrm) = 2 * (M ^ 2 * Nrm) by ring)).trans (by linarith))
  · exact h23 3 huC (((abs_consumptionRateC_sub_le hP ht (X 3) (X 2) (Y 3) (Y 2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc 3) (hc 2)) (by positivity))).trans_eq
      (show 3 * M ^ 3 * (Nrm + Nrm) = 6 * (M ^ 3 * Nrm) by ring))
  · rw [show growthRateD P t (X 3) (X 2) * max (X 4) 0 - (P.a + P.mD t) * max (X 4) 0 -
      (growthRateD P t (Y 3) (Y 2) * max (Y 4) 0 - (P.a + P.mD t) * max (Y 4) 0) =
      (growthRateD P t (X 3) (X 2) * max (X 4) 0 - growthRateD P t (Y 3) (Y 2) * max (Y 4) 0) -
      (P.a + P.mD t) * (max (X 4) 0 - max (Y 4) 0) by ring]
    have hm : (P.a + P.mD t) * Nrm ≤ 2 * U := by nlinarith [hP.a_mem.2, hP.mD_lt ht, hNrm, hMN]
    linarith [(abs_sub _ _).trans (add_le_add (hg 4)
      (abs_lin_posPart_sub_le (add_nonneg hP.a_pos.le (hP.mD_nonneg ht)) hm (hc 4)))]
  · rw [show secretionRateM P t (X 3) (X 2) * max (X 4) 0 - P.a * max (X 5) 0 -
      (secretionRateM P t (Y 3) (Y 2) * max (Y 4) 0 - P.a * max (Y 5) 0) =
      (secretionRateM P t (X 3) (X 2) * max (X 4) 0 -
        secretionRateM P t (Y 3) (Y 2) * max (Y 4) 0) - P.a * (max (X 5) 0 - max (Y 5) 0) by ring]
    have hs_sub := ((abs_secretionRateM_sub_le hP ht (X 3) (X 2) (Y 3) (Y 2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc 3) (hc 2)) (by positivity))).trans_eq
      (show 2 * M ^ 3 * (Nrm + Nrm) = 4 * (M ^ 3 * Nrm) by ring)
    linarith [(abs_sub _ _).trans (add_le_add
      (abs_rate_posPart_sub_le (X 4) (secretionRateM_nonneg hP ht (X 3) (X 2))
        (((secretionRateM_le hP ht (X 3) (X 2)).trans (hP.μM_mem ht).2.le).trans hM3)
        hs_sub (hc 4) hR (hY 4).2) (ha 5))]
/-- Spatial Lipschitz continuity of `mucilageFieldPosPart P t` with constant `posPartLipConst M R`
on `ODE.boxCube (Fin 6) (-R) R` uniformly for $t \ge 0$. -/
theorem lipschitzOnWith_mucilageFieldPosPart_boxCube (hP : P.HasBounds M) (ht : 0 ≤ t) (R : ℝ) :
    LipschitzOnWith (posPartLipConst M R) (mucilageFieldPosPart P t)
      (ODE.boxCube (Fin 6) (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_
  have hX' := ODE.mem_boxCube_iff.mp hX; have hR : 0 ≤ R := by linarith [(hX' 0).1, (hX' 0).2]
  rw [posPartLipConst_coe hP.bound_pos.le hR, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by have := hP.bound_pos; positivity),
    EuclideanSpace.real_norm_sq_eq]
  refine ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
      ∑ _i : Fin 6, ((8 + 4 * R) * M ^ 3 * ‖X - Y‖) ^ 2 =
        6 * ((8 + 4 * R) * M ^ 3 * ‖X - Y‖) ^ 2)).trans
    (by nlinarith [sq_nonneg ((8 + 4 * R) * M ^ 3 * ‖X - Y‖)])
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_mucilageFieldPosPart_coord_sub_le hP ht hX hY i) 2
private lemma closedBall_zero_subset_boxCube (R : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R ⊆ ODE.boxCube (Fin 6) (-R) R :=
  fun X hX ↦ ODE.mem_boxCube_iff.mpr fun i ↦ abs_le.mp <|
    (show |X i| ≤ ‖X‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le X i).trans
      (mem_closedBall_zero_iff.mp hX)
private lemma lipschitzWith_posPart_clamp {R : ℝ} (hP : P.HasBounds M) (ht : 0 ≤ t)
    (hlu : -R ≤ R) : LipschitzWith (posPartLipConst M R)
      (fun U ↦ mucilageFieldPosPart P t (ODE.clampCube hlu U)) :=
  LipschitzWith.of_dist_le_mul fun U V ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact ((lipschitzOnWith_mucilageFieldPosPart_boxCube hP ht R).norm_sub_le
      (ODE.clampCube_mem_boxCube hlu U) (ODE.clampCube_mem_boxCube hlu V)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (ODE.lipschitzWith_one_clampCube hlu).norm_sub_le U V)
        (NNReal.coe_nonneg _))
/-- Spatial Lipschitz continuity of `mucilageFieldPosPart P t` on `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_mucilageFieldPosPart_closedBall (hP : P.HasBounds M) (ht : 0 ≤ t)
    (R : ℝ) : LipschitzOnWith (posPartLipConst M R) (mucilageFieldPosPart P t)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) :=
  (lipschitzOnWith_mucilageFieldPosPart_boxCube hP ht R).mono (closedBall_zero_subset_boxCube R)
/-- Local Lipschitz regularity of `X ↦ mucilageFieldPosPart P t X` on `ℝ⁶` for every $t \ge 0$. -/
theorem locallyLipschitz_mucilageFieldPosPart (hP : P.HasBounds M) (ht : 0 ≤ t) :
    LocallyLipschitz (mucilageFieldPosPart P t) :=
  fun X ↦ ⟨posPartLipConst M (‖X‖ + 1), Metric.closedBall 0 (‖X‖ + 1),
    Metric.closedBall_mem_nhds_of_mem (by simp),
    lipschitzOnWith_mucilageFieldPosPart_closedBall hP ht (‖X‖ + 1)⟩
end FieldLipschitz

/-! ## 2. Local Uniqueness and Maximal Solution of `(S+)` (Lemma 2) -/

section MaximalPosPart
variable {P : MucilageParameters} {M T : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 6)}
/-- Uniqueness on `[0, T]` of solutions to the positive-part Cauchy problem `(S+)`. -/
theorem posPartSolutionOn_eqOn (hP : P.HasBounds M) (h₁ : IsPosPartSolutionOn P X₀ X₁ T)
    (h₂ : IsPosPartSolutionOn P X₀ X₂ T) : EqOn X₁ X₂ (Icc 0 T) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc.image_of_continuousOn h₁.continuousOn).union
      (isCompact_Icc.image_of_continuousOn h₂.continuousOn)).isBounded
  set R := max 0 R₀
  have h₁b : ∀ t ∈ Ioo 0 T, X₁ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R :=
    fun t ht ↦ mem_closedBall_zero_iff.mpr
      ((hR₀ _ (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)).trans (le_max_right _ _))
  have h₂b : ∀ t ∈ Ioo 0 T, X₂ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R :=
    fun t ht ↦ mem_closedBall_zero_iff.mpr
      ((hR₀ _ (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)).trans (le_max_right _ _))
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := mucilageFieldPosPart P)
    (v₂ := mucilageFieldPosPart P) (s := fun _ ↦ Metric.closedBall 0 R) (L := posPartLipConst M R)
    (δ := 0) h₁.continuousOn (fun _ ht ↦ h₁.hasDerivAt hP ht) h₁b h₂.continuousOn
    (fun _ ht ↦ h₂.hasDerivAt hP ht) h₂b (fun _ ht _ hu _ hw ↦
      (lipschitzOnWith_mucilageFieldPosPart_closedBall hP ht.1.le R).norm_sub_le hu hw)
    (fun _ _ ↦ by simp)
  exact fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa [h₁.init, h₂.init, gronwallBound_ε0_δ0] using hgr t ht))
private lemma boxCube_subset_closedBall {R : ℝ} (hR : 0 ≤ R) :
    ODE.boxCube (Fin 6) (-R) R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) (3 * R) :=
  fun U hU ↦ mem_closedBall_zero_iff.mpr <| by
    have hU' := ODE.mem_boxCube_iff.mp hU
    rw [← sq_le_sq₀ (norm_nonneg U) (by positivity), EuclideanSpace.real_norm_sq_eq]
    refine ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        ∑ _i : Fin 6, R ^ 2 = 6 * R ^ 2)).trans (by nlinarith [sq_nonneg R])
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hU' i)) 2
private lemma exists_pos_step_extend_of_norm_le (hP : P.HasBounds M) (Tm B : ℝ) :
    ∃ δ > 0, ∀ {X₀ : EuclideanSpace ℝ (Fin 6)} {Y : ℝ → EuclideanSpace ℝ (Fin 6)} {T : ℝ},
      IsPosPartSolutionOn P X₀ Y T → T ≤ Tm → ‖Y T‖ ≤ B →
      ∃ W : ℝ → EuclideanSpace ℝ (Fin 6), IsPosPartSolutionOn P X₀ W (T + δ) := by
  set R := max B 0 + 1; have hR_pos : 0 < R := by positivity
  have hlu : -R ≤ R := by linarith
  obtain ⟨Bv₀, hBv₀⟩ := isBounded_iff_forall_norm_le.mp <|
    ((isCompact_Icc (a := 0) (b := max Tm 0 + 1)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 6)) (3 * R))).image_of_continuousOn
      ((continuousOn_mucilageFieldPosPart hP).mono
        (prod_mono Icc_subset_Ici_self (subset_univ _))) |>.isBounded
  set Bv := max Bv₀ 0; have hBv_nn : 0 ≤ Bv := le_max_right _ _
  set δ := min (1 / 2) (1 / (Bv + 1)); have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ, fun {X₀ Y T} hY hTTm hYT ↦ ?_⟩; have hT : 0 ≤ T := hY.nonneg_end
  let vClamp t (Z : EuclideanSpace ℝ (Fin 6)) := mucilageFieldPosPart P t (ODE.clampCube hlu Z)
  obtain ⟨Z, hZ_cont, hZ_init, _, _, hZ_pic, _⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (a := T) (b := T + δ) (by linarith)
      (fun _ ↦ continuousOn_mucilageFieldPosPart_comp hP hT continuousOn_const)
      (fun t ht ↦ lipschitzWith_posPart_clamp hP (hT.trans ht.1) hlu) (Y T)
  have hZ_box : ∀ t ∈ Icc T (T + δ), Z t ∈ ODE.boxCube (Fin 6) (-R) R := fun t ht ↦ by
    refine closedBall_zero_subset_boxCube R (mem_closedBall_zero_iff.mpr ?_)
    have hp := hZ_pic t ht; rw [ODE.picard_apply] at hp
    have hdiff : ‖Z t - Y T‖ ≤ Bv * (t - T) := by
      rw [sub_eq_iff_eq_add'.mpr hp]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)])
      rw [uIoc_of_le ht.1] at hs
      refine (hBv₀ _ ⟨(s, ODE.clampCube hlu (Z s)), ⟨⟨hT.trans hs.1.le, ?_⟩,
        boxCube_subset_closedBall hR_pos.le (ODE.clampCube_mem_boxCube hlu (Z s))⟩, rfl⟩).trans
        (le_max_left _ _)
      linarith [hs.2, ht.2, hTTm, le_max_left Tm 0, min_le_left (1 / 2) (1 / (Bv + 1))]
    have hBvδ : Bv * (t - T) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add'.mpr ht.2).trans (min_le_right _ _))
        hBv_nn).trans (by rw [mul_one_div]; exact (div_le_one (by positivity)).mpr (by linarith))
    simpa only [add_sub_cancel] using (norm_add_le (Y T) (Z t - Y T)).trans
      (add_le_add (hYT.trans (le_max_left B 0)) (hdiff.trans hBvδ))
  let W : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ if t ≤ T then Y t else Z t
  have hW_left : EqOn W Y (Icc 0 T) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hW_right : EqOn W Z (Icc T (T + δ)) := fun t ht ↦ by
    dsimp only [W]; split_ifs with hle; · rw [le_antisymm hle ht.1, hZ_init]
    · rfl
  have hW_cont : ContinuousOn W (Icc 0 (T + δ)) := by
    rw [← Icc_union_Icc_eq_Icc hT (by linarith : T ≤ T + δ)]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨hY.continuousOn.congr hW_left, hZ_cont.congr hW_right⟩
  refine ⟨W, (isPosPartSolutionOn_iff_eq_add_intervalIntegral hP (by linarith)).mpr
    ⟨hW_cont, fun t ht ↦ ?_⟩⟩
  rcases le_total t T with htT | hTt
  · rw [hW_left ⟨ht.1, htT⟩, hY.eq_add_intervalIntegral hP ⟨ht.1, htT⟩]
    exact congrArg (X₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [hW_left (uIcc_subset_Icc (left_mem_Icc.mpr hT) ⟨ht.1, htT⟩ hs)])
  · have hfg := continuousOn_mucilageFieldPosPart_comp hP le_rfl hW_cont
    have hint1 := (hfg.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
      (μ := volume) hT
    have hint2 := (hfg.mono (Icc_subset_Icc hT ht.2)).intervalIntegrable_of_Icc (μ := volume) hTt
    have hzT := hZ_pic t ⟨hTt, ht.2⟩; rw [ODE.picard_apply] at hzT
    have hI2 : ∫ s in T..t, mucilageFieldPosPart P s (W s) = ∫ s in T..t, vClamp s (Z s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs' : s ∈ Icc T (T + δ) :=
          ⟨(uIcc_of_le hTt ▸ hs).1, (uIcc_of_le hTt ▸ hs).2.trans ht.2⟩
        rw [hW_right hs']; dsimp only [vClamp]; rw [ODE.clampCube_eq_self hlu (hZ_box s hs')]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hW_right ⟨hTt, ht.2⟩,
      intervalIntegral.integral_congr fun s hs ↦ by rw [hW_left (uIcc_of_le hT ▸ hs)],
      hI2, hzT, hY.eq_add_intervalIntegral hP (right_mem_Icc.mpr hT)]
    abel
/-- Picard–Lindelöf existence, uniqueness, and finite-time blow-up alternative for the maximal
solution of `(S+)` for any initial state $X_0 \in \mathbb{R}^6$. -/
theorem exists_maximal_posPartSolution (hP : P.HasBounds M) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    ∃ (Tmax : ℝ≥0∞) (X : ℝ → EuclideanSpace ℝ (Fin 6)), IsMaximalPosPartSolution P X₀ X Tmax ∧
      (∀ Y Tmax', IsMaximalPosPartSolution P X₀ Y Tmax' →
        Tmax' = Tmax ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → Y t = X t) ∧
      (Tmax < ⊤ → Tendsto (fun t ↦ ‖X t‖) (𝓝[<] Tmax.toReal) atTop) := by
  let Tmax : ℝ≥0∞ := sSup {r | ∃ T Y, IsPosPartSolutionOn P X₀ Y T ∧ r = ENNReal.ofReal T}
  have hex_step : ∀ {Y T}, IsPosPartSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax :=
      fun {Y T} hY ↦ by
    obtain ⟨δ, hδ, hex⟩ := exists_pos_step_extend_of_norm_le hP T ‖Y T‖
    obtain ⟨W, hW⟩ := hex hY le_rfl le_rfl
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hY.nonneg_end])).mpr
      (by linarith)).trans_le (le_sSup ⟨T + δ, W, hW, rfl⟩)
  have hTmax_pos : 0 < Tmax := by
    simpa using hex_step ((isPosPartSolutionOn_iff_eq_add_intervalIntegral
      (X := fun _ ↦ X₀) hP le_rfl).mpr
      ⟨continuousOn_const, fun _ ht ↦ by simp [le_antisymm ht.2 ht.1]⟩)
  have hex_sol : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal t < Tmax →
      ∃ T, t ≤ T ∧ ∃ Y, IsPosPartSolutionOn P X₀ Y T := fun ht hlt ↦ by
    obtain ⟨_, ⟨T, Y, hY, rfl⟩, hr⟩ := lt_sSup_iff.mp hlt
    exact ⟨T, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hr).le, Y, hY⟩
  let X : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦
    if h : 0 ≤ t ∧ ENNReal.ofReal t < Tmax then (hex_sol h.1 h.2).choose_spec.2.choose t else X₀
  have hEqOn : ∀ Y T, IsPosPartSolutionOn P X₀ Y T → EqOn Y X (Icc 0 T) := fun Y T hY t ht ↦ by
    have hc : 0 ≤ t ∧ ENNReal.ofReal t < Tmax :=
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt (hex_step hY)⟩
    simp only [X, hc.1, hc.2, and_self, ↓reduceDIte]
    exact posPartSolutionOn_eqOn hP (hY.mono ht.1 ht.2)
      ((hex_sol hc.1 hc.2).choose_spec.2.choose_spec.mono ht.1 (hex_sol hc.1 hc.2).choose_spec.1)
      (right_mem_Icc.mpr ht.1)
  have hMax_raw : 0 < Tmax ∧
      (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsPosPartSolutionOn P X₀ X T) ∧
      ∀ Y T, IsPosPartSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T) :=
    ⟨hTmax_pos, fun T hT hlt ↦ by
      obtain ⟨T₁, hTT₁, Y, hY⟩ := hex_sol hT hlt
      exact (hY.mono hT hTT₁).congr ((hEqOn Y T₁ hY).mono (Icc_subset_Icc_right hTT₁)),
      fun Y T hY ↦ ⟨hex_step hY, hEqOn Y T hY⟩⟩
  have hMax : IsMaximalPosPartSolution P X₀ X Tmax := isMaximalPosPartSolution_iff.mpr hMax_raw
  have hle : ∀ {A B : ℝ≥0∞} {YA YB}, IsMaximalPosPartSolution P X₀ YA A →
      IsMaximalPosPartSolution P X₀ YB B → B ≤ A := fun {A B YA YB} hA hB ↦ by
    have hA' := isMaximalPosPartSolution_iff.mp hA; have hB' := isMaximalPosPartSolution_iff.mp hB
    by_contra! hlt; have hA_ne : A ≠ ⊤ := hlt.ne_top
    have hlt' := (hA'.2.2 YB A.toReal
      (hB'.2.1 A.toReal ENNReal.toReal_nonneg ((ENNReal.ofReal_toReal hA_ne).symm ▸ hlt))).1
    rw [ENNReal.ofReal_toReal hA_ne] at hlt'; exact lt_irrefl A hlt'
  refine ⟨Tmax, X, hMax, fun Y Tmax' hY ↦ ?_, fun hfin ↦ ?_⟩
  · have hY' := isMaximalPosPartSolution_iff.mp hY
    exact ⟨le_antisymm (hle hMax hY) (hle hY hMax), fun t ht hlt ↦
      (hMax_raw.2.2 Y t (hY'.2.1 t ht (hlt.trans_le (hle hY hMax)))).2 (right_mem_Icc.mpr ht)⟩
  · set T₁ := Tmax.toReal; have hT₁_pos : 0 < T₁ := ENNReal.toReal_pos hTmax_pos.ne' hfin.ne
    have hofT₁ : ENNReal.ofReal T₁ = Tmax := ENNReal.ofReal_toReal hfin.ne
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨δ, hδ, hex⟩ := exists_pos_step_extend_of_norm_le hP T₁ (max B 0)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hT₁_pos (by linarith : T₁ - δ / 2 < T₁))] with t₀ ht₀
    by_contra! hltB; have ht₀_nn : 0 ≤ t₀ := (le_max_left 0 (T₁ - δ / 2)).trans ht₀.1.le
    obtain ⟨W, hW⟩ := hex (hMax_raw.2.1 t₀ ht₀_nn (hofT₁ ▸
      (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mpr ht₀.2)) ht₀.2.le
      (hltB.le.trans (le_max_left _ 0))
    linarith [le_max_right 0 (T₁ - δ / 2), ht₀.1, (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mp
      (hofT₁.symm ▸ (hMax_raw.2.2 W _ hW).1)]
end MaximalPosPart
/-! ## 3. Nonnegativity and Equivalence with `(S)` (Lemma 3, Thm 1(1)) -/
section Positivity
variable {P : MucilageParameters} {M T t : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 6)} {Tmax : ℝ≥0∞}
/-- Boundary inwardness of `mucilageFieldPosPart`: $F_i(t, X^+) \ge 0$ if $X_i \le 0$ and
$t \ge 0$. -/
theorem mucilageFieldPosPart_nonneg_of_coord_nonpos (hP : P.HasBounds M) (ht : 0 ≤ t)
    {Y : EuclideanSpace ℝ (Fin 6)} {i : Fin 6} (hYi : Y i ≤ 0) :
    0 ≤ mucilageFieldPosPart P t Y i := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hYi ⊢ <;>
    simp only [mucilageFieldPosPart_apply, mucilageField_apply_0, mucilageField_apply_1,
      mucilageField_apply_2, mucilageField_apply_3, mucilageField_apply_4, mucilageField_apply_5,
      posPartVec_apply, max_eq_right hYi, sub_zero, mul_zero, sub_self, consumptionRateC_def]
  · simp only [uptakeN_def, zero_div, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg hP.a_pos.le (hP.Nin_pos ht).le
  · simp only [uptakeC_def, zero_div, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg hP.a_pos.le (hP.Cin_pos ht).le
  · rw [consumptionRateN_eq_zero_of_le_QNMin hP.QNMin_pos t (max (Y 3) 0) hP.QNMin_pos.le,
      sub_zero]; exact uptakeN_nonneg hP ht (le_max_right _ _)
  · rw [consumptionRateN_eq_zero_of_le_QCMin hP.QCMin_pos t hP.QCMin_pos.le,
      consumptionRateM_eq_zero_of_le_QCMin hP.QCMin_pos t hP.QCMin_pos.le, mul_zero, add_zero,
      sub_zero]
    exact uptakeC_nonneg hP ht (le_max_right _ _)
  · exact le_rfl
  · exact mul_nonneg (secretionRateM_nonneg hP ht _ _) (le_max_right _ _)
/-- Every solution to `(S+)` starting from $X_0 \ge 0$ remains nonnegative on `[0, T]`. -/
theorem nonneg_of_isPosPartSolutionOn (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀)
    (hsol : IsPosPartSolutionOn P X₀ X T) : ∀ s ∈ Icc 0 T, IsNonnegState (X s) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hsol.continuousOn).isBounded
  set R := max R₀ 0; have hR : 0 ≤ R := le_max_right _ _; have hlu : -R ≤ R := by linarith
  have hmem := ODE.mem_nonnegOrthant_of_inward
    (v := fun r U ↦ mucilageFieldPosPart P r (ODE.clampCube hlu U)) (L := posPartLipConst M R)
    hsol.continuousOn (fun r hr ↦ by
      have hbox := closedBall_zero_subset_boxCube R (mem_closedBall_zero_iff.mpr
        ((hR₀ (X r) ⟨r, Ioo_subset_Icc_self hr, rfl⟩).trans (le_max_left _ _)))
      simpa only [ODE.clampCube_eq_self hlu hbox] using hsol.hasDerivAt hP hr)
    (hsol.init.symm ▸ ODE.mem_nonnegOrthant_iff.mpr hX₀.coord_nonneg)
    (fun r hr y z ↦ (lipschitzWith_posPart_clamp hP hr.1.le hlu).norm_sub_le y z)
    (fun r hr y _ i hyi ↦ mucilageFieldPosPart_nonneg_of_coord_nonpos hP hr.1.le <| by
      rw [ODE.clampCube_apply, hyi, projIcc_of_mem hlu ⟨neg_nonpos.mpr hR, hR⟩])
  exact fun s hs ↦ isNonnegState_iff.mpr (ODE.mem_nonnegOrthant_iff.mp (hmem s hs))
/-- Any solution to `(S+)` on `[0, T]` with $X_0 \ge 0$ is a nonnegative solution to `(S)`. -/
theorem isMucilageSolutionOn_of_isPosPartSolutionOn (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀)
    (hsol : IsPosPartSolutionOn P X₀ X T) : IsMucilageSolutionOn P X₀ X T :=
  isMucilageSolutionOn_iff_isPosPartSolutionOn.mpr
    ⟨nonneg_of_isPosPartSolutionOn hP hX₀ hsol, hsol⟩
/-- Equivalence of `(S)` and `(S+)` on `[0, T]` for nonnegative initial data $X_0 \ge 0$. -/
theorem isMucilageSolutionOn_iff_posPart_of_nonneg_init (hP : P.HasBounds M)
    (hX₀ : IsNonnegState X₀) :
    IsMucilageSolutionOn P X₀ X T ↔ IsPosPartSolutionOn P X₀ X T :=
  ⟨IsMucilageSolutionOn.isPosPartSolutionOn, isMucilageSolutionOn_of_isPosPartSolutionOn hP hX₀⟩
/-- Any global solution to `(S+)` with $X_0 \ge 0$ is a global nonnegative solution to `(S)`. -/
theorem isMucilageSolutionGlobal_of_isPosPartSolutionGlobal (hP : P.HasBounds M)
    (hX₀ : IsNonnegState X₀) (hsol : IsPosPartSolutionGlobal P X₀ X) :
    IsMucilageSolutionGlobal P X₀ X :=
  isMucilageSolutionGlobal_iff.mpr fun _ hT ↦
    isMucilageSolutionOn_of_isPosPartSolutionOn hP hX₀ (hsol.on hT)
/-- Uniqueness on `[0, T]` of nonnegative solutions to system `(S)`. -/
theorem mucilageSolutionOn_eqOn (hP : P.HasBounds M) (h₁ : IsMucilageSolutionOn P X₀ X₁ T)
    (h₂ : IsMucilageSolutionOn P X₀ X₂ T) : EqOn X₁ X₂ (Icc 0 T) :=
  posPartSolutionOn_eqOn hP h₁.isPosPartSolutionOn h₂.isPosPartSolutionOn
/-- Equivalence between maximal solutions of `(S)` and `(S+)` when $X_0 \ge 0$. -/
theorem isMaximalMucilageSolution_iff_isMaximalPosPartSolution (hP : P.HasBounds M)
    (hX₀ : IsNonnegState X₀) :
    IsMaximalMucilageSolution P X₀ X Tmax ↔ IsMaximalPosPartSolution P X₀ X Tmax := by
  simp only [isMaximalMucilageSolution_iff, isMaximalPosPartSolution_iff,
    isMucilageSolutionOn_iff_posPart_of_nonneg_init hP hX₀]
/-- Existence, uniqueness, and blow-up alternative for the maximal nonnegative solution of `(S)`
for every nonnegative initial state $X_0 \ge 0$. -/
theorem exists_maximal_mucilageSolution (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀) :
    ∃ (Tmax : ℝ≥0∞) (X : ℝ → EuclideanSpace ℝ (Fin 6)), IsMaximalMucilageSolution P X₀ X Tmax ∧
      (∀ Y Tmax', IsMaximalMucilageSolution P X₀ Y Tmax' →
        Tmax' = Tmax ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → Y t = X t) ∧
      (Tmax < ⊤ → Tendsto (fun t ↦ ‖X t‖) (𝓝[<] Tmax.toReal) atTop) := by
  obtain ⟨Tmax, X, hMax, hUniq, hBlowup⟩ := exists_maximal_posPartSolution hP X₀
  exact ⟨Tmax, X, (isMaximalMucilageSolution_iff_isMaximalPosPartSolution hP hX₀).mpr hMax,
    fun Y Tmax' hY ↦ hUniq Y Tmax'
      ((isMaximalMucilageSolution_iff_isMaximalPosPartSolution hP hX₀).mp hY), hBlowup⟩
end Positivity
/-! ## 4. Gronwall Estimate, Global Existence, and `mucilageSol` (Lemma 4 & Theorem 1(1)–(2)) -/
section GlobalSolutions
/-- Explicit Gronwall growth constant $C(M) = 4 M^2$ depending only on the parameter bound $M$. -/
def gronwallConst (M : ℝ) : ℝ := 4 * M ^ 2
theorem gronwallConst_def (M : ℝ) : gronwallConst M = 4 * M ^ 2 := by rfl
/-- Nonnegativity of `gronwallConst M` for every real $M$. -/
theorem gronwallConst_nonneg (M : ℝ) : 0 ≤ gronwallConst M := by
  rw [gronwallConst_def]; positivity
/-- Strict positivity $0 < C(M)$ of `gronwallConst M` for $0 < M$. -/
theorem gronwallConst_pos {M : ℝ} (hM : 0 < M) : 0 < gronwallConst M := by
  rw [gronwallConst_def]; positivity
private lemma coord_mul_le_sq_of_upper (x M : ℝ) {F : ℝ} (hnonpos : x ≤ 0 → 0 ≤ F)
    (hupper : 0 < x → F ≤ M ^ 2) : F * x ≤ M ^ 2 / 2 * (1 + x ^ 2) := by
  rcases le_or_gt x 0 with hx | hx
  · exact (mul_nonpos_of_nonneg_of_nonpos (hnonpos hx) hx).trans (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_right (hupper hx) hx.le, sq_nonneg (x - 1), sq_nonneg M]
/-- Euclidean inner-product growth estimate
$\langle F(t, X^+), X \rangle \le \frac{1}{2} C(M) (1 + \|X\|^2)$ for $t \ge 0$. -/
theorem inner_mucilageFieldPosPart_le {P : MucilageParameters} {M t : ℝ} (hP : P.HasBounds M)
    (ht : 0 ≤ t) (X : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ (mucilageFieldPosPart P t X) X ≤ (gronwallConst M / 2) * (1 + ‖X‖ ^ 2) := by
  have hM : 0 < M := hP.bound_pos; have hM2 : M ≤ M ^ 2 := by nlinarith [hP.one_lt_bound]
  have hinw (i : Fin 6) (h : X i ≤ 0) := mucilageFieldPosPart_nonneg_of_coord_nonpos hP ht h
  have hc0 := coord_mul_le_sq_of_upper (X 0) M (hinw 0) fun h0 ↦ by
    simp only [mucilageFieldPosPart_apply, mucilageField_apply_0, posPartVec_apply,
      max_eq_left h0.le]
    nlinarith [mul_nonneg (uptakeN_nonneg hP ht h0.le) (le_max_right (X 4) 0),
      mul_le_mul hP.a_mem.2.le (hP.Nin_mem ht).2.le (hP.Nin_pos ht).le hM.le, hP.a_pos]
  have hc1 := coord_mul_le_sq_of_upper (X 1) M (hinw 1) fun h1 ↦ by
    simp only [mucilageFieldPosPart_apply, mucilageField_apply_1, posPartVec_apply,
      max_eq_left h1.le]
    nlinarith [mul_nonneg (uptakeC_nonneg hP ht h1.le) (le_max_right (X 4) 0),
      mul_le_mul hP.a_mem.2.le (hP.Cin_mem ht).2.le (hP.Cin_pos ht).le hM.le, hP.a_pos]
  have hc2 := coord_mul_le_sq_of_upper (X 2) M (hinw 2) fun h2 ↦ by
    simp only [mucilageFieldPosPart_apply, mucilageField_apply_2, posPartVec_apply,
      max_eq_left h2.le]
    linarith [(uptakeN_le hP ht (le_max_right (X 0) 0)).trans (hP.VNmax_mem ht).2.le,
      consumptionRateN_nonneg hP ht (max (X 3) 0) (X 2),
      mul_nonneg (growthRateD_nonneg hP ht (max (X 3) 0) (X 2)) h2.le]
  have hc3 := coord_mul_le_sq_of_upper (X 3) M (hinw 3) fun h3 ↦ by
    simp only [mucilageFieldPosPart_apply, mucilageField_apply_3, posPartVec_apply,
      max_eq_left h3.le]
    linarith [(uptakeC_le hP ht (le_max_right (X 1) 0)).trans (hP.VCmax_mem ht).2.le,
      consumptionRateC_nonneg hP ht (X 3) (max (X 2) 0),
      mul_nonneg (growthRateD_nonneg hP ht (X 3) (max (X 2) 0)) h3.le]
  have hc4 : mucilageFieldPosPart P t X 4 * X 4 ≤ M ^ 2 * X 4 ^ 2 := by
    rcases le_or_gt (X 4) 0 with h4 | h4
    · exact (mul_nonpos_of_nonneg_of_nonpos (hinw 4 h4) h4).trans (by positivity)
    · simp only [mucilageFieldPosPart_apply, mucilageField_apply_4, posPartVec_apply,
        max_eq_left h4.le]
      rw [show (growthRateD P t (max (X 3) 0) (max (X 2) 0) * X 4 - (P.a + P.mD t) * X 4) * X 4 =
        (growthRateD P t (max (X 3) 0) (max (X 2) 0) - (P.a + P.mD t)) * X 4 ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [hP.a_pos, hP.mD_nonneg ht,
        ((growthRateD_le hP ht (max (X 3) 0) (max (X 2) 0)).trans (hP.μD_mem ht).2.le).trans hM2])
        (sq_nonneg (X 4))
  have hc5 : mucilageFieldPosPart P t X 5 * X 5 ≤ M ^ 2 / 2 * (X 4 ^ 2 + X 5 ^ 2) := by
    rcases le_or_gt (X 5) 0 with h5 | h5
    · exact (mul_nonpos_of_nonneg_of_nonpos (hinw 5 h5) h5).trans (by positivity)
    · simp only [mucilageFieldPosPart_apply, mucilageField_apply_5, posPartVec_apply,
        max_eq_left h5.le]
      have ham : max (X 4) 0 * X 5 ≤ (X 4 ^ 2 + X 5 ^ 2) / 2 := by
        rcases le_total (X 4) 0 with hx4 | hx4
        · rw [max_eq_right hx4, zero_mul]; positivity
        · rw [max_eq_left hx4]; nlinarith [sq_nonneg (X 4 - X 5)]
      have hs := (mul_le_mul_of_nonneg_right (((secretionRateM_le hP ht (max (X 3) 0)
        (max (X 2) 0)).trans (hP.μM_mem ht).2.le).trans hM2)
        (mul_nonneg (le_max_right (X 4) 0) h5.le)).trans
        (mul_le_mul_of_nonneg_left ham (sq_nonneg M))
      rw [sub_mul, mul_assoc]; linarith [mul_nonneg hP.a_pos.le (mul_nonneg h5.le h5.le)]
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm],
    EuclideanSpace.real_norm_sq_eq X, gronwallConst_def, Fin.sum_univ_six, Fin.sum_univ_six]
  nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2), sq_nonneg (X 3), sq_nonneg (X 4),
    sq_nonneg (X 5), sq_nonneg M]
/-- Euclidean inner-product growth estimate on nonnegative states $X \ge 0$. -/
theorem inner_mucilageField_le {P : MucilageParameters} {M t : ℝ} (hP : P.HasBounds M)
    (ht : 0 ≤ t) {X : EuclideanSpace ℝ (Fin 6)} (hX : IsNonnegState X) :
    inner ℝ (mucilageField P t X) X ≤ (gronwallConst M / 2) * (1 + ‖X‖ ^ 2) := by
  rw [← mucilageFieldPosPart_eq_of_nonneg hX]; exact inner_mucilageFieldPosPart_le hP ht X
section GronwallAndGlobal
variable {P : MucilageParameters} {M T t : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X : ℝ → EuclideanSpace ℝ (Fin 6)} {Tmax : ℝ≥0∞}
/-- Gronwall bound $\|X(t)\|^2 \le e^{C(M) t} (\|X_0\|^2 + C(M) t)$ on `[0, T]` for `(S+)`. -/
theorem norm_sq_le_of_isPosPartSolutionOn (hP : P.HasBounds M)
    (hsol : IsPosPartSolutionOn P X₀ X T) (ht : t ∈ Icc 0 T) :
    ‖X t‖ ^ 2 ≤ Real.exp (gronwallConst M * t) * (‖X₀‖ ^ 2 + gronwallConst M * t) := by
  set C := gronwallConst M; have hC : 0 < C := gronwallConst_pos hP.bound_pos
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * ‖X s‖ ^ 2 - C * s
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := by have := hsol.continuousOn; fun_prop
  have hψ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt ψ
      (Real.exp (-C * s) * (2 * inner ℝ (mucilageFieldPosPart P s (X s)) (X s) - C * ‖X s‖ ^ 2) -
        C) s := fun s hs ↦
    ((((hasDerivAt_id' s).const_mul (-C)).exp.mul (hsol.hasDerivAt hP hs).norm_sq).sub
      ((hasDerivAt_id' s).const_mul C)).congr_deriv (by rw [real_inner_comm (X s)]; ring)
  have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_ <;> rw [interior_Icc]
    · exact fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [(hψ_deriv s hs).deriv]
      have hin := inner_mucilageFieldPosPart_le hP hs.1.le (X s); dsimp only [C] at hin ⊢
      nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hC] : -C * s ≤ 0),
        Real.exp_pos (-C * s), mul_le_mul_of_nonneg_left
          (show 2 * inner ℝ (mucilageFieldPosPart P s (X s)) (X s) - gronwallConst M * ‖X s‖ ^ 2 ≤
            gronwallConst M by linarith) (Real.exp_pos (-gronwallConst M * s)).le]
  have hle : ψ t ≤ ψ 0 := hψ_anti (left_mem_Icc.mpr hsol.nonneg_end) ht ht.1
  have hbound : Real.exp (-C * t) * ‖X t‖ ^ 2 ≤ ‖X₀‖ ^ 2 + C * t := by
    have hψ0 : ψ 0 = ‖X₀‖ ^ 2 := by simp [ψ, hsol.init]
    dsimp only [ψ] at hle; linarith
  exact (show ‖X t‖ ^ 2 = Real.exp (C * t) * (Real.exp (-C * t) * ‖X t‖ ^ 2) by
    rw [← mul_assoc, ← Real.exp_add]; simp).trans_le
    (mul_le_mul_of_nonneg_left hbound (Real.exp_pos (C * t)).le)
/-- Gronwall bound $\|X(t)\|^2 \le e^{C(M) t} (\|X_0\|^2 + C(M) t)$ on `[0, T]` for `(S)`. -/
theorem norm_sq_le_of_isMucilageSolutionOn (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ X T) (ht : t ∈ Icc 0 T) :
    ‖X t‖ ^ 2 ≤ Real.exp (gronwallConst M * t) * (‖X₀‖ ^ 2 + gronwallConst M * t) :=
  norm_sq_le_of_isPosPartSolutionOn hP hsol.isPosPartSolutionOn ht
/-- Every maximal solution to `(S+)` has $T_{\max} = \top$ and is global on $[0, +\infty)$. -/
theorem tmax_eq_top_of_isMaximalPosPartSolution (hP : P.HasBounds M)
    (hMax : IsMaximalPosPartSolution P X₀ X Tmax) :
    Tmax = ⊤ ∧ IsPosPartSolutionGlobal P X₀ X := by
  obtain ⟨Tmax₀, X_max, hMax₀, hUniq, hBlowup⟩ := exists_maximal_posPartSolution hP X₀
  obtain ⟨rfl, _⟩ := hUniq X Tmax hMax; have hMax₀' := isMaximalPosPartSolution_iff.mp hMax₀
  have htop : Tmax = ⊤ := by
    by_contra hne; have hfin : Tmax < ⊤ := lt_top_iff_ne_top.mpr hne
    set T₁ := Tmax.toReal; have hT₁_pos : 0 < T₁ := ENNReal.toReal_pos hMax₀'.1.ne' hne
    have hofT₁ : ENNReal.ofReal T₁ = Tmax := ENNReal.ofReal_toReal hne
    set B := Real.sqrt (Real.exp (gronwallConst M * T₁) * (‖X₀‖ ^ 2 + gronwallConst M * T₁))
    have hC_nn : 0 ≤ gronwallConst M := gronwallConst_nonneg M
    have hleB : ∀ s ∈ Ioo 0 T₁, ‖X_max s‖ ≤ B := fun s hs ↦
      Real.le_sqrt_of_sq_le ((norm_sq_le_of_isPosPartSolutionOn hP
        (hMax₀'.2.1 s hs.1.le (hofT₁ ▸ (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mpr hs.2))
        (right_mem_Icc.mpr hs.1.le)).trans (mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hC_nn))
          (by linarith [mul_le_mul_of_nonneg_left hs.2.le hC_nn])
          (add_nonneg (sq_nonneg _) (mul_nonneg hC_nn hs.1.le)) (Real.exp_pos _).le))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((Filter.tendsto_atTop.mp (hBlowup hfin)) (B + 1)))
    set s := max (T₁ / 2) (T₁ - ε / 2)
    have hs_Ioo : s ∈ Ioo 0 T₁ := ⟨by positivity, max_lt (by linarith) (by linarith)⟩
    have hs_dist : dist s T₁ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_Ioo.2)]
      linarith [le_max_right (T₁ / 2) (T₁ - ε / 2)]
    linarith [hleB s hs_Ioo, hball hs_dist hs_Ioo.2]
  exact ⟨htop, (isMaximalPosPartSolution_top_iff.mp (htop ▸ hMax)).1⟩
/-- Every maximal nonnegative solution to `(S)` has $T_{\max} = \top$ and is global. -/
theorem tmax_eq_top_of_isMaximalMucilageSolution (hP : P.HasBounds M)
    (hMax : IsMaximalMucilageSolution P X₀ X Tmax) :
    Tmax = ⊤ ∧ IsMucilageSolutionGlobal P X₀ X := by
  have hMax' := isMaximalMucilageSolution_iff.mp hMax
  have hX₀ : IsNonnegState X₀ := (hMax'.2.1 0 le_rfl (by simpa using hMax'.1)).init_nonneg
  obtain ⟨htop, hglob⟩ := tmax_eq_top_of_isMaximalPosPartSolution hP
    ((isMaximalMucilageSolution_iff_isMaximalPosPartSolution hP hX₀).mp hMax)
  exact ⟨htop, isMucilageSolutionGlobal_of_isPosPartSolutionGlobal hP hX₀ hglob⟩
end GronwallAndGlobal
/-- Canonical global trajectory for parameters `P` and initial state `X₀`, independent of $M$:
agrees on $(0, +\infty)$ with the global solution of `(S+)` when one exists, else equals `X₀`. -/
noncomputable def mucilageSol (P : MucilageParameters)
    (X₀ : EuclideanSpace ℝ (Fin 6)) (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  @dite _ (∃ X, IsPosPartSolutionGlobal P X₀ X) (Classical.propDecidable _)
    (fun h ↦ if 0 < t then h.choose t else X₀) (fun _ ↦ X₀)
theorem mucilageSol_def (P : MucilageParameters) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    mucilageSol P X₀ = fun t ↦
      @dite _ (∃ X, IsPosPartSolutionGlobal P X₀ X) (Classical.propDecidable _)
        (fun h ↦ if 0 < t then h.choose t else X₀) (fun _ ↦ X₀) := by rfl
section MucilageSolAPI
variable {P : MucilageParameters} {M T t : ℝ} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {Y : ℝ → EuclideanSpace ℝ (Fin 6)}
/-- Evaluation of `mucilageSol P X₀` on $(-\infty, 0]$ equals `X₀`. -/
theorem mucilageSol_of_nonpos (P : MucilageParameters) (X₀ : EuclideanSpace ℝ (Fin 6))
    {t : ℝ} (ht : t ≤ 0) : mucilageSol P X₀ t = X₀ := by
  rw [mucilageSol_def]; dsimp only; split_ifs with h hpos
  · exact absurd ht (not_le.mpr hpos)
  all_goals rfl
/-- Initial-condition identity `mucilageSol P X₀ 0 = X₀`. -/
@[simp] theorem mucilageSol_zero (P : MucilageParameters) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    mucilageSol P X₀ 0 = X₀ := mucilageSol_of_nonpos P X₀ le_rfl
/-- Under `P.HasBounds M`, `mucilageSol P X₀` is a global solution to `(S+)` on $[0, +\infty)$. -/
theorem isPosPartSolutionGlobal_mucilageSol (hP : P.HasBounds M) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    IsPosPartSolutionGlobal P X₀ (mucilageSol P X₀) := by
  obtain ⟨Tmax, X, hMax, _, _⟩ := exists_maximal_posPartSolution hP X₀
  have hex : ∃ Z, IsPosPartSolutionGlobal P X₀ Z :=
    ⟨X, (tmax_eq_top_of_isMaximalPosPartSolution hP hMax).2⟩
  refine isPosPartSolutionGlobal_iff.mpr fun _ hT ↦ (hex.choose_spec.on hT).congr fun s hs ↦ ?_
  rw [mucilageSol_def]; dsimp only; simp only [hex, ↓reduceDIte]; split_ifs with hpos
  · rfl
  · rw [le_antisymm (not_lt.mp hpos) hs.1, hex.choose_spec.init]
/-- Agreement on `[0, T]` of any local solution of `(S+)` with `mucilageSol P X₀`. -/
theorem eqOn_mucilageSol_of_isPosPartSolutionOn (hP : P.HasBounds M)
    (hsol : IsPosPartSolutionOn P X₀ Y T) : EqOn Y (mucilageSol P X₀) (Icc 0 T) :=
  posPartSolutionOn_eqOn hP hsol ((isPosPartSolutionGlobal_mucilageSol hP X₀).on hsol.nonneg_end)
/-- Global existence and uniqueness on $[0, +\infty)$ for `(S+)` and $X_0 \in \mathbb{R}^6$. -/
theorem existsUnique_posPartSolutionGlobal (hP : P.HasBounds M) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 6), IsPosPartSolutionGlobal P X₀ X ∧
      IsMaximalPosPartSolution P X₀ X ⊤ ∧
      ∀ Z, IsPosPartSolutionGlobal P X₀ Z → EqOn Z X (Ici 0) :=
  ⟨mucilageSol P X₀, isPosPartSolutionGlobal_mucilageSol hP X₀,
    isMaximalPosPartSolution_top_iff.mpr ⟨isPosPartSolutionGlobal_mucilageSol hP X₀,
      fun _ _ hY ↦ eqOn_mucilageSol_of_isPosPartSolutionOn hP hY⟩,
    fun _ hY _ ht ↦ eqOn_mucilageSol_of_isPosPartSolutionOn hP (hY.on ht) (right_mem_Icc.mpr ht)⟩
/-- Global coordinatewise nonnegativity of `mucilageSol P X₀` for $X_0 \ge 0$. -/
theorem isNonnegState_mucilageSol (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀) (s : ℝ) :
    IsNonnegState (mucilageSol P X₀ s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [mucilageSol_of_nonpos P X₀ hs]; exact hX₀
  · exact nonneg_of_isPosPartSolutionOn hP hX₀
      ((isPosPartSolutionGlobal_mucilageSol hP X₀).on hs.le) s (right_mem_Icc.mpr hs.le)
/-- Under `P.HasBounds M` and $X_0 \ge 0$, `mucilageSol P X₀` is a global solution to `(S)`. -/
theorem isMucilageSolutionGlobal_mucilageSol (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀) :
    IsMucilageSolutionGlobal P X₀ (mucilageSol P X₀) :=
  isMucilageSolutionGlobal_of_isPosPartSolutionGlobal hP hX₀
    (isPosPartSolutionGlobal_mucilageSol hP X₀)
/-- Under `P.HasBounds M` and $X_0 \ge 0$, `mucilageSol P X₀` is the maximal solution to `(S)`. -/
theorem isMaximalMucilageSolution_mucilageSol (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀) :
    IsMaximalMucilageSolution P X₀ (mucilageSol P X₀) ⊤ :=
  (isMaximalMucilageSolution_iff_isMaximalPosPartSolution hP hX₀).mpr
    (isMaximalPosPartSolution_top_iff.mpr ⟨isPosPartSolutionGlobal_mucilageSol hP X₀,
      fun _ _ hY ↦ eqOn_mucilageSol_of_isPosPartSolutionOn hP hY⟩)
/-- Agreement on `[0, T]` of any local nonnegative solution of `(S)` with `mucilageSol P X₀`. -/
theorem eqOn_mucilageSol_of_isMucilageSolutionOn (hP : P.HasBounds M)
    (hsol : IsMucilageSolutionOn P X₀ Y T) : EqOn Y (mucilageSol P X₀) (Icc 0 T) :=
  eqOn_mucilageSol_of_isPosPartSolutionOn hP hsol.isPosPartSolutionOn
/-- Global existence and uniqueness of maximal and global nonnegative solutions to `(S)`. -/
theorem existsUnique_mucilageSolutionGlobal (hP : P.HasBounds M) (hX₀ : IsNonnegState X₀) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 6), IsMucilageSolutionGlobal P X₀ X ∧
      IsMaximalMucilageSolution P X₀ X ⊤ ∧
      (∀ Z Tmax, IsMaximalMucilageSolution P X₀ Z Tmax → Tmax = ⊤ ∧ EqOn Z X (Ici 0)) ∧
      ∀ Z, IsMucilageSolutionGlobal P X₀ Z → EqOn Z X (Ici 0) := by
  have heqG : ∀ {Z}, IsMucilageSolutionGlobal P X₀ Z → EqOn Z (mucilageSol P X₀) (Ici 0) :=
    fun hZ _ hs ↦ eqOn_mucilageSol_of_isMucilageSolutionOn hP (hZ.on hs) (right_mem_Icc.mpr hs)
  refine ⟨mucilageSol P X₀, isMucilageSolutionGlobal_mucilageSol hP hX₀,
    isMaximalMucilageSolution_mucilageSol hP hX₀, fun Z Tmax hZ ↦ ?_, fun _ hZ ↦ heqG hZ⟩
  obtain ⟨htop, hglob⟩ := tmax_eq_top_of_isMaximalMucilageSolution hP hZ; exact ⟨htop, heqG hglob⟩
/-- Squared Euclidean norm Gronwall bound on `mucilageSol P X₀` for all $t \ge 0$. -/
theorem norm_mucilageSol_sq_le (hP : P.HasBounds M) (X₀ : EuclideanSpace ℝ (Fin 6))
    {t : ℝ} (ht : 0 ≤ t) : ‖mucilageSol P X₀ t‖ ^ 2 ≤
      Real.exp (gronwallConst M * t) * (‖X₀‖ ^ 2 + gronwallConst M * t) :=
  norm_sq_le_of_isPosPartSolutionOn hP ((isPosPartSolutionGlobal_mucilageSol hP X₀).on ht)
    (right_mem_Icc.mpr ht)
/-- Euclidean norm Gronwall bound on `mucilageSol P X₀` for all $t \ge 0$. -/
theorem norm_mucilageSol_le (hP : P.HasBounds M) (X₀ : EuclideanSpace ℝ (Fin 6))
    {t : ℝ} (ht : 0 ≤ t) : ‖mucilageSol P X₀ t‖ ≤
      Real.sqrt (Real.exp (gronwallConst M * t) * (‖X₀‖ ^ 2 + gronwallConst M * t)) :=
  Real.le_sqrt_of_sq_le (norm_mucilageSol_sq_le hP X₀ ht)
end MucilageSolAPI
end GlobalSolutions
end Papers.arxiv_2301_03476
