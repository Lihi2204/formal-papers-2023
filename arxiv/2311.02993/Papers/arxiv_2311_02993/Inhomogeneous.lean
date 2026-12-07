module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Sabirov, "The nonlinear stationary
   differential equations with fractional order $1<\alpha<2$ on metric star graphs",
   arXiv:2311.02993, https://arxiv.org/abs/2311.02993. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02993.Homogeneous

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inhomogeneous Fractional Stationary Equations on Metric Star Graphs (Theorem 2)

Formalizes the inhomogeneous nonlinear stationary fractional BVP on finite-bond metric star graphs
with $1 < \alpha < 2$,
$(D_{0,x}^\alpha y_j)(x) = \lambda_j x^{\beta_j} [y_j(x)]^{m_j} + b_j x^{\nu_j}$ for
$\nu_j = \gamma_j^*$, together with the transcendental amplitude equation, root-existence theorems,
repaired vertex compatibility conditions, three-bond Theorem 2, arbitrary-$N$-bond extension,
symmetric parameter specialization, and a concrete genuinely inhomogeneous non-vacuity witness.

## Main declarations

- `Papers.arxiv_2311_02993.IsAdmissibleInhomogParams`: parameter admissibility predicate.
- `Papers.arxiv_2311_02993.SatisfiesAmplitudeEq`: transcendental amplitude equation
  $\Gamma(\gamma_j - \alpha) (\lambda_j A_j^{m_j} + b_j) - \Gamma(\gamma_j) A_j = 0$.
- `Papers.arxiv_2311_02993.exists_pos_satisfiesAmplitudeEq_of_one_lt`,
  `Papers.arxiv_2311_02993.exists_pos_satisfiesAmplitudeEq_of_lt_one`: positive root existence.
- `Papers.arxiv_2311_02993.inhomogNu`, `Papers.arxiv_2311_02993.inhomogExactSol`: forcing
  exponent $\nu_j = \gamma_j^*$ and exact power-law bond profiles
  $y_j(x) = A_j x^{\frac{\beta_j + \alpha}{1 - m_j}}$.
- `Papers.arxiv_2311_02993.InhomogWeightCompat`,
  `Papers.arxiv_2311_02993.InhomogKirchhoffCompat`: vertex compatibility equations.
- `Papers.arxiv_2311_02993.IsInhomogeneousStarSolution`,
  `Papers.arxiv_2311_02993.IsInhomogeneousStarSolutionThree`: BVP solution predicates.
- `Papers.arxiv_2311_02993.inhomogExactSol_isSolution`,
  `Papers.arxiv_2311_02993.theorem_2`,
  `Papers.arxiv_2311_02993.symmetric_inhomog_exists_solution`,
  `Papers.arxiv_2311_02993.witness_inhomog_three_bond`: existence, three-bond theorem,
  symmetric specialization, and concrete non-vacuity witness.

## Source correspondence

- `main.tex` (arXiv:2311.02993):
  - Section 5 (Eq. (16), Theorem 2): all declarations in this module.
  - Section 6: `inhomogExactSol_isSolution` for arbitrary finite `ι`.

## Formalization Notes

See `README.md#formalization-notes` regarding the $\Gamma(\gamma_j - \alpha)$ denominator
and $L_j^{\gamma_j - \alpha - 1}$ exponent in Eq. (21), and the implicit compatibility
and amplitude-solvability hypotheses in Theorem 2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_02993

section InhomogeneousProblem

variable {ι : Type*}

/-- Admissibility conditions for parameters of the inhomogeneous nonlinear stationary fractional
star-graph problem: $1 < \alpha < 2$, and on every bond $j$, $m_j > 0$, $m_j \neq 1$,
$0 < \gamma_j^* - \alpha < 1$, $L_j > 0$, and $\lambda_j > 0$. -/
@[expose] def IsAdmissibleInhomogParams (α : ℝ) (β m L lam : ι → ℝ) : Prop :=
  1 < α ∧ α < 2 ∧ ∀ j : ι, 0 < m j ∧ m j ≠ 1 ∧ 0 < gammaStar α (β j) (m j) - α ∧
    gammaStar α (β j) (m j) - α < 1 ∧ 0 < L j ∧ 0 < lam j

@[simp, grind =] theorem isAdmissibleInhomogParams_iff (α : ℝ) (β m L lam : ι → ℝ) :
    IsAdmissibleInhomogParams α β m L lam ↔
      1 < α ∧ α < 2 ∧ ∀ j : ι, 0 < m j ∧ m j ≠ 1 ∧ 0 < gammaStar α (β j) (m j) - α ∧
        gammaStar α (β j) (m j) - α < 1 ∧ 0 < L j ∧ 0 < lam j := Iff.rfl

/-- Coercion from inhomogeneous admissibility (`m j > 0`) to homogeneous admissibility. -/
theorem IsAdmissibleInhomogParams.toHomog {α : ℝ} {β m L lam : ι → ℝ}
    (hadm : IsAdmissibleInhomogParams α β m L lam) : IsAdmissibleHomogParams α β m L lam :=
  ⟨hadm.1, hadm.2.1, fun j ↦ (hadm.2.2 j).2⟩

/-- Transcendental amplitude equation for the inhomogeneous bond profile:
$\Gamma(\gamma - \alpha)(\lambda A^m + b) - \Gamma(\gamma) A = 0$. -/
@[expose] def SatisfiesAmplitudeEq (α β m lam b A : ℝ) : Prop :=
  Real.Gamma (gammaExp α β m - α) * (lam * A ^ m + b) -
    Real.Gamma (gammaExp α β m) * A = 0

@[simp, grind =] theorem satisfiesAmplitudeEq_iff (α β m lam b A : ℝ) :
    SatisfiesAmplitudeEq α β m lam b A ↔
      Real.Gamma (gammaExp α β m - α) * (lam * A ^ m + b) -
        Real.Gamma (gammaExp α β m) * A = 0 := Iff.rfl

/-- Equivalent quotient form of the inhomogeneous amplitude equation `SatisfiesAmplitudeEq`. -/
theorem satisfiesAmplitudeEq_iff_eq {α β m lam b A : ℝ}
    (hα₁ : 1 < α) (hm : m ≠ 1) (hμ₀ : 0 < gammaStar α β m - α) :
    SatisfiesAmplitudeEq α β m lam b A ↔
      A * (Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) =
        lam * A ^ m + b := by
  have hγs : 1 < gammaStar α β m := by linarith
  have hG : 0 < Real.Gamma (gammaStar α β m + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [satisfiesAmplitudeEq_iff, gammaExp_sub_alpha_eq hm]
  constructor
  · intro h
    have hmul : Real.Gamma (gammaStar α β m + 1) * (lam * A ^ m + b) =
        Real.Gamma (gammaExp α β m) * A := sub_eq_zero.mp h
    field_simp [hG.ne']
    linarith
  · intro h
    have hmul : A * Real.Gamma (gammaExp α β m) =
        (lam * A ^ m + b) * Real.Gamma (gammaStar α β m + 1) := by
      field_simp [hG.ne'] at h
      linarith
    linarith

/-- Positive root existence for the amplitude equation when $m > 1$, $\lambda > 0$, and
$b \le 0$. -/
theorem exists_pos_satisfiesAmplitudeEq_of_one_lt {α β m lam b : ℝ}
    (hα₁ : 1 < α) (hm₁ : 1 < m) (hμ₀ : 0 < gammaStar α β m - α) (hlam : 0 < lam)
    (hb : b ≤ 0) :
    ∃ A : ℝ, 0 < A ∧ SatisfiesAmplitudeEq α β m lam b A := by
  have hm : m ≠ 1 := hm₁.ne'
  rcases eq_or_lt_of_le hb with rfl | hb_neg
  · refine ⟨homogPowerCoeff α β m lam, homogPowerCoeff_pos hα₁ hm hμ₀ hlam, ?_⟩
    rw [satisfiesAmplitudeEq_iff_eq hα₁ hm hμ₀, add_zero]
    exact homogPowerCoeff_mul_gamma_ratio hα₁ hm hμ₀ hlam
  · have hγs : 1 < gammaStar α β m := by linarith
    have hγ_eq := gammaExp_eq_gammaStar_add_alpha_add_one (α := α) (β := β) hm
    have hγ : 0 < gammaExp α β m := by linarith
    have hG₁ : 0 < Real.Gamma (gammaExp α β m) := Real.Gamma_pos_of_pos hγ
    have hG₂ : 0 < Real.Gamma (gammaStar α β m + 1) := Real.Gamma_pos_of_pos (by linarith)
    set g : ℝ → ℝ := fun A ↦
      Real.Gamma (gammaExp α β m - α) * (lam * A ^ m + b) - Real.Gamma (gammaExp α β m) * A
    have hm_pos : 0 < m := by linarith
    have hg_cont : Continuous g := by
      refine (continuous_const.mul ((continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hm_pos.le)).add continuous_const)).sub
        (continuous_const.mul continuous_id)
    have hg0 : g 0 < 0 := by
      dsimp only [g]
      rw [Real.zero_rpow hm_pos.ne', mul_zero, zero_add, mul_zero, sub_zero,
        gammaExp_sub_alpha_eq hm]
      exact mul_neg_of_pos_of_neg hG₂ hb_neg
    have hR_tend : Tendsto (fun R : ℝ ↦ lam * R ^ (m - 1)) atTop atTop :=
      Tendsto.const_mul_atTop hlam (tendsto_rpow_atTop (sub_pos.mpr hm₁))
    set C : ℝ := Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1) + (-b) + 1
    have hR_ev : ∀ᶠ r : ℝ in atTop, C ≤ lam * r ^ (m - 1) := hR_tend (Ici_mem_atTop C)
    rw [eventually_atTop] at hR_ev
    obtain ⟨R₀, hR₀⟩ := hR_ev
    set R : ℝ := max 1 R₀
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    have hR_val : lam * R ^ m + b -
        (Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) * R ≥ 0 := by
      have hRm : R ^ m = R * R ^ (m - 1) := by
        have h1 : R * R ^ (m - 1) = R ^ (1 + (m - 1)) := by
          rw [Real.rpow_add hR_pos, Real.rpow_one]
        rw [h1]; congr 1; ring
      have h1 : C * R ≤ lam * R ^ m := by
        rw [hRm, mul_left_comm]
        linarith [mul_le_mul_of_nonneg_left (hR₀ R (le_max_right _ _)) hR_pos.le]
      have h2 : (-b) ≤ (-b) * R := by nlinarith
      have h3 : (Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) * R + (-b) * R ≤
          C * R := by
        dsimp only [C]; nlinarith
      linarith
    have hgR : 0 ≤ g R := by
      dsimp only [g]
      rw [gammaExp_sub_alpha_eq hm]
      have hG_le : Real.Gamma (gammaStar α β m + 1) *
            ((Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) * R) ≤
          Real.Gamma (gammaStar α β m + 1) * (lam * R ^ m + b) :=
        mul_le_mul_of_nonneg_left (by linarith) hG₂.le
      have hG_eq : Real.Gamma (gammaStar α β m + 1) *
          ((Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)) * R) =
          Real.Gamma (gammaExp α β m) * R := by
        field_simp [hG₂.ne']
      linarith
    obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc hR_pos.le hg_cont.continuousOn
      ⟨hg0.le, hgR⟩
    have hA_ne : A ≠ 0 := by
      rintro rfl
      linarith [hg0, hA_eq]
    exact ⟨A, lt_of_le_of_ne hA_mem.1 hA_ne.symm, hA_eq⟩

/-- Positive root existence for the amplitude equation when $0 < m < 1$, $\lambda > 0$, and
$0 \le b$. -/
theorem exists_pos_satisfiesAmplitudeEq_of_lt_one {α β m lam b : ℝ}
    (hα₁ : 1 < α) (hm₀ : 0 < m) (hm₁ : m < 1) (hμ₀ : 0 < gammaStar α β m - α) (hlam : 0 < lam)
    (hb : 0 ≤ b) :
    ∃ A : ℝ, 0 < A ∧ SatisfiesAmplitudeEq α β m lam b A := by
  have hm : m ≠ 1 := hm₁.ne
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨homogPowerCoeff α β m lam, homogPowerCoeff_pos hα₁ hm hμ₀ hlam, ?_⟩
    rw [satisfiesAmplitudeEq_iff_eq hα₁ hm hμ₀, add_zero]
    exact homogPowerCoeff_mul_gamma_ratio hα₁ hm hμ₀ hlam
  · have hγs : 1 < gammaStar α β m := by linarith
    have hγ_eq := gammaExp_eq_gammaStar_add_alpha_add_one (α := α) (β := β) hm
    have hγ : 0 < gammaExp α β m := by linarith
    have hG₁ : 0 < Real.Gamma (gammaExp α β m) := Real.Gamma_pos_of_pos hγ
    have hG₂ : 0 < Real.Gamma (gammaStar α β m + 1) := Real.Gamma_pos_of_pos (by linarith)
    set g : ℝ → ℝ := fun A ↦
      Real.Gamma (gammaExp α β m) * A - Real.Gamma (gammaExp α β m - α) * (lam * A ^ m + b)
    have hg_cont : Continuous g := by
      refine (continuous_const.mul continuous_id).sub (continuous_const.mul
        ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hm₀.le)).add
          continuous_const))
    have hg0 : g 0 < 0 := by
      dsimp only [g]
      rw [mul_zero, Real.zero_rpow hm₀.ne', mul_zero, zero_add, zero_sub,
        gammaExp_sub_alpha_eq hm]
      exact neg_neg_of_pos (mul_pos hG₂ hb_pos)
    set c : ℝ := Real.Gamma (gammaExp α β m) / Real.Gamma (gammaStar α β m + 1)
    have hc_pos : 0 < c := div_pos hG₁ hG₂
    have hR_tend : Tendsto (fun R : ℝ ↦ lam * R ^ (m - 1)) atTop (𝓝 0) := by
      have h1 : lam * 0 = 0 := mul_zero lam
      rw [← h1]
      have hfun : (fun R : ℝ ↦ lam * R ^ (m - 1)) = fun R : ℝ ↦ lam * R ^ (-(1 - m)) := by
        ext R; ring_nf
      rw [hfun]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hm₁)).const_mul lam
    have hR_ev : ∀ᶠ r : ℝ in atTop, lam * r ^ (m - 1) ≤ c / 2 :=
      hR_tend (Iic_mem_nhds (half_pos hc_pos))
    rw [eventually_atTop] at hR_ev
    obtain ⟨R₀, hR₀⟩ := hR_ev
    set R : ℝ := max (max 1 R₀) ((2 * b) / c)
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hR_pos : 0 < R := by linarith
    have hR_ge_R₀ : R₀ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    have hR_lam : lam * R ^ (m - 1) ≤ c / 2 := hR₀ R hR_ge_R₀
    have hR_b : b ≤ (c / 2) * R := by
      have h1 : (2 * b) / c ≤ R := le_max_right _ _
      have h2 : 2 * b ≤ R * c := (div_le_iff₀ hc_pos).mp h1
      linarith
    have hgR : 0 ≤ g R := by
      dsimp only [g]
      rw [gammaExp_sub_alpha_eq hm]
      have hRm : R ^ m = R * R ^ (m - 1) := by
        have h1 : R * R ^ (m - 1) = R ^ (1 + (m - 1)) := by
          rw [Real.rpow_add hR_pos, Real.rpow_one]
        rw [h1]; congr 1; ring
      have hlam_R : lam * R ^ m ≤ (c / 2) * R := by
        rw [hRm, mul_left_comm]
        have hmul := mul_le_mul_of_nonneg_left hR_lam hR_pos.le
        linarith
      have hsum : lam * R ^ m + b ≤ c * R := by linarith
      have hG_le : Real.Gamma (gammaStar α β m + 1) * (lam * R ^ m + b) ≤
          Real.Gamma (gammaStar α β m + 1) * (c * R) :=
        mul_le_mul_of_nonneg_left hsum hG₂.le
      have hG_eq :
          Real.Gamma (gammaStar α β m + 1) * (c * R) = Real.Gamma (gammaExp α β m) * R := by
        dsimp only [c]; field_simp [hG₂.ne']
      linarith
    obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc hR_pos.le hg_cont.continuousOn
      ⟨hg0.le, hgR⟩
    have hA_ne : A ≠ 0 := by
      rintro rfl
      linarith [hg0, hA_eq]
    refine ⟨A, lt_of_le_of_ne hA_mem.1 hA_ne.symm, ?_⟩
    rw [satisfiesAmplitudeEq_iff]
    linarith [hA_eq]

/-- Inhomogeneous forcing exponent $\nu_j = \gamma_j^* = \frac{\beta_j + m_j \alpha}{1 - m_j}$. -/
@[expose] noncomputable def inhomogNu (α : ℝ) (β m : ι → ℝ) (j : ι) : ℝ :=
  gammaStar α (β j) (m j)

lemma inhomogNu_def (α : ℝ) (β m : ι → ℝ) (j : ι) :
    inhomogNu α β m j = gammaStar α (β j) (m j) := rfl

/-- Exact power-law bond profile $y_j(x) = A_j x^{\frac{\beta_j + \alpha}{1 - m_j}}$ for the
inhomogeneous equation. -/
@[expose] noncomputable def inhomogExactSol (A : ι → ℝ) (α : ℝ) (β m : ι → ℝ) (j : ι) (x : ℝ) : ℝ :=
  A j * x ^ (gammaExp α (β j) (m j) - 1)

lemma inhomogExactSol_def (A : ι → ℝ) (α : ℝ) (β m : ι → ℝ) (j : ι) (x : ℝ) :
    inhomogExactSol A α β m j x = A j * x ^ (gammaExp α (β j) (m j) - 1) := rfl

/-- Curried function form of `inhomogExactSol` on bond `j`. -/
lemma inhomogExactSol_eq_fun (A : ι → ℝ) (α : ℝ) (β m : ι → ℝ) (j : ι) :
    inhomogExactSol A α β m j = fun x : ℝ ↦ A j * x ^ (gammaExp α (β j) (m j) - 1) := rfl

/-- Strict positivity of `inhomogExactSol` on $(0, \infty)$ when $A_j > 0$. -/
theorem inhomogExactSol_pos {A : ι → ℝ} (hA : ∀ j, 0 < A j) (α : ℝ) (β m : ι → ℝ)
    (j : ι) {x : ℝ} (hx : 0 < x) : 0 < inhomogExactSol A α β m j x :=
  mul_pos (hA j) (Real.rpow_pos_of_pos hx _)

/-- Weight-continuity compatibility condition for the inhomogeneous exact solution:
$\lambda_j^{\frac{1}{m_j - 1}} A_j L_j^{\gamma_j - 1} =
\lambda_k^{\frac{1}{m_k - 1}} A_k L_k^{\gamma_k - 1}$ for all $j, k$. -/
@[expose] def InhomogWeightCompat (α : ℝ) (β m L lam A : ι → ℝ) : Prop :=
  ∀ j k : ι,
    (lam j) ^ (1 / (m j - 1)) * A j * (L j) ^ (gammaExp α (β j) (m j) - 1) =
      (lam k) ^ (1 / (m k - 1)) * A k * (L k) ^ (gammaExp α (β k) (m k) - 1)

@[simp, grind =] theorem inhomogWeightCompat_iff (α : ℝ) (β m L lam A : ι → ℝ) :
    InhomogWeightCompat α β m L lam A ↔
      ∀ j k : ι,
        (lam j) ^ (1 / (m j - 1)) * A j * (L j) ^ (gammaExp α (β j) (m j) - 1) =
          (lam k) ^ (1 / (m k - 1)) * A k * (L k) ^ (gammaExp α (β k) (m k) - 1) := Iff.rfl

/-- Repaired generalized Kirchhoff compatibility condition for the inhomogeneous exact solution
(using the true derivative order $\alpha - 1$ factor $\frac{\Gamma(\gamma_j)}{\Gamma(\gamma_j -
\alpha + 1)} L_j^{\gamma_j - \alpha}$). -/
@[expose] def InhomogKirchhoffCompat [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam A : ι → ℝ) : Prop :=
  (lam j₀) ^ (m j₀ / (m j₀ - 1)) * A j₀ *
      (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
        Real.Gamma (gammaExp α (β j₀) (m j₀) - α + 1)) *
      (L j₀) ^ (gammaExp α (β j₀) (m j₀) - α) =
    ∑ j ∈ Finset.univ.erase j₀,
      (lam j) ^ (m j / (m j - 1)) * A j *
        (Real.Gamma (gammaExp α (β j) (m j)) /
          Real.Gamma (gammaExp α (β j) (m j) - α + 1)) *
        (L j) ^ (gammaExp α (β j) (m j) - α)

@[simp, grind =] theorem inhomogKirchhoffCompat_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam A : ι → ℝ) :
    InhomogKirchhoffCompat j₀ α β m L lam A ↔
      (lam j₀) ^ (m j₀ / (m j₀ - 1)) * A j₀ *
          (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
            Real.Gamma (gammaExp α (β j₀) (m j₀) - α + 1)) *
          (L j₀) ^ (gammaExp α (β j₀) (m j₀) - α) =
        ∑ j ∈ Finset.univ.erase j₀,
          (lam j) ^ (m j / (m j - 1)) * A j *
            (Real.Gamma (gammaExp α (β j) (m j)) /
              Real.Gamma (gammaExp α (β j) (m j) - α + 1)) *
            (L j) ^ (gammaExp α (β j) (m j) - α) := Iff.rfl

/-- Solution predicate for the inhomogeneous nonlinear fractional star-graph BVP on `ι` with
incoming bond `j₀`, including interior Riemann–Liouville integrability, $C^2$ regularity of
$I_{0,x}^{2 - \alpha} y_j$, and real-power domain positivity $y_j(x) > 0$ on $(0, L_j)$. -/
@[expose] def IsInhomogeneousStarSolution [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam b nu : ι → ℝ) (y : ι → ℝ → ℝ) : Prop :=
  (∀ j : ι, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
  (∀ j : ι, ∀ x ∈ Ioo 0 (L j),
    0 < y j x ∧
    RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
    riemannLiouvilleDerivOrder 2 α 0 (y j) x =
      lam j * x ^ (β j) * (y j x) ^ (m j) + b j * x ^ (nu j)) ∧
  HasWeightContinuity m L lam y ∧
  HasGeneralizedKirchhoffFlux j₀ α m L lam y ∧
  HasEndOfBondZero α y

@[simp, grind =] theorem isInhomogeneousStarSolution_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (α : ℝ) (β m L lam b nu : ι → ℝ) (y : ι → ℝ → ℝ) :
    IsInhomogeneousStarSolution j₀ α β m L lam b nu y ↔
      (∀ j : ι, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
      (∀ j : ι, ∀ x ∈ Ioo 0 (L j),
        0 < y j x ∧
        RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
        ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
        riemannLiouvilleDerivOrder 2 α 0 (y j) x =
          lam j * x ^ (β j) * (y j x) ^ (m j) + b j * x ^ (nu j)) ∧
      HasWeightContinuity m L lam y ∧
      HasGeneralizedKirchhoffFlux j₀ α m L lam y ∧
      HasEndOfBondZero α y := Iff.rfl

/-- Weight continuity projection from `IsInhomogeneousStarSolution`. -/
theorem IsInhomogeneousStarSolution.hasWeightContinuity [Fintype ι] [DecidableEq ι] {j₀ : ι}
    {α : ℝ} {β m L lam b nu : ι → ℝ} {y : ι → ℝ → ℝ}
    (h : IsInhomogeneousStarSolution j₀ α β m L lam b nu y) :
    HasWeightContinuity m L lam y :=
  h.2.2.1

/-- Generalized Kirchhoff flux projection from `IsInhomogeneousStarSolution`. -/
theorem IsInhomogeneousStarSolution.hasGeneralizedKirchhoffFlux [Fintype ι] [DecidableEq ι]
    {j₀ : ι} {α : ℝ} {β m L lam b nu : ι → ℝ} {y : ι → ℝ → ℝ}
    (h : IsInhomogeneousStarSolution j₀ α β m L lam b nu y) :
    HasGeneralizedKirchhoffFlux j₀ α m L lam y :=
  h.2.2.2.1

/-- Three-bond specialization (`Fin 3`, incoming bond `0`) of `IsInhomogeneousStarSolution`. -/
@[expose] def IsInhomogeneousStarSolutionThree
    (α : ℝ) (β m L lam b nu : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) : Prop :=
  (∀ j : Fin 3, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
  (∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j),
    0 < y j x ∧
    RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
    riemannLiouvilleDerivOrder 2 α 0 (y j) x =
      lam j * x ^ (β j) * (y j x) ^ (m j) + b j * x ^ (nu j)) ∧
  HasWeightContinuity m L lam y ∧
  HasGeneralizedKirchhoffFluxThree α m L lam y ∧
  HasEndOfBondZero α y

@[simp, grind =] theorem isInhomogeneousStarSolutionThree_iff
    (α : ℝ) (β m L lam b nu : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) :
    IsInhomogeneousStarSolutionThree α β m L lam b nu y ↔
      (∀ j : Fin 3, MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j) (y j)) ∧
      (∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j),
        0 < y j x ∧
        RiemannLiouvilleIntegrable (2 - α) 0 (y j) x ∧
        ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) 0 (y j)) x ∧
        riemannLiouvilleDerivOrder 2 α 0 (y j) x =
          lam j * x ^ (β j) * (y j x) ^ (m j) + b j * x ^ (nu j)) ∧
      HasWeightContinuity m L lam y ∧
      HasGeneralizedKirchhoffFluxThree α m L lam y ∧
      HasEndOfBondZero α y := Iff.rfl

/-- Weight continuity projection from `IsInhomogeneousStarSolutionThree`. -/
theorem IsInhomogeneousStarSolutionThree.hasWeightContinuity
    {α : ℝ} {β m L lam b nu : Fin 3 → ℝ} {y : Fin 3 → ℝ → ℝ}
    (h : IsInhomogeneousStarSolutionThree α β m L lam b nu y) :
    HasWeightContinuity m L lam y :=
  h.2.2.1

/-- Generalized Kirchhoff flux projection from `IsInhomogeneousStarSolutionThree`. -/
theorem IsInhomogeneousStarSolutionThree.hasGeneralizedKirchhoffFluxThree
    {α : ℝ} {β m L lam b nu : Fin 3 → ℝ} {y : Fin 3 → ℝ → ℝ}
    (h : IsInhomogeneousStarSolutionThree α β m L lam b nu y) :
    HasGeneralizedKirchhoffFluxThree α m L lam y :=
  h.2.2.2.1

/-- Equivalence between `IsInhomogeneousStarSolution 0` on `Fin 3` and
`IsInhomogeneousStarSolutionThree`. -/
theorem isInhomogeneousStarSolution_fin3_iff
    (α : ℝ) (β m L lam b nu : Fin 3 → ℝ) (y : Fin 3 → ℝ → ℝ) :
    IsInhomogeneousStarSolution (0 : Fin 3) α β m L lam b nu y ↔
      IsInhomogeneousStarSolutionThree α β m L lam b nu y := by
  simp only [isInhomogeneousStarSolution_iff, isInhomogeneousStarSolutionThree_iff,
    hasGeneralizedKirchhoffFlux_fin3_iff]

/-- `inhomogExactSol` belongs to the weighted space $C_{\gamma_j^* - \alpha}[0, L_j]$. -/
theorem inhomogExactSol_memWeighted {α : ℝ} {β m L lam A : ι → ℝ}
    (hadm : IsAdmissibleInhomogParams α β m L lam) (j : ι) :
    MemWeightedContinuousOn (gammaStar α (β j) (m j) - α) 0 (L j)
      (inhomogExactSol A α β m j) := by
  obtain ⟨hα₁, _, hj⟩ := hadm
  obtain ⟨_, hm, hμ₀, _, _, _⟩ := hj j
  exact memWeightedContinuousOn_rpow_of_gammaStar hα₁ hμ₀
    (gammaExp_eq_gammaStar_add_alpha_add_one hm)

/-- `inhomogExactSol` satisfies the inhomogeneous fractional ODE
$(D_{0,x}^\alpha y_j)(x) = \lambda_j x^{\beta_j} [y_j(x)]^{m_j} + b_j x^{\gamma_j^*}$
on $(0, L_j)$ whenever $A_j > 0$ solves `SatisfiesAmplitudeEq`. -/
theorem inhomogExactSol_satisfies_ode {α : ℝ} {β m L lam b A : ι → ℝ}
    (hadm : IsAdmissibleInhomogParams α β m L lam)
    (hA : ∀ j, 0 < A j) (hamp : ∀ j, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j))
    (j : ι) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDerivOrder 2 α 0 (inhomogExactSol A α β m j) x =
      lam j * x ^ (β j) * (inhomogExactSol A α β m j x) ^ (m j) +
        b j * x ^ (inhomogNu α β m j) := by
  obtain ⟨hα₁, hα₂, hj⟩ := hadm
  obtain ⟨_, hm, hμ₀, _, _, _⟩ := hj j
  set γ := gammaExp α (β j) (m j)
  set γs := gammaStar α (β j) (m j)
  have hγα : 0 < γ - α := by
    rw [gammaExp_sub_alpha_eq hm]; linarith
  have hrel : A j * (Real.Gamma γ / Real.Gamma (γs + 1)) = lam j * (A j) ^ (m j) + b j :=
    (satisfiesAmplitudeEq_iff_eq hα₁ hm hμ₀).mp (hamp j)
  have hexp_eq : β j + (γ - 1) * m j = γs := by
    dsimp only [γ, γs]
    rw [mul_comm]
    exact beta_add_mul_gammaExp_sub_one hm
  have hrhs_pow : x ^ (β j) * (A j * x ^ (γ - 1)) ^ (m j) = (A j) ^ (m j) * x ^ γs := by
    rw [Real.mul_rpow (hA j).le (Real.rpow_pos_of_pos hx _).le,
      ← Real.rpow_mul hx.le, mul_left_comm, ← Real.rpow_add hx, hexp_eq]
  rw [inhomogExactSol_eq_fun, riemannLiouvilleDerivOrder_two_rpow hα₁ hα₂ hγα hx,
    gammaExp_sub_alpha_eq hm, gammaExp_sub_one_sub_alpha_eq hm, inhomogNu_def]
  dsimp only
  rw [mul_assoc (lam j), hrhs_pow]
  have hcomb : lam j * ((A j) ^ (m j) * x ^ γs) + b j * x ^ γs =
      (lam j * (A j) ^ (m j) + b j) * x ^ γs := by ring
  rw [hcomb, ← hrel, mul_assoc]

/-- `inhomogExactSol` satisfies the end-of-bond conditions $(I_{0,x}^{2-\alpha} y_j)(+0) = 0$ and
$(D_{0,x}^{\alpha-1} y_j)(+0) = 0$ together with Riemann–Liouville integrability and smoothness near
$+0$. -/
theorem inhomogExactSol_endOfBond {α : ℝ} {β m L lam A : ι → ℝ}
    (hadm : IsAdmissibleInhomogParams α β m L lam) :
    HasEndOfBondZero α (inhomogExactSol A α β m) ∧
      HasEndOfBondDerivZero α (inhomogExactSol A α β m) := by
  obtain ⟨hα₁, hα₂, hj⟩ := hadm
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · obtain ⟨_, hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [inhomogExactSol_eq_fun]
    exact riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα
  · obtain ⟨_, hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    exact tendsto_riemannLiouvilleIntegral_two_sub_rpow_zero hα₁ hα₂ hγα
  · obtain ⟨_, hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [inhomogExactSol_eq_fun, show 1 - (α - 1) = 2 - α by ring]
    exact ⟨riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα,
      (contDiffAt_riemannLiouvilleIntegral_two_sub_rpow hα₁ hα₂ hγα hx).differentiableAt
        (by norm_num)⟩
  · obtain ⟨_, hm, hμ₀, _, _, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    exact tendsto_riemannLiouvilleDeriv_sub_one_rpow_zero hα₁ hα₂ hγα

/-- `inhomogExactSol` satisfies weight continuity at the central branched vertex iff
`InhomogWeightCompat` holds. -/
theorem inhomogExactSol_hasWeightContinuity_iff (α : ℝ) (β m L lam A : ι → ℝ) :
    HasWeightContinuity m L lam (inhomogExactSol A α β m) ↔ InhomogWeightCompat α β m L lam A := by
  refine forall₂_congr fun j k ↦ ?_
  simp only [inhomogExactSol_def, ← mul_assoc]

/-- `inhomogExactSol` satisfies the generalized Kirchhoff flux rule iff `InhomogKirchhoffCompat`
holds. -/
theorem inhomogExactSol_hasGeneralizedKirchhoffFlux_iff [Fintype ι] [DecidableEq ι] (j₀ : ι)
    {α : ℝ} {β m L lam A : ι → ℝ} (hadm : IsAdmissibleInhomogParams α β m L lam) :
    HasGeneralizedKirchhoffFlux j₀ α m L lam (inhomogExactSol A α β m) ↔
      InhomogKirchhoffCompat j₀ α β m L lam A := by
  obtain ⟨hα₁, hα₂, hj⟩ := hadm
  have hreg : ∀ j : ι, ∀ᶠ x in 𝓝[<] (L j),
      RiemannLiouvilleIntegrable (1 - (α - 1)) 0 (inhomogExactSol A α β m j) x ∧
      DifferentiableAt ℝ
        (riemannLiouvilleIntegral (1 - (α - 1)) 0 (inhomogExactSol A α β m j)) x := by
    intro j
    obtain ⟨_, hm, hμ₀, _, hL, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hL)) self_mem_nhdsWithin] with
      x ⟨hx0, _⟩
    rw [inhomogExactSol_eq_fun, show 1 - (α - 1) = 2 - α by ring]
    exact ⟨riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα,
      (contDiffAt_riemannLiouvilleIntegral_two_sub_rpow hα₁ hα₂ hγα hx0).differentiableAt
        (by norm_num)⟩
  have hlim : ∀ j : ι, Tendsto (riemannLiouvilleDeriv (α - 1) 0 (inhomogExactSol A α β m j))
      (𝓝[<] (L j))
      (𝓝 (A j *
        (Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaExp α (β j) (m j) - α + 1)) *
        (L j) ^ (gammaExp α (β j) (m j) - α))) := by
    intro j
    obtain ⟨_, hm, hμ₀, _, hL, _⟩ := hj j
    have hγα : 0 < gammaExp α (β j) (m j) - α := by
      rw [gammaExp_sub_alpha_eq hm]; linarith
    rw [inhomogExactSol_eq_fun]
    exact tendsto_riemannLiouvilleDeriv_sub_one_rpow hα₁ hα₂ hγα hL
  constructor
  · rintro ⟨_, flux, hflux, heq⟩
    have hfeq : ∀ j : ι, flux j =
        A j * (Real.Gamma (gammaExp α (β j) (m j)) /
          Real.Gamma (gammaExp α (β j) (m j) - α + 1)) *
          (L j) ^ (gammaExp α (β j) (m j) - α) :=
      fun j ↦ tendsto_nhds_unique (hflux j) (hlim j)
    rw [inhomogKirchhoffCompat_iff]
    have hLhs : (lam j₀) ^ (m j₀ / (m j₀ - 1)) * A j₀ *
        (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
          Real.Gamma (gammaExp α (β j₀) (m j₀) - α + 1)) *
        (L j₀) ^ (gammaExp α (β j₀) (m j₀) - α) =
        (lam j₀) ^ (m j₀ / (m j₀ - 1)) * flux j₀ := by
      rw [hfeq j₀]; ring
    rw [hLhs, heq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfeq j]; ring
  · intro hcompat
    refine ⟨hreg, _, hlim, ?_⟩
    have hLhs : (lam j₀) ^ (m j₀ / (m j₀ - 1)) *
        (A j₀ * (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
          Real.Gamma (gammaExp α (β j₀) (m j₀) - α + 1)) *
          (L j₀) ^ (gammaExp α (β j₀) (m j₀) - α)) =
        (lam j₀) ^ (m j₀ / (m j₀ - 1)) * A j₀ *
          (Real.Gamma (gammaExp α (β j₀) (m j₀)) /
            Real.Gamma (gammaExp α (β j₀) (m j₀) - α + 1)) *
          (L j₀) ^ (gammaExp α (β j₀) (m j₀) - α) := by ring
    rw [hLhs, hcompat]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **General $N$-bond theorem (inhomogeneous)**: under parameter admissibility, amplitude-equation
solvability (`hA`, `hamp`), and the vertex compatibility conditions `InhomogWeightCompat` and
`InhomogKirchhoffCompat`, `inhomogExactSol` is an exact positive solution of the inhomogeneous
fractional star-graph BVP and also satisfies `HasEndOfBondDerivZero`. -/
theorem inhomogExactSol_isSolution [Fintype ι] [DecidableEq ι] (j₀ : ι)
    {α : ℝ} {β m L lam b A : ι → ℝ} (hadm : IsAdmissibleInhomogParams α β m L lam)
    (hA : ∀ j, 0 < A j) (hamp : ∀ j, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j))
    (hwt : InhomogWeightCompat α β m L lam A)
    (hkir : InhomogKirchhoffCompat j₀ α β m L lam A) :
    IsInhomogeneousStarSolution j₀ α β m L lam b (inhomogNu α β m)
        (inhomogExactSol A α β m) ∧
      HasEndOfBondDerivZero α (inhomogExactSol A α β m) := by
  refine ⟨⟨fun j ↦ inhomogExactSol_memWeighted hadm j, fun j x hx ↦ ?_,
    (inhomogExactSol_hasWeightContinuity_iff α β m L lam A).mpr hwt,
    (inhomogExactSol_hasGeneralizedKirchhoffFlux_iff j₀ hadm).mpr hkir,
    (inhomogExactSol_endOfBond hadm).1⟩,
    (inhomogExactSol_endOfBond hadm).2⟩
  have hα₁ : 1 < α := hadm.1
  have hα₂ : α < 2 := hadm.2.1
  obtain ⟨_, hm, hμ₀, _, _, _⟩ := hadm.2.2 j
  have hγα : 0 < gammaExp α (β j) (m j) - α := by
    rw [gammaExp_sub_alpha_eq hm]; linarith
  refine ⟨inhomogExactSol_pos hA α β m j hx.1, ?_, ?_,
    inhomogExactSol_satisfies_ode hadm hA hamp j hx.1⟩
  · rw [inhomogExactSol_eq_fun]
    exact riemannLiouvilleIntegrable_two_sub_rpow hα₁ hα₂ hγα
  · rw [inhomogExactSol_eq_fun]
    exact contDiffAt_riemannLiouvilleIntegral_two_sub_rpow hα₁ hα₂ hγα hx.1

/-- **Theorem 2** (three-bond metric star graph): under admissibility, amplitude-equation
solvability, and the vertex compatibility equations on `Fin 3`, `inhomogExactSol` solves the
inhomogeneous nonlinear stationary fractional problem on the three-bond star graph and glues along
`starMetricGraph`. -/
theorem theorem_2 {α : ℝ} {β m L lam b A : Fin 3 → ℝ}
    (hadm : IsAdmissibleInhomogParams α β m L lam)
    (hA : ∀ j, 0 < A j) (hamp : ∀ j, SatisfiesAmplitudeEq α (β j) (m j) (lam j) (b j) (A j))
    (hwt : InhomogWeightCompat α β m L lam A)
    (hkir : InhomogKirchhoffCompat (0 : Fin 3) α β m L lam A) :
    IsInhomogeneousStarSolutionThree α β m L lam b (inhomogNu α β m)
        (inhomogExactSol A α β m) ∧
      HasEndOfBondDerivZero α (inhomogExactSol A α β m) ∧
      ∃ v₀ : ℝ, ∀ j : Fin 3, ∀ x ∈ Icc 0 (L j),
        gluedWeightedField L (fun j ↦ (hadm.2.2 j).2.2.2.2.1) m lam
          (inhomogExactSol A α β m) v₀
          ((starMetricGraph L (fun j ↦ (hadm.2.2 j).2.2.2.2.1)).edgeMap j x) =
        (lam j) ^ (1 / (m j - 1)) * inhomogExactSol A α β m j x := by
  obtain ⟨hsol, hder⟩ := inhomogExactSol_isSolution (0 : Fin 3) hadm hA hamp hwt hkir
  refine ⟨(isInhomogeneousStarSolution_fin3_iff α β m L lam b (inhomogNu α β m) _).mp hsol,
    hder, ?_⟩
  refine ⟨(lam 0) ^ (1 / (m 0 - 1)) * inhomogExactSol A α β m 0 (L 0), fun j x hx ↦ ?_⟩
  exact gluedWeightedField_edgeMap (fun j ↦ (hadm.2.2 j).2.2.2.2.1)
    (fun k ↦ hsol.hasWeightContinuity k 0) j hx

/-- **Symmetric specialization (inhomogeneous)**: when $m_j = m_0$, $\beta_j = \beta_0$,
$L_j = L_0$, $\lambda_{j_0} = \sum_{j \neq j_0} \lambda_j$, and the weighted amplitudes
$\lambda_j^{\frac{1}{m_0 - 1}} A_j$ agree across all bonds (with $A_j > 0$ solving
`SatisfiesAmplitudeEq`), both `InhomogWeightCompat` and `InhomogKirchhoffCompat` hold
automatically and `inhomogExactSol` solves the inhomogeneous star-graph BVP. -/
theorem symmetric_inhomog_exists_solution [Fintype ι] [DecidableEq ι] (j₀ : ι)
    {α β₀ m₀ L₀ : ℝ} {lam b A : ι → ℝ}
    (hadm : IsAdmissibleInhomogParams α (fun _ ↦ β₀) (fun _ ↦ m₀) (fun _ ↦ L₀) lam)
    (hA : ∀ j, 0 < A j)
    (hamp : ∀ j, SatisfiesAmplitudeEq α β₀ m₀ (lam j) (b j) (A j))
    (hlam_sum : lam j₀ = ∑ j ∈ Finset.univ.erase j₀, lam j)
    (hA_wt : ∀ j k : ι, (lam j) ^ (1 / (m₀ - 1)) * A j = (lam k) ^ (1 / (m₀ - 1)) * A k) :
    IsInhomogeneousStarSolution j₀ α (fun _ ↦ β₀) (fun _ ↦ m₀) (fun _ ↦ L₀) lam b
        (inhomogNu α (fun _ ↦ β₀) (fun _ ↦ m₀)) (inhomogExactSol A α (fun _ ↦ β₀)
          (fun _ ↦ m₀)) ∧
      HasEndOfBondDerivZero α (inhomogExactSol A α (fun _ ↦ β₀) (fun _ ↦ m₀)) := by
  have hwt : InhomogWeightCompat α (fun _ ↦ β₀) (fun _ ↦ m₀) (fun _ ↦ L₀) lam A := by
    intro j k
    rw [hA_wt j k]
  refine inhomogExactSol_isSolution j₀ hadm hA hamp hwt ?_
  rw [inhomogKirchhoffCompat_iff]
  obtain ⟨_, _, hj⟩ := hadm
  set C : ℝ := ((lam j₀) ^ (1 / (m₀ - 1)) * A j₀) *
      (Real.Gamma (gammaExp α β₀ m₀) / Real.Gamma (gammaExp α β₀ m₀ - α + 1)) *
      L₀ ^ (gammaExp α β₀ m₀ - α)
  have hrew : ∀ j : ι,
      (lam j) ^ (m₀ / (m₀ - 1)) * A j *
          (Real.Gamma (gammaExp α β₀ m₀) / Real.Gamma (gammaExp α β₀ m₀ - α + 1)) *
          L₀ ^ (gammaExp α β₀ m₀ - α) =
        lam j * C := by
    intro j
    obtain ⟨_, hm₀, _, _, _, hlamj⟩ := hj j
    have hm_split : (lam j) ^ (m₀ / (m₀ - 1)) = lam j * (lam j) ^ (1 / (m₀ - 1)) := by
      have h1 : lam j * (lam j) ^ (1 / (m₀ - 1)) = (lam j) ^ (1 + 1 / (m₀ - 1)) := by
        rw [Real.rpow_add hlamj, Real.rpow_one]
      rw [h1]
      congr 1
      field_simp [sub_ne_zero.mpr hm₀]
      ring
    rw [hm_split, mul_assoc (lam j) ((lam j) ^ (1 / (m₀ - 1))) (A j), hA_wt j j₀]
    dsimp only [C]
    ring
  simp_rw [hrew, ← Finset.sum_mul, hlam_sum]

/-- Closed-form evaluation $\Gamma(9/2) = \frac{105}{16}\sqrt{\pi}$. -/
theorem gamma_nine_halves_eq : Real.Gamma (9 / 2) = (105 / 16) * Real.sqrt Real.pi := by
  have h1 : (9 / 2 : ℝ) = 7 / 2 + 1 := by norm_num
  have h2 : (7 / 2 : ℝ) = 5 / 2 + 1 := by norm_num
  have h3 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
  have h4 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
    h3, Real.Gamma_add_one (by norm_num), h4, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- Concrete genuinely inhomogeneous non-degenerate intended-domain witness for `theorem_2` on
`Fin 3` with $\alpha = 3/2$, $m_j = 2$, $\beta_j = -5$, $L_j = 1$, $\lambda = (3, 1, 2)$,
$A = (1/3, 1, 1/2)$, and strictly positive distinct forcing coefficients $b_j > 0$. -/
theorem witness_inhomog_three_bond :
    let α : ℝ := 3 / 2
    let β : Fin 3 → ℝ := fun _ ↦ -5
    let m : Fin 3 → ℝ := fun _ ↦ 2
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let lam : Fin 3 → ℝ := ![3, 1, 2]
    let A : Fin 3 → ℝ := ![1 / 3, 1, 1 / 2]
    let b : Fin 3 → ℝ := fun j ↦
      A j * (Real.Gamma (gammaExp α (β j) (m j)) /
        Real.Gamma (gammaStar α (β j) (m j) + 1)) - lam j * (A j) ^ (m j)
    IsAdmissibleInhomogParams α β m L lam ∧
      (∀ j : Fin 3, 0 < b j) ∧ b 0 ≠ b 1 ∧ b 1 ≠ b 2 ∧ b 0 ≠ b 2 ∧
      IsInhomogeneousStarSolutionThree α β m L lam b (inhomogNu α β m)
        (inhomogExactSol A α β m) ∧
      HasEndOfBondDerivZero α (inhomogExactSol A α β m) ∧
      ∀ j : Fin 3, ∀ x ∈ Ioo 0 (L j), 0 < inhomogExactSol A α β m j x := by
  intro α β m L lam A b
  have hadm : IsAdmissibleInhomogParams α β m L lam := by
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_⟩
    have hγs : gammaStar α (β j) (m j) - α = 1 / 2 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    have hlam : 0 < lam j := by fin_cases j <;> norm_num [lam]
    exact ⟨by norm_num [m], by norm_num [m], by rw [hγs]; norm_num, by rw [hγs]; norm_num,
      by norm_num [L], hlam⟩
  have hA_pos : ∀ j : Fin 3, 0 < A j := fun j ↦ by fin_cases j <;> norm_num [A]
  have hratio_gt : ∀ j : Fin 3,
      1 < Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaStar α (β j) (m j) + 1) := by
    intro j
    have hγ_val : gammaExp α (β j) (m j) = 9 / 2 := by
      dsimp only [α, β, m]; rw [gammaExp_def]; norm_num
    have hγs_val : gammaStar α (β j) (m j) + 1 = 3 := by
      dsimp only [α, β, m]; rw [gammaStar_def]; norm_num
    rw [hγ_val, hγs_val]
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hpi : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
    rw [gamma_nine_halves_eq, hG3]
    nlinarith
  have hprod : ∀ j : Fin 3, lam j * (A j) ^ (m j) = A j := fun j ↦ by
    fin_cases j <;> norm_num [lam, A, m]
  have hb_eq : ∀ j : Fin 3, b j = A j *
      (Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaStar α (β j) (m j) + 1) - 1) := by
    intro j
    dsimp only [b]
    rw [hprod j]
    ring
  have hb_pos : ∀ j : Fin 3, 0 < b j := fun j ↦ by
    rw [hb_eq j]
    exact mul_pos (hA_pos j) (sub_pos.mpr (hratio_gt j))
  have hR_const : ∀ j k : Fin 3,
      Real.Gamma (gammaExp α (β j) (m j)) / Real.Gamma (gammaStar α (β j) (m j) + 1) =
        Real.Gamma (gammaExp α (β k) (m k)) / Real.Gamma (gammaStar α (β k) (m k) + 1) := by
    intro j k; rfl
  have hb_ne01 : b 0 ≠ b 1 := by
    rw [hb_eq 0, hb_eq 1, ← hR_const 0 1]
    intro h
    have h1 := mul_right_cancel₀ (sub_pos.mpr (hratio_gt 0)).ne' h
    norm_num [A] at h1
  have hb_ne12 : b 1 ≠ b 2 := by
    rw [hb_eq 1, hb_eq 2, ← hR_const 1 2]
    intro h
    have h1 := mul_right_cancel₀ (sub_pos.mpr (hratio_gt 1)).ne' h
    norm_num [A] at h1
  have hb_ne02 : b 0 ≠ b 2 := by
    rw [hb_eq 0, hb_eq 2, ← hR_const 0 2]
    intro h
    have h1 := mul_right_cancel₀ (sub_pos.mpr (hratio_gt 0)).ne' h
    norm_num [A] at h1
  have hamp : ∀ j : Fin 3, SatisfiesAmplitudeEq α (-5) 2 (lam j) (b j) (A j) := by
    intro j
    have hm : (2 : ℝ) ≠ 1 := by norm_num
    have hμ₀ : 0 < gammaStar α (-5) 2 - α := by
      dsimp only [α]; rw [gammaStar_def]; norm_num
    rw [satisfiesAmplitudeEq_iff_eq hadm.1 hm hμ₀]
    dsimp only [b, β, m]
    ring
  have hsum : lam 0 = ∑ j ∈ Finset.univ.erase (0 : Fin 3), lam j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 3)), Fin.sum_univ_three]
    norm_num [lam]
  have hA_wt : ∀ j k : Fin 3,
      (lam j) ^ (1 / ((2 : ℝ) - 1)) * A j = (lam k) ^ (1 / ((2 : ℝ) - 1)) * A k := by
    intro j k
    have hval : ∀ i : Fin 3, (lam i) ^ (1 / ((2 : ℝ) - 1)) * A i = 1 := fun i ↦ by
      fin_cases i <;> norm_num [lam, A]
    rw [hval j, hval k]
  obtain ⟨hsol, hder⟩ := symmetric_inhomog_exists_solution (0 : Fin 3) hadm hA_pos hamp hsum hA_wt
  exact ⟨hadm, hb_pos, hb_ne01, hb_ne12, hb_ne02,
    (isInhomogeneousStarSolution_fin3_iff α β m L lam b (inhomogNu α β m) _).mp hsol,
    hder, fun j x hx ↦ inhomogExactSol_pos hA_pos α β m j hx.1⟩

end InhomogeneousProblem

end Papers.arxiv_2311_02993
