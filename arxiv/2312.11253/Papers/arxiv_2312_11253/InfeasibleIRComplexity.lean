module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.InfeasibleInteriorIR

/-!
# Complexity of Synchronous Repaired and 1-Step Lagged Infeasible IR

Formalizes the iteration complexity theorem (`\label{theo: convergence of iterative refinement}`,
lines 1417–1432) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky
(`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*, for both synchronous repaired `IR-IN` / `IR-II` (`η (k + 1)`) and literal 1-step
lagged `IR-IN` / `IR-II` (`η k`).

## Main declarations

- **Scaling, rate factor, and iteration bound**: `irScalingStep`, `irRateFactor`, `irIterBound`,
  `irRateFactor_gt_one`, `div_irRateFactor_pow_le_of_irIterBound_le`,
  `irIterBound_le_mul_log_ratio`.
- **Synchronous repaired infeasible IR trajectories and convergence**: `IsRepairedIrInRun`,
  `IsRepairedIrIiRun`, `repairedIrIn_active_bounds`, `repairedIrIn_converges`,
  `repairedIrIi_active_bounds`, `repairedIrIi_converges`.
- **Literal 1-step lagged infeasible IR trajectories and convergence**: `IsLaggedIrInRun`,
  `IsLaggedIrIiRun`, `laggedIrIn_active_bounds`, `laggedIrIn_converges`,
  `laggedIrIi_active_bounds`, `laggedIrIi_converges`.

## Source correspondence

`sn-article.tex`, Appendix A:
- `\label{alg:IR-IN}` (lines 1304–1324): `IsRepairedIrInRun`, `IsLaggedIrInRun`.
- `\label{alg:IR-II}` (lines 1394–1414): `IsRepairedIrIiRun`, `IsLaggedIrIiRun`.
- `\label{theo: convergence of iterative refinement}` (lines 1417–1432): `irScalingStep`,
  `irRateFactor`, `irIterBound`, `irRateFactor_gt_one`,
  `div_irRateFactor_pow_le_of_irIterBound_le`, `irIterBound_le_mul_log_ratio`,
  `repairedIrIn_active_bounds`, `repairedIrIn_converges`, `repairedIrIi_active_bounds`,
  `repairedIrIi_converges`, `laggedIrIn_active_bounds`, `laggedIrIn_converges`,
  `laggedIrIi_active_bounds`, `laggedIrIi_converges`.

## Formalization Notes

1. **Scaling-factor index lag in Steps 4–5 of Algorithms 5 & 6 (lines 1315–1318 and 1405–1408)**:
   Step 3 computes $\eta^{(k+1)} = \min\{1 / r^{(k)}, \rho \eta^{(k)}\}$, whereas Steps 4–5 use
   $\eta^{(k)}$ (initialized to $\eta^{(1)} = 1$). Both the synchronous update using $\eta^{(k+1)}$
   (matching the proof of `\label{theo: convergence of iterative refinement}`, lines 1423–1428) and
   the literal 1-step lagged update using $\eta^{(k)}$ (which satisfies
   $\eta_{k+2} \ge \vartheta \eta_k$) are formalized and proved to achieve
   $\mathcal{O}(\log(1/\tilde{\epsilon}) / \log(1/\epsilon))$ iteration complexity.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Complexity of Repaired and 1-Step Lagged Infeasible Iterative Refinement -/

section Complexity

/-- Scaling update formula `min (1 / r) (ρ * ηPrev)` of infeasible iterative refinement. -/
noncomputable def irScalingStep (ρ r ηPrev : ℝ) : ℝ :=
  min (1 / r) (ρ * ηPrev)

lemma irScalingStep_def (ρ r ηPrev : ℝ) :
    irScalingStep ρ r ηPrev = min (1 / r) (ρ * ηPrev) := by rfl

/-- Geometric growth factor `ϑ = min ρ (1 / ε)` of infeasible iterative refinement. -/
noncomputable def irRateFactor (ρ ε : ℝ) : ℝ :=
  min ρ (1 / ε)

lemma irRateFactor_def (ρ ε : ℝ) :
    irRateFactor ρ ε = min ρ (1 / ε) := by rfl

/-- When `1 < ρ` and `0 < ε < 1`, the geometric rate factor `ϑ = min ρ (1 / ε)` satisfies
`1 < ϑ`. -/
theorem irRateFactor_gt_one {ρ ε : ℝ} (hρ : 1 < ρ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < irRateFactor ρ ε :=
  lt_min hρ ((one_lt_div hε0).mpr hε1)

/-- Explicit logarithmic iteration bound `⌈log (ε / ε̃) / log ϑ⌉₊` for infeasible iterative
refinement with rate factor `ϑ = min ρ (1 / ε)`. -/
noncomputable def irIterBound (ε εTilde ρ : ℝ) : ℕ :=
  Nat.ceil (Real.log (ε / εTilde) / Real.log (irRateFactor ρ ε))

lemma irIterBound_def (ε εTilde ρ : ℝ) :
    irIterBound ε εTilde ρ = Nat.ceil (Real.log (ε / εTilde) / Real.log (irRateFactor ρ ε)) := by
  rfl

/-- At precision `ε / ϑ ^ k`, once `k ≥ irIterBound ε εTilde ρ`, we have `ε / ϑ ^ k ≤ εTilde`. -/
theorem div_irRateFactor_pow_le_of_irIterBound_le {ε εTilde ρ : ℝ} {k : ℕ}
    (hε0 : 0 < ε) (hεTilde0 : 0 < εTilde) (hϑ : 1 < irRateFactor ρ ε)
    (hk : irIterBound ε εTilde ρ ≤ k) :
    ε / irRateFactor ρ ε ^ k ≤ εTilde := by
  set ϑ := irRateFactor ρ ε
  have hlogϑ : 0 < Real.log ϑ := Real.log_pos hϑ
  have hceil : Real.log (ε / εTilde) / Real.log ϑ ≤ (k : ℝ) := by
    rw [irIterBound_def] at hk
    exact (Nat.ceil_le).mp hk
  have hlog_le : Real.log (ε / εTilde) ≤ (k : ℝ) * Real.log ϑ := (div_le_iff₀ hlogϑ).mp hceil
  rw [← Real.log_rpow (zero_lt_one.trans hϑ), Real.rpow_natCast] at hlog_le
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (div_pos hε0 hεTilde0), Real.exp_log (pow_pos (zero_lt_one.trans hϑ) k)] at hexp
  exact (div_le_iff₀ (pow_pos (zero_lt_one.trans hϑ) k)).mpr
    (((div_le_iff₀ hεTilde0).mp hexp).trans_eq (mul_comm _ _))

/-- Explicit `O(log(1 / ε̃) / log(1 / ε))` upper bound on `irIterBound`: for fixed `0 < ε < 1`
and `1 < ρ`, every `0 < εTilde < ε` has `log (ε / εTilde) / log ϑ` bounded by
`(log (1 / ε) / log ϑ) * (log (1 / εTilde) / log (1 / ε))`, and for `0 < εTilde ≤ ε ^ 2` we have
`irIterBound ε εTilde ρ ≤ (2 * log (1 / ε) / log ϑ) * (log (1 / εTilde) / log (1 / ε))`. -/
theorem irIterBound_le_mul_log_ratio {ε εTilde ρ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ) (hεTilde0 : 0 < εTilde) :
    Real.log (ε / εTilde) / Real.log (irRateFactor ρ ε) ≤
        (Real.log (1 / ε) / Real.log (irRateFactor ρ ε)) *
          (Real.log (1 / εTilde) / Real.log (1 / ε)) ∧
      (εTilde ≤ ε ^ 2 →
        (irIterBound ε εTilde ρ : ℝ) ≤
          (2 * Real.log (1 / ε) / Real.log (irRateFactor ρ ε)) *
            (Real.log (1 / εTilde) / Real.log (1 / ε))) := by
  set ϑ := irRateFactor ρ ε
  have hϑ : 1 < ϑ := irRateFactor_gt_one hρ hε0 hε1
  have hlogϑ : 0 < Real.log ϑ := Real.log_pos hϑ
  have hlog_inv_ε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hlog_ε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hratio_eq :
      (Real.log (1 / ε) / Real.log ϑ) * (Real.log (1 / εTilde) / Real.log (1 / ε)) =
        Real.log (1 / εTilde) / Real.log ϑ := by
    field_simp [hlogϑ.ne', hlog_inv_ε.ne']
  have hlog_sub : Real.log (ε / εTilde) = Real.log ε + Real.log (1 / εTilde) := by
    rw [Real.log_div hε0.ne' hεTilde0.ne', Real.log_div one_ne_zero hεTilde0.ne', Real.log_one]
    ring
  have hfirst : Real.log (ε / εTilde) / Real.log ϑ ≤
      (Real.log (1 / ε) / Real.log ϑ) * (Real.log (1 / εTilde) / Real.log (1 / ε)) := by
    rw [hratio_eq, hlog_sub]
    exact div_le_div_of_nonneg_right (by linarith) hlogϑ.le
  refine ⟨hfirst, fun hsq ↦ ?_⟩
  have hεTilde_le : εTilde ≤ ε := hsq.trans (by nlinarith)
  have hε_le_1inv : 1 / ε ≤ 1 / εTilde := one_div_le_one_div_of_le hεTilde0 hεTilde_le
  have h1_le_ratio : 1 ≤ Real.log (1 / εTilde) / Real.log ϑ := by
    rw [le_div_iff₀ hlogϑ, one_mul]
    exact Real.log_le_log (zero_lt_one.trans hϑ) ((min_le_right ρ (1 / ε)).trans hε_le_1inv)
  have hceil_lt : (irIterBound ε εTilde ρ : ℝ) < Real.log (ε / εTilde) / Real.log ϑ + 1 := by
    rw [irIterBound_def]
    exact Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg ((one_le_div hεTilde0).mpr hεTilde_le)) hlogϑ.le)
  have h2eq : (2 * Real.log (1 / ε) / Real.log ϑ) *
      (Real.log (1 / εTilde) / Real.log (1 / ε)) =
      2 * (Real.log (1 / εTilde) / Real.log ϑ) := by
    field_simp [hlogϑ.ne', hlog_inv_ε.ne']
  rw [h2eq]
  linarith

private lemma irRateFactor_mul_le_irScalingStep {ρ ε r η : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ ε / η) (hε0 : 0 < ε) (hη : 0 < η) :
    irRateFactor ρ ε * η ≤ irScalingStep ρ r η := by
  rw [irRateFactor_def, irScalingStep_def, min_mul_of_nonneg _ _ hη.le]
  refine le_min ?_ (min_le_left _ _)
  refine (min_le_right _ _).trans ?_
  calc (1 / ε) * η = η / ε := by ring
    _ ≤ 1 / r := by
        rw [div_le_div_iff₀ hε0 hr_pos, one_mul]
        have hm := (le_div_iff₀ hη).mp hr_le
        linarith

private lemma exists_first_not_lt {P : ℕ → Prop} {K : ℕ} (hfail : ∃ j < K, ¬ P j) :
    ∃ k < K, ¬ P k ∧ ∀ l < k, P l := by
  classical
  let k := Nat.find hfail
  have hk := Nat.find_spec hfail
  refine ⟨k, hk.1, hk.2, fun l hlk ↦ ?_⟩
  by_contra hnl
  exact Nat.find_min hfail hlk ⟨hlk.trans hk.1, hnl⟩

/-- Synchronous repaired infeasible non-interior (`IR-IN`) trajectory predicate: starting from
an `ε`-precise iterate `(X 0, y 0, S 0)` with `η 0 = 1`, at every active step `k` where
`infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde`, `η (k + 1)` equals
`irScalingStep ρ r_k (η k)` and `(X (k + 1), y (k + 1), S (k + 1))` comes from an `ε`-precise
refining solution at scaling `η (k + 1)`. -/
def IsRepairedIrInRun {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) : Prop :=
  η 0 = 1 ∧
  IsSdpInfeasibleNonInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
  ∀ k : ℕ, (∀ hX : (X k).IsSymm, ∀ hS : (S k).IsSymm,
      infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde) →
    ∃ (hX : (X k).IsSymm) (hS : (S k).IsSymm)
      (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
      η (k + 1) = irScalingStep ρ (infeasibleNonInteriorResidual A b (X k) (S k) hX hS) (η k) ∧
      IsIrInRefiningPrecise A b (X k) (S k) (η (k + 1)) ε XBar yBar SBar ∧
      X (k + 1) = X k + (η (k + 1))⁻¹ • XBar ∧
      y (k + 1) = y k + (η (k + 1))⁻¹ • yBar ∧
      S (k + 1) = sdoDualSlack A C (y (k + 1))

lemma isRepairedIrInRun_def {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) :
    IsRepairedIrInRun A b C ε εTilde ρ X S y η =
      (η 0 = 1 ∧
      IsSdpInfeasibleNonInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, (∀ hX : (X k).IsSymm, ∀ hS : (S k).IsSymm,
          infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde) →
        ∃ (hX : (X k).IsSymm) (hS : (S k).IsSymm)
          (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleNonInteriorResidual A b (X k) (S k) hX hS) (η k) ∧
          IsIrInRefiningPrecise A b (X k) (S k) (η (k + 1)) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η (k + 1))⁻¹ • XBar ∧
          y (k + 1) = y k + (η (k + 1))⁻¹ • yBar ∧
          S (k + 1) = sdoDualSlack A C (y (k + 1))) := by rfl

@[simp, grind =]
lemma isRepairedIrInRun_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ} :
    IsRepairedIrInRun A b C ε εTilde ρ X S y η ↔
      η 0 = 1 ∧
      IsSdpInfeasibleNonInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, (∀ hX : (X k).IsSymm, ∀ hS : (S k).IsSymm,
          infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde) →
        ∃ (hX : (X k).IsSymm) (hS : (S k).IsSymm)
          (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleNonInteriorResidual A b (X k) (S k) hX hS) (η k) ∧
          IsIrInRefiningPrecise A b (X k) (S k) (η (k + 1)) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η (k + 1))⁻¹ • XBar ∧
          y (k + 1) = y k + (η (k + 1))⁻¹ • yBar ∧
          S (k + 1) = sdoDualSlack A C (y (k + 1)) := by rfl

/-- Synchronous repaired infeasible interior (`IR-II`) trajectory predicate: starting from an
`ε`-precise iterate `(X 0, y 0, S 0)` with `η 0 = 1`, at every active step `k` where
`infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde`, `η (k + 1)` equals
`irScalingStep ρ r_k (η k)` and `(X (k + 1), y (k + 1), S (k + 1))` comes from an `ε`-precise
refining solution at scaling `η (k + 1)`. -/
def IsRepairedIrIiRun {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) : Prop :=
  η 0 = 1 ∧
  IsSdpInfeasibleInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
  ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
    ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
      η (k + 1) =
        irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
      IsIrIiRefiningPrecise A b C (X k) (y k) (S k) (η (k + 1)) ε XBar yBar SBar ∧
      X (k + 1) = X k + (η (k + 1))⁻¹ • XBar ∧
      y (k + 1) = y k + (η (k + 1))⁻¹ • yBar ∧
      S (k + 1) = S k + (η (k + 1))⁻¹ • SBar

lemma isRepairedIrIiRun_def {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) :
    IsRepairedIrIiRun A b C ε εTilde ρ X S y η =
      (η 0 = 1 ∧
      IsSdpInfeasibleInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
        ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
          IsIrIiRefiningPrecise A b C (X k) (y k) (S k) (η (k + 1)) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η (k + 1))⁻¹ • XBar ∧
          y (k + 1) = y k + (η (k + 1))⁻¹ • yBar ∧
          S (k + 1) = S k + (η (k + 1))⁻¹ • SBar) := by rfl

@[simp, grind =]
lemma isRepairedIrIiRun_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ} :
    IsRepairedIrIiRun A b C ε εTilde ρ X S y η ↔
      η 0 = 1 ∧
      IsSdpInfeasibleInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
        ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
          IsIrIiRefiningPrecise A b C (X k) (y k) (S k) (η (k + 1)) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η (k + 1))⁻¹ • XBar ∧
          y (k + 1) = y k + (η (k + 1))⁻¹ • yBar ∧
          S (k + 1) = S k + (η (k + 1))⁻¹ • SBar := by rfl

/-- Geometric scaling and precision bounds for synchronous repaired infeasible non-interior
(`IR-IN`) trajectories. -/
theorem repairedIrIn_active_bounds {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsRepairedIrInRun A b C ε εTilde ρ X S y η) :
    ∀ k : ℕ,
      (∀ j < k, ∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
        infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde) →
      irRateFactor ρ ε ^ k ≤ η k ∧ 1 ≤ η k ∧
        IsSdpInfeasibleNonInteriorPrecise A b C (ε / η k) (X k) (y k) (S k) ∧
        (1 ≤ k → (X k * S k).trace ≤ ε / irRateFactor ρ ε ^ (2 * k)) := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  rcases isRepairedIrInRun_iff.mp hrun with ⟨hη0, hinit, hstep⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [hη0], by simp [hη0], ?_, fun h1 ↦ by omega⟩
    simpa [hη0] using hinit
  | succ k ih =>
    intro hact
    obtain ⟨hpow, hη_ge, hprec, _⟩ := ih fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)
    have hact_k := hact k (Nat.lt_succ_self k)
    obtain ⟨hX, hS, XBar, yBar, SBar, hη_eq, href, hX_eq, hy_eq, hS_eq⟩ := hstep k hact_k
    have hr_pos : 0 < infeasibleNonInteriorResidual A b (X k) (S k) hX hS :=
      hεTilde.trans (hact_k hX hS)
    obtain ⟨_, _, hS_def, hle⟩ := isSdpInfeasibleNonInteriorPrecise_iff_residual.mp hprec
    have hr_le : infeasibleNonInteriorResidual A b (X k) (S k) hX hS ≤ ε / η k := hle
    have hstep_ge : irRateFactor ρ ε * η k ≤ η (k + 1) := by
      rw [hη_eq]
      exact irRateFactor_mul_le_irScalingStep hr_pos hr_le hε0 (lt_of_lt_of_le zero_lt_one hη_ge)
    have hpow' : irRateFactor ρ ε ^ (k + 1) ≤ η (k + 1) := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hϑ).le).trans hstep_ge
    have hη_ge' : 1 ≤ η (k + 1) := (one_le_pow₀ hϑ.le).trans hpow'
    obtain ⟨hupd, hsq⟩ := isSdpInfeasibleNonInteriorPrecise_update hS_def hη_ge' href
    rw [← hX_eq, ← hy_eq, ← hS_eq] at hupd hsq
    refine ⟨hpow', hη_ge', hupd, fun _ ↦ ?_⟩
    have hsq_pow : irRateFactor ρ ε ^ (2 * (k + 1)) ≤ η (k + 1) ^ 2 := by
      rw [mul_comm 2 (k + 1), pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (zero_lt_one.trans hϑ).le _) hpow' 2
    exact hsq.trans (div_le_div_of_nonneg_left hε0.le
      (pow_pos (zero_lt_one.trans hϑ) _) hsq_pow)

/-- **Logarithmic iteration complexity for synchronous repaired `IR-IN`**: if `0 < ε̃ < ε < 1`
and `1 < ρ`, then at any step index `K ≥ irIterBound ε εTilde ρ`, there exists `k ≤ K` at which
`(X k, y k, S k)` lies in `\mathcal{PD}_{\tilde{\epsilon}}^{\mathrm{IN}}`. -/
theorem repairedIrIn_converges {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsRepairedIrInRun A b C ε εTilde ρ X S y η)
    {K : ℕ} (hK : irIterBound ε εTilde ρ ≤ K) :
    ∃ k ≤ K, IsSdpInfeasibleNonInteriorPrecise A b C εTilde (X k) (y k) (S k) := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  by_cases hstop : ∃ j < K, ¬ (∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
      infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde)
  · obtain ⟨k, hkK, hnot, hact⟩ := exists_first_not_lt hstop
    push Not at hnot
    obtain ⟨hX, hS, hle⟩ := hnot
    obtain ⟨_, _, hprec, _⟩ := repairedIrIn_active_bounds hεTilde hε0 hε1 hρ hrun k hact
    obtain ⟨_, _, hS_def, _⟩ := isSdpInfeasibleNonInteriorPrecise_iff_residual.mp hprec
    exact ⟨k, hkK.le, isSdpInfeasibleNonInteriorPrecise_iff_residual.mpr ⟨hX, hS, hS_def, hle⟩⟩
  · push Not at hstop
    obtain ⟨hpow, _, hprec, _⟩ := repairedIrIn_active_bounds hεTilde hε0 hε1 hρ hrun K hstop
    have hdiv : ε / η K ≤ εTilde :=
      (div_le_div_of_nonneg_left hε0.le (pow_pos (zero_lt_one.trans hϑ) K) hpow).trans
        (div_irRateFactor_pow_le_of_irIterBound_le hε0 hεTilde hϑ hK)
    exact ⟨K, le_rfl, hprec.mono hdiv⟩

/-- Geometric scaling and precision bounds for synchronous repaired infeasible interior (`IR-II`)
trajectories. -/
theorem repairedIrIi_active_bounds {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsRepairedIrIiRun A b C ε εTilde ρ X S y η) :
    ∀ k : ℕ, (∀ j < k, infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde) →
      irRateFactor ρ ε ^ k ≤ η k ∧ 1 ≤ η k ∧
        IsSdpInfeasibleInteriorPrecise A b C (ε / η k) (X k) (y k) (S k) ∧
        (1 ≤ k → (X k * S k).trace ≤ ε / irRateFactor ρ ε ^ (2 * k)) := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  rcases isRepairedIrIiRun_iff.mp hrun with ⟨hη0, hinit, hstep⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [hη0], by simp [hη0], ?_, fun h1 ↦ by omega⟩
    simpa [hη0] using hinit
  | succ k ih =>
    intro hact
    obtain ⟨hpow, hη_ge, hprec, _⟩ := ih fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)
    have hact_k := hact k (Nat.lt_succ_self k)
    obtain ⟨XBar, yBar, SBar, hη_eq, href, hX_eq, hy_eq, hS_eq⟩ := hstep k hact_k
    have hr_pos : 0 < infeasibleInteriorResidual A b C (X k) (y k) (S k) :=
      hεTilde.trans hact_k
    obtain ⟨_, _, hr_le⟩ := isSdpInfeasibleInteriorPrecise_iff_residual.mp hprec
    have hstep_ge : irRateFactor ρ ε * η k ≤ η (k + 1) := by
      rw [hη_eq]
      exact irRateFactor_mul_le_irScalingStep hr_pos hr_le hε0 (lt_of_lt_of_le zero_lt_one hη_ge)
    have hpow' : irRateFactor ρ ε ^ (k + 1) ≤ η (k + 1) := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hϑ).le).trans hstep_ge
    have hη_ge' : 1 ≤ η (k + 1) := (one_le_pow₀ hϑ.le).trans hpow'
    obtain ⟨hupd, hsq⟩ := isSdpInfeasibleInteriorPrecise_update hη_ge' href
    rw [← hX_eq, ← hy_eq] at hupd
    rw [← hX_eq, ← hS_eq] at hsq
    rw [← hS_eq] at hupd
    refine ⟨hpow', hη_ge', hupd, fun _ ↦ ?_⟩
    have hsq_pow : irRateFactor ρ ε ^ (2 * (k + 1)) ≤ η (k + 1) ^ 2 := by
      rw [mul_comm 2 (k + 1), pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (zero_lt_one.trans hϑ).le _) hpow' 2
    exact hsq.trans (div_le_div_of_nonneg_left hε0.le
      (pow_pos (zero_lt_one.trans hϑ) _) hsq_pow)

/-- **Logarithmic iteration complexity for synchronous repaired `IR-II`**: if `0 < ε̃ < ε < 1`
and `1 < ρ`, then at any step index `K ≥ irIterBound ε εTilde ρ`, there exists `k ≤ K` at which
`(X k, y k, S k)` lies in `\mathcal{PD}_{\tilde{\epsilon}}^{\mathrm{II}}`. -/
theorem repairedIrIi_converges {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsRepairedIrIiRun A b C ε εTilde ρ X S y η)
    {K : ℕ} (hK : irIterBound ε εTilde ρ ≤ K) :
    ∃ k ≤ K, IsSdpInfeasibleInteriorPrecise A b C εTilde (X k) (y k) (S k) := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  by_cases hstop : ∃ j < K, ¬ (infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde)
  · obtain ⟨k, hkK, hnot, hact⟩ := exists_first_not_lt hstop
    have hle : infeasibleInteriorResidual A b C (X k) (y k) (S k) ≤ εTilde := le_of_not_gt hnot
    obtain ⟨_, _, hprec, _⟩ := repairedIrIi_active_bounds hεTilde hε0 hε1 hρ hrun k hact
    obtain ⟨hXk_psd, hSk_psd, _⟩ := isSdpInfeasibleInteriorPrecise_iff.mp hprec
    exact ⟨k, hkK.le, isSdpInfeasibleInteriorPrecise_iff_residual.mpr
      ⟨hXk_psd, hSk_psd, hle⟩⟩
  · push Not at hstop
    obtain ⟨hpow, _, hprec, _⟩ := repairedIrIi_active_bounds hεTilde hε0 hε1 hρ hrun K hstop
    have hdiv : ε / η K ≤ εTilde :=
      (div_le_div_of_nonneg_left hε0.le (pow_pos (zero_lt_one.trans hϑ) K) hpow).trans
        (div_irRateFactor_pow_le_of_irIterBound_le hε0 hεTilde hϑ hK)
    exact ⟨K, le_rfl, hprec.mono hdiv⟩

/-- Literal 1-step lagged infeasible non-interior (`IR-IN`) trajectory predicate (solving and
updating with the previous scaling factor `η k`, under the repaired residual guard
`r^{(k)} > ε̃`). -/
def IsLaggedIrInRun {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) : Prop :=
  η 0 = 1 ∧
  IsSdpInfeasibleNonInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
  ∀ k : ℕ, (∀ hX : (X k).IsSymm, ∀ hS : (S k).IsSymm,
      infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde) →
    ∃ (hX : (X k).IsSymm) (hS : (S k).IsSymm)
      (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
      η (k + 1) = irScalingStep ρ (infeasibleNonInteriorResidual A b (X k) (S k) hX hS) (η k) ∧
      IsIrInRefiningPrecise A b (X k) (S k) (η k) ε XBar yBar SBar ∧
      X (k + 1) = X k + (η k)⁻¹ • XBar ∧
      y (k + 1) = y k + (η k)⁻¹ • yBar ∧
      S (k + 1) = sdoDualSlack A C (y (k + 1))

lemma isLaggedIrInRun_def {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) :
    IsLaggedIrInRun A b C ε εTilde ρ X S y η =
      (η 0 = 1 ∧
      IsSdpInfeasibleNonInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, (∀ hX : (X k).IsSymm, ∀ hS : (S k).IsSymm,
          infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde) →
        ∃ (hX : (X k).IsSymm) (hS : (S k).IsSymm)
          (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleNonInteriorResidual A b (X k) (S k) hX hS) (η k) ∧
          IsIrInRefiningPrecise A b (X k) (S k) (η k) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η k)⁻¹ • XBar ∧
          y (k + 1) = y k + (η k)⁻¹ • yBar ∧
          S (k + 1) = sdoDualSlack A C (y (k + 1))) := by rfl

@[simp, grind =]
lemma isLaggedIrInRun_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ} :
    IsLaggedIrInRun A b C ε εTilde ρ X S y η ↔
      η 0 = 1 ∧
      IsSdpInfeasibleNonInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, (∀ hX : (X k).IsSymm, ∀ hS : (S k).IsSymm,
          infeasibleNonInteriorResidual A b (X k) (S k) hX hS > εTilde) →
        ∃ (hX : (X k).IsSymm) (hS : (S k).IsSymm)
          (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleNonInteriorResidual A b (X k) (S k) hX hS) (η k) ∧
          IsIrInRefiningPrecise A b (X k) (S k) (η k) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η k)⁻¹ • XBar ∧
          y (k + 1) = y k + (η k)⁻¹ • yBar ∧
          S (k + 1) = sdoDualSlack A C (y (k + 1)) := by rfl

/-- Literal 1-step lagged infeasible interior (`IR-II`) trajectory predicate (solving and
updating with the previous scaling factor `η k`, under the repaired residual guard
`r^{(k)} > ε̃`). -/
def IsLaggedIrIiRun {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) : Prop :=
  η 0 = 1 ∧
  IsSdpInfeasibleInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
  ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
    ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
      η (k + 1) =
        irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
      IsIrIiRefiningPrecise A b C (X k) (y k) (S k) (η k) ε XBar yBar SBar ∧
      X (k + 1) = X k + (η k)⁻¹ • XBar ∧
      y (k + 1) = y k + (η k)⁻¹ • yBar ∧
      S (k + 1) = S k + (η k)⁻¹ • SBar

lemma isLaggedIrIiRun_def {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (ε εTilde ρ : ℝ)
    (X S : ℕ → Matrix n n ℝ) (y : ℕ → m → ℝ) (η : ℕ → ℝ) :
    IsLaggedIrIiRun A b C ε εTilde ρ X S y η =
      (η 0 = 1 ∧
      IsSdpInfeasibleInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
        ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
          IsIrIiRefiningPrecise A b C (X k) (y k) (S k) (η k) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η k)⁻¹ • XBar ∧
          y (k + 1) = y k + (η k)⁻¹ • yBar ∧
          S (k + 1) = S k + (η k)⁻¹ • SBar) := by rfl

@[simp, grind =]
lemma isLaggedIrIiRun_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ} :
    IsLaggedIrIiRun A b C ε εTilde ρ X S y η ↔
      η 0 = 1 ∧
      IsSdpInfeasibleInteriorPrecise A b C ε (X 0) (y 0) (S 0) ∧
      ∀ k : ℕ, infeasibleInteriorResidual A b C (X k) (y k) (S k) > εTilde →
        ∃ (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ),
          η (k + 1) =
            irScalingStep ρ (infeasibleInteriorResidual A b C (X k) (y k) (S k)) (η k) ∧
          IsIrIiRefiningPrecise A b C (X k) (y k) (S k) (η k) ε XBar yBar SBar ∧
          X (k + 1) = X k + (η k)⁻¹ • XBar ∧
          y (k + 1) = y k + (η k)⁻¹ • yBar ∧
          S (k + 1) = S k + (η k)⁻¹ • SBar := by rfl

/-- Exact lagged-step scaling bounds for 1-step lagged `IR-IN`: while active, `1 ≤ η k`,
`(X k, y k, S k) ∈ \mathcal{PD}_{\epsilon / \eta (k-1)}^{\mathrm{IN}}` (at `k = 0`,
`\mathcal{PD}_\epsilon^{\mathrm{IN}}`), and `η k ≥ irRateFactor ρ ε ^ (k / 2)`. -/
theorem laggedIrIn_active_bounds {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsLaggedIrInRun A b C ε εTilde ρ X S y η) :
    ∀ k : ℕ,
      (∀ j < k, ∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
        infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde) →
      1 ≤ η k ∧
        IsSdpInfeasibleNonInteriorPrecise A b C
          (ε / (if k = 0 then 1 else η (k - 1))) (X k) (y k) (S k) ∧
        irRateFactor ρ ε ^ (k / 2) ≤ η k := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  have hϑ_nn : 0 ≤ irRateFactor ρ ε := (zero_lt_one.trans hϑ).le
  rcases isLaggedIrInRun_iff.mp hrun with ⟨hη0, hinit, hstep⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hact
    cases k with
    | zero =>
      refine ⟨by simp [hη0], ?_, by simp [hη0]⟩
      simpa [hη0] using hinit
    | succ k =>
      have hk_lt : k < k + 1 := Nat.lt_succ_self k
      have hact_k_all : ∀ j < k, ∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
          infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde :=
        fun j hj ↦ hact j (hj.trans hk_lt)
      obtain ⟨hηk_ge, hpreck, _⟩ := ih k hk_lt hact_k_all
      have hact_k := hact k hk_lt
      obtain ⟨hX, hS, XBar, yBar, SBar, hη_eq, href, hX_eq, hy_eq, hS_eq⟩ := hstep k hact_k
      obtain ⟨_, _, hS_def, hrk_le⟩ := isSdpInfeasibleNonInteriorPrecise_iff_residual.mp hpreck
      have hrk_le' : infeasibleNonInteriorResidual A b (X k) (S k) hX hS ≤
          ε / (if k = 0 then 1 else η (k - 1)) := by
        simpa using hrk_le
      have hr_pos : 0 < infeasibleNonInteriorResidual A b (X k) (S k) hX hS :=
        hεTilde.trans (hact_k hX hS)
      have hupd_step := isSdpInfeasibleNonInteriorPrecise_update hS_def hηk_ge href
      have hprec' : IsSdpInfeasibleNonInteriorPrecise A b C (ε / η k)
          (X (k + 1)) (y (k + 1)) (S (k + 1)) := by
        simpa only [← hX_eq, ← hy_eq, ← hS_eq] using hupd_step.1
      have hprev_ge_one : 1 ≤ (if k = 0 then (1 : ℝ) else η (k - 1)) := by
        cases k with
        | zero => simp
        | succ k' =>
          have hk'_lt : k' < k' + 2 := by omega
          exact (ih k' hk'_lt fun j hj ↦ hact j (hj.trans hk'_lt)).1
      have hrk_le_ε : infeasibleNonInteriorResidual A b (X k) (S k) hX hS ≤ ε :=
        hrk_le'.trans (div_le_self hε0.le hprev_ge_one)
      have h1_le_inv_rk : 1 ≤ 1 / infeasibleNonInteriorResidual A b (X k) (S k) hX hS :=
        (one_le_div hr_pos).mpr (hrk_le_ε.trans hε1.le)
      have hη_succ_ge_one : 1 ≤ η (k + 1) := by
        rw [hη_eq, irScalingStep_def]
        exact le_min h1_le_inv_rk (one_le_mul_of_one_le_of_one_le hρ.le hηk_ge)
      have hpow_succ : irRateFactor ρ ε ^ ((k + 1) / 2) ≤ η (k + 1) := by
        cases k with
        | zero =>
          simpa [Nat.zero_add] using hη_succ_ge_one
        | succ k' =>
          have hact_k' : ∀ j < k', ∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
              infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde :=
            fun j hj ↦ hact j (hj.trans (by omega))
          obtain ⟨hηk'_ge, _, hpow_k'⟩ := ih k' (by omega) hact_k'
          have hact_k'_step := hact_k_all k' (Nat.lt_succ_self k')
          obtain ⟨hXk', hSk', _, _, _, hηk_eq, _, _, _, _⟩ := hstep k' hact_k'_step
          have hstep_prev : irRateFactor ρ ε * η k' ≤ η (k' + 2) := by
            rw [hη_eq, irScalingStep_def]
            refine le_min ?_ ?_
            · rw [irRateFactor_def, min_mul_of_nonneg _ _ (zero_lt_one.trans_le hηk'_ge).le]
              refine (min_le_right _ _).trans ?_
              rw [one_div_mul_eq_div, div_le_div_iff₀ hε0 hr_pos, one_mul]
              have hrk_s : infeasibleNonInteriorResidual A b (X (k' + 1)) (S (k' + 1)) hX hS ≤
                  ε / η k' := by simpa using hrk_le'
              have hmul := (le_div_iff₀ (zero_lt_one.trans_le hηk'_ge)).mp hrk_s
              linarith
            · have hle_ρ : irRateFactor ρ ε ≤ ρ := irRateFactor_def ρ ε ▸ min_le_left _ _
              by_cases hmono_k' : η k' ≤ η (k' + 1)
              · exact (mul_le_mul_of_nonneg_right hle_ρ (zero_lt_one.trans_le hηk'_ge).le).trans
                  (mul_le_mul_of_nonneg_left hmono_k' (zero_lt_one.trans hρ).le)
              · have hlt_k' : η (k' + 1) < η k' := lt_of_not_ge hmono_k'
                have hrk'_pos : 0 < infeasibleNonInteriorResidual A b (X k') (S k') hXk' hSk' :=
                  hεTilde.trans (hact_k'_step hXk' hSk')
                have hηk_eq_inv : η (k' + 1) =
                    1 / infeasibleNonInteriorResidual A b (X k') (S k') hXk' hSk' := by
                  rw [hηk_eq, irScalingStep_def] at hlt_k' ⊢
                  rcases le_total (1 / infeasibleNonInteriorResidual A b (X k') (S k') hXk' hSk')
                      (ρ * η k') with hle | hge
                  · exact min_eq_left hle
                  · rw [min_eq_right hge] at hlt_k'
                    have hle_ρ' : η k' ≤ ρ * η k' :=
                      le_mul_of_one_le_left (zero_lt_one.trans_le hηk'_ge).le hρ.le
                    linarith
                cases k' with
                | zero =>
                  have hpreck'_0 := (ih 0 (by omega) hact_k').2.1
                  obtain ⟨_, _, _, hr0_le⟩ :=
                    isSdpInfeasibleNonInteriorPrecise_iff_residual.mp hpreck'_0
                  have hr0_le_ε : infeasibleNonInteriorResidual A b (X 0) (S 0) hXk' hSk' ≤ ε := by
                    simpa using hr0_le
                  have h1_lt : 1 < 1 / infeasibleNonInteriorResidual A b (X 0) (S 0) hXk' hSk' :=
                    (one_lt_div hrk'_pos).mpr (hr0_le_ε.trans_lt hε1)
                  linarith [hη0]
                | succ k'' =>
                  have hact_k'' : ∀ j < k'', ∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
                      infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde :=
                    fun j hj ↦ hact j (hj.trans (by omega))
                  obtain ⟨hηk''_ge, _⟩ := ih k'' (by omega) hact_k''
                  have hpreck'_1 := (ih (k'' + 1) (by omega) hact_k').2.1
                  obtain ⟨_, _, _, hrk'_le⟩ :=
                    isSdpInfeasibleNonInteriorPrecise_iff_residual.mp hpreck'_1
                  have hinv_ge : (1 / ε) * η k'' ≤ η (k'' + 2) := by
                    rw [hηk_eq_inv, one_div_mul_eq_div, div_le_div_iff₀ hε0 hrk'_pos, one_mul]
                    have hrk'_s : infeasibleNonInteriorResidual A b (X (k'' + 1)) (S (k'' + 1))
                        hXk' hSk' ≤ ε / η k'' := by simpa using hrk'_le
                    have hmul := (le_div_iff₀ (zero_lt_one.trans_le hηk''_ge)).mp hrk'_s
                    linarith
                  have hact_k''_step := hact_k' k'' (Nat.lt_succ_self k'')
                  obtain ⟨_, _, _, _, _, hηk'_eq, _, _, _, _⟩ := hstep k'' hact_k''_step
                  have hηk'_le_ρ : η (k'' + 1) ≤ ρ * η k'' := by
                    rw [hηk'_eq, irScalingStep_def]
                    exact min_le_right _ _
                  have hle_invε : irRateFactor ρ ε ≤ 1 / ε :=
                    irRateFactor_def ρ ε ▸ min_le_right _ _
                  calc irRateFactor ρ ε * η (k'' + 1)
                      ≤ (1 / ε) * η (k'' + 1) :=
                          mul_le_mul_of_nonneg_right hle_invε (zero_lt_one.trans_le hηk'_ge).le
                    _ ≤ (1 / ε) * (ρ * η k'') :=
                          mul_le_mul_of_nonneg_left hηk'_le_ρ (one_div_nonneg.mpr hε0.le)
                    _ = ρ * ((1 / ε) * η k'') := by ring
                    _ ≤ ρ * η (k'' + 2) :=
                          mul_le_mul_of_nonneg_left hinv_ge (zero_lt_one.trans hρ).le
          have hdiv_eq : (k' + 2) / 2 = k' / 2 + 1 := Nat.add_div_right k' zero_lt_two
          rw [hdiv_eq, pow_succ']
          exact (mul_le_mul_of_nonneg_left hpow_k' hϑ_nn).trans hstep_prev
      exact ⟨hη_succ_ge_one, hprec', hpow_succ⟩

/-- **Logarithmic iteration complexity for 1-step lagged `IR-IN`**: if `0 < ε̃ < ε < 1` and
`1 < ρ`, then within at most `K ≥ 2 * irIterBound ε εTilde ρ + 1` iterations, there exists
`k ≤ K` at which `(X k, y k, S k) ∈ \mathcal{PD}_{\tilde{\epsilon}}^{\mathrm{IN}}`. -/
theorem laggedIrIn_converges {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsLaggedIrInRun A b C ε εTilde ρ X S y η)
    {K : ℕ} (hK : 2 * irIterBound ε εTilde ρ + 1 ≤ K) :
    ∃ k ≤ K, IsSdpInfeasibleNonInteriorPrecise A b C εTilde (X k) (y k) (S k) := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  by_cases hstop : ∃ j < K, ¬ (∀ hX : (X j).IsSymm, ∀ hS : (S j).IsSymm,
      infeasibleNonInteriorResidual A b (X j) (S j) hX hS > εTilde)
  · obtain ⟨k, hkK, hnot, hact⟩ := exists_first_not_lt hstop
    push Not at hnot
    obtain ⟨hX, hS, hle⟩ := hnot
    obtain ⟨_, hprec, _⟩ := laggedIrIn_active_bounds hεTilde hε0 hε1 hρ hrun k hact
    obtain ⟨_, _, hS_def, _⟩ := isSdpInfeasibleNonInteriorPrecise_iff_residual.mp hprec
    exact ⟨k, hkK.le, isSdpInfeasibleNonInteriorPrecise_iff_residual.mpr ⟨hX, hS, hS_def, hle⟩⟩
  · push Not at hstop
    have hK1 : 1 ≤ K := by omega
    have hKm1_lt : K - 1 < K := by omega
    obtain ⟨_, hprec, _⟩ := laggedIrIn_active_bounds hεTilde hε0 hε1 hρ hrun K hstop
    obtain ⟨_, _, hpow⟩ := laggedIrIn_active_bounds hεTilde hε0 hε1 hρ hrun (K - 1)
      fun j hj ↦ hstop j (hj.trans hKm1_lt)
    have hdiv_bound : irIterBound ε εTilde ρ ≤ (K - 1) / 2 := by omega
    have hK0 : K ≠ 0 := by omega
    have hdiv_le : ε / (if K = 0 then 1 else η (K - 1)) ≤ εTilde := by
      simp only [hK0, ↓reduceIte]
      exact (div_le_div_of_nonneg_left hε0.le
        (pow_pos (zero_lt_one.trans hϑ) _) hpow).trans
        (div_irRateFactor_pow_le_of_irIterBound_le hε0 hεTilde hϑ hdiv_bound)
    exact ⟨K, le_rfl, hprec.mono hdiv_le⟩

/-- Exact lagged-step scaling bounds for 1-step lagged `IR-II`: while active, `1 ≤ η k`,
`(X k, y k, S k) ∈ \mathcal{PD}_{\epsilon / \eta (k-1)}^{\mathrm{II}}` (at `k = 0`,
`\mathcal{PD}_\epsilon^{\mathrm{II}}`), and `η k ≥ irRateFactor ρ ε ^ (k / 2)`. -/
theorem laggedIrIi_active_bounds {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsLaggedIrIiRun A b C ε εTilde ρ X S y η) :
    ∀ k : ℕ, (∀ j < k, infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde) →
      1 ≤ η k ∧
        IsSdpInfeasibleInteriorPrecise A b C
          (ε / (if k = 0 then 1 else η (k - 1))) (X k) (y k) (S k) ∧
        irRateFactor ρ ε ^ (k / 2) ≤ η k := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  have hϑ_nn : 0 ≤ irRateFactor ρ ε := (zero_lt_one.trans hϑ).le
  rcases isLaggedIrIiRun_iff.mp hrun with ⟨hη0, hinit, hstep⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hact
    cases k with
    | zero =>
      refine ⟨by simp [hη0], ?_, by simp [hη0]⟩
      simpa [hη0] using hinit
    | succ k =>
      have hk_lt : k < k + 1 := Nat.lt_succ_self k
      have hact_k_all : ∀ j < k, infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde :=
        fun j hj ↦ hact j (hj.trans hk_lt)
      obtain ⟨hηk_ge, hpreck, _⟩ := ih k hk_lt hact_k_all
      have hact_k := hact k hk_lt
      obtain ⟨XBar, yBar, SBar, hη_eq, href, hX_eq, hy_eq, hS_eq⟩ := hstep k hact_k
      obtain ⟨_, _, hrk_le⟩ := isSdpInfeasibleInteriorPrecise_iff_residual.mp hpreck
      have hr_pos : 0 < infeasibleInteriorResidual A b C (X k) (y k) (S k) :=
        hεTilde.trans hact_k
      have hupd_step := isSdpInfeasibleInteriorPrecise_update hηk_ge href
      have hprec' : IsSdpInfeasibleInteriorPrecise A b C (ε / η k)
          (X (k + 1)) (y (k + 1)) (S (k + 1)) := by
        rw [hX_eq, hy_eq, hS_eq]
        exact hupd_step.1
      have hprev_ge_one : 1 ≤ (if k = 0 then (1 : ℝ) else η (k - 1)) := by
        cases k with
        | zero => simp
        | succ k' =>
          have hk'_lt : k' < k' + 2 := by omega
          exact (ih k' hk'_lt fun j hj ↦ hact j (hj.trans hk'_lt)).1
      have hrk_le_ε : infeasibleInteriorResidual A b C (X k) (y k) (S k) ≤ ε :=
        hrk_le.trans (div_le_self hε0.le hprev_ge_one)
      have h1_le_inv_rk : 1 ≤ 1 / infeasibleInteriorResidual A b C (X k) (y k) (S k) :=
        (one_le_div hr_pos).mpr (hrk_le_ε.trans hε1.le)
      have hη_succ_ge_one : 1 ≤ η (k + 1) := by
        rw [hη_eq, irScalingStep_def]
        exact le_min h1_le_inv_rk (one_le_mul_of_one_le_of_one_le hρ.le hηk_ge)
      have hpow_succ : irRateFactor ρ ε ^ ((k + 1) / 2) ≤ η (k + 1) := by
        cases k with
        | zero =>
          simpa [Nat.zero_add] using hη_succ_ge_one
        | succ k' =>
          have hact_k' : ∀ j < k', infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde :=
            fun j hj ↦ hact j (hj.trans (by omega))
          obtain ⟨hηk'_ge, _, hpow_k'⟩ := ih k' (by omega) hact_k'
          have hact_k'_step := hact_k_all k' (Nat.lt_succ_self k')
          obtain ⟨_, _, _, hηk_eq, _, _, _, _⟩ := hstep k' hact_k'_step
          have hstep_prev : irRateFactor ρ ε * η k' ≤ η (k' + 2) := by
            rw [hη_eq, irScalingStep_def]
            refine le_min ?_ ?_
            · rw [irRateFactor_def, min_mul_of_nonneg _ _ (zero_lt_one.trans_le hηk'_ge).le]
              refine (min_le_right _ _).trans ?_
              rw [one_div_mul_eq_div, div_le_div_iff₀ hε0 hr_pos, one_mul]
              have hrk_s : infeasibleInteriorResidual A b C (X (k' + 1)) (y (k' + 1))
                  (S (k' + 1)) ≤ ε / η k' := by simpa using hrk_le
              have hmul := (le_div_iff₀ (zero_lt_one.trans_le hηk'_ge)).mp hrk_s
              linarith
            · have hle_ρ : irRateFactor ρ ε ≤ ρ := irRateFactor_def ρ ε ▸ min_le_left _ _
              by_cases hmono_k' : η k' ≤ η (k' + 1)
              · exact (mul_le_mul_of_nonneg_right hle_ρ (zero_lt_one.trans_le hηk'_ge).le).trans
                  (mul_le_mul_of_nonneg_left hmono_k' (zero_lt_one.trans hρ).le)
              · have hlt_k' : η (k' + 1) < η k' := lt_of_not_ge hmono_k'
                have hrk'_pos : 0 < infeasibleInteriorResidual A b C (X k') (y k') (S k') :=
                  hεTilde.trans hact_k'_step
                have hηk_eq_inv : η (k' + 1) =
                    1 / infeasibleInteriorResidual A b C (X k') (y k') (S k') := by
                  rw [hηk_eq, irScalingStep_def] at hlt_k' ⊢
                  rcases le_total (1 / infeasibleInteriorResidual A b C (X k') (y k') (S k'))
                      (ρ * η k') with hle | hge
                  · exact min_eq_left hle
                  · rw [min_eq_right hge] at hlt_k'
                    have hle_ρ' : η k' ≤ ρ * η k' :=
                      le_mul_of_one_le_left (zero_lt_one.trans_le hηk'_ge).le hρ.le
                    linarith
                cases k' with
                | zero =>
                  have hpreck'_0 := (ih 0 (by omega) hact_k').2.1
                  obtain ⟨_, _, hr0_le⟩ := isSdpInfeasibleInteriorPrecise_iff_residual.mp hpreck'_0
                  have hr0_le_ε : infeasibleInteriorResidual A b C (X 0) (y 0) (S 0) ≤ ε := by
                    simpa using hr0_le
                  have h1_lt : 1 < 1 / infeasibleInteriorResidual A b C (X 0) (y 0) (S 0) :=
                    (one_lt_div hrk'_pos).mpr (hr0_le_ε.trans_lt hε1)
                  linarith [hη0]
                | succ k'' =>
                  have hact_k'' : ∀ j < k'',
                      infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde :=
                    fun j hj ↦ hact j (hj.trans (by omega))
                  obtain ⟨hηk''_ge, _⟩ := ih k'' (by omega) hact_k''
                  have hpreck'_1 := (ih (k'' + 1) (by omega) hact_k').2.1
                  obtain ⟨_, _, hrk'_le⟩ := isSdpInfeasibleInteriorPrecise_iff_residual.mp hpreck'_1
                  have hinv_ge : (1 / ε) * η k'' ≤ η (k'' + 2) := by
                    rw [hηk_eq_inv, one_div_mul_eq_div, div_le_div_iff₀ hε0 hrk'_pos, one_mul]
                    have hrk'_s : infeasibleInteriorResidual A b C (X (k'' + 1)) (y (k'' + 1))
                        (S (k'' + 1)) ≤ ε / η k'' := by simpa using hrk'_le
                    have hmul := (le_div_iff₀ (zero_lt_one.trans_le hηk''_ge)).mp hrk'_s
                    linarith
                  have hact_k''_step := hact_k' k'' (Nat.lt_succ_self k'')
                  obtain ⟨_, _, _, hηk'_eq, _, _, _, _⟩ := hstep k'' hact_k''_step
                  have hηk'_le_ρ : η (k'' + 1) ≤ ρ * η k'' := by
                    rw [hηk'_eq, irScalingStep_def]
                    exact min_le_right _ _
                  have hle_invε : irRateFactor ρ ε ≤ 1 / ε :=
                    irRateFactor_def ρ ε ▸ min_le_right _ _
                  calc irRateFactor ρ ε * η (k'' + 1)
                      ≤ (1 / ε) * η (k'' + 1) :=
                          mul_le_mul_of_nonneg_right hle_invε (zero_lt_one.trans_le hηk'_ge).le
                    _ ≤ (1 / ε) * (ρ * η k'') :=
                          mul_le_mul_of_nonneg_left hηk'_le_ρ (one_div_nonneg.mpr hε0.le)
                    _ = ρ * ((1 / ε) * η k'') := by ring
                    _ ≤ ρ * η (k'' + 2) :=
                          mul_le_mul_of_nonneg_left hinv_ge (zero_lt_one.trans hρ).le
          have hdiv_eq : (k' + 2) / 2 = k' / 2 + 1 := Nat.add_div_right k' zero_lt_two
          rw [hdiv_eq, pow_succ']
          exact (mul_le_mul_of_nonneg_left hpow_k' hϑ_nn).trans hstep_prev
      exact ⟨hη_succ_ge_one, hprec', hpow_succ⟩

/-- **Logarithmic iteration complexity for 1-step lagged `IR-II`**: if `0 < ε̃ < ε < 1` and
`1 < ρ`, then within at most `K ≥ 2 * irIterBound ε εTilde ρ + 1` iterations, there exists
`k ≤ K` at which `(X k, y k, S k) ∈ \mathcal{PD}_{\tilde{\epsilon}}^{\mathrm{II}}`. -/
theorem laggedIrIi_converges {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε εTilde ρ : ℝ}
    {X S : ℕ → Matrix n n ℝ} {y : ℕ → m → ℝ} {η : ℕ → ℝ}
    (hεTilde : 0 < εTilde) (hε0 : 0 < ε) (hε1 : ε < 1) (hρ : 1 < ρ)
    (hrun : IsLaggedIrIiRun A b C ε εTilde ρ X S y η)
    {K : ℕ} (hK : 2 * irIterBound ε εTilde ρ + 1 ≤ K) :
    ∃ k ≤ K, IsSdpInfeasibleInteriorPrecise A b C εTilde (X k) (y k) (S k) := by
  have hϑ : 1 < irRateFactor ρ ε := irRateFactor_gt_one hρ hε0 hε1
  by_cases hstop : ∃ j < K, ¬ (infeasibleInteriorResidual A b C (X j) (y j) (S j) > εTilde)
  · obtain ⟨k, hkK, hnot, hact⟩ := exists_first_not_lt hstop
    have hle : infeasibleInteriorResidual A b C (X k) (y k) (S k) ≤ εTilde := le_of_not_gt hnot
    obtain ⟨_, hprec, _⟩ := laggedIrIi_active_bounds hεTilde hε0 hε1 hρ hrun k hact
    obtain ⟨hXk_psd, hSk_psd, _⟩ := isSdpInfeasibleInteriorPrecise_iff.mp hprec
    exact ⟨k, hkK.le, isSdpInfeasibleInteriorPrecise_iff_residual.mpr ⟨hXk_psd, hSk_psd, hle⟩⟩
  · push Not at hstop
    have hK1 : 1 ≤ K := by omega
    have hKm1_lt : K - 1 < K := by omega
    obtain ⟨_, hprec, _⟩ := laggedIrIi_active_bounds hεTilde hε0 hε1 hρ hrun K hstop
    obtain ⟨_, _, hpow⟩ := laggedIrIi_active_bounds hεTilde hε0 hε1 hρ hrun (K - 1)
      fun j hj ↦ hstop j (hj.trans hKm1_lt)
    have hdiv_bound : irIterBound ε εTilde ρ ≤ (K - 1) / 2 := by omega
    have hK0 : K ≠ 0 := by omega
    have hdiv_le : ε / (if K = 0 then 1 else η (K - 1)) ≤ εTilde := by
      simp only [hK0, ↓reduceIte]
      exact (div_le_div_of_nonneg_left hε0.le
        (pow_pos (zero_lt_one.trans hϑ) _) hpow).trans
        (div_irRateFactor_pow_le_of_irIterBound_le hε0 hεTilde hϑ hdiv_bound)
    exact ⟨K, le_rfl, hprec.mono hdiv_le⟩

end Complexity

end Papers.arxiv_2312_11253
