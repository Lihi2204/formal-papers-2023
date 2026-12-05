module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.Duality

/-!
# Unbalanced Low-Rank Optimal Transport: Potential-Space Dykstra Solver

Alternating maximization on the proximal KL barycenter dual, global and unique coordinate
optimality, KKT fixed-point strong duality, and strict ascent off fixed points
(`sections/contrib.tex` 64–96; `sections/appendix.tex` App. C.2). Errata: none.
-/

public section
noncomputable section

open Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### Potential-Space Alternating Maximization and KKT Fixed-Point Optimality -/

section PotentialDykstra

variable {ι κ ρ : Type*}

/-- Closed-form Dykstra update for the first marginal potential `f₁`. -/
def dykstraNextF1 [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ) (h₁ : ρ → ℝ)
    (i : ι) : ℝ :=
  (1 / γ) * Real.log ((a i / ∑ l, Ξ₁ i l * Real.exp (γ * h₁ l)) ^ (τ₁ / (τ₁ + 1 / γ)))
theorem dykstraNextF1_def [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ) (h₁ : ρ → ℝ)
    (i : ι) : dykstraNextF1 γ τ₁ a Ξ₁ h₁ i = (1 / γ) *
      Real.log ((a i / ∑ l, Ξ₁ i l * Real.exp (γ * h₁ l)) ^ (τ₁ / (τ₁ + 1 / γ))) := (rfl)
@[simp, grind =] theorem dykstraNextF1_apply [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (h₁ : ρ → ℝ) (i : ι) : dykstraNextF1 γ τ₁ a Ξ₁ h₁ i = (1 / γ) *
      Real.log ((a i / ∑ l, Ξ₁ i l * Real.exp (γ * h₁ l)) ^ (τ₁ / (τ₁ + 1 / γ))) := (rfl)

/-- Closed-form Dykstra update for the second marginal potential `f₂`. -/
def dykstraNextF2 [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ) (h₂ : ρ → ℝ)
    (j : κ) : ℝ :=
  (1 / γ) * Real.log ((b j / ∑ l, Ξ₂ j l * Real.exp (γ * h₂ l)) ^ (τ₂ / (τ₂ + 1 / γ)))
theorem dykstraNextF2_def [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ) (h₂ : ρ → ℝ)
    (j : κ) : dykstraNextF2 γ τ₂ b Ξ₂ h₂ j = (1 / γ) *
      Real.log ((b j / ∑ l, Ξ₂ j l * Real.exp (γ * h₂ l)) ^ (τ₂ / (τ₂ + 1 / γ))) := (rfl)
@[simp, grind =] theorem dykstraNextF2_apply [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (h₂ : ρ → ℝ) (j : κ) : dykstraNextF2 γ τ₂ b Ξ₂ h₂ j = (1 / γ) *
      Real.log ((b j / ∑ l, Ξ₂ j l * Real.exp (γ * h₂ l)) ^ (τ₂ / (τ₂ + 1 / γ))) := (rfl)

section
variable [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
  (ξ₃ : ρ → ℝ) (f₁ : ι → ℝ) (f₂ : κ → ℝ) (l : ρ)

/-- Closed-form Dykstra update for the latent mass vector `g`. -/
def dykstraNextG : ℝ :=
  (ξ₃ l * (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j))) ^
    ((1 : ℝ) / 3)
theorem dykstraNextG_def : dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l = (ξ₃ l *
    (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j))) ^
    ((1 : ℝ) / 3) := (rfl)
@[simp, grind =] theorem dykstraNextG_apply : dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l = (ξ₃ l *
    (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j))) ^
    ((1 : ℝ) / 3) := (rfl)

/-- Closed-form Dykstra update for the first latent potential `h₁`. -/
def dykstraNextH1 : ℝ :=
  (1 / γ) * Real.log (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ i, Ξ₁ i l * Real.exp (γ * f₁ i))
theorem dykstraNextH1_def : dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l = (1 / γ) *
    Real.log (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) := (rfl)
@[simp, grind =] theorem dykstraNextH1_apply : dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l = (1 / γ) *
    Real.log (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) := (rfl)

/-- Closed-form Dykstra update for the second latent potential `h₂`. -/
def dykstraNextH2 : ℝ :=
  (1 / γ) * Real.log (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ j, Ξ₂ j l * Real.exp (γ * f₂ j))
theorem dykstraNextH2_def : dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l = (1 / γ) *
    Real.log (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) := (rfl)
@[simp, grind =] theorem dykstraNextH2_apply : dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l = (1 / γ) *
    Real.log (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) := (rfl)
end

private lemma sum_mul_exp_pos_right [Fintype ρ] [Nonempty ρ] (γ : ℝ) {Ξ : Matrix ι ρ ℝ}
    (hΞ : IsPosMat Ξ) (h : ρ → ℝ) (i : ι) : 0 < ∑ l, Ξ i l * Real.exp (γ * h l) := Finset.sum_pos
  (fun _ _ ↦ mul_pos (isPosMat_iff.mp hΞ i _) (Real.exp_pos _)) Finset.univ_nonempty

private lemma sum_mul_exp_pos_left [Fintype ι] [Nonempty ι] (γ : ℝ) {Ξ : Matrix ι ρ ℝ}
    (hΞ : IsPosMat Ξ) (f : ι → ℝ) (l : ρ) : 0 < ∑ i, Ξ i l * Real.exp (γ * f i) := Finset.sum_pos
  (fun _ _ ↦ mul_pos (isPosMat_iff.mp hΞ _ l) (Real.exp_pos _)) Finset.univ_nonempty

/-- Exponential form of the `f₁` Dykstra update. -/
theorem exp_mul_dykstraNextF1 [Fintype ρ] [Nonempty ρ] {γ : ℝ} (hγ : γ ≠ 0) (τ₁ : ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) (h₁ : ρ → ℝ) (i : ι) :
    Real.exp (γ * dykstraNextF1 γ τ₁ a Ξ₁ h₁ i) =
      (a i / ∑ l, Ξ₁ i l * Real.exp (γ * h₁ l)) ^ (τ₁ / (τ₁ + 1 / γ)) := by
  rw [dykstraNextF1_apply, ← mul_assoc, mul_one_div_cancel hγ, one_mul]
  exact Real.exp_log (Real.rpow_pos_of_pos
    (div_pos (isPosVec_iff.mp ha i) (sum_mul_exp_pos_right γ hΞ₁ h₁ i)) _)

/-- Exponential form of the `f₂` Dykstra update. -/
theorem exp_mul_dykstraNextF2 [Fintype ρ] [Nonempty ρ] {γ : ℝ} (hγ : γ ≠ 0) (τ₂ : ℝ)
    {b : κ → ℝ} (hb : IsPosVec b) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) (h₂ : ρ → ℝ) (j : κ) :
    Real.exp (γ * dykstraNextF2 γ τ₂ b Ξ₂ h₂ j) =
      (b j / ∑ l, Ξ₂ j l * Real.exp (γ * h₂ l)) ^ (τ₂ / (τ₂ + 1 / γ)) :=
  exp_mul_dykstraNextF1 hγ τ₂ hb hΞ₂ h₂ j

/-- Strict positivity of the Dykstra latent mass update `dykstraNextG`. -/
theorem isPosVec_dykstraNextG [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (γ : ℝ)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (f₁ : ι → ℝ) (f₂ : κ → ℝ) :
    IsPosVec (dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂) :=
  isPosVec_iff.mpr fun l ↦ Real.rpow_pos_of_pos (mul_pos (mul_pos (isPosVec_iff.mp hξ₃ l)
    (sum_mul_exp_pos_left γ hΞ₁ f₁ l)) (sum_mul_exp_pos_left γ hΞ₂ f₂ l)) _

section
variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {γ : ℝ} (hγ : γ ≠ 0)
  {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
  {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (f₁ : ι → ℝ) (f₂ : κ → ℝ) (l : ρ)
include hγ hΞ₁ hΞ₂ hξ₃

/-- Exponential form of the `h₁` Dykstra update. -/
theorem exp_mul_dykstraNextH1 : Real.exp (γ * dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l) =
    dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ i, Ξ₁ i l * Real.exp (γ * f₁ i) := by
  rw [dykstraNextH1_apply, ← mul_assoc, mul_one_div_cancel hγ, one_mul]
  exact Real.exp_log (div_pos (isPosVec_iff.mp (isPosVec_dykstraNextG γ hΞ₁ hΞ₂ hξ₃ f₁ f₂) l)
    (sum_mul_exp_pos_left γ hΞ₁ f₁ l))

/-- Exponential form of the `h₂` Dykstra update. -/
theorem exp_mul_dykstraNextH2 : Real.exp (γ * dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l) =
    dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l / ∑ j, Ξ₂ j l * Real.exp (γ * f₂ j) := by
  rw [dykstraNextH2_apply, ← mul_assoc, mul_one_div_cancel hγ, one_mul]
  exact Real.exp_log (div_pos (isPosVec_iff.mp (isPosVec_dykstraNextG γ hΞ₁ hΞ₂ hξ₃ f₁ f₂) l)
    (sum_mul_exp_pos_left γ hΞ₂ f₂ l))
end

/-- Row-sum stationarity `(dualPrimalQ γ Ξ₁ f₁* h₁).rowSum = a ⊙ e^{-f₁* / τ₁}` at `f₁*`. -/
theorem rowSum_dualPrimalQ_dykstraNextF1 [Fintype ρ] [Nonempty ρ] {γ τ₁ : ℝ}
    (hγ : 0 < γ) (hτ₁ : 0 < τ₁) {a : ι → ℝ} (ha : IsPosVec a)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) (h₁ : ρ → ℝ) :
    (dualPrimalQ γ Ξ₁ (dykstraNextF1 γ τ₁ a Ξ₁ h₁) h₁).rowSum =
      fun i ↦ a i * Real.exp (-dykstraNextF1 γ τ₁ a Ξ₁ h₁ i / τ₁) := by
  funext i; rw [rowSum_dualPrimalQ]
  let w := ∑ l, Ξ₁ i l * Real.exp (γ * h₁ l); let fS := dykstraNextF1 γ τ₁ a Ξ₁ h₁ i
  have hw := sum_mul_exp_pos_right γ hΞ₁ h₁ i; have hd := div_pos (isPosVec_iff.mp ha i) hw
  have hexp : Real.exp (γ * fS) * Real.exp (fS / τ₁) = a i / w := by
    rw [← Real.exp_add, show γ * fS + fS / τ₁ = Real.log (a i / w) by
      have := hγ.ne'; have := hτ₁.ne'; have := (add_pos hτ₁ (one_div_pos.mpr hγ)).ne'
      simp only [fS, dykstraNextF1_apply, w, Real.log_rpow hd]; field_simp, Real.exp_log hd]
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne',
    mul_right_comm, hexp, div_mul_cancel₀ _ hw.ne']

/-- Row-sum stationarity `(dualPrimalR γ Ξ₂ f₂* h₂).rowSum = b ⊙ e^{-f₂* / τ₂}` at `f₂*`. -/
theorem rowSum_dualPrimalR_dykstraNextF2 [Fintype ρ] [Nonempty ρ] {γ τ₂ : ℝ}
    (hγ : 0 < γ) (hτ₂ : 0 < τ₂) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) (h₂ : ρ → ℝ) :
    (dualPrimalR γ Ξ₂ (dykstraNextF2 γ τ₂ b Ξ₂ h₂) h₂).rowSum =
      fun j ↦ b j * Real.exp (-dykstraNextF2 γ τ₂ b Ξ₂ h₂ j / τ₂) := by
  rw [dualPrimalR_def, ← dualPrimalQ_def]; exact rowSum_dualPrimalQ_dykstraNextF1 hγ hτ₂ hb hΞ₂ h₂

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ρ] {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ)
  (hτ₁ : 0 < τ₁) {a : ι → ℝ} (ha : IsPosVec a) (b : κ → ℝ) {Ξ₁ : Matrix ι ρ ℝ}
  (hΞ₁ : IsPosMat Ξ₁) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (z : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ)
  (h₂ : ρ → ℝ)
include hγ hτ₁ ha hΞ₁

private lemma barycenterDualObj_dykstraNextF1_sub :
    let fS := dykstraNextF1 γ τ₁ a Ξ₁ h₁; let QStar := dualPrimalQ γ Ξ₁ fS h₁
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ fS h₁ f₂ h₂ -
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ z h₁ f₂ h₂ =
      (1 / γ) * klDivMat QStar (dualPrimalQ γ Ξ₁ z h₁) +
        τ₁ * klDivVec QStar.rowSum (fun i ↦ a i * Real.exp (-z i / τ₁)) := by
  intro fS QStar
  have hQ := isPosMat_dualPrimalQ γ hΞ₁ fS h₁
  have hs := subproblemPrimalQ_sub_subproblemDualQ hγ.ne' hτ₁ ha hΞ₁ hQ.isNonnegMat h₁ fS
  have hz := subproblemPrimalQ_sub_subproblemDualQ hγ.ne' hτ₁ ha hΞ₁ hQ.isNonnegMat h₁ z
  rw [klDivMat_self hQ, rowSum_dualPrimalQ_dykstraNextF1 hγ hτ₁ ha hΞ₁ h₁, klDivVec_self
    (isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i) (Real.exp_pos _))] at hs
  linarith [show barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ fS h₁ f₂ h₂ -
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ z h₁ f₂ h₂ =
      subproblemDualQ γ τ₁ a Ξ₁ h₁ fS - subproblemDualQ γ τ₁ a Ξ₁ h₁ z by
    simp only [barycenterDualObj_def, subproblemDualQ_def]; ring]

/-- Global maximization of `barycenterDualObj` over `f₁` by `dykstraNextF1`. -/
theorem barycenterDualObj_le_dykstraNextF1 :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ z h₁ f₂ h₂ ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (dykstraNextF1 γ τ₁ a Ξ₁ h₁) h₁ f₂ h₂ := by
  rw [← sub_nonneg, barycenterDualObj_dykstraNextF1_sub hγ hτ₁ ha b hΞ₁ Ξ₂ ξ₃ z h₁ f₂ h₂]
  have hQ := (isPosMat_dualPrimalQ γ hΞ₁ (dykstraNextF1 γ τ₁ a Ξ₁ h₁) h₁).isNonnegMat
  exact add_nonneg (mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hQ
      (isPosMat_dualPrimalQ γ hΞ₁ z h₁))) (mul_nonneg hτ₁.le (klDivVec_nonneg
    (isNonnegVec_rowSum hQ) (isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i)
      (Real.exp_pos _))))

/-- Unique global maximization of `barycenterDualObj` over `f₁` by `dykstraNextF1`. -/
theorem barycenterDualObj_eq_dykstraNextF1_iff :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ z h₁ f₂ h₂ =
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (dykstraNextF1 γ τ₁ a Ξ₁ h₁) h₁ f₂ h₂ ↔
      z = dykstraNextF1 γ τ₁ a Ξ₁ h₁ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  let fS := dykstraNextF1 γ τ₁ a Ξ₁ h₁
  have hQ := (isPosMat_dualPrimalQ γ hΞ₁ fS h₁).isNonnegMat
  have hQeq := (klDivMat_eq_zero_iff hQ (isPosMat_dualPrimalQ γ hΞ₁ z h₁)).mp
    ((mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg (mul_nonneg (one_div_nonneg.mpr hγ.le)
        (klDivMat_nonneg hQ (isPosMat_dualPrimalQ γ hΞ₁ z h₁)))
      (mul_nonneg hτ₁.le (klDivVec_nonneg (isNonnegVec_rowSum hQ) (isPosVec_iff.mpr fun j ↦
        mul_pos (isPosVec_iff.mp ha j) (Real.exp_pos _))))).mp
      ((barycenterDualObj_dykstraNextF1_sub hγ hτ₁ ha b hΞ₁ Ξ₂ ξ₃ z h₁ f₂ h₂).symm.trans
        (sub_eq_zero.mpr h.symm))).1).resolve_left (one_div_ne_zero hγ.ne'))
  have hi := congr_fun (congr_fun hQeq i) (Classical.arbitrary ρ)
  simp only [dualPrimalQ_apply] at hi
  exact ((mul_right_inj' hγ.ne').mp (Real.exp_injective ((mul_left_inj'
    (isPosMat_iff.mp hΞ₁ i _).ne').mp ((mul_left_inj' (Real.exp_pos _).ne').mp hi)))).symm
end

private lemma barycenterDualObj_swap [Fintype ι] [Fintype κ] [Fintype ρ]
    (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (ξ₃ : ρ → ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      barycenterDualObj γ τ₂ τ₁ b a Ξ₂ Ξ₁ ξ₃ f₂ h₂ f₁ h₁ := by
  simp only [barycenterDualObj_def, dotProduct, add_comm (h₁ _) (h₂ _)]; ring

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ρ] {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ)
  (hτ₂ : 0 < τ₂) (a : ι → ℝ) {b : κ → ℝ} (hb : IsPosVec b) (Ξ₁ : Matrix ι ρ ℝ)
  {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) (ξ₃ : ρ → ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (z : κ → ℝ)
  (h₂ : ρ → ℝ)
include hγ hτ₂ hb hΞ₂

/-- Global maximization of `barycenterDualObj` over `f₂` by `dykstraNextF2`. -/
theorem barycenterDualObj_le_dykstraNextF2 :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ z h₂ ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ (dykstraNextF2 γ τ₂ b Ξ₂ h₂) h₂ := by
  rw [barycenterDualObj_swap, barycenterDualObj_swap γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁]
  exact barycenterDualObj_le_dykstraNextF1 hγ hτ₂ hb a hΞ₂ Ξ₁ ξ₃ z h₂ f₁ h₁

/-- Unique global maximization of `barycenterDualObj` over `f₂` by `dykstraNextF2`. -/
theorem barycenterDualObj_eq_dykstraNextF2_iff :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ z h₂ =
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ (dykstraNextF2 γ τ₂ b Ξ₂ h₂) h₂ ↔
      z = dykstraNextF2 γ τ₂ b Ξ₂ h₂ := by
  rw [barycenterDualObj_swap, barycenterDualObj_swap γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁]
  exact barycenterDualObj_eq_dykstraNextF1_iff hγ hτ₂ hb a hΞ₂ Ξ₁ ξ₃ z h₂ f₁ h₁
end

/-- Column-sum and latent-mass feasibility of `(dykstraNextH1, dykstraNextH2)` in `Π_r⁺`. -/
theorem dualPrimal_dykstraNextH_mem_posLowRankFactorSet [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {γ : ℝ} (hγ : γ ≠ 0) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁)
    {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (f₂ : κ → ℝ) :
    let gS := dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂
    let h₁S := dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂; let h₂S := dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂
    (dualPrimalQ γ Ξ₁ f₁ h₁S).colSum = gS ∧ (dualPrimalR γ Ξ₂ f₂ h₂S).colSum = gS ∧
      dualPrimalG γ ξ₃ h₁S h₂S = gS ∧ (dualPrimalQ γ Ξ₁ f₁ h₁S, dualPrimalR γ Ξ₂ f₂ h₂S,
        dualPrimalG γ ξ₃ h₁S h₂S) ∈ posLowRankFactorSet ι κ ρ := by
  intro gS h₁S h₂S
  have hcolQ : (dualPrimalQ γ Ξ₁ f₁ h₁S).colSum = gS := funext fun l ↦ by
    rw [colSum_dualPrimalQ, exp_mul_dykstraNextH1 hγ hΞ₁ hΞ₂ hξ₃ f₁ f₂ l,
      mul_div_cancel₀ _ (sum_mul_exp_pos_left γ hΞ₁ f₁ l).ne']
  have hcolR : (dualPrimalR γ Ξ₂ f₂ h₂S).colSum = gS := funext fun l ↦ by
    rw [dualPrimalR_def, ← dualPrimalQ_def, colSum_dualPrimalQ,
      exp_mul_dykstraNextH2 hγ hΞ₁ hΞ₂ hξ₃ f₁ f₂ l,
      mul_div_cancel₀ _ (sum_mul_exp_pos_left γ hΞ₂ f₂ l).ne']
  have hgEq : dualPrimalG γ ξ₃ h₁S h₂S = gS := funext fun l ↦ by
    let A := ∑ i, Ξ₁ i l * Real.exp (γ * f₁ i); let B := ∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)
    have hb := mul_pos (mul_pos (isPosVec_iff.mp hξ₃ l) (sum_mul_exp_pos_left γ hΞ₁ f₁ l))
      (sum_mul_exp_pos_left γ hΞ₂ f₂ l)
    have hpow : (gS l) ^ 3 = ξ₃ l * A * B := by
      dsimp only [gS]; rw [dykstraNextG_apply, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hb.le]
      norm_num; rfl
    have hgpos := (isPosVec_iff.mp (isPosVec_dykstraNextG γ hΞ₁ hΞ₂ hξ₃ f₁ f₂) l).ne'
    rw [dualPrimalG_apply, show -γ * (h₁S l + h₂S l) = -(γ * h₁S l) + -(γ * h₂S l) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg, exp_mul_dykstraNextH1 hγ hΞ₁ hΞ₂ hξ₃ f₁ f₂ l,
      exp_mul_dykstraNextH2 hγ hΞ₁ hΞ₂ hξ₃ f₁ f₂ l, inv_div, inv_div]
    field_simp; rw [← hpow]; ring
  have hQ := isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁S; have hR := isPosMat_dualPrimalR γ hΞ₂ f₂ h₂S
  have hG := isPosVec_dualPrimalG γ hξ₃ h₁S h₂S
  exact ⟨hcolQ, hcolR, hgEq, mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
    ⟨hQ.isNonnegMat, hR.isNonnegMat, hG.isNonnegVec, hcolQ.trans hgEq.symm,
      hcolR.trans hgEq.symm⟩, hQ, hR, hG⟩⟩

private lemma eq_of_dualPrimalQ_eq {α β : Type*} [Nonempty α] {γ : ℝ} (hγ : γ ≠ 0)
    {Ξ : Matrix α β ℝ} (hΞ : IsPosMat Ξ) (f : α → ℝ) {h₁ h₂ : β → ℝ}
    (hq : dualPrimalQ γ Ξ f h₁ = dualPrimalQ γ Ξ f h₂) : h₁ = h₂ := funext fun l ↦ by
  have hi := congr_fun (congr_fun hq (Classical.arbitrary α)) l
  simp only [dualPrimalQ_apply] at hi
  exact (mul_right_inj' hγ).mp (Real.exp_injective ((mul_right_inj'
    (mul_pos (Real.exp_pos _) (isPosMat_iff.mp hΞ _ l)).ne').mp hi))

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ι] [Nonempty κ] {γ τ₁ τ₂ : ℝ}
  (hγ : 0 < γ) (a : ι → ℝ) (b : κ → ℝ) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁)
  {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (f₁ : ι → ℝ)
  (f₂ : κ → ℝ) (z₁ z₂ : ρ → ℝ)
include hγ hΞ₁ hΞ₂ hξ₃

private lemma barycenterDualObj_dykstraNextH_sub :
    let h₁S := dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂; let h₂S := dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁S f₂ h₂S -
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ z₁ f₂ z₂ =
      (1 / γ) * klDivMat (dualPrimalQ γ Ξ₁ f₁ h₁S) (dualPrimalQ γ Ξ₁ f₁ z₁) +
        (1 / γ) * klDivMat (dualPrimalR γ Ξ₂ f₂ h₂S) (dualPrimalR γ Ξ₂ f₂ z₂) +
        (1 / γ) * klDivVec (dualPrimalG γ ξ₃ h₁S h₂S) (dualPrimalG γ ξ₃ z₁ z₂) := by
  intro h₁S h₂S
  have hmem := (mem_posLowRankFactorSet_iff.mp
    (dualPrimal_dykstraNextH_mem_posLowRankFactorSet hγ.ne' hΞ₁ hΞ₂ hξ₃ f₁ f₂).2.2.2).1
  have hs := barycenterPrimalObj_sub_barycenterDualObj hγ.ne' zero_lt_one zero_lt_one
    (isPosVec_iff.mpr fun _ ↦ zero_lt_one) (isPosVec_iff.mpr fun _ ↦ zero_lt_one)
    hΞ₁ hΞ₂ hξ₃ hmem f₁ h₁S f₂ h₂S
  have hz := barycenterPrimalObj_sub_barycenterDualObj hγ.ne' zero_lt_one zero_lt_one
    (isPosVec_iff.mpr fun _ ↦ zero_lt_one) (isPosVec_iff.mpr fun _ ↦ zero_lt_one)
    hΞ₁ hΞ₂ hξ₃ hmem f₁ z₁ f₂ z₂
  rw [klDivMat_self (isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁S),
    klDivMat_self (isPosMat_dualPrimalR γ hΞ₂ f₂ h₂S),
    klDivVec_self (isPosVec_dualPrimalG γ hξ₃ h₁S h₂S)] at hs
  linarith [show barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁S f₂ h₂S -
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ z₁ f₂ z₂ =
      barycenterDualObj γ 1 1 (fun _ ↦ 1) (fun _ ↦ 1) Ξ₁ Ξ₂ ξ₃ f₁ h₁S f₂ h₂S -
      barycenterDualObj γ 1 1 (fun _ ↦ 1) (fun _ ↦ 1) Ξ₁ Ξ₂ ξ₃ f₁ z₁ f₂ z₂ by
    simp only [barycenterDualObj_def]; ring]

/-- Global maximization of `barycenterDualObj` over `(h₁, h₂)`. -/
theorem barycenterDualObj_le_dykstraNextH :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ z₁ f₂ z₂ ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ (dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂) f₂
        (dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂) := by
  rw [← sub_nonneg, barycenterDualObj_dykstraNextH_sub hγ a b hΞ₁ hΞ₂ hξ₃ f₁ f₂ z₁ z₂]
  have hγ' := one_div_nonneg.mpr hγ.le
  refine add_nonneg (add_nonneg (mul_nonneg hγ' (klDivMat_nonneg
      (isPosMat_dualPrimalQ γ hΞ₁ f₁ _).isNonnegMat (isPosMat_dualPrimalQ γ hΞ₁ f₁ z₁)))
    (mul_nonneg hγ' (klDivMat_nonneg (isPosMat_dualPrimalR γ hΞ₂ f₂ _).isNonnegMat
      (isPosMat_dualPrimalR γ hΞ₂ f₂ z₂)))) (mul_nonneg hγ' (klDivVec_nonneg
    (isPosVec_dualPrimalG γ hξ₃ _ _).isNonnegVec (isPosVec_dualPrimalG γ hξ₃ z₁ z₂)))

/-- Unique global maximization of `barycenterDualObj` over `(h₁, h₂)`. -/
theorem barycenterDualObj_eq_dykstraNextH_iff :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ z₁ f₂ z₂ =
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ (dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂) f₂
          (dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂) ↔
      z₁ = dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ ∧ z₂ = dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  let h₁S := dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂; let h₂S := dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂
  have hQ := (isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁S).isNonnegMat
  have hR := (isPosMat_dualPrimalR γ hΞ₂ f₂ h₂S).isNonnegMat
  have hγ' := one_div_nonneg.mpr hγ.le
  have h1 := mul_nonneg hγ' (klDivMat_nonneg hQ (isPosMat_dualPrimalQ γ hΞ₁ f₁ z₁))
  have h2 := mul_nonneg hγ' (klDivMat_nonneg hR (isPosMat_dualPrimalR γ hΞ₂ f₂ z₂))
  have h12 := (add_eq_zero_iff_of_nonneg h1 h2).mp ((add_eq_zero_iff_of_nonneg (add_nonneg h1 h2)
    (mul_nonneg hγ' (klDivVec_nonneg (isPosVec_dualPrimalG γ hξ₃ h₁S h₂S).isNonnegVec
      (isPosVec_dualPrimalG γ hξ₃ z₁ z₂)))).mp ((barycenterDualObj_dykstraNextH_sub hγ a b hΞ₁ hΞ₂
        hξ₃ f₁ f₂ z₁ z₂).symm.trans (sub_eq_zero.mpr h.symm))).1
  have hQeq := (klDivMat_eq_zero_iff hQ (isPosMat_dualPrimalQ γ hΞ₁ f₁ z₁)).mp
    ((mul_eq_zero.mp h12.1).resolve_left (one_div_ne_zero hγ.ne'))
  have hReq := (klDivMat_eq_zero_iff hR (isPosMat_dualPrimalR γ hΞ₂ f₂ z₂)).mp
    ((mul_eq_zero.mp h12.2).resolve_left (one_div_ne_zero hγ.ne'))
  exact ⟨(eq_of_dualPrimalQ_eq hγ.ne' hΞ₁ f₁ hQeq).symm, (eq_of_dualPrimalQ_eq hγ.ne' hΞ₂ f₂
    (by simpa only [dualPrimalR_def, ← dualPrimalQ_def] using hReq)).symm⟩
end

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
  (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (h₁ h₂ : ρ → ℝ)

/-- Potential-space Dykstra sweep updating `(f₁, f₂)` from `(h₁, h₂)` and then `(h₁, h₂)`. -/
def dykstraPotentialSweep : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) :=
  let f₁' := dykstraNextF1 γ τ₁ a Ξ₁ h₁; let f₂' := dykstraNextF2 γ τ₂ b Ξ₂ h₂
  (f₁', dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁' f₂', f₂', dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁' f₂')
theorem dykstraPotentialSweep_def : dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂ =
    (let f₁' := dykstraNextF1 γ τ₁ a Ξ₁ h₁; let f₂' := dykstraNextF2 γ τ₂ b Ξ₂ h₂
     (f₁', dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁' f₂', f₂', dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁' f₂')) := (rfl)
@[simp, grind =] theorem dykstraPotentialSweep_fst :
    (dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂).1 = dykstraNextF1 γ τ₁ a Ξ₁ h₁ := (rfl)
@[simp, grind =] theorem dykstraPotentialSweep_snd_fst :
    (dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂).2.1 = dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃
      (dykstraNextF1 γ τ₁ a Ξ₁ h₁) (dykstraNextF2 γ τ₂ b Ξ₂ h₂) := (rfl)
@[simp, grind =] theorem dykstraPotentialSweep_snd_snd_fst :
    (dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂).2.2.1 = dykstraNextF2 γ τ₂ b Ξ₂ h₂ := (rfl)
@[simp, grind =] theorem dykstraPotentialSweep_snd_snd_snd :
    (dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂).2.2.2 = dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃
      (dykstraNextF1 γ τ₁ a Ξ₁ h₁) (dykstraNextF2 γ τ₂ b Ξ₂ h₂) := (rfl)
end

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ι] [Nonempty κ] [Nonempty ρ]
  {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {a : ι → ℝ} (ha : IsPosVec a)
  {b : κ → ℝ} (hb : IsPosVec b) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁)
  {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
include hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃

/-- Fixed-point optimality of the Dykstra alternating maximization scheme. -/
theorem dykstraStep_fixedPoint_kkt {f₁ : ι → ℝ} {h₁ : ρ → ℝ} {f₂ : κ → ℝ} {h₂ : ρ → ℝ}
    (hf₁ : dykstraNextF1 γ τ₁ a Ξ₁ h₁ = f₁) (hf₂ : dykstraNextF2 γ τ₂ b Ξ₂ h₂ = f₂)
    (hh₁ : dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ = h₁) (hh₂ : dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ = h₂) :
    let QStar := dualPrimalQ γ Ξ₁ f₁ h₁; let RStar := dualPrimalR γ Ξ₂ f₂ h₂
    let gStar := dualPrimalG γ ξ₃ h₁ h₂
    (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ ∧
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar =
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ∧
      (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
          barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g ∧
        (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
            barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ↔
          Q = QStar ∧ R = RStar ∧ g = gStar)) ∧
      (∀ f₁' h₁' f₂' h₂', barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' ≤
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) := by
  intro QStar RStar gStar
  have hmem : (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ := by
    simpa only [hh₁, hh₂] using
      (dualPrimal_dykstraNextH_mem_posLowRankFactorSet hγ.ne' hΞ₁ hΞ₂ hξ₃ f₁ f₂).2.2.2
  have hs := barycenterStrongDuality_of_kkt hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ f₁ h₁ f₂ h₂
    (mem_posLowRankFactorSet_iff.mp hmem).1 (hf₁ ▸ rowSum_dualPrimalQ_dykstraNextF1 hγ hτ₁ ha
      hΞ₁ h₁) (hf₂ ▸ rowSum_dualPrimalR_dykstraNextF2 hγ hτ₂ hb hΞ₂ h₂)
  exact ⟨hmem, hs.1, hs.2.1, hs.2.2.1⟩

/-- Ascent of `barycenterDualObj` under `dykstraPotentialSweep`, strict off fixed points. -/
theorem barycenterDualObj_le_dykstraPotentialSweep (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ)
    (h₂ : ρ → ℝ) :
    let s := dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ s.1 s.2.1 s.2.2.1 s.2.2.2 ∧
      (barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ <
          barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ s.1 s.2.1 s.2.2.1 s.2.2.2 ↔
        ¬ (dykstraNextF1 γ τ₁ a Ξ₁ h₁ = f₁ ∧ dykstraNextF2 γ τ₂ b Ξ₂ h₂ = f₂ ∧
          dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ = h₁ ∧ dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ = h₂)) := by
  intro s
  let f₁' := dykstraNextF1 γ τ₁ a Ξ₁ h₁; let f₂' := dykstraNextF2 γ τ₂ b Ξ₂ h₂
  have h01 := barycenterDualObj_le_dykstraNextF1 (τ₂ := τ₂) hγ hτ₁ ha b hΞ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
  have h12 := barycenterDualObj_le_dykstraNextF2 (τ₁ := τ₁) hγ hτ₂ a hb Ξ₁ hΞ₂ ξ₃ f₁' h₁ f₂ h₂
  have h23 := barycenterDualObj_le_dykstraNextH (τ₁ := τ₁) (τ₂ := τ₂) hγ a b hΞ₁ hΞ₂ hξ₃
    f₁' f₂' h₁ h₂
  have hle : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ s.1 s.2.1 s.2.2.1 s.2.2.2 :=
    (h01.trans h12).trans h23
  refine ⟨hle, ?_⟩; rw [lt_iff_le_and_ne, and_iff_right hle, not_iff_not]
  simp only [s, dykstraPotentialSweep_fst, dykstraPotentialSweep_snd_fst,
    dykstraPotentialSweep_snd_snd_fst, dykstraPotentialSweep_snd_snd_snd]
  refine ⟨fun heq ↦ ?_, fun ⟨hf₁, hf₂, hh₁, hh₂⟩ ↦ by simp only [hf₁, hf₂, hh₁, hh₂]⟩
  have hf₁ := (barycenterDualObj_eq_dykstraNextF1_iff (τ₂ := τ₂) hγ hτ₁ ha b hΞ₁ Ξ₂ ξ₃ f₁ h₁
    f₂ h₂).mp (by linarith)
  have hf₂ := (barycenterDualObj_eq_dykstraNextF2_iff (τ₁ := τ₁) hγ hτ₂ a hb Ξ₁ hΞ₂ ξ₃ f₁' h₁
    f₂ h₂).mp (by linarith)
  have ⟨hh₁, hh₂⟩ := (barycenterDualObj_eq_dykstraNextH_iff (τ₁ := τ₁) (τ₂ := τ₂) hγ a b hΞ₁
    hΞ₂ hξ₃ f₁' f₂' h₁ h₂).mp (by linarith)
  exact ⟨hf₁.symm, hf₂.symm, hf₁ ▸ hf₂ ▸ hh₁.symm, hf₁ ▸ hf₂ ▸ hh₂.symm⟩
end

end PotentialDykstra

end Papers.arxiv_2305_19727
