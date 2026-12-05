module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.MSACStability

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clamped Global Flow for MSAC with High-Order Tuner Adaptation

Formalization in Lean with standard axioms of the clamped auxiliary ODE vector field, Lipschitz
continuity, global forward/backward ray solutions, uniqueness on compact intervals, and
off-diagonal `diag(λ)` invariance underlying `Papers.arxiv_2303_06221.MSACExistence` for
Sunbochen Tang and Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of
Input Saturation*, `arXiv:2303.06221`.

## Main declarations

- `Papers.arxiv_2303_06221.MSACState` — product state space `(x_p, x_m, e_Δ, Ξ_a, Θ̂_a)`
- `Papers.arxiv_2303_06221.extractKx`, `extractKr`, `extractLam` — block parameter extractors
- `Papers.arxiv_2303_06221.clampedMSACField` — globally Lipschitz clamped MSAC vector field
- `Papers.arxiv_2303_06221.exists_global_clampedMSAC_sol` — global clamped solution on `ℝ`
- `Papers.arxiv_2303_06221.clampedMSAC_sol_eqOn` — uniqueness on `[t₀, t₀ + T]`
- `Papers.arxiv_2303_06221.clampedMSAC_sol_mask_false_zero` — off-diagonal mask invariance

## Source correspondence

Anchored to `main.tex` (lines 244–388): closed-loop ODEs
`\label{equ:ref_sys}`, and
`\label{equ:HT_adap}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_06221

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder NNReal

/-- Augmented closed-loop ODE state `(x_p, x_m, e_Δ, Ξ_a, Θ̂_a)`. -/
abbrev MSACState (n_x n_u : ℕ) :=
  EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x) ×
    (Fin n_u → Fin (n_x + 2 * n_u) → ℝ) × (Fin n_u → Fin (n_x + 2 * n_u) → ℝ)

/-- State-feedback gain matrix block `K̂_x` extracted from the augmented parameter matrix `Θ`. -/
@[expose] def extractKx {n_x n_u : ℕ} (Θ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) :
    Matrix (Fin n_u) (Fin n_x) ℝ := Matrix.of fun i ix ↦ Θ i (augColKx ix)

/-- Feedforward gain matrix block `K̂_r` extracted from the augmented parameter matrix `Θ`. -/
@[expose] def extractKr {n_x n_u : ℕ} (Θ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) :
    Matrix (Fin n_u) (Fin n_u) ℝ := Matrix.of fun i ir ↦ Θ i (augColKr ir)

/-- Input-effectiveness diagonal vector `λ̂` extracted from the augmented parameter matrix `Θ`. -/
@[expose] def extractLam {n_x n_u : ℕ} (Θ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) :
    Fin n_u → ℝ := fun i ↦ Θ i (augColLam i)

section PrivateHelpers

private theorem hasDerivAt_fst' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_snd' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private def augColEquiv {n_x n_u : ℕ} :
    Fin (n_x + 2 * n_u) ≃ (Fin n_x ⊕ Fin n_u) ⊕ Fin n_u :=
  ((finCongr (by omega : n_x + 2 * n_u = (n_x + n_u) + n_u)).trans
    finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

private theorem splitAugCol_injective {n_x n_u : ℕ} :
    Function.Injective (splitAugCol (n_x := n_x) (n_u := n_u)) := by
  intro j₁ j₂ h
  exact augColEquiv.injective (by
    simpa only [augColEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
      ← splitAugCol_def] using h)

private theorem eq_augCol_cases {n_x n_u : ℕ} (j : Fin (n_x + 2 * n_u)) :
    (∃ ix, j = augColKx ix) ∨ (∃ ir, j = augColKr ir) ∨ (∃ iu, j = augColLam iu) := by
  rcases h : splitAugCol j with (ix | ir) | iu
  · exact Or.inl ⟨ix, splitAugCol_injective (h.trans (splitAugCol_augColKx ix).symm)⟩
  · exact Or.inr (Or.inl ⟨ir, splitAugCol_injective (h.trans (splitAugCol_augColKr ir).symm)⟩)
  · exact Or.inr (Or.inr ⟨iu, splitAugCol_injective (h.trans (splitAugCol_augColLam iu).symm)⟩)

private theorem entry_abs_le_pi_norm {m n : ℕ} (M : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ :=
  (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i))

private theorem norm_matCLM_le_mul_of_entry_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖matCLM M‖ ≤ (m : ℝ) * (n : ℝ) * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖matCLM M v‖ ^ 2 ≤ ((m : ℝ) * (n : ℝ) * C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Real.norm_eq_abs, sq_abs]
    have hrow : ∀ i : Fin m, (∑ j : Fin n, M i j * v j) ^ 2 ≤ (n : ℝ) * C ^ 2 * ‖v‖ ^ 2 :=
      fun i ↦ by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j ↦ M i j) (fun j ↦ v j)
        have hM_sq : ∑ j : Fin n, (M i j) ^ 2 ≤ (n : ℝ) * C ^ 2 := by
          calc ∑ j : Fin n, (M i j) ^ 2
              ≤ ∑ _j : Fin n, C ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs (M i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
            _ = (n : ℝ) * C ^ 2 := by simp
        have hv_sq : ∑ j : Fin n, (v j) ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hv_sq] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _))
    have hsum_le : ∑ i : Fin m, (∑ j : Fin n, M i j * v j) ^ 2 ≤
        (m : ℝ) * ((n : ℝ) * C ^ 2 * ‖v‖ ^ 2) :=
          (Finset.sum_le_sum fun i _ ↦ hrow i).trans (by simp)
    have hmn_sq : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) * (n : ℝ)) ^ 2 := by
      exact_mod_cast (by nlinarith : m * n ≤ (m * n) ^ 2)
    calc ∑ i : Fin m, (∑ j : Fin n, M i j * v j) ^ 2
        ≤ ((m : ℝ) * (n : ℝ)) * (C ^ 2 * ‖v‖ ^ 2) := hsum_le.trans_eq (by ring)
      _ ≤ ((m : ℝ) * (n : ℝ)) ^ 2 * (C ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hmn_sq (by positivity)
      _ = ((m : ℝ) * (n : ℝ) * C) ^ 2 * ‖v‖ ^ 2 := by ring
  nlinarith [norm_nonneg (matCLM M v),
    mul_nonneg (by positivity : 0 ≤ (m : ℝ) * (n : ℝ) * C) (norm_nonneg v)]

private theorem norm_matCLM_diagonal_le {n_u : ℕ} {lam : Fin n_u → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlam : ∀ i, |lam i| ≤ C) : ‖matCLM (Matrix.diagonal lam)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖matCLM (Matrix.diagonal lam) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, ← sq_abs (lam i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hlam i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (matCLM (Matrix.diagonal lam) v), mul_nonneg hC (norm_nonneg v)]

private theorem norm_augRegressor_le {n_x n_u : ℕ} (x_p : EuclideanSpace ℝ (Fin n_x))
    (r du : EuclideanSpace ℝ (Fin n_u)) : ‖augRegressor x_p r du‖ ≤ ‖x_p‖ + ‖r‖ + ‖du‖ := by
  have hsq : ‖augRegressor x_p r du‖ ^ 2 ≤ (‖x_p‖ + ‖r‖ + ‖du‖) ^ 2 := by
    rw [norm_sq_augRegressor]; nlinarith [norm_nonneg x_p, norm_nonneg r, norm_nonneg du]
  nlinarith [norm_nonneg (augRegressor x_p r du), norm_nonneg x_p, norm_nonneg r, norm_nonneg du]

private theorem augRegressor_sub {n_x n_u : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin n_x)) (r₁ r₂ du₁ du₂ : EuclideanSpace ℝ (Fin n_u)) :
    augRegressor x₁ r₁ du₁ - augRegressor x₂ r₂ du₂ =
      augRegressor (x₁ - x₂) (r₁ - r₂) (du₁ - du₂) := by
  apply WithLp.ofLp_injective; ext j
  simp only [PiLp.sub_apply, augRegressor_def, WithLp.ofLp_toLp]
  cases splitAugCol j with | inl s => cases s <;> simp | inr iu => simp; ring

private theorem state_comp_bounds {n_x n_u : ℕ} {R : ℝ} (z : MSACState n_x n_u) (hz : ‖z‖ ≤ R) :
    ‖z.1‖ ≤ R ∧ ‖z.2.1‖ ≤ R ∧ ‖z.2.2.1‖ ≤ R ∧ ‖z.2.2.2.1‖ ≤ R ∧ ‖z.2.2.2.2‖ ≤ R := by
  simp only [Prod.norm_def] at hz
  exact ⟨(le_max_left _ _).trans hz, (le_max_left _ _).trans ((le_max_right _ _).trans hz),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz)),
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz))),
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz)))⟩

private def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

private theorem abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_clampReal_sub_le (R x y : ℝ) : |clampReal R x - clampReal R y| ≤ |x - y| := by
  have hmax : ∀ u v : ℝ, max (-R) u - max (-R) v ≤ |u - v| := fun u v ↦
    sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (-R) v, abs_nonneg (u - v)])
      (by linarith [le_max_right (-R) v, le_abs_self (u - v)]))
  have h1 : |max (-R) (min R x) - max (-R) (min R y)| ≤ |min R x - min R y| :=
    abs_le.mpr ⟨by linarith [hmax (min R y) (min R x), abs_sub_comm (min R x) (min R y)],
      hmax (min R x) (min R y)⟩
  have hmin : ∀ u v : ℝ, min R u - min R v ≤ |u - v| := fun u v ↦ by
    rcases le_total R v with h | h
    · rw [min_eq_left h]; linarith [min_le_left R u, abs_nonneg (u - v)]
    · rw [min_eq_right h]; exact (sub_le_sub_right (min_le_right R u) v).trans (le_abs_self _)
  exact h1.trans (abs_le.mpr ⟨by linarith [hmin y x, abs_sub_comm x y], hmin x y⟩)

private theorem clampReal_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : clampReal R x = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩; simp [clampReal, min_eq_right hhi, max_eq_right hlo]

private def clampMat {n_x n_u : ℕ} (R : ℝ)
    (M : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) : Fin n_u → Fin (n_x + 2 * n_u) → ℝ :=
  fun i j ↦ clampReal R (M i j)

private theorem norm_clampMat_le {n_x n_u : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (M : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) : ‖clampMat R M‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ by
    simpa only [clampMat, Real.norm_eq_abs] using abs_clampReal_le hR (M i j)

private theorem norm_clampMat_sub_le {n_x n_u : ℕ} (R : ℝ)
    (M₁ M₂ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) : ‖clampMat R M₁ - clampMat R M₂‖ ≤ ‖M₁ - M₂‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
      exact (abs_clampReal_sub_le R (M₁ i j) (M₂ i j)).trans (entry_abs_le_pi_norm (M₁ - M₂) i j)

private theorem clampMat_of_norm_le {n_x n_u : ℕ} {R : ℝ}
    {M : Fin n_u → Fin (n_x + 2 * n_u) → ℝ} (hM : ‖M‖ ≤ R) : clampMat R M = M := by
  ext i j; exact clampReal_of_abs_le ((entry_abs_le_pi_norm M i j).trans hM)

private noncomputable def clampState {n_x n_u : ℕ} (R : ℝ) (z : MSACState n_x n_u) :
    MSACState n_x n_u :=
  (ballSat R z.1, ballSat R z.2.1, ballSat R z.2.2.1, clampMat R z.2.2.2.1, clampMat R z.2.2.2.2)

private theorem norm_clampState_le {n_x n_u : ℕ} {R : ℝ} (hR : 0 ≤ R) (z : MSACState n_x n_u) :
    ‖clampState R z‖ ≤ R := by
  simp only [clampState, Prod.norm_def]
  exact max_le (norm_ballSat_le hR z.1) (max_le (norm_ballSat_le hR z.2.1)
    (max_le (norm_ballSat_le hR z.2.2.1)
      (max_le (norm_clampMat_le hR z.2.2.2.1) (norm_clampMat_le hR z.2.2.2.2))))

private theorem norm_clampState_sub_le {n_x n_u : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (z₁ z₂ : MSACState n_x n_u) : ‖clampState R z₁ - clampState R z₂‖ ≤ ‖z₁ - z₂‖ := by
  simp only [clampState, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le ((norm_ballSat_sub_ballSat_le hR z₁.1 z₂.1).trans (le_max_left _ _))
    (max_le ((norm_ballSat_sub_ballSat_le hR z₁.2.1 z₂.2.1).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      (max_le ((norm_ballSat_sub_ballSat_le hR z₁.2.2.1 z₂.2.2.1).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        (max_le ((norm_clampMat_sub_le R z₁.2.2.2.1 z₂.2.2.2.1).trans ((le_max_left _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
          ((norm_clampMat_sub_le R z₁.2.2.2.2 z₂.2.2.2.2).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))

private theorem clampState_of_norm_le {n_x n_u : ℕ} {R : ℝ} {z : MSACState n_x n_u}
    (hz : ‖z‖ ≤ R) : clampState R z = z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := state_comp_bounds z hz
  rcases z with ⟨x_p, x_m, e_Δ, Ξ, Θ⟩
  simp only [clampState, ballSat_of_norm_le h1, ballSat_of_norm_le h2, ballSat_of_norm_le h3,
    clampMat_of_norm_le h4, clampMat_of_norm_le h5]

private structure MSACSys (n_x n_u : ℕ) where
  A_p : Matrix (Fin n_x) (Fin n_x) ℝ
  A_m : Matrix (Fin n_x) (Fin n_x) ℝ
  B_p : Matrix (Fin n_x) (Fin n_u) ℝ
  B_m : Matrix (Fin n_x) (Fin n_u) ℝ
  P : Matrix (Fin n_x) (Fin n_x) ℝ
  lam : Fin n_u → ℝ
  u_max : ℝ
  r_max : ℝ
  γ : ℝ
  β : ℝ
  μ : ℝ
  r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)

private noncomputable def rawMSACField {n_x n_u : ℕ} (sys : MSACSys n_x n_u) (t : ℝ)
    (z : MSACState n_x n_u) : MSACState n_x n_u :=
  let x_p := z.1; let x_m := z.2.1; let e_Δ := z.2.2.1
  let Ξ := z.2.2.2.1; let Θ := z.2.2.2.2; let rt := sys.r_ext t
  let u_hat := msacControl (extractKx Θ) (extractKr Θ) x_p rt
  let du := satDiscrepancy sys.u_max u_hat; let e_u := (x_p - x_m) - e_Δ
  let phi_a := augRegressor x_p rt du
  let dx_p := plantRHS sys.A_p sys.B_p sys.lam sys.u_max x_p u_hat
  let dx_m := refSystemRHS sys.A_m sys.B_m x_m rt
  let de_Δ := auxErrorRHS sys.A_m sys.B_p (extractLam Θ) e_Δ du
  let dΞ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ := fun i j ↦
    if augParamMask i j then -sys.γ * ((sys.B_pᵀ * sys.P).toEuclideanLin e_u i) * phi_a j else 0
  let dΘ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ := fun i j ↦
    if augParamMask i j then -sys.β * hotNormFactor sys.μ phi_a * (Θ i j - Ξ i j) else 0
  (dx_p, dx_m, de_Δ, dΞ, dΘ)

private noncomputable def clampedMSACFieldSys {n_x n_u : ℕ} (sys : MSACSys n_x n_u) (R t : ℝ)
    (z : MSACState n_x n_u) : MSACState n_x n_u :=
  rawMSACField sys t (clampState R z)

private theorem continuous_ballSat {n_u : ℕ} {u_max : ℝ} (hu : 0 ≤ u_max) :
    Continuous (ballSat (n_u := n_u) u_max) :=
  Metric.continuous_iff.mpr fun v ε hε ↦
    ⟨ε, hε, fun w hw ↦ (norm_ballSat_sub_ballSat_le hu w v).trans_lt hw⟩

private theorem continuous_augRegressor {n_x n_u : ℕ} {x_p : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r du : ℝ → EuclideanSpace ℝ (Fin n_u)} (hx : Continuous x_p) (hr : Continuous r)
    (hdu : Continuous du) : Continuous (fun t ↦ augRegressor (x_p t) (r t) (du t)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n_x + 2 * n_u) ↦ ℝ)).comp <| continuous_pi fun j ↦ by
    rcases eq_augCol_cases j with ⟨ix, rfl⟩ | ⟨ir, rfl⟩ | ⟨iu, rfl⟩
    · simpa [augRegressor_def, Function.comp_def] using (PiLp.continuous_apply 2 _ ix).comp hx
    · simpa [augRegressor_def, Function.comp_def] using (PiLp.continuous_apply 2 _ ir).comp hr
    · simpa [augRegressor_def, Function.comp_def] using
        ((PiLp.continuous_apply 2 _ iu).comp hdu).neg

private theorem continuous_rawMSACField_comp {n_x n_u : ℕ} (sys : MSACSys n_x n_u)
    (hu : 0 ≤ sys.u_max) (hr : Continuous sys.r_ext) {w : ℝ → MSACState n_x n_u}
    (hw : Continuous w) : Continuous (fun t ↦ rawMSACField sys t (w t)) := by
  have hx_p := continuous_fst.comp hw
  have hx_m := (continuous_fst.comp continuous_snd).comp hw
  have he_Δ := (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp hw
  have hΞ := (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp
    hw
  have hΘ := (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp
    hw
  have hKx := continuous_pi fun i ↦ continuous_pi fun ix ↦
    (continuous_apply (augColKx ix)).comp ((continuous_apply i).comp hΘ)
  have hKr := continuous_pi fun i ↦ continuous_pi fun ir ↦
    (continuous_apply (augColKr ir)).comp ((continuous_apply i).comp hΘ)
  have hlam := continuous_pi fun i ↦
    (continuous_apply (augColLam i)).comp ((continuous_apply i).comp hΘ)
  have hu_hat := ((continuous_matCLM.comp hKx).clm_apply hx_p).add
    ((continuous_matCLM.comp hKr).clm_apply hr)
  have hdu := ((continuous_ballSat hu).comp hu_hat).sub hu_hat
  have he_u := (hx_p.sub hx_m).sub he_Δ
  have hphi := continuous_augRegressor hx_p hr hdu
  have hdx_p := ((matCLM sys.A_p).continuous.comp hx_p).add ((matCLM (effInputMatrix sys.B_p
    sys.lam)).continuous.comp ((continuous_ballSat hu).comp hu_hat))
  have hdx_m := ((matCLM sys.A_m).continuous.comp hx_m).add ((matCLM sys.B_m).continuous.comp hr)
  have hlam_mat : Continuous (fun t ↦ effInputMatrix sys.B_p (extractLam (w t).2.2.2.2)) :=
    continuous_const.matrix_mul <| continuous_pi fun i ↦ continuous_pi fun j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [extractLam, Matrix.diagonal, Function.comp_def] using
          (continuous_apply i).comp hlam
      · simp [Matrix.diagonal, hij, continuous_const]
  have hde_Δ := ((matCLM sys.A_m).continuous.comp he_Δ).add
    ((continuous_matCLM.comp hlam_mat).clm_apply hdu)
  have hdΞ : Continuous (fun t ↦ (rawMSACField sys t (w t)).2.2.2.1) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      dsimp only [rawMSACField]
      cases augParamMask i j
      · simpa using continuous_const
      · simp only [↓reduceIte]
        have hb := (PiLp.continuous_apply 2 _ i).comp
          ((matCLM (sys.B_pᵀ * sys.P)).continuous.comp he_u)
        exact (continuous_const.mul hb).mul ((PiLp.continuous_apply 2 _ j).comp hphi)
  have hdΘ : Continuous (fun t ↦ (rawMSACField sys t (w t)).2.2.2.2) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      dsimp only [rawMSACField]
      cases augParamMask i j
      · simpa using continuous_const
      · simp only [↓reduceIte, hotNormFactor_def]
        have hN := (continuous_const (y := (1 : ℝ))).add
          ((continuous_const (y := sys.μ)).mul (hphi.norm.pow 2))
        have hdiff := ((continuous_apply j).comp ((continuous_apply i).comp hΘ)).sub
          ((continuous_apply j).comp ((continuous_apply i).comp hΞ))
        exact ((continuous_const (y := -sys.β)).mul hN).mul hdiff
  exact hdx_p.prodMk (hdx_m.prodMk (hde_Δ.prodMk (hdΞ.prodMk hdΘ)))

private theorem continuous_clampedMSACField_comp {n_x n_u : ℕ} (sys : MSACSys n_x n_u)
    {R : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ sys.u_max) (hr : Continuous sys.r_ext)
    {z : ℝ → MSACState n_x n_u} (hz : Continuous z) :
    Continuous (fun t ↦ clampedMSACFieldSys sys R t (z t)) := by
  have hclamp : Continuous (fun t ↦ clampState R (z t)) :=
    Metric.continuous_iff.mpr fun t ε hε ↦ by
      obtain ⟨δ, hδ, hzδ⟩ := Metric.continuous_iff.mp hz t ε hε
      exact ⟨δ, hδ, fun s hs ↦ by
        rw [dist_eq_norm]
        exact (norm_clampState_sub_le hR (z s)
          (z t)).trans_lt (by simpa [dist_eq_norm] using hzδ s hs)⟩
  exact continuous_rawMSACField_comp sys hu hr hclamp

private noncomputable def msacLipConst {n_x n_u : ℕ} (sys : MSACSys n_x n_u) (R : ℝ) : ℝ :=
  let Lu := (n_u : ℝ) * (n_x : ℝ) * R + (n_u : ℝ) * (n_x : ℝ) * R +
    (n_u : ℝ) * (n_u : ℝ) * sys.r_max
  let Bu := (n_u : ℝ) * (n_x : ℝ) * R * R + (n_u : ℝ) * (n_u : ℝ) * R * sys.r_max
  let Bdu := sys.u_max + Bu; let Ldu := 2 * Lu
  let Bphi := R + sys.r_max + Bdu; let Lphi := 1 + Ldu
  let Lxp := ‖matCLM sys.A_p‖ + ‖matCLM (effInputMatrix sys.B_p sys.lam)‖ * Lu
  let Lxm := ‖matCLM sys.A_m‖
  let Led := ‖matCLM sys.A_m‖ + ‖matCLM sys.B_p‖ * (Bdu + R * Ldu)
  let Lxi := |sys.γ| * (‖matCLM (sys.B_pᵀ * sys.P)‖ * 3 * Bphi +
    ‖matCLM (sys.B_pᵀ * sys.P)‖ * (3 * R) * Lphi)
  let Lth := |sys.β| * (|sys.μ| * (2 * Bphi) * Lphi * (2 * R) + (1 + |sys.μ| * Bphi ^ 2) * 2)
  max Lxp (max Lxm (max Led (max Lxi Lth)))

private theorem msacLipConst_nonneg {n_x n_u : ℕ} (sys : MSACSys n_x n_u) (R : ℝ) :
    0 ≤ msacLipConst sys R := by
  dsimp only [msacLipConst]; exact le_max_of_le_right (le_max_of_le_left (norm_nonneg _))

private theorem norm_msacControl_le {n_x n_u : ℕ} {R r_max : ℝ} (hR : 0 ≤ R)
    {Θ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ} {x_p : EuclideanSpace ℝ (Fin n_x)}
    {rt : EuclideanSpace ℝ (Fin n_u)} (hΘ : ‖Θ‖ ≤ R) (hx : ‖x_p‖ ≤ R) (hrt : ‖rt‖ ≤ r_max) :
    ‖msacControl (extractKx Θ) (extractKr Θ) x_p rt‖ ≤
      (n_u : ℝ) * (n_x : ℝ) * R * R + (n_u : ℝ) * (n_u : ℝ) * R * r_max := by
  have hKx := norm_matCLM_le_mul_of_entry_le (extractKx Θ) hR fun i ix ↦
    (entry_abs_le_pi_norm Θ i (augColKx ix)).trans hΘ
  have hKr := norm_matCLM_le_mul_of_entry_le (extractKr Θ) hR fun i ir ↦
    (entry_abs_le_pi_norm Θ i (augColKr ir)).trans hΘ
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_toEuclideanLin_le (extractKx Θ) x_p).trans
      (mul_le_mul hKx hx (norm_nonneg _) (by positivity)))
    ((norm_toEuclideanLin_le (extractKr Θ) rt).trans
      (mul_le_mul hKr hrt (norm_nonneg _) (by positivity))))

private theorem norm_msacControl_sub_le {n_x n_u : ℕ} {R r_max d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    {Θ₁ Θ₂ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n_x)}
    {rt : EuclideanSpace ℝ (Fin n_u)} (hΘ₂ : ‖Θ₂‖ ≤ R) (hΘ_d : ‖Θ₁ - Θ₂‖ ≤ d) (hx₁ : ‖x₁‖ ≤ R)
    (hx_d : ‖x₁ - x₂‖ ≤ d) (hrt : ‖rt‖ ≤ r_max) :
    ‖msacControl (extractKx Θ₁) (extractKr Θ₁) x₁ rt -
      msacControl (extractKx Θ₂) (extractKr Θ₂) x₂ rt‖ ≤
      ((n_u : ℝ) * (n_x : ℝ) * R + (n_u : ℝ) * (n_x : ℝ) * R +
        (n_u : ℝ) * (n_u : ℝ) * r_max) * d := by
  have hKx₂ := norm_matCLM_le_mul_of_entry_le (extractKx Θ₂) hR fun i ix ↦
    (entry_abs_le_pi_norm Θ₂ i (augColKx ix)).trans hΘ₂
  have hKx_d := norm_matCLM_le_mul_of_entry_le (extractKx Θ₁ - extractKx Θ₂) hd fun i ix ↦
    (entry_abs_le_pi_norm (Θ₁ - Θ₂) i (augColKx ix)).trans hΘ_d
  have hKr_d := norm_matCLM_le_mul_of_entry_le (extractKr Θ₁ - extractKr Θ₂) hd fun i ir ↦
    (entry_abs_le_pi_norm (Θ₁ - Θ₂) i (augColKr ir)).trans hΘ_d
  rw [show msacControl (extractKx Θ₁) (extractKr Θ₁) x₁ rt -
      msacControl (extractKx Θ₂) (extractKr Θ₂) x₂ rt =
      (extractKx Θ₁ - extractKx Θ₂).toEuclideanLin x₁ + (extractKx Θ₂).toEuclideanLin (x₁ - x₂) +
        (extractKr Θ₁ - extractKr Θ₂).toEuclideanLin rt by
    simp only [msacControl_def, map_sub, LinearMap.sub_apply]; abel]
  have h1 := (norm_toEuclideanLin_le (extractKx Θ₁ - extractKx Θ₂) x₁).trans
    (mul_le_mul hKx_d hx₁ (norm_nonneg _) (by positivity))
  have h2 := (norm_toEuclideanLin_le (extractKx Θ₂) (x₁ - x₂)).trans
    (mul_le_mul hKx₂ hx_d (norm_nonneg _) (by positivity))
  have h3 := (norm_toEuclideanLin_le (extractKr Θ₁ - extractKr Θ₂) rt).trans
    (mul_le_mul hKr_d hrt (norm_nonneg _) (by positivity))
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)

private theorem norm_auxErrorRHS_sub_le {n_x n_u : ℕ} {R Bdu Ldu d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    (A_m : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    {l₁ l₂ : Fin n_u → ℝ} {e₁ e₂ : EuclideanSpace ℝ (Fin n_x)}
    {du₁ du₂ : EuclideanSpace ℝ (Fin n_u)} (hl₂ : ∀ i, |l₂ i| ≤ R)
    (hl_d : ∀ i, |l₁ i - l₂ i| ≤ d) (he_d : ‖e₁ - e₂‖ ≤ d) (hdu₁ : ‖du₁‖ ≤ Bdu)
    (hdu_d : ‖du₁ - du₂‖ ≤ Ldu * d) :
    ‖auxErrorRHS A_m B_p l₁ e₁ du₁ - auxErrorRHS A_m B_p l₂ e₂ du₂‖ ≤
      (‖matCLM A_m‖ + ‖matCLM B_p‖ * (Bdu + R * Ldu)) * d := by
  have hdiag : Matrix.diagonal l₁ - Matrix.diagonal l₂ = Matrix.diagonal (l₁ - l₂) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hmul : ∀ (l : Fin n_u → ℝ) (v : EuclideanSpace ℝ (Fin n_u)),
      (B_p * Matrix.diagonal l).toEuclideanLin v =
        B_p.toEuclideanLin ((Matrix.diagonal l).toEuclideanLin v) := fun l v ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [show auxErrorRHS A_m B_p l₁ e₁ du₁ - auxErrorRHS A_m B_p l₂ e₂ du₂ =
      A_m.toEuclideanLin (e₁ - e₂) + B_p.toEuclideanLin
        ((Matrix.diagonal (l₁ - l₂)).toEuclideanLin du₁ +
          (Matrix.diagonal l₂).toEuclideanLin (du₁ - du₂)) by
    simp only [auxErrorRHS_def, effInputMatrix_def, hmul, map_sub A_m.toEuclideanLin]
    have hsub : B_p.toEuclideanLin ((Matrix.diagonal l₁).toEuclideanLin du₁) -
        B_p.toEuclideanLin ((Matrix.diagonal l₂).toEuclideanLin du₂) =
        B_p.toEuclideanLin ((Matrix.diagonal (l₁ - l₂)).toEuclideanLin du₁ +
          (Matrix.diagonal l₂).toEuclideanLin (du₁ - du₂)) := by
      rw [← map_sub B_p.toEuclideanLin]; congr 1
      rw [← hdiag, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
        map_sub (Matrix.diagonal l₂).toEuclideanLin]; abel
    rw [← hsub]; abel]
  have h1 := (norm_toEuclideanLin_le A_m (e₁ -
    e₂)).trans (mul_le_mul_of_nonneg_left he_d (norm_nonneg _))
  have h2a := (norm_toEuclideanLin_le (Matrix.diagonal (l₁ - l₂)) du₁).trans
    (mul_le_mul (norm_matCLM_diagonal_le hd hl_d) hdu₁ (norm_nonneg _) hd)
  have h2b := (norm_toEuclideanLin_le (Matrix.diagonal l₂) (du₁ - du₂)).trans
    (mul_le_mul (norm_matCLM_diagonal_le hR hl₂) hdu_d (norm_nonneg _) hR)
  have h2 := (norm_toEuclideanLin_le B_p _).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h2a h2b)) (norm_nonneg _))
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private theorem norm_dXi_sub_le {n_x n_u : ℕ} {γ : ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {R Bphi Lphi d : ℝ} (hR : 0 ≤ R) (hBphi : 0 ≤ Bphi)
    (hLphi : 0 ≤ Lphi) (hd : 0 ≤ d) {eu₁ eu₂ : EuclideanSpace ℝ (Fin n_x)}
    {phi₁ phi₂ : EuclideanSpace ℝ (Fin (n_x + 2 * n_u))} (heu₂ : ‖eu₂‖ ≤ 3 * R)
    (heu_d : ‖eu₁ - eu₂‖ ≤ 3 * d) (hphi₁ : ‖phi₁‖ ≤ Bphi) (hphi_d : ‖phi₁ - phi₂‖ ≤ Lphi * d) :
    ‖(fun i j ↦ if augParamMask i j then -γ * ((B_pᵀ * P).toEuclideanLin eu₁ i) * phi₁ j else 0) -
      (fun i j ↦ if augParamMask i j then -γ * ((B_pᵀ * P).toEuclideanLin eu₂ i) * phi₂ j else 0)‖ ≤
      (|γ| * (‖matCLM (B_pᵀ * P)‖ * 3 * Bphi + ‖matCLM (B_pᵀ * P)‖ * (3 * R) * Lphi)) * d := by
  have hL_nn : 0 ≤ (|γ| * (‖matCLM (B_pᵀ * P)‖ * 3 * Bphi +
      ‖matCLM (B_pᵀ * P)‖ * (3 * R) * Lphi)) * d := by positivity
  refine (pi_norm_le_iff_of_nonneg hL_nn).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg hL_nn).mpr fun j ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  cases augParamMask i j
  · simp [hL_nn]
  · simp only [↓reduceIte]
    set bp₁ := (B_pᵀ * P).toEuclideanLin eu₁ i; set bp₂ := (B_pᵀ * P).toEuclideanLin eu₂ i
    have hbp_sub : |bp₁ - bp₂| ≤ ‖matCLM (B_pᵀ * P)‖ * (3 * d) := by
      rw [show bp₁ - bp₂ = ((B_pᵀ * P).toEuclideanLin (eu₁ - eu₂)) i by simp [bp₁, bp₂]]
      exact (PiLp.norm_apply_le _ i).trans ((norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_left heu_d (norm_nonneg _)))
    have hbp₂ : |bp₂| ≤ ‖matCLM (B_pᵀ * P)‖ * (3 * R) := (PiLp.norm_apply_le _ i).trans
      ((norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left heu₂ (norm_nonneg _)))
    have hphi₁_j : |phi₁ j| ≤ Bphi := (PiLp.norm_apply_le phi₁ j).trans hphi₁
    have hphi_j_sub : |phi₁ j - phi₂ j| ≤ Lphi * d := by
      change |(phi₁ - phi₂) j| ≤ Lphi * d; exact (PiLp.norm_apply_le (phi₁ - phi₂) j).trans hphi_d
    rw [show -γ * bp₁ * phi₁ j - -γ * bp₂ * phi₂ j =
        -γ * ((bp₁ - bp₂) * phi₁ j + bp₂ * (phi₁ j - phi₂ j)) by ring, abs_mul, abs_neg]
    have ht1 : |(bp₁ - bp₂) * phi₁ j| ≤ ‖matCLM (B_pᵀ * P)‖ * (3 * d) * Bphi := by
      rw [abs_mul]; exact mul_le_mul hbp_sub hphi₁_j (abs_nonneg _) (by positivity)
    have ht2 : |bp₂ * (phi₁ j - phi₂ j)| ≤ ‖matCLM (B_pᵀ * P)‖ * (3 * R) * (Lphi * d) := by
      rw [abs_mul]; exact mul_le_mul hbp₂ hphi_j_sub (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      (abs_nonneg _)).trans_eq (by ring)

private theorem norm_dTheta_sub_le {n_x n_u : ℕ} {β μ R Bphi Lphi d : ℝ} (hR : 0 ≤ R)
    (hBphi : 0 ≤ Bphi) (hLphi : 0 ≤ Lphi) (hd : 0 ≤ d)
    {phi₁ phi₂ : EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    {Ξ₁ Ξ₂ Θ₁ Θ₂ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ} (hphi₁ : ‖phi₁‖ ≤ Bphi)
    (hphi₂ : ‖phi₂‖ ≤ Bphi) (hphi_d : ‖phi₁ - phi₂‖ ≤ Lphi * d) (hΞ₁ : ‖Ξ₁‖ ≤ R) (hΘ₁ : ‖Θ₁‖ ≤ R)
    (hΞ_d : ‖Ξ₁ - Ξ₂‖ ≤ d) (hΘ_d : ‖Θ₁ - Θ₂‖ ≤ d) :
    ‖(fun i j ↦ if augParamMask i j then -β * hotNormFactor μ phi₁ * (Θ₁ i j - Ξ₁ i j) else 0) -
      (fun i j ↦ if augParamMask i j then -β * hotNormFactor μ phi₂ * (Θ₂ i j - Ξ₂ i j) else 0)‖ ≤
      (|β| * (|μ| * (2 * Bphi) * Lphi * (2 * R) + (1 + |μ| * Bphi ^ 2) * 2)) * d := by
  have hL_nn : 0 ≤ (|β| * (|μ| * (2 * Bphi) * Lphi * (2 * R) + (1 + |μ| * Bphi ^ 2) * 2)) * d := by
    positivity
  refine (pi_norm_le_iff_of_nonneg hL_nn).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg hL_nn).mpr fun j ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  cases augParamMask i j
  · simp [hL_nn]
  · simp only [↓reduceIte]
    set N₁ := hotNormFactor μ phi₁; set N₂ := hotNormFactor μ phi₂
    set δ₁ := Θ₁ i j - Ξ₁ i j; set δ₂ := Θ₂ i j - Ξ₂ i j
    have hN₂ : |N₂| ≤ 1 + |μ| * Bphi ^ 2 := by
      rw [show N₂ = 1 + μ * ‖phi₂‖ ^ 2 from hotNormFactor_def μ phi₂]
      refine (abs_add_le _ _).trans ?_; rw [abs_one, abs_mul, abs_pow, abs_norm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hphi₂ 2) (abs_nonneg _))
    have hN_sub : |N₁ - N₂| ≤ |μ| * (2 * Bphi) * (Lphi * d) := by
      rw [show N₁ - N₂ = μ * ((‖phi₁‖ + ‖phi₂‖) * (‖phi₁‖ - ‖phi₂‖)) by
        dsimp only [N₁, N₂]; rw [hotNormFactor_def, hotNormFactor_def]; ring,
        abs_mul, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (show ‖phi₁‖ + ‖phi₂‖ ≤ 2 * Bphi by linarith)
        ((abs_norm_sub_norm_le phi₁ phi₂).trans hphi_d) (abs_nonneg _) (by positivity))
        (abs_nonneg _)).trans_eq (by ring)
    have hδ₁ : |δ₁| ≤ 2 * R := by
      linarith [(abs_sub _ _).trans (add_le_add
        ((entry_abs_le_pi_norm Θ₁ i j).trans hΘ₁) ((entry_abs_le_pi_norm Ξ₁ i j).trans hΞ₁))]
    have hδ_sub : |δ₁ - δ₂| ≤ 2 * d := by
      rw [show δ₁ - δ₂ = (Θ₁ - Θ₂) i j - (Ξ₁ - Ξ₂) i j by
        dsimp only [δ₁, δ₂]; simp only [Pi.sub_apply]; ring]
      linarith [(abs_sub _ _).trans (add_le_add
        ((entry_abs_le_pi_norm (Θ₁ - Θ₂) i j).trans hΘ_d)
        ((entry_abs_le_pi_norm (Ξ₁ - Ξ₂) i j).trans hΞ_d))]
    rw [show -β * N₁ * δ₁ - -β * N₂ * δ₂ = -β * ((N₁ - N₂) * δ₁ + N₂ * (δ₁ - δ₂)) by ring,
      abs_mul, abs_neg]
    have ht1 : |(N₁ - N₂) * δ₁| ≤ |μ| * (2 * Bphi) * (Lphi * d) * (2 * R) := by
      rw [abs_mul]; exact mul_le_mul hN_sub hδ₁ (abs_nonneg _) (by positivity)
    have ht2 : |N₂ * (δ₁ - δ₂)| ≤ (1 + |μ| * Bphi ^ 2) * (2 * d) := by
      rw [abs_mul]; exact mul_le_mul hN₂ hδ_sub (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      (abs_nonneg _)).trans_eq (by ring)

private theorem norm_rawMSACField_sub_le {n_x n_u : ℕ} (sys : MSACSys n_x n_u) {R : ℝ}
    (hR : 0 ≤ R) (hu : 0 ≤ sys.u_max) (hr_bound : ∀ t, ‖sys.r_ext t‖ ≤ sys.r_max) (t : ℝ)
    {z₁ z₂ : MSACState n_x n_u} (hz₁ : ‖z₁‖ ≤ R) (hz₂ : ‖z₂‖ ≤ R) :
    ‖rawMSACField sys t z₁ - rawMSACField sys t z₂‖ ≤ msacLipConst sys R * ‖z₁ - z₂‖ := by
  set d := ‖z₁ - z₂‖; have hd_nn : 0 ≤ d := norm_nonneg _
  have hrmax : 0 ≤ sys.r_max := (norm_nonneg (sys.r_ext t)).trans (hr_bound t)
  obtain ⟨hx₁, hxm₁, hed₁, hxi₁, hth₁⟩ := state_comp_bounds z₁ hz₁
  obtain ⟨hx₂, hxm₂, hed₂, hxi₂, hth₂⟩ := state_comp_bounds z₂ hz₂
  obtain ⟨hdx, hdxm, hded, hdxi, hdth⟩ := state_comp_bounds (z₁ - z₂) le_rfl
  change ‖z₁.1 - z₂.1‖ ≤ d at hdx; change ‖z₁.2.1 - z₂.2.1‖ ≤ d at hdxm
  change ‖z₁.2.2.1 - z₂.2.2.1‖ ≤ d at hded
  change ‖z₁.2.2.2.1 - z₂.2.2.2.1‖ ≤ d at hdxi; change ‖z₁.2.2.2.2 - z₂.2.2.2.2‖ ≤ d at hdth
  let rt := sys.r_ext t; have hrt : ‖rt‖ ≤ sys.r_max := hr_bound t
  let u₁ := msacControl (extractKx z₁.2.2.2.2) (extractKr z₁.2.2.2.2) z₁.1 rt
  let u₂ := msacControl (extractKx z₂.2.2.2.2) (extractKr z₂.2.2.2.2) z₂.1 rt
  let du₁ := satDiscrepancy sys.u_max u₁; let du₂ := satDiscrepancy sys.u_max u₂
  let eu₁ := (z₁.1 - z₁.2.1) - z₁.2.2.1; let eu₂ := (z₂.1 - z₂.2.1) - z₂.2.2.1
  let phi₁ := augRegressor z₁.1 rt du₁; let phi₂ := augRegressor z₂.1 rt du₂
  let Lu := (n_u : ℝ) * (n_x : ℝ) * R + (n_u : ℝ) * (n_x : ℝ) * R +
    (n_u : ℝ) * (n_u : ℝ) * sys.r_max
  let Bu := (n_u : ℝ) * (n_x : ℝ) * R * R + (n_u : ℝ) * (n_u : ℝ) * R * sys.r_max
  let Bdu := sys.u_max + Bu; let Ldu := 2 * Lu
  let Bphi := R + sys.r_max + Bdu; let Lphi := 1 + Ldu
  have hBphi_nn : 0 ≤ Bphi := by dsimp only [Bphi, Bdu, Bu]; positivity
  have hLphi_nn : 0 ≤ Lphi := by dsimp only [Lphi, Ldu, Lu]; positivity
  have hu_sub : ‖u₁ - u₂‖ ≤ Lu * d := norm_msacControl_sub_le hR hd_nn hth₂ hdth hx₁ hdx hrt
  have hdu₁_norm : ‖du₁‖ ≤ Bdu :=
    (norm_sub_le _ _).trans
      (add_le_add (norm_ballSat_le hu u₁) (norm_msacControl_le hR hth₁ hx₁ hrt))
  have hdu₂_norm : ‖du₂‖ ≤ Bdu :=
    (norm_sub_le _ _).trans
      (add_le_add (norm_ballSat_le hu u₂) (norm_msacControl_le hR hth₂ hx₂ hrt))
  have hdu_sub : ‖du₁ - du₂‖ ≤ Ldu * d := by
    rw [show du₁ - du₂ = (ballSat sys.u_max u₁ - ballSat sys.u_max u₂) - (u₁ - u₂) by
      simp only [du₁, du₂, satDiscrepancy_def]; abel]
    have htri := (norm_sub_le _ _).trans
      (add_le_add (norm_ballSat_sub_ballSat_le hu u₁ u₂) (le_refl ‖u₁ - u₂‖))
    linarith [hu_sub, show Ldu * d = 2 * (Lu * d) by dsimp only [Ldu]; ring]
  have heu₂_norm : ‖eu₂‖ ≤ 3 * R := by
    linarith [(norm_sub_le (z₂.1 -
      z₂.2.1) z₂.2.2.1).trans (add_le_add (norm_sub_le _ _) (le_refl ‖z₂.2.2.1‖))]
  have heu_sub : ‖eu₁ - eu₂‖ ≤ 3 * d := by
    rw [show eu₁ - eu₂ = ((z₁.1 - z₂.1) - (z₁.2.1 - z₂.2.1)) - (z₁.2.2.1 - z₂.2.2.1) by
      dsimp only [eu₁, eu₂]; abel]
    linarith [(norm_sub_le ((z₁.1 - z₂.1) - (z₁.2.1 - z₂.2.1)) (z₁.2.2.1 - z₂.2.2.1)).trans
      (add_le_add (norm_sub_le _ _) (le_refl ‖z₁.2.2.1 - z₂.2.2.1‖))]
  have hphi₁_norm : ‖phi₁‖ ≤ Bphi :=
    (norm_augRegressor_le z₁.1 rt du₁).trans (add_le_add (add_le_add hx₁ hrt) hdu₁_norm)
  have hphi₂_norm : ‖phi₂‖ ≤ Bphi :=
    (norm_augRegressor_le z₂.1 rt du₂).trans (add_le_add (add_le_add hx₂ hrt) hdu₂_norm)
  have hphi_sub : ‖phi₁ - phi₂‖ ≤ Lphi * d := by
    rw [show phi₁ - phi₂ = augRegressor (z₁.1 - z₂.1) 0 (du₁ - du₂) by
      simpa using augRegressor_sub z₁.1 z₂.1 rt rt du₁ du₂]
    have h0 : ‖z₁.1 - z₂.1‖ + ‖(0 : EuclideanSpace ℝ (Fin n_u))‖ + ‖du₁ - du₂‖ ≤ Lphi * d := by
      rw [norm_zero, add_zero]; exact (add_le_add hdx hdu_sub).trans_eq (by dsimp only [Lphi]; ring)
    exact (norm_augRegressor_le (z₁.1 - z₂.1) 0 (du₁ - du₂)).trans h0
  have hdx_p : ‖(rawMSACField sys t z₁).1 - (rawMSACField sys t z₂).1‖ ≤
      (‖matCLM sys.A_p‖ + ‖matCLM (effInputMatrix sys.B_p sys.lam)‖ * Lu) * d := by
    rw [show (rawMSACField sys t z₁).1 - (rawMSACField sys t z₂).1 =
      sys.A_p.toEuclideanLin (z₁.1 - z₂.1) +
        (effInputMatrix sys.B_p sys.lam).toEuclideanLin (ballSat sys.u_max u₁ -
          ballSat sys.u_max u₂) by
      simp only [rawMSACField, plantRHS_def, map_sub]; abel]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_toEuclideanLin_le sys.A_p _).trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg _)))
      ((norm_toEuclideanLin_le (effInputMatrix sys.B_p sys.lam) _).trans (mul_le_mul_of_nonneg_left
        ((norm_ballSat_sub_ballSat_le hu u₁ u₂).trans hu_sub) (norm_nonneg _))))).trans_eq (by ring)
  have hdx_m : ‖(rawMSACField sys t z₁).2.1 - (rawMSACField sys t z₂).2.1‖ ≤
    ‖matCLM sys.A_m‖ * d := by
    rw [show (rawMSACField sys t z₁).2.1 - (rawMSACField sys t z₂).2.1 =
      sys.A_m.toEuclideanLin (z₁.2.1 - z₂.2.1) by
      simp only [rawMSACField, refSystemRHS_def, map_sub]; abel]
    exact (norm_toEuclideanLin_le sys.A_m _).trans (mul_le_mul_of_nonneg_left hdxm (norm_nonneg _))
  have hde_Δ := norm_auxErrorRHS_sub_le hR hd_nn sys.A_m sys.B_p
    (fun i ↦ (entry_abs_le_pi_norm z₂.2.2.2.2 i (augColLam i)).trans hth₂)
    (fun i ↦ (entry_abs_le_pi_norm (z₁.2.2.2.2 - z₂.2.2.2.2) i (augColLam i)).trans hdth)
    hded hdu₁_norm hdu_sub
  have hdΞ := norm_dXi_sub_le (γ := sys.γ) (B_p := sys.B_p) (P := sys.P)
    hR hBphi_nn hLphi_nn hd_nn heu₂_norm heu_sub hphi₁_norm hphi_sub
  have hdΘ := norm_dTheta_sub_le (β := sys.β) (μ := sys.μ)
    hR hBphi_nn hLphi_nn hd_nn hphi₁_norm hphi₂_norm hphi_sub hxi₁ hth₁ hdxi hdth
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]; dsimp only [msacLipConst]
  exact max_le (hdx_p.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nn))
    (max_le (hdx_m.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hd_nn))
      (max_le (hde_Δ.trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hd_nn))
        (max_le (hdΞ.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hd_nn))
          (hdΘ.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hd_nn)))))

private theorem norm_clampedMSACField_sub_le {n_x n_u : ℕ} (sys : MSACSys n_x n_u) {R : ℝ}
    (hR : 0 ≤ R) (hu : 0 ≤ sys.u_max) (hr_bound : ∀ t, ‖sys.r_ext t‖ ≤ sys.r_max)
    (t : ℝ) (z₁ z₂ : MSACState n_x n_u) :
    ‖clampedMSACFieldSys sys R t z₁ - clampedMSACFieldSys sys R t z₂‖ ≤
      msacLipConst sys R * ‖z₁ - z₂‖ :=
  (norm_rawMSACField_sub_le sys hR hu hr_bound t (norm_clampState_le hR z₁)
    (norm_clampState_le hR z₂)).trans
    (mul_le_mul_of_nonneg_left (norm_clampState_sub_le hR z₁ z₂) (msacLipConst_nonneg sys R))

end PrivateHelpers

/-- Reconstruction of the masked augmented parameter matrix from `(extractKx, extractKr,
extractLam)` when off-diagonal entries of the `diag(λ)` block vanish. -/
theorem augParamEst_extract_eq {n_x n_u : ℕ}
    (Θ : Fin n_u → Fin (n_x + 2 * n_u) → ℝ)
    (hmask : ∀ i j, augParamMask i j = false → Θ i j = 0) :
    augParamEst (extractKx Θ) (extractKr Θ) (extractLam Θ) = Matrix.of Θ := by
  ext i j
  rcases eq_augCol_cases j with ⟨ix, rfl⟩ | ⟨ir, rfl⟩ | ⟨iu, rfl⟩
  · simp [extractKx]
  · simp [extractKr]
  · by_cases hi : i = iu
    · subst hi; simp [extractLam]
    · simp only [augParamEst_augColLam, Matrix.diagonal_apply_ne _ hi, Matrix.of_apply]
      exact (hmask i (augColLam iu) (by simp [augParamMask_augColLam, hi])).symm

/-- Globally Lipschitz clamped MSAC + High-Order Tuner vector field on `MSACState n_x n_u`. -/
noncomputable def clampedMSACField {n_x n_u : ℕ}
    (A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (lam : Fin n_u → ℝ) (u_max γ β μ : ℝ)
    (r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)) (R t : ℝ)
    (z : MSACState n_x n_u) : MSACState n_x n_u :=
  clampedMSACFieldSys
    { A_p := A_p, A_m := A_m, B_p := B_p, B_m := B_m, P := P, lam := lam,
      u_max := u_max, r_max := 0, γ := γ, β := β, μ := μ, r_ext := r_ext } R t z

/-- On the closed ball `‖z‖ ≤ R`, `clampedMSACField` equals the unclamped MSAC vector field. -/
theorem clampedMSACField_of_norm_le {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {u_max γ β μ : ℝ}
    {r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)} {R t : ℝ} {z : MSACState n_x n_u} (hz : ‖z‖ ≤ R) :
    clampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext R t z =
      let x_p := z.1; let x_m := z.2.1; let e_Δ := z.2.2.1
      let Ξ := z.2.2.2.1; let Θ := z.2.2.2.2; let rt := r_ext t
      let u_hat := msacControl (extractKx Θ) (extractKr Θ) x_p rt
      let du := satDiscrepancy u_max u_hat; let e_u := (x_p - x_m) - e_Δ
      let phi_a := augRegressor x_p rt du
      (plantRHS A_p B_p lam u_max x_p u_hat,
        refSystemRHS A_m B_m x_m rt,
        auxErrorRHS A_m B_p (extractLam Θ) e_Δ du,
        (fun i j ↦ if augParamMask i j then
          -γ * ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j else 0),
        (fun i j ↦ if augParamMask i j then
          -β * hotNormFactor μ phi_a * (Θ i j - Ξ i j) else 0)) := by
  rw [clampedMSACField, clampedMSACFieldSys, clampState_of_norm_le hz]; rfl

/-- Global existence of a continuously differentiable solution on `ℝ` for `clampedMSACField`. -/
theorem exists_global_clampedMSAC_sol {n_x n_u : ℕ}
    (A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (lam : Fin n_u → ℝ) (u_max γ β μ : ℝ)
    (r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)) {r_max R : ℝ}
    (hR : 0 ≤ R) (hu : 0 ≤ u_max) (hr_cont : Continuous r_ext)
    (hr_bound : ∀ t, ‖r_ext t‖ ≤ r_max) (t₀ : ℝ) (z₀ : MSACState n_x n_u) :
    ∃ z : ℝ → MSACState n_x n_u,
      Continuous z ∧ z t₀ = z₀ ∧
      ∀ t : ℝ, HasDerivAt z (clampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext R t (z t))
        t := by
  let sys : MSACSys n_x n_u :=
    { A_p := A_p, A_m := A_m, B_p := B_p, B_m := B_m, P := P, lam := lam,
      u_max := u_max, r_max := r_max, γ := γ, β := β, μ := μ, r_ext := r_ext }
  let L := msacLipConst sys R
  let f_fwd : ℝ → MSACState n_x n_u → MSACState n_x n_u :=
    fun s y ↦ clampedMSACFieldSys sys R (t₀ + s) y
  let f_bwd : ℝ → MSACState n_x n_u → MSACState n_x n_u :=
    fun s y ↦ -clampedMSACFieldSys sys R (t₀ - s) y
  have hcont_fwd : ∀ y, ContinuousOn (fun s ↦ f_fwd s y) (Ici 0) := fun y ↦
    ((continuous_clampedMSACField_comp sys hR hu hr_cont (continuous_const (y := y))).comp
      (continuous_const.add continuous_id)).continuousOn
  have hcont_bwd : ∀ y, ContinuousOn (fun s ↦ f_bwd s y) (Ici 0) := fun y ↦
    (((continuous_clampedMSACField_comp sys hR hu hr_cont (continuous_const (y := y))).comp
      (continuous_sub_left t₀)).neg).continuousOn
  have hlip_fwd : ∀ s ∈ Ici 0, ∀ y₁ y₂, ‖f_fwd s y₁ - f_fwd s y₂‖ ≤ L * ‖y₁ - y₂‖ :=
    fun s _ y₁ y₂ ↦ norm_clampedMSACField_sub_le sys hR hu hr_bound (t₀ + s) y₁ y₂
  have hlip_bwd : ∀ s ∈ Ici 0, ∀ y₁ y₂, ‖f_bwd s y₁ - f_bwd s y₂‖ ≤ L * ‖y₁ - y₂‖ :=
    fun s _ y₁ y₂ ↦ by
      dsimp only [f_bwd]
      rw [show -clampedMSACFieldSys sys R (t₀ - s) y₁ - -clampedMSACFieldSys sys R (t₀ - s) y₂ =
        -(clampedMSACFieldSys sys R (t₀ - s) y₁ - clampedMSACFieldSys sys R (t₀ - s) y₂) by abel,
        norm_neg]
      exact norm_clampedMSACField_sub_le sys hR hu hr_bound (t₀ - s) y₁ y₂
  obtain ⟨y_fwd, hy_fwd⟩ :=
    ODE.exists_isGlobalODESolutionIci continuousOn_const hcont_fwd hlip_fwd z₀
  obtain ⟨y_bwd, hy_bwd⟩ :=
    ODE.exists_isGlobalODESolutionIci continuousOn_const hcont_bwd hlip_bwd z₀
  let z : ℝ → MSACState n_x n_u := fun t ↦ if t₀ ≤ t then y_fwd (t - t₀) else y_bwd (t₀ - t)
  have hz_fwd_eq : EqOn z (fun t ↦ y_fwd (t - t₀)) (Ici t₀) := fun t ht ↦ ite_eq_left ht
  have hz_bwd_eq : EqOn z (fun t ↦ y_bwd (t₀ - t)) (Iic t₀) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [z, hy_fwd.apply_zero, hy_bwd.apply_zero]
    · exact ite_eq_right (not_le.mpr hlt)
  have hz_cont : Continuous z := continuousOn_univ.mp <| by
    rw [← Ici_union_Iic (a := t₀)]
    exact ((hy_fwd.continuousOn.comp (continuous_sub_right t₀).continuousOn
        fun t ht ↦ sub_nonneg.mpr ht).congr hz_fwd_eq).union_of_isClosed
      ((hy_bwd.continuousOn.comp (continuous_sub_left t₀).continuousOn
        fun t ht ↦ sub_nonneg.mpr ht).congr hz_bwd_eq) isClosed_Ici isClosed_Iic
  have hF_cont := continuous_clampedMSACField_comp sys hR hu hr_cont hz_cont
  have hf_fwd_cont : ContinuousOn (fun s ↦ f_fwd s (y_fwd s)) (Ici 0) :=
    (hF_cont.comp ((continuous_const (y := t₀)).add continuous_id)).continuousOn.congr
      fun s hs ↦ by
        dsimp only [f_fwd, Function.comp_apply, Pi.add_apply, id_eq]
        rw [hz_fwd_eq (mem_Ici.mpr (by linarith [mem_Ici.mp hs]))]
        dsimp only; rw [add_sub_cancel_left]
  have hf_bwd_cont : ContinuousOn (fun s ↦ f_bwd s (y_bwd s)) (Ici 0) :=
    ((hF_cont.comp (continuous_sub_left t₀)).neg).continuousOn.congr fun s hs ↦ by
      dsimp only [f_bwd, Pi.neg_apply, Function.comp_apply]
      rw [hz_bwd_eq (mem_Iic.mpr (by linarith [mem_Ici.mp hs]))]
      dsimp only; rw [sub_sub_cancel]
  have hz_int : ∀ t : ℝ, z t = z₀ + ∫ s in t₀..t, clampedMSACFieldSys sys R s (z s) := fun t ↦ by
    rcases le_total t₀ t with ht | ht
    · have hy := hy_fwd.eq_add_intervalIntegral hf_fwd_cont (sub_nonneg.mpr ht)
      rw [hz_fwd_eq ht]; dsimp only; rw [hy]; congr 1
      have hcongr : ∫ u in (0 : ℝ)..(t - t₀), f_fwd u (y_fwd u) =
          ∫ u in (0 : ℝ)..(t - t₀), clampedMSACFieldSys sys R (t₀ + u) (z (t₀ + u)) :=
        intervalIntegral.integral_congr fun u hu' ↦ by
          rw [uIcc_of_le (sub_nonneg.mpr ht)] at hu'
          dsimp only [f_fwd]
          rw [hz_fwd_eq (mem_Ici.mpr (by linarith [hu'.1]))]
          dsimp only; rw [add_sub_cancel_left]
      rw [hcongr,
        intervalIntegral.integral_comp_add_left (fun s ↦ clampedMSACFieldSys sys R s (z s)) t₀]
      simp [add_sub_cancel]
    · have hy := hy_bwd.eq_add_intervalIntegral hf_bwd_cont (sub_nonneg.mpr ht)
      rw [hz_bwd_eq ht]; dsimp only; rw [hy]; congr 1
      have hcongr : ∫ u in (0 : ℝ)..(t₀ - t), f_bwd u (y_bwd u) =
          ∫ u in (0 : ℝ)..(t₀ - t), -clampedMSACFieldSys sys R (t₀ - u) (z (t₀ - u)) :=
        intervalIntegral.integral_congr fun u hu' ↦ by
          rw [uIcc_of_le (sub_nonneg.mpr ht)] at hu'
          dsimp only [f_bwd]
          rw [hz_bwd_eq (mem_Iic.mpr (by linarith [hu'.1]))]
          dsimp only; rw [sub_sub_cancel]
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun s ↦ clampedMSACFieldSys sys R s (z s)) t₀]
      simp [intervalIntegral.integral_symm t t₀]
  refine ⟨z, hz_cont, by simp [z, hy_fwd.apply_zero], fun t ↦ ?_⟩
  have hd := (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable t₀ t)
    (hF_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hF_cont.continuousAt).const_add z₀
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hz_int s)

/-- Uniqueness of solutions to `clampedMSACField` on `[t₀, t₀ + T]`. -/
theorem clampedMSAC_sol_eqOn {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {u_max r_max γ β μ : ℝ}
    {r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)} {R t₀ T : ℝ}
    (hR : 0 ≤ R) (hu : 0 ≤ u_max) (hr_bound : ∀ t, ‖r_ext t‖ ≤ r_max)
    {z₁ z₂ : ℝ → MSACState n_x n_u} (hz₁_cont : ContinuousOn z₁ (Icc t₀ (t₀ + T)))
    (hz₂_cont : ContinuousOn z₂ (Icc t₀ (t₀ + T)))
    (hz₁_deriv : ∀ s ∈ Ico t₀ (t₀ + T),
      HasDerivAt z₁ (clampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext R s (z₁ s)) s)
    (hz₂_deriv : ∀ s ∈ Ico t₀ (t₀ + T),
      HasDerivAt z₂ (clampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext R s (z₂ s)) s)
    (h0 : z₁ t₀ = z₂ t₀) : EqOn z₁ z₂ (Icc t₀ (t₀ + T)) := by
  let sys : MSACSys n_x n_u :=
    { A_p := A_p, A_m := A_m, B_p := B_p, B_m := B_m, P := P, lam := lam,
      u_max := u_max, r_max := r_max, γ := γ, β := β, μ := μ, r_ext := r_ext }
  let K : ℝ≥0 := (msacLipConst sys R).toNNReal
  have hK_coe : (K : ℝ) = msacLipConst sys R := Real.coe_toNNReal _ (msacLipConst_nonneg sys R)
  have hLip : ∀ s ∈ Ico t₀ (t₀ + T), LipschitzOnWith K (clampedMSACFieldSys sys R s) univ :=
    fun s _ ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, hK_coe]
      exact norm_clampedMSACField_sub_le sys hR hu hr_bound s u v
  intro t ht
  have hdist := dist_le_of_trajectories_ODE_of_mem hLip hz₁_cont
    (fun s hs ↦ (hz₁_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ trivial)
    hz₂_cont (fun s hs ↦ (hz₂_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ trivial)
    (by rw [h0, dist_self]) t ht
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

/-- Invariance of zero off-diagonal entries of the `diag(λ)` block along `clampedMSACField`. -/
theorem clampedMSAC_sol_mask_false_zero {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {u_max γ β μ : ℝ}
    {r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)} {R t₀ : ℝ} {z : ℝ → MSACState n_x n_u}
    (hz_deriv : ∀ t : ℝ,
      HasDerivAt z (clampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext R t (z t)) t)
    (hmask0 : ∀ i j, augParamMask i j = false → (z t₀).2.2.2.1 i j = 0 ∧ (z t₀).2.2.2.2 i j = 0) :
    ∀ i j, augParamMask i j = false → ∀ s : ℝ, (z s).2.2.2.1 i j = 0 ∧ (z s).2.2.2.2 i j = 0 := by
  intro i j hmask s
  have hd_xi : ∀ t : ℝ, HasDerivAt (fun τ ↦ (z τ).2.2.2.1 i j) 0 t := fun t ↦ by
    have h1 := hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hz_deriv t))))) i) j
    simpa [clampedMSACField, clampedMSACFieldSys, rawMSACField, hmask] using h1
  have hd_th : ∀ t : ℝ, HasDerivAt (fun τ ↦ (z τ).2.2.2.2 i j) 0 t := fun t ↦ by
    have h1 := hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hz_deriv t))))) i) j
    simpa [clampedMSACField, clampedMSACFieldSys, rawMSACField, hmask] using h1
  exact ⟨(is_const_of_deriv_eq_zero (fun t ↦ (hd_xi t).differentiableAt)
      (fun t ↦ (hd_xi t).deriv) s t₀).trans (hmask0 i j hmask).1,
    (is_const_of_deriv_eq_zero (fun t ↦ (hd_th t).differentiableAt)
      (fun t ↦ (hd_th t).deriv) s t₀).trans (hmask0 i j hmask).2⟩

end Papers.arxiv_2303_06221
