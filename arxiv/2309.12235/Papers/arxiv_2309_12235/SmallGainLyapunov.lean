module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_12235.Algorithm
public import Papers.arxiv_2309_12235.SmallGainSeq

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Small-Gain Closure and Quadratic Lyapunov Descent for `DC-Grad`

Small-gain parameters, admissible step-size scaling existence (`exists_admissible_stepScale`),
coupled `(x̃, z̃)` small-gain $\ell_2$ partial-norm closure, quadratic Lyapunov descent, and
uniform $\ell_2$ partial-norm and objective boundedness.

## Main declarations

* `gammaLam`, `rhoXZ`, `rhoXD`, `smallGainLoop`, `muXD`, `muZD`, `lyapunovQuadCoeff`, and
  `IsAdmissibleStep`.
* `diagMean_pos_of_pos`, `diagMean_const_mul`, `exists_admissible_stepScale`.
* `dcGradIter_l2PartialNorm_consensus_bounds`, `dcGradIter_lyapunov_quadratic_bound`, and
  `dcGradIter_l2PartialNorm_bdd`.

## Source correspondence

* `sections/convergence_analysis.tex` (`arXiv:2309.12235v1`):
  setup for Theorem `\label{thm:agreement}` and small-gain / Lyapunov descent conditions.
* `sections/appendix.tex` (`arXiv:2309.12235v1`): Appendix B.

## Formalization Notes

* In `appendix.tex` of `arXiv:2309.12235v1`, bounding the trace
  inner product by its absolute value makes the quadratic Lyapunov coefficient positive and
  includes `‖g̃^{(k+1)}‖₂²` in `R^{(k)}`. Using the signed identity
  `rowMean (gradMatrix f x) = -rowMean z + b • rowMean z` for uniform `β k i = b ∈ [0, 1)`
  yields `lyapunovQuadCoeff < 0` for all sufficiently small step-size scales
  (`exists_admissible_stepScale`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_12235

/-! ### 1. Small-Gain Constants, Lyapunov Coefficient, and Step-Size Admissibility -/

section GainConstants

/-- Contraction $\ell_2$-gain `√2 / (1 - lam)` for a scalar contraction rate `lam < 1`. -/
noncomputable def gammaLam (lam : ℝ) : ℝ := Real.sqrt 2 / (1 - lam)
/-- Definitional expansion of `gammaLam`. -/
theorem gammaLam_def (lam : ℝ) : gammaLam lam = Real.sqrt 2 / (1 - lam) := rfl
/-- Nonnegativity of `gammaLam lam` for `lam < 1`. -/
theorem gammaLam_nonneg {lam : ℝ} (hlam1 : lam < 1) : 0 ≤ gammaLam lam := by
  rw [gammaLam_def]; exact div_nonneg (Real.sqrt_nonneg 2) (sub_pos.mpr hlam1).le

/-- Small-gain coupling coefficient `ρ_{xz} = gammaLam lam * lam * α_max * (1 + r_α)`. -/
noncomputable def rhoXZ (lam α_max r_α : ℝ) : ℝ := gammaLam lam * lam * α_max * (1 + r_α)
/-- Definitional expansion of `rhoXZ`. -/
theorem rhoXZ_def (lam α_max r_α : ℝ) :
    rhoXZ lam α_max r_α = gammaLam lam * lam * α_max * (1 + r_α) := rfl

/-- Small-gain coupling coefficient `ρ_{xd} = gammaLam lam * lam * r_α`. -/
noncomputable def rhoXD (lam r_α : ℝ) : ℝ := gammaLam lam * lam * r_α
/-- Definitional expansion of `rhoXD`. -/
theorem rhoXD_def (lam r_α : ℝ) : rhoXD lam r_α = gammaLam lam * lam * r_α := rfl

/-- Loop gain `2 * rhoXZ * gammaLam lam * lam * gammaLam b * L` of the `(x̃, z̃)` small-gain
system. -/
noncomputable def smallGainLoop (lam L b α_max r_α : ℝ) : ℝ :=
  2 * rhoXZ lam α_max r_α * gammaLam lam * lam * gammaLam b * L
/-- Definitional expansion of `smallGainLoop`. -/
theorem smallGainLoop_def (lam L b α_max r_α : ℝ) :
    smallGainLoop lam L b α_max r_α =
      2 * rhoXZ lam α_max r_α * gammaLam lam * lam * gammaLam b * L := rfl

/-- Closed-loop $\ell_2$ gain `μ_{xd}` from `rowMean (diag α * z)` into `consensusViolation x`. -/
noncomputable def muXD (lam L b α_max r_α : ℝ) : ℝ :=
  (rhoXZ lam α_max r_α * gammaLam lam * lam * gammaLam b * L + rhoXD lam r_α) /
    (1 - smallGainLoop lam L b α_max r_α)
/-- Definitional expansion of `muXD`. -/
theorem muXD_def (lam L b α_max r_α : ℝ) :
    muXD lam L b α_max r_α =
      (rhoXZ lam α_max r_α * gammaLam lam * lam * gammaLam b * L + rhoXD lam r_α) /
        (1 - smallGainLoop lam L b α_max r_α) := rfl
/-- Nonnegativity of `muXD` when `smallGainLoop < 1`. -/
theorem muXD_nonneg {lam L b α_max r_α : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hL : 0 ≤ L) (hb1 : b < 1) (hα_max : 0 ≤ α_max) (hr_α : 0 ≤ r_α)
    (hsg : smallGainLoop lam L b α_max r_α < 1) : 0 ≤ muXD lam L b α_max r_α := by
  rw [muXD_def, rhoXZ_def, rhoXD_def]
  have := gammaLam_nonneg hlam1; have := gammaLam_nonneg hb1
  have : 0 < 1 - smallGainLoop lam L b α_max r_α := sub_pos.mpr hsg; positivity

/-- Closed-loop $\ell_2$ gain `μ_{zd}` from `rowMean (diag α * z)` into `consensusViolation z`. -/
noncomputable def muZD (lam L b α_max r_α : ℝ) : ℝ :=
  gammaLam lam * lam * gammaLam b * L * (2 * muXD lam L b α_max r_α + 1)
/-- Definitional expansion of `muZD`. -/
theorem muZD_def (lam L b α_max r_α : ℝ) :
    muZD lam L b α_max r_α =
      gammaLam lam * lam * gammaLam b * L * (2 * muXD lam L b α_max r_α + 1) := rfl
/-- Nonnegativity of `muZD` when `smallGainLoop < 1`. -/
theorem muZD_nonneg {lam L b α_max r_α : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hL : 0 ≤ L) (hb1 : b < 1) (hα_max : 0 ≤ α_max) (hr_α : 0 ≤ r_α)
    (hsg : smallGainLoop lam L b α_max r_α < 1) : 0 ≤ muZD lam L b α_max r_α := by
  rw [muZD_def]; have := gammaLam_nonneg hlam1; have := gammaLam_nonneg hb1
  have := muXD_nonneg hlam0 hlam1 hL hb1 hα_max hr_α hsg; positivity

/-- Quadratic Lyapunov coefficient `a₁` multiplying `(l2PartialNorm ‖rowMean (diag α * z)‖ t) ^ 2`
in the telescoped smoothness descent inequality. -/
noncomputable def lyapunovQuadCoeff (lam L b α_bar_min α_bar_max α_max : ℝ) : ℝ :=
  -1 / α_bar_max + b / α_bar_min + L / 2 +
    (1 + b) * (α_max / α_bar_min) * muZD lam L b α_max (α_max / α_bar_min) +
    L * muXD lam L b α_max (α_max / α_bar_min)
/-- Definitional expansion of `lyapunovQuadCoeff`. -/
theorem lyapunovQuadCoeff_def (lam L b α_bar_min α_bar_max α_max : ℝ) :
    lyapunovQuadCoeff lam L b α_bar_min α_bar_max α_max =
      -1 / α_bar_max + b / α_bar_min + L / 2 +
        (1 + b) * (α_max / α_bar_min) * muZD lam L b α_max (α_max / α_bar_min) +
        L * muXD lam L b α_max (α_max / α_bar_min) := rfl

/-- Admissibility predicate bundling uniform momentum `β k i = b ∈ [0, 1)`, step-size bounds
`0 ≤ α k i ≤ α_max` and `0 < α_bar_min ≤ diagMean (α k) ≤ α_bar_max`, small-gain condition
`smallGainLoop < 1`, and negative Lyapunov coefficient `lyapunovQuadCoeff < 0`. -/
def IsAdmissibleStep {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (L : ℝ)
    (α β : ℕ → Fin N → ℝ) (b α_bar_min α_bar_max α_max : ℝ) : Prop :=
  0 ≤ b ∧ b < 1 ∧ (∀ k i, β k i = b) ∧ 0 < α_bar_min ∧ 0 ≤ α_max ∧
  (∀ k i, 0 ≤ α k i ∧ α k i ≤ α_max) ∧
  (∀ k, α_bar_min ≤ diagMean (α k)) ∧ (∀ k, diagMean (α k) ≤ α_bar_max) ∧
  smallGainLoop (Matrix.spectralNorm (W - avgMatrix N)) L b α_max (α_max / α_bar_min) < 1 ∧
  lyapunovQuadCoeff (Matrix.spectralNorm (W - avgMatrix N)) L b α_bar_min α_bar_max α_max < 0
/-- Definitional expansion of `IsAdmissibleStep`. -/
theorem isAdmissibleStep_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (L : ℝ)
    (α β : ℕ → Fin N → ℝ) (b α_bar_min α_bar_max α_max : ℝ) :
    IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max =
      (0 ≤ b ∧ b < 1 ∧ (∀ k i, β k i = b) ∧ 0 < α_bar_min ∧ 0 ≤ α_max ∧
      (∀ k i, 0 ≤ α k i ∧ α k i ≤ α_max) ∧
      (∀ k, α_bar_min ≤ diagMean (α k)) ∧ (∀ k, diagMean (α k) ≤ α_bar_max) ∧
      smallGainLoop (Matrix.spectralNorm (W - avgMatrix N)) L b α_max (α_max / α_bar_min) < 1 ∧
      lyapunovQuadCoeff (Matrix.spectralNorm (W - avgMatrix N)) L b α_bar_min α_bar_max α_max < 0)
      := rfl
@[simp, grind =] theorem isAdmissibleStep_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (L : ℝ)
    (α β : ℕ → Fin N → ℝ) (b α_bar_min α_bar_max α_max : ℝ) :
    IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max ↔
      0 ≤ b ∧ b < 1 ∧ (∀ k i, β k i = b) ∧ 0 < α_bar_min ∧ 0 ≤ α_max ∧
      (∀ k i, 0 ≤ α k i ∧ α k i ≤ α_max) ∧
      (∀ k, α_bar_min ≤ diagMean (α k)) ∧ (∀ k, diagMean (α k) ≤ α_bar_max) ∧
      smallGainLoop (Matrix.spectralNorm (W - avgMatrix N)) L b α_max (α_max / α_bar_min) < 1 ∧
      lyapunovQuadCoeff (Matrix.spectralNorm (W - avgMatrix N)) L b α_bar_min α_bar_max α_max < 0 :=
  Iff.rfl

/-- If every entry of `v : Fin N → ℝ` is strictly positive and `N ≠ 0`, then `0 < diagMean v`. -/
theorem diagMean_pos_of_pos {N : ℕ} [NeZero N] {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) :
    0 < diagMean v := by
  rw [diagMean_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty)
    (Nat.cast_pos.mpr (NeZero.pos N))

/-- Scaling a scalar vector by `c` scales `diagMean` by `c`. -/
theorem diagMean_const_mul {N : ℕ} (c : ℝ) (v : Fin N → ℝ) :
    diagMean (fun i ↦ c * v i) = c * diagMean v := by
  rw [diagMean_def, diagMean_def, ← Finset.mul_sum, mul_div_assoc]

/-- **Existence of admissible step-size scales**: for any spectral contraction `0 ≤ lam < 1`,
smoothness constant `0 < L`, uniform momentum `0 ≤ b < 1`, and arbitrary positive uncoordinated
step-size profile `α₀ : Fin N → ℝ` (`∀ i, 0 < α₀ i`), there exists `η₀ > 0` such that every
scaling `η ∈ (0, η₀)` simultaneously satisfies `smallGainLoop < 1` and `lyapunovQuadCoeff < 0`. -/
theorem exists_admissible_stepScale {N : ℕ} [NeZero N] {lam L b : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hL : 0 < L) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {α₀ : Fin N → ℝ} (hα₀ : ∀ i, 0 < α₀ i) :
    let M₀ := Finset.univ.sup' Finset.univ_nonempty α₀
    let m₀ := diagMean α₀
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
      smallGainLoop lam L b (η * M₀) (M₀ / m₀) < 1 ∧
        lyapunovQuadCoeff lam L b (η * m₀) (η * m₀) (η * M₀) < 0 := by
  dsimp only
  set M₀ := Finset.univ.sup' Finset.univ_nonempty α₀; set m₀ := diagMean α₀
  have hM₀ : 0 < M₀ := lt_of_lt_of_le (hα₀ ⟨0, NeZero.pos N⟩)
    (Finset.le_sup' α₀ (Finset.mem_univ ⟨0, NeZero.pos N⟩))
  have hm₀ : 0 < m₀ := diagMean_pos_of_pos hα₀
  set r₀ := M₀ / m₀; have hr₀ : 0 ≤ r₀ := div_nonneg hM₀.le hm₀.le
  have hgl := gammaLam_nonneg hlam1; have hgb := gammaLam_nonneg hb1
  set C_sg : ℝ := 2 * (gammaLam lam * lam * M₀ * (1 + r₀)) * gammaLam lam * lam * gammaLam b * L
  have hC_sg : 0 ≤ C_sg := by positivity
  set M_X : ℝ := 1 / 2 + 2 * rhoXD lam r₀
  have hM_X : 0 ≤ M_X := by dsimp only [M_X]; rw [rhoXD_def]; positivity
  set M_Z : ℝ := gammaLam lam * lam * gammaLam b * L * (2 * M_X + 1)
  have hM_Z : 0 ≤ M_Z := by positivity
  set K_lyap : ℝ := L / 2 + (1 + b) * r₀ * M_Z + L * M_X
  have hK_lyap : 0 < K_lyap := by
    have : 0 ≤ (1 + b) * r₀ * M_Z := by positivity
    have : 0 ≤ L * M_X := by positivity
    dsimp only [K_lyap]; linarith
  refine ⟨min ((2 * C_sg + 1)⁻¹) ((1 - b) / (m₀ * K_lyap)),
    lt_min (inv_pos.mpr (by linarith)) (div_pos (sub_pos.mpr hb1) (mul_pos hm₀ hK_lyap)),
    fun η hη0 hηlt ↦ ?_⟩
  have hη1 := lt_of_lt_of_le hηlt (min_le_left _ _)
  have hη2 := lt_of_lt_of_le hηlt (min_le_right _ _)
  have hsg_eq : smallGainLoop lam L b (η * M₀) r₀ = η * C_sg := by
    rw [smallGainLoop_def, rhoXZ_def]; dsimp only [C_sg]; ring
  have hsg_half : smallGainLoop lam L b (η * M₀) r₀ < 1 / 2 := by
    have hpos : 0 < 2 * C_sg + 1 := by linarith
    have hmul := (mul_lt_mul_of_pos_right hη1 hpos).trans_eq (inv_mul_cancel₀ hpos.ne')
    rw [hsg_eq]; nlinarith
  have hsg_lt : smallGainLoop lam L b (η * M₀) r₀ < 1 := by linarith
  have hmuX_le : muXD lam L b (η * M₀) r₀ ≤ M_X := by
    rw [muXD_def, show rhoXZ lam (η * M₀) r₀ * gammaLam lam * lam * gammaLam b * L +
        rhoXD lam r₀ = smallGainLoop lam L b (η * M₀) r₀ / 2 + rhoXD lam r₀ by
      rw [smallGainLoop_def]; ring, div_le_iff₀ (sub_pos.mpr hsg_lt)]
    have : M_X = 2 * (1 / 4 + rhoXD lam r₀) := by dsimp only [M_X]; ring
    have : 0 ≤ 1 / 4 + rhoXD lam r₀ := by rw [rhoXD_def]; positivity
    nlinarith
  have hmuZ_le : muZD lam L b (η * M₀) r₀ ≤ M_Z := by
    rw [muZD_def]; dsimp only [M_Z]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdesc : K_lyap < (1 - b) / (η * m₀) := by
    rw [lt_div_iff₀ (mul_pos hη0 hm₀)]
    linarith [(mul_lt_mul_of_pos_right hη2 (mul_pos hm₀ hK_lyap)).trans_eq
      (div_mul_cancel₀ _ (mul_pos hm₀ hK_lyap).ne')]
  refine ⟨hsg_lt, ?_⟩
  rw [lyapunovQuadCoeff_def, mul_div_mul_left M₀ m₀ hη0.ne',
    show -1 / (η * m₀) + b / (η * m₀) = -((1 - b) / (η * m₀)) by ring]
  have h1 := mul_le_mul_of_nonneg_left hmuZ_le (show 0 ≤ (1 + b) * r₀ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmuX_le hL.le
  dsimp only [K_lyap] at hdesc; linarith

end GainConstants

/-! ### 2. Small-Gain Closure and Quadratic Lyapunov Descent -/

section SmallGainAndLyapunov
variable {N n : ℕ}

/-- Trace inner product of any matrix `A` with `rowMean B` equals the trace inner product of
`rowMean A` with `rowMean B`. -/
theorem trace_transpose_mul_rowMean [NeZero N] (A B : Matrix (Fin N) (Fin n) ℝ) :
    (Aᵀ * rowMean B).trace = ((rowMean A)ᵀ * rowMean B).trace := by
  conv_lhs => rw [← rowMean_rowMean B, rowMean_def (rowMean B)]
  rw [← Matrix.mul_assoc, ← avgMatrix_transpose N, ← Matrix.transpose_mul, ← rowMean_def]

private lemma trace_transpose_mul_self (A : Matrix (Fin N) (Fin n) ℝ) :
    (Aᵀ * A).trace = ‖A‖ ^ 2 := by
  rw [trace_transpose_mul_eq_sum_inner, frobenius_norm_sq_eq_sum_rowVec_sq]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (rowVec A i)

/-- Left multiplication by a constant diagonal matrix equals scalar multiplication. -/
theorem diagonal_const_mul (c : ℝ) (B : Matrix (Fin N) (Fin n) ℝ) :
    Matrix.diagonal (fun _ : Fin N ↦ c) * B = c • B := by ext i j; simp [Matrix.diagonal_mul]

private lemma l2PartialNorm_s_diff_le [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hβ : ∀ k i, β k i = b) (t : ℕ) :
    let st := dcGradIter f W α β X₀
    let uX := fun k ↦ ‖consensusViolation (st k).x‖
    let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
    let uDs := fun k ↦ ‖(st (k + 1)).s - (st k).s‖
    l2PartialNorm uDs t ≤
      gammaLam b * L * (2 * l2PartialNorm uX (t + 1) + l2PartialNorm uD t) +
        uDs 0 * Real.sqrt (2 / (1 - b ^ 2)) := by
  dsimp only; set st := dcGradIter f W α β X₀
  set uX := fun k ↦ ‖consensusViolation (st k).x‖
  set uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
  set uDs := fun k ↦ ‖(st (k + 1)).s - (st k).s‖
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hgb := gammaLam_nonneg hb1
  have hrec : ∀ k, uDs (k + 1) ≤ b * uDs k + L * (uX (k + 2) + uX (k + 1) + uD (k + 1)) :=
    fun k ↦ dcGradIter_succ_s_sub_norm_le_of_uniform hW.2.1 hL.le
      (fun i ↦ (hsmooth i).2.2) α β X₀ k hb0 (hβ (k + 1)) (hβ k)
  cases t with
  | zero =>
    have h0 := l2PartialNorm_zero_le_contraction_const (ν := uDs) hb0 hb1 (norm_nonneg _)
    have hnn : 0 ≤ gammaLam b * L * (2 * l2PartialNorm uX 1 + l2PartialNorm uD 0) :=
      mul_nonneg (mul_nonneg hgb hL.le)
        (add_nonneg (mul_nonneg zero_le_two (l2PartialNorm_nonneg _ _)) (l2PartialNorm_nonneg _ _))
    linarith
  | succ m =>
    have hc := l2PartialNorm_le_of_contraction (ν := uDs) hb0 hb1
      (fun k ↦ norm_nonneg ((st (k + 1)).s - (st k).s)) hrec m
    have hω : l2PartialNorm (fun k ↦ L * (uX (k + 2) + uX (k + 1) + uD (k + 1))) m ≤
        L * (2 * l2PartialNorm uX (m + 2) + l2PartialNorm uD (m + 1)) := by
      rw [l2PartialNorm_const_mul_of_nonneg hL.le]; refine mul_le_mul_of_nonneg_left ?_ hL.le
      have htri1 := l2PartialNorm_add_le (fun k ↦ uX (k + 2) + uX (k + 1)) (fun k ↦ uD (k + 1)) m
      have htri2 := l2PartialNorm_add_le (fun k ↦ uX (k + 2)) (fun k ↦ uX (k + 1)) m
      have hs1 := (l2PartialNorm_shift_le (fun j ↦ uX (j + 1)) m).trans
        (l2PartialNorm_shift_le uX (m + 1))
      have hs2 := (l2PartialNorm_shift_le uX m).trans (l2PartialNorm_mono uX (Nat.le_succ (m + 1)))
      linarith [l2PartialNorm_shift_le uD m]
    rw [← gammaLam_def] at hc; linarith [mul_le_mul_of_nonneg_left hω hgb]

/-- **Coupled Small-Gain Closure for `DC-Grad`**: under a mixing matrix `W`, `L`-smooth local
objectives, and uniform momentum / bounded step-sizes with `smallGainLoop < 1`, the partial
$\ell_2$ norms of `x`- and `z`-consensus violations are bounded affinely by
`l2PartialNorm (fun k ↦ ‖rowMean (diag (α k) * (st k).z)‖) t` with gains `muXD` and `muZD`. -/
theorem dcGradIter_l2PartialNorm_consensus_bounds [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b α_bar_min α_max : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hβ : ∀ k i, β k i = b)
    (hα_bar_min : 0 < α_bar_min) (hα_max : 0 ≤ α_max)
    (hα_bd : ∀ k i, 0 ≤ α k i ∧ α k i ≤ α_max) (hα_mean_lo : ∀ k, α_bar_min ≤ diagMean (α k))
    (hsg : smallGainLoop (Matrix.spectralNorm (W - avgMatrix N)) L b α_max
      (α_max / α_bar_min) < 1) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let r_α := α_max / α_bar_min
    let st := dcGradIter f W α β X₀
    let uX := fun k ↦ ‖consensusViolation (st k).x‖
    let uZ := fun k ↦ ‖consensusViolation (st k).z‖
    let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
    ∃ cX ≥ 0, ∃ cZ ≥ 0, ∀ t : ℕ,
      l2PartialNorm uX (t + 1) ≤ muXD lam L b α_max r_α * l2PartialNorm uD t + cX ∧
      l2PartialNorm uZ (t + 1) ≤ muZD lam L b α_max r_α * l2PartialNorm uD t + cZ := by
  dsimp only
  have hlam0 := Matrix.spectralNorm_nonneg (W - avgMatrix N)
  have hlam1 := hW.2.2; have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hr_α : 0 ≤ α_max / α_bar_min := div_nonneg hα_max hα_bar_min.le
  have hgl := gammaLam_nonneg hlam1; have hgb := gammaLam_nonneg hb1
  let st := dcGradIter f W α β X₀; let uX := fun k ↦ ‖consensusViolation (st k).x‖
  let uZ := fun k ↦ ‖consensusViolation (st k).z‖
  let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
  let uDs := fun k ↦ ‖(st (k + 1)).s - (st k).s‖
  set lam := Matrix.spectralNorm (W - avgMatrix N); set r_α := α_max / α_bar_min
  set epsX := uX 0 * Real.sqrt (2 / (1 - lam ^ 2))
  set epsZ := uZ 0 * Real.sqrt (2 / (1 - lam ^ 2))
  set epsS := uDs 0 * Real.sqrt (2 / (1 - b ^ 2))
  have hepsX : 0 ≤ epsX := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hepsZ : 0 ≤ epsZ := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hepsS : 0 ≤ epsS := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  set ρ₁ := rhoXZ lam α_max r_α; set ρ₂ := rhoXD lam r_α
  set ρ₄ := gammaLam lam * lam * gammaLam b * L; set ρ₃ := 2 * ρ₄
  set c₂ := gammaLam lam * lam * epsS + epsZ
  have hρ₁ : 0 ≤ ρ₁ := by dsimp only [ρ₁]; rw [rhoXZ_def]; positivity
  have hρ₃ : 0 ≤ ρ₃ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hsg' : ρ₁ * ρ₃ < 1 := by
    rwa [show ρ₁ * ρ₃ = smallGainLoop lam L b α_max r_α by
      dsimp only [ρ₁, ρ₃, ρ₄]; rw [smallGainLoop_def]; ring]
  have hden : 0 < 1 - ρ₁ * ρ₃ := sub_pos.mpr hsg'
  set cX := (ρ₁ * c₂ + epsX) / (1 - ρ₁ * ρ₃); set cZ := 2 * ρ₄ * cX + c₂
  refine ⟨cX, div_nonneg (by positivity) hden.le, cZ, by positivity, fun t ↦ ?_⟩
  have hrecX : ∀ k, uX (k + 1) ≤
      lam * uX k + (lam * α_max * (1 + r_α) * uZ k + lam * r_α * uD k) := fun k ↦ by
    have h1 := consensusViolation_dcGradIter_succ_x_norm_le hW f α β X₀ k hα_max (hα_bd k)
      (lt_of_lt_of_le hα_bar_min (hα_mean_lo k))
      (div_le_div_of_nonneg_left hα_max hα_bar_min (hα_mean_lo k))
    dsimp only at h1; linarith
  have hX_step : l2PartialNorm uX (t + 1) ≤ ρ₁ * l2PartialNorm uZ (t + 1) +
      ρ₂ * l2PartialNorm uD t + epsX := by
    have hc := l2PartialNorm_le_of_contraction (ν := uX) hlam0 hlam1
      (fun k ↦ norm_nonneg (consensusViolation (st k).x)) hrecX t
    rw [← gammaLam_def] at hc
    have hω := l2PartialNorm_add_le
      (fun k ↦ lam * α_max * (1 + r_α) * uZ k) (fun k ↦ lam * r_α * uD k) t
    rw [l2PartialNorm_const_mul_of_nonneg (by positivity),
      l2PartialNorm_const_mul_of_nonneg (by positivity)] at hω
    have hmul := mul_le_mul_of_nonneg_left hω hgl
    have hmono' := mul_le_mul_of_nonneg_left (l2PartialNorm_mono uZ (Nat.le_succ t)) hρ₁
    linarith [show gammaLam lam * (lam * α_max * (1 + r_α) * l2PartialNorm uZ t +
        lam * r_α * l2PartialNorm uD t) = ρ₁ * l2PartialNorm uZ t + ρ₂ * l2PartialNorm uD t by
      dsimp only [ρ₁, ρ₂]; rw [rhoXZ_def, rhoXD_def]; ring]
  have hZ_step : l2PartialNorm uZ (t + 1) ≤ ρ₃ * l2PartialNorm uX (t + 1) +
      ρ₄ * l2PartialNorm uD t + c₂ := by
    have hrecZ : ∀ k, uZ (k + 1) ≤ lam * uZ k + lam * uDs k := fun k ↦
      consensusViolation_dcGradIter_succ_z_norm_le hW f α β X₀ k
    have hc := l2PartialNorm_le_of_contraction (ν := uZ) hlam0 hlam1
      (fun k ↦ norm_nonneg (consensusViolation (st k).z)) hrecZ t
    rw [← gammaLam_def, l2PartialNorm_const_mul_of_nonneg hlam0] at hc
    have hDs := l2PartialNorm_s_diff_le hW hsmooth α β X₀ hb0 hb1 hβ t
    dsimp only at hDs; have hmul := mul_le_mul_of_nonneg_left hDs (mul_nonneg hgl hlam0)
    linarith [show gammaLam lam * lam *
        (gammaLam b * L * (2 * l2PartialNorm uX (t + 1) + l2PartialNorm uD t) + epsS) + epsZ =
        ρ₃ * l2PartialNorm uX (t + 1) + ρ₄ * l2PartialNorm uD t + c₂ by
      dsimp only [ρ₃, ρ₄, c₂]; ring,
      show gammaLam lam * (lam * l2PartialNorm uDs t) =
        gammaLam lam * lam * l2PartialNorm uDs t by ring]
  have hsol := (smallGain_solve_two hρ₁ hρ₃ hsg' hX_step hZ_step).1
  rw [show (ρ₁ * ρ₄ + ρ₂) / (1 - ρ₁ * ρ₃) = muXD lam L b α_max r_α by
    rw [muXD_def, smallGainLoop_def]; dsimp only [ρ₁, ρ₂, ρ₃, ρ₄]; ring] at hsol
  refine ⟨hsol, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsol hρ₃
  linarith [show ρ₃ * (muXD lam L b α_max r_α * l2PartialNorm uD t + cX) +
      ρ₄ * l2PartialNorm uD t + c₂ = muZD lam L b α_max r_α * l2PartialNorm uD t + cZ by
    rw [muZD_def]; dsimp only [ρ₃, ρ₄, cZ]; ring]

private lemma trace_rowMean_z_mul_eq [NeZero N] {α_bar_min α_max : ℝ}
    (hα_bar_min : 0 < α_bar_min) (hα_max : 0 ≤ α_max) {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ α_max) (hmean_lo : α_bar_min ≤ diagMean v)
    (Z D : Matrix (Fin N) (Fin n) ℝ) :
    let Δ := rowMean (Matrix.diagonal v * Z)
    (diagMean v)⁻¹ ≤ 1 / α_bar_min ∧ 0 < diagMean v ∧
      ∃ E : Matrix (Fin N) (Fin n) ℝ, ‖E‖ ≤ α_max * ‖consensusViolation Z‖ ∧
        ((rowMean Z)ᵀ * D).trace = (diagMean v)⁻¹ * ((Δᵀ * D).trace - (Eᵀ * D).trace) := by
  set Δ := rowMean (Matrix.diagonal v * Z)
  set E := rowMean (diagViolation v * consensusViolation Z)
  have hmean := lt_of_lt_of_le hα_bar_min hmean_lo
  have hZ_eq : rowMean Z = (diagMean v)⁻¹ • (Δ - E) := by
    have hd : Δ = diagMean v • rowMean Z + E := by
      simpa only [Δ, E, diagMeanMatrix_mul] using rowMean_diagonal_mul_eq v Z
    rw [hd, add_sub_cancel_right, inv_smul_smul₀ hmean.ne']
  refine ⟨by rw [one_div]; exact inv_anti₀ hα_bar_min hmean_lo, hmean, E,
    (frobenius_norm_rowMean_le _).trans (frobenius_norm_diagViolation_mul_le hα_max hv _), ?_⟩
  rw [hZ_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

private lemma trace_rowMean_z_mul_delta_le [NeZero N]
    {α_bar_min α_bar_max α_max : ℝ} (hα_bar_min : 0 < α_bar_min)
    (hα_max : 0 ≤ α_max) {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ α_max)
    (hmean_lo : α_bar_min ≤ diagMean v) (hmean_hi : diagMean v ≤ α_bar_max)
    (Z : Matrix (Fin N) (Fin n) ℝ) :
    -((rowMean Z)ᵀ * rowMean (Matrix.diagonal v * Z)).trace ≤
      -(1 / α_bar_max) * ‖rowMean (Matrix.diagonal v * Z)‖ ^ 2 +
        (α_max / α_bar_min) * ‖consensusViolation Z‖ * ‖rowMean (Matrix.diagonal v * Z)‖ := by
  set Δ := rowMean (Matrix.diagonal v * Z)
  obtain ⟨hinv_hi, hmean, E, hE, htr⟩ :=
    trace_rowMean_z_mul_eq hα_bar_min hα_max hv hmean_lo Z Δ
  rw [htr, trace_transpose_mul_self, mul_sub, neg_sub, sub_eq_neg_add]
  have hcs : (Eᵀ * Δ).trace ≤ α_max * ‖consensusViolation Z‖ * ‖Δ‖ :=
    ((le_abs_self _).trans (abs_trace_transpose_mul_le E Δ)).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg Δ))
  have hinv_lo : 1 / α_bar_max ≤ (diagMean v)⁻¹ := by rw [one_div]; exact inv_anti₀ hmean hmean_hi
  have h1 : -((diagMean v)⁻¹ * ‖Δ‖ ^ 2) ≤ -(1 / α_bar_max) * ‖Δ‖ ^ 2 := by nlinarith [sq_nonneg ‖Δ‖]
  have hstep1 := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hmean.le)
  have hstep2 := mul_le_mul_of_nonneg_right hinv_hi
    (mul_nonneg (mul_nonneg hα_max (norm_nonneg (consensusViolation Z))) (norm_nonneg Δ))
  linarith [show 1 / α_bar_min * (α_max * ‖consensusViolation Z‖ * ‖Δ‖) =
    (α_max / α_bar_min) * ‖consensusViolation Z‖ * ‖Δ‖ by ring]

private lemma trace_rowMean_z_mul_other_le [NeZero N]
    {α_bar_min α_max : ℝ} (hα_bar_min : 0 < α_bar_min) (hα_max : 0 ≤ α_max)
    {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ α_max) (hmean_lo : α_bar_min ≤ diagMean v)
    (Z D : Matrix (Fin N) (Fin n) ℝ) :
    ((rowMean Z)ᵀ * D).trace ≤
      (1 / (2 * α_bar_min)) * (‖rowMean (Matrix.diagonal v * Z)‖ ^ 2 + ‖D‖ ^ 2) +
        (α_max / α_bar_min) * ‖consensusViolation Z‖ * ‖D‖ := by
  set Δ := rowMean (Matrix.diagonal v * Z)
  obtain ⟨hinv_hi, hmean, E, hE, htr⟩ := trace_rowMean_z_mul_eq hα_bar_min hα_max hv hmean_lo Z D
  rw [htr]
  have hcs1 : (Δᵀ * D).trace ≤ ‖Δ‖ * ‖D‖ := (le_abs_self _).trans (abs_trace_transpose_mul_le Δ D)
  have hcs2 : -(Eᵀ * D).trace ≤ α_max * ‖consensusViolation Z‖ * ‖D‖ :=
    ((neg_le_abs _).trans (abs_trace_transpose_mul_le E D)).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg D))
  have ham : ‖Δ‖ * ‖D‖ ≤ (‖Δ‖ ^ 2 + ‖D‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖Δ‖ - ‖D‖)]
  have hsum_le : (Δᵀ * D).trace - (Eᵀ * D).trace ≤
      (‖Δ‖ ^ 2 + ‖D‖ ^ 2) / 2 + α_max * ‖consensusViolation Z‖ * ‖D‖ := by linarith
  have hnn : 0 ≤ (‖Δ‖ ^ 2 + ‖D‖ ^ 2) / 2 + α_max * ‖consensusViolation Z‖ * ‖D‖ :=
    add_nonneg (div_nonneg (add_nonneg (sq_nonneg ‖Δ‖) (sq_nonneg ‖D‖)) zero_le_two)
      (mul_nonneg (mul_nonneg hα_max (norm_nonneg (consensusViolation Z))) (norm_nonneg D))
  have hstep1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hmean.le)
  have hstep2 := mul_le_mul_of_nonneg_right hinv_hi hnn
  linarith [show 1 / α_bar_min *
      ((‖Δ‖ ^ 2 + ‖D‖ ^ 2) / 2 + α_max * ‖consensusViolation Z‖ * ‖D‖) =
      (1 / (2 * α_bar_min)) * (‖Δ‖ ^ 2 + ‖D‖ ^ 2) +
        (α_max / α_bar_min) * ‖consensusViolation Z‖ * ‖D‖ by ring]

/-- Smoothness trace bound for `gradMatrix f (rowMean X) - gradMatrix f X`. -/
theorem trace_grad_diff_le {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (X Δ : Matrix (Fin N) (Fin n) ℝ) (hL : 0 ≤ L) :
    ((gradMatrix f (rowMean X) - gradMatrix f X)ᵀ * Δ).trace ≤
      L * ‖consensusViolation X‖ * ‖Δ‖ := by
  calc _ ≤ |((gradMatrix f (rowMean X) - gradMatrix f X)ᵀ * Δ).trace| := le_abs_self _
    _ ≤ ‖gradMatrix f (rowMean X) - gradMatrix f X‖ * ‖Δ‖ := abs_trace_transpose_mul_le _ _
    _ ≤ (L * ‖rowMean X - X‖) * ‖Δ‖ := mul_le_mul_of_nonneg_right
        (frobenius_norm_gradMatrix_sub_le hL (fun i ↦ (hsmooth i).2.2) _ _) (norm_nonneg _)
    _ = L * ‖consensusViolation X‖ * ‖Δ‖ := by
      rw [show rowMean X - X = -consensusViolation X by rw [consensusViolation_def]; abel, norm_neg]

private lemma one_step_aggObj_descent_zero [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {α_bar_min α_bar_max α_max : ℝ} (hα_bar_min : 0 < α_bar_min) (hα_max : 0 ≤ α_max)
    (hα0 : ∀ i, 0 ≤ α 0 i ∧ α 0 i ≤ α_max)
    (hmean_lo : α_bar_min ≤ diagMean (α 0)) (hmean_hi : diagMean (α 0) ≤ α_bar_max) :
    let st := dcGradIter f W α β X₀
    (N : ℝ) * (aggObj f (rowMean (st 1).x) - aggObj f (rowMean (st 0).x)) ≤
      (-1 / α_bar_max + L / 2) * ‖rowMean (Matrix.diagonal (α 0) * (st 0).z)‖ ^ 2 +
        (α_max / α_bar_min) * ‖consensusViolation (st 0).z‖ *
          ‖rowMean (Matrix.diagonal (α 0) * (st 0).z)‖ +
        L * ‖consensusViolation (st 0).x‖ * ‖rowMean (Matrix.diagonal (α 0) * (st 0).z)‖ := by
  dsimp only; set st := dcGradIter f W α β X₀; set Δ₀ := rowMean (Matrix.diagonal (α 0) * (st 0).z)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hstep := aggObj_le_add_trace_add_half_mul_sq hsmooth (rowMean (st 0).x) (rowMean (st 1).x)
  rw [show rowMean (st 1).x - rowMean (st 0).x = Δ₀ by
    change rowMean (dcGradIter f W α β X₀ (0 + 1)).x - rowMean (st 0).x = Δ₀
    rw [rowMean_dcGradIter_succ_x hW.2.1, add_sub_cancel_left]] at hstep
  have hmul : (N : ℝ) * (aggObj f (rowMean (st 1).x) - aggObj f (rowMean (st 0).x)) ≤
      ((gradMatrix f (rowMean (st 0).x))ᵀ * Δ₀).trace + (L / 2) * ‖Δ₀‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hstep) hN.le
    linarith [show (N : ℝ) * ((N : ℝ)⁻¹ * ((gradMatrix f (rowMean (st 0).x))ᵀ * Δ₀).trace +
        (N : ℝ)⁻¹ * (L / 2) * ‖Δ₀‖ ^ 2) =
        ((gradMatrix f (rowMean (st 0).x))ᵀ * Δ₀).trace + (L / 2) * ‖Δ₀‖ ^ 2 by
      field_simp [hN.ne']]
  have hsplit : ((gradMatrix f (rowMean (st 0).x))ᵀ * Δ₀).trace =
      -((rowMean (st 0).z)ᵀ * Δ₀).trace +
        ((gradMatrix f (rowMean (st 0).x) - gradMatrix f (st 0).x)ᵀ * Δ₀).trace := by
    conv_lhs => rw [show gradMatrix f (rowMean (st 0).x) =
      gradMatrix f (st 0).x + (gradMatrix f (rowMean (st 0).x) - gradMatrix f (st 0).x) by abel,
      Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    rw [trace_transpose_mul_rowMean (gradMatrix f (st 0).x) (Matrix.diagonal (α 0) * (st 0).z),
      show rowMean (st 0).z = -rowMean (gradMatrix f (st 0).x) by
        rw [show (st 0).z = -gradMatrix f (st 0).x from rfl, rowMean_neg],
      Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  have hlip := trace_grad_diff_le hsmooth (st 0).x Δ₀ hL.le
  have hz_bd := trace_rowMean_z_mul_delta_le hα_bar_min hα_max hα0 hmean_lo hmean_hi (st 0).z
  change -((rowMean (st 0).z)ᵀ * Δ₀).trace ≤
      -(1 / α_bar_max) * ‖Δ₀‖ ^ 2 + (α_max / α_bar_min) * ‖consensusViolation (st 0).z‖ * ‖Δ₀‖
    at hz_bd
  rw [show (-1 / α_bar_max + L / 2) * ‖Δ₀‖ ^ 2 = -(1 / α_bar_max) * ‖Δ₀‖ ^ 2 + L / 2 * ‖Δ₀‖ ^ 2 by
    ring]
  linarith

private lemma one_step_aggObj_descent_succ [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b α_bar_min α_bar_max α_max : ℝ} (hb0 : 0 ≤ b) (hβ : ∀ k i, β k i = b)
    (hα_bar_min : 0 < α_bar_min) (hα_max : 0 ≤ α_max)
    (hα_bd : ∀ k i, 0 ≤ α k i ∧ α k i ≤ α_max)
    (hmean_lo : ∀ k, α_bar_min ≤ diagMean (α k)) (hmean_hi : ∀ k, diagMean (α k) ≤ α_bar_max)
    (m : ℕ) :
    let st := dcGradIter f W α β X₀
    let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
    (N : ℝ) * (aggObj f (rowMean (st (m + 2)).x) - aggObj f (rowMean (st (m + 1)).x)) ≤
      (-1 / α_bar_max + L / 2) * (uD (m + 1)) ^ 2 +
        (b / (2 * α_bar_min)) * ((uD m) ^ 2 + (uD (m + 1)) ^ 2) +
        (α_max / α_bar_min) * ‖consensusViolation (st (m + 1)).z‖ * uD (m + 1) +
        b * (α_max / α_bar_min) * ‖consensusViolation (st m).z‖ * uD (m + 1) +
        L * ‖consensusViolation (st (m + 1)).x‖ * uD (m + 1) := by
  dsimp only; set st := dcGradIter f W α β X₀
  set Δ₁ := rowMean (Matrix.diagonal (α (m + 1)) * (st (m + 1)).z)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hstep := aggObj_le_add_trace_add_half_mul_sq hsmooth
    (rowMean (st (m + 1)).x) (rowMean (st (m + 2)).x)
  rw [show rowMean (st (m + 2)).x - rowMean (st (m + 1)).x = Δ₁ by
    change rowMean (dcGradIter f W α β X₀ (m + 1 + 1)).x - rowMean (st (m + 1)).x = Δ₁
    rw [rowMean_dcGradIter_succ_x hW.2.1, add_sub_cancel_left]] at hstep
  have hmul : (N : ℝ) * (aggObj f (rowMean (st (m + 2)).x) - aggObj f (rowMean (st (m + 1)).x)) ≤
      ((gradMatrix f (rowMean (st (m + 1)).x))ᵀ * Δ₁).trace + (L / 2) * ‖Δ₁‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hstep) hN.le
    linarith [show (N : ℝ) * ((N : ℝ)⁻¹ * ((gradMatrix f (rowMean (st (m + 1)).x))ᵀ * Δ₁).trace +
        (N : ℝ)⁻¹ * (L / 2) * ‖Δ₁‖ ^ 2) =
        ((gradMatrix f (rowMean (st (m + 1)).x))ᵀ * Δ₁).trace + (L / 2) * ‖Δ₁‖ ^ 2 by
      field_simp [hN.ne']]
  have hmean_g : rowMean (gradMatrix f (st (m + 1)).x) =
      -rowMean (st (m + 1)).z + b • rowMean (st m).z := by
    have hs := rowMean_dcGradIter_succ_s f W α β X₀ m; dsimp only at hs
    rw [show β m = fun _ ↦ b from funext (hβ m), diagonal_const_mul, rowMean_smul,
      ← rowMean_dcGradIter_z_eq_s hW.2.1, ← rowMean_dcGradIter_z_eq_s hW.2.1] at hs
    calc rowMean (gradMatrix f (st (m + 1)).x)
        = -rowMean (st (m + 1)).z + (rowMean (st (m + 1)).z +
            rowMean (gradMatrix f (st (m + 1)).x)) := by abel
      _ = -rowMean (st (m + 1)).z + b • rowMean (st m).z := by rw [hs]; abel
  have hsplit : ((gradMatrix f (rowMean (st (m + 1)).x))ᵀ * Δ₁).trace =
      -((rowMean (st (m + 1)).z)ᵀ * Δ₁).trace + b * ((rowMean (st m).z)ᵀ * Δ₁).trace +
        ((gradMatrix f (rowMean (st (m + 1)).x) - gradMatrix f (st (m + 1)).x)ᵀ * Δ₁).trace := by
    conv_lhs => rw [show gradMatrix f (rowMean (st (m + 1)).x) = gradMatrix f (st (m + 1)).x +
      (gradMatrix f (rowMean (st (m + 1)).x) - gradMatrix f (st (m + 1)).x) by abel,
      Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    rw [trace_transpose_mul_rowMean (gradMatrix f (st (m + 1)).x)
      (Matrix.diagonal (α (m + 1)) * (st (m + 1)).z), hmean_g, Matrix.transpose_add,
      Matrix.transpose_neg, Matrix.transpose_smul, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have hlip := trace_grad_diff_le hsmooth (st (m + 1)).x Δ₁ hL.le
  have hz1 := trace_rowMean_z_mul_delta_le hα_bar_min hα_max (hα_bd (m + 1))
    (hmean_lo (m + 1)) (hmean_hi (m + 1)) (st (m + 1)).z
  change -((rowMean (st (m + 1)).z)ᵀ * Δ₁).trace ≤
      -(1 / α_bar_max) * ‖Δ₁‖ ^ 2 +
        (α_max / α_bar_min) * ‖consensusViolation (st (m + 1)).z‖ * ‖Δ₁‖ at hz1
  have hz0 := trace_rowMean_z_mul_other_le hα_bar_min hα_max (hα_bd m) (hmean_lo m) (st m).z Δ₁
  change ((rowMean (st m).z)ᵀ * Δ₁).trace ≤
      (1 / (2 * α_bar_min)) * (‖rowMean (Matrix.diagonal (α m) * (st m).z)‖ ^ 2 + ‖Δ₁‖ ^ 2) +
        (α_max / α_bar_min) * ‖consensusViolation (st m).z‖ * ‖Δ₁‖ at hz0
  have hbmul := mul_le_mul_of_nonneg_left hz0 hb0
  rw [show b * (1 / (2 * α_bar_min) *
      (‖rowMean (Matrix.diagonal (α m) * (st m).z)‖ ^ 2 + ‖Δ₁‖ ^ 2) +
      α_max / α_bar_min * ‖consensusViolation (st m).z‖ * ‖Δ₁‖) =
    b / (2 * α_bar_min) * (‖rowMean (Matrix.diagonal (α m) * (st m).z)‖ ^ 2 + ‖Δ₁‖ ^ 2) +
      b * (α_max / α_bar_min) * ‖consensusViolation (st m).z‖ * ‖Δ₁‖ by ring] at hbmul
  rw [show (-1 / α_bar_max + L / 2) * ‖Δ₁‖ ^ 2 = -(1 / α_bar_max) * ‖Δ₁‖ ^ 2 + L / 2 * ‖Δ₁‖ ^ 2
    by ring]
  linarith

/-- **Quadratic Lyapunov Descent Bound**: under a mixing matrix `W`, `L`-smooth local objectives,
uniform momentum `b ∈ [0, 1)`, bounded uncoordinated step-sizes, and `smallGainLoop < 1`, there
exists `a₂ ≥ 0` (independent of `t`) such that for every `t : ℕ`,
`(N : ℝ) * (aggObj f (rowMean (st (t + 1)).x) - aggObj f (rowMean X₀))` is bounded by
`lyapunovQuadCoeff * (D t) ^ 2 + a₂ * D t`. -/
theorem dcGradIter_lyapunov_quadratic_bound [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b α_bar_min α_bar_max α_max : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hβ : ∀ k i, β k i = b)
    (hα_bar_min : 0 < α_bar_min) (hα_max : 0 ≤ α_max)
    (hα_bd : ∀ k i, 0 ≤ α k i ∧ α k i ≤ α_max)
    (hmean_lo : ∀ k, α_bar_min ≤ diagMean (α k)) (hmean_hi : ∀ k, diagMean (α k) ≤ α_bar_max)
    (hsg : smallGainLoop (Matrix.spectralNorm (W - avgMatrix N)) L b α_max
      (α_max / α_bar_min) < 1) :
    let lam := Matrix.spectralNorm (W - avgMatrix N)
    let st := dcGradIter f W α β X₀
    let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
    ∃ a₂ ≥ 0, ∀ t : ℕ,
      (N : ℝ) * (aggObj f (rowMean (st (t + 1)).x) - aggObj f (rowMean X₀)) ≤
        lyapunovQuadCoeff lam L b α_bar_min α_bar_max α_max * (l2PartialNorm uD t) ^ 2 +
          a₂ * l2PartialNorm uD t := by
  dsimp only; have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hr_α : 0 ≤ α_max / α_bar_min := div_nonneg hα_max hα_bar_min.le
  obtain ⟨cX, hcX, cZ, hcZ, hsg_bds⟩ := dcGradIter_l2PartialNorm_consensus_bounds hW hsmooth α β X₀
    hb0 hb1 hβ hα_bar_min hα_max hα_bd hmean_lo hsg
  let st := dcGradIter f W α β X₀; let uX := fun k ↦ ‖consensusViolation (st k).x‖
  let uZ := fun k ↦ ‖consensusViolation (st k).z‖
  let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
  let r_α := α_max / α_bar_min; let lam := Matrix.spectralNorm (W - avgMatrix N)
  refine ⟨(1 + b) * r_α * cZ + L * cX, by positivity, fun t ↦ ?_⟩
  have htel_step :
      (N : ℝ) * (aggObj f (rowMean (st (t + 1)).x) - aggObj f (rowMean X₀)) ≤
        (-1 / α_bar_max + b / α_bar_min + L / 2) * (l2PartialNorm uD t) ^ 2 +
          (1 + b) * r_α * l2PartialNorm uZ t * l2PartialNorm uD t +
          L * l2PartialNorm uX t * l2PartialNorm uD t := by
    have hsum_tel : ∑ k ∈ Finset.range (t + 1),
          (N : ℝ) * (aggObj f (rowMean (st (k + 1)).x) - aggObj f (rowMean (st k).x)) =
          (N : ℝ) * (aggObj f (rowMean (st (t + 1)).x) - aggObj f (rowMean X₀)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ aggObj f (rowMean (st k).x)) (t + 1)]; rfl
    have h0 := one_step_aggObj_descent_zero hW hsmooth α β X₀ hα_bar_min hα_max
      (hα_bd 0) (hmean_lo 0) (hmean_hi 0)
    dsimp only at h0
    cases t with
    | zero =>
      rw [l2PartialNorm_zero_of_nonneg (u := uD) (norm_nonneg _),
        l2PartialNorm_zero_of_nonneg (u := uZ) (norm_nonneg _),
        l2PartialNorm_zero_of_nonneg (u := uX) (norm_nonneg _)]
      have h1 : 0 ≤ (b / α_bar_min) * (uD 0) ^ 2 := by positivity
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hb0 hr_α)
        (norm_nonneg (consensusViolation (st 0).z)))
        (norm_nonneg (rowMean (Matrix.diagonal (α 0) * (st 0).z)))
      change (N : ℝ) * (aggObj f (rowMean (st 1).x) - aggObj f (rowMean (st 0).x)) ≤ _; linarith
    | succ K =>
      rw [Finset.sum_range_succ' _ (K + 1)] at hsum_tel
      have hsucc_sum : ∑ m ∈ Finset.range (K + 1),
            (N : ℝ) * (aggObj f (rowMean (st (m + 2)).x) - aggObj f (rowMean (st (m + 1)).x)) ≤
            (-1 / α_bar_max + L / 2) * ∑ m ∈ Finset.range (K + 1), (uD (m + 1)) ^ 2 +
            (b / (2 * α_bar_min)) * (∑ m ∈ Finset.range (K + 1), (uD m) ^ 2 +
              ∑ m ∈ Finset.range (K + 1), (uD (m + 1)) ^ 2) +
            r_α * ∑ m ∈ Finset.range (K + 1), uZ (m + 1) * uD (m + 1) +
            b * r_α * ∑ m ∈ Finset.range (K + 1), uZ m * uD (m + 1) +
            L * ∑ m ∈ Finset.range (K + 1), uX (m + 1) * uD (m + 1) := by
        have hpt := Finset.sum_le_sum fun m (_ : m ∈ Finset.range (K + 1)) ↦
          one_step_aggObj_descent_succ hW hsmooth α β X₀ hb0 hβ hα_bar_min hα_max
            hα_bd hmean_lo hmean_hi m
        dsimp only at hpt
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] using hpt
      have hD_full : ∑ m ∈ Finset.range (K + 1), (uD (m + 1)) ^ 2 + (uD 0) ^ 2 =
          (l2PartialNorm uD (K + 1)) ^ 2 := by
        rw [l2PartialNorm_sq, Finset.sum_range_succ' (fun k ↦ (uD k) ^ 2) (K + 1)]
      have hD_lag1 : ∑ m ∈ Finset.range (K + 1), (uD m) ^ 2 ≤ (l2PartialNorm uD (K + 1)) ^ 2 := by
        rw [← l2PartialNorm_sq uD K]
        exact pow_le_pow_left₀ (l2PartialNorm_nonneg _ _) (l2PartialNorm_mono uD (Nat.le_succ K)) 2
      have hD_lag2 : ∑ m ∈ Finset.range (K + 1), (uD (m + 1)) ^ 2 ≤
          (l2PartialNorm uD (K + 1)) ^ 2 := by linarith [sq_nonneg (uD 0)]
      have hZD_full : ∑ m ∈ Finset.range (K + 1), uZ (m + 1) * uD (m + 1) + uZ 0 * uD 0 ≤
          l2PartialNorm uZ (K + 1) * l2PartialNorm uD (K + 1) := by
        rw [← Finset.sum_range_succ' (fun k ↦ uZ k * uD k) (K + 1)]
        exact sum_mul_le_l2PartialNorm_mul uZ uD (K + 1)
      have hXD_full : ∑ m ∈ Finset.range (K + 1), uX (m + 1) * uD (m + 1) + uX 0 * uD 0 ≤
          l2PartialNorm uX (K + 1) * l2PartialNorm uD (K + 1) := by
        rw [← Finset.sum_range_succ' (fun k ↦ uX k * uD k) (K + 1)]
        exact sum_mul_le_l2PartialNorm_mul uX uD (K + 1)
      have hZD_lag := (sum_mul_le_l2PartialNorm_mul uZ (fun m ↦ uD (m + 1)) K).trans
        (mul_le_mul (l2PartialNorm_mono uZ (Nat.le_succ K)) (l2PartialNorm_shift_le uD K)
          (l2PartialNorm_nonneg _ _) (l2PartialNorm_nonneg _ _))
      have hcomb_b := mul_le_mul_of_nonneg_left (add_le_add hD_lag1 hD_lag2)
        (show 0 ≤ b / (2 * α_bar_min) by positivity)
      rw [show b / (2 * α_bar_min) *
          ((l2PartialNorm uD (K + 1)) ^ 2 + (l2PartialNorm uD (K + 1)) ^ 2) =
          (b / α_bar_min) * (l2PartialNorm uD (K + 1)) ^ 2 by ring] at hcomb_b
      have hcomb_r := mul_le_mul_of_nonneg_left hZD_full hr_α
      have hcomb_br := mul_le_mul_of_nonneg_left hZD_lag (mul_nonneg hb0 hr_α)
      have hcomb_L := mul_le_mul_of_nonneg_left hXD_full hL.le
      have hcomb_lead : (-1 / α_bar_max + L / 2) * ∑ m ∈ Finset.range (K + 1), (uD (m + 1)) ^ 2 +
          (-1 / α_bar_max + L / 2) * (uD 0) ^ 2 =
          (-1 / α_bar_max + L / 2) * (l2PartialNorm uD (K + 1)) ^ 2 := by rw [← mul_add, hD_full]
      linarith
  have hX_t := (l2PartialNorm_mono uX (Nat.le_succ t)).trans (hsg_bds t).1
  have hZ_t := (l2PartialNorm_mono uZ (Nat.le_succ t)).trans (hsg_bds t).2
  have hD_nn := l2PartialNorm_nonneg uD t
  have hmulZ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZ_t (show 0 ≤ (1 + b) * r_α by positivity)) hD_nn
  have hmulX := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_t hL.le) hD_nn
  rw [lyapunovQuadCoeff_def]; linarith

/-- **Uniform $\ell_2$ Partial-Norm and Objective Boundedness**: when `xStar` minimizes
`globalObj f` and `IsAdmissibleStep` holds, the partial $\ell_2$ norms of
`rowMean (diag α * z)`, `consensusViolation x`, `consensusViolation z`, and `s_{k+1} - s_k` are
all uniformly bounded, and `aggObj f (rowMean (st k).x)` is uniformly bounded above. -/
theorem dcGradIter_l2PartialNorm_bdd [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    (∃ M, ∀ t, l2PartialNorm (fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖) t ≤ M) ∧
    (∃ M, ∀ t, l2PartialNorm (fun k ↦ ‖consensusViolation (st k).x‖) t ≤ M) ∧
    (∃ M, ∀ t, l2PartialNorm (fun k ↦ ‖consensusViolation (st k).z‖) t ≤ M) ∧
    (∃ M, ∀ t, l2PartialNorm (fun k ↦ ‖(st (k + 1)).s - (st k).s‖) t ≤ M) ∧
    (∃ C, ∀ k, aggObj f (rowMean (st k).x) ≤ C) := by
  dsimp only
  rcases hadm with ⟨hb0, hb1, hβ, hα_bar_min, hα_max, hα_bd, hmean_lo, hmean_hi, hsg, hlyap⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hlam0 := Matrix.spectralNorm_nonneg (W - avgMatrix N)
  have hr_α : 0 ≤ α_max / α_bar_min := div_nonneg hα_max hα_bar_min.le
  obtain ⟨a₂, ha₂, hquad_obj⟩ := dcGradIter_lyapunov_quadratic_bound hW hsmooth α β X₀
    hb0 hb1 hβ hα_bar_min hα_max hα_bd hmean_lo hmean_hi hsg
  let st := dcGradIter f W α β X₀; let uX := fun k ↦ ‖consensusViolation (st k).x‖
  let uZ := fun k ↦ ‖consensusViolation (st k).z‖
  let uD := fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖
  let uDs := fun k ↦ ‖(st (k + 1)).s - (st k).s‖
  set a₁ := lyapunovQuadCoeff (Matrix.spectralNorm (W - avgMatrix N)) L b
    α_bar_min α_bar_max α_max
  have hmin_agg : ∀ k, globalObj f xStar ≤ aggObj f (rowMean (st k).x) := fun k ↦ by
    rw [rowMean_eq_replicateRowVec_rowMeanVec, aggObj_replicateRowVec]; exact hmin (Set.mem_univ _)
  set c₀ := (N : ℝ) * (aggObj f (rowMean X₀) - globalObj f xStar)
  have hc₀ : 0 ≤ c₀ := mul_nonneg hN.le (sub_nonneg.mpr (hmin_agg 0))
  have hquad : ∀ t, 0 ≤ a₁ * (l2PartialNorm uD t) ^ 2 + a₂ * l2PartialNorm uD t + c₀ := fun t ↦ by
    have h1 := hquad_obj t; have h2 := mul_nonneg hN.le (sub_nonneg.mpr (hmin_agg (t + 1)))
    dsimp only [c₀] at *; linarith
  have hD_bdd := (tendsto_zero_of_quadratic_l2_bound
    (fun k ↦ norm_nonneg (rowMean (Matrix.diagonal (α k) * (st k).z))) hlyap hc₀ hquad).1
  set M_D := (a₂ + Real.sqrt (a₂ ^ 2 - 4 * a₁ * c₀)) / (-2 * a₁)
  obtain ⟨cX, _, cZ, _, hsg_bds⟩ := dcGradIter_l2PartialNorm_consensus_bounds hW hsmooth α β X₀
    hb0 hb1 hβ hα_bar_min hα_max hα_bd hmean_lo hsg
  let lam := Matrix.spectralNorm (W - avgMatrix N); let r_α := α_max / α_bar_min
  have hmuX_nn := muXD_nonneg hlam0 hW.2.2 hL.le hb1 hα_max hr_α hsg
  have hmuZ_nn := muZD_nonneg hlam0 hW.2.2 hL.le hb1 hα_max hr_α hsg
  have hX_succ_bdd : ∀ t, l2PartialNorm uX (t + 1) ≤ muXD lam L b α_max r_α * M_D + cX := fun t ↦
    (hsg_bds t).1.trans (by linarith [mul_le_mul_of_nonneg_left (hD_bdd t) hmuX_nn])
  have hX_bdd : ∀ t, l2PartialNorm uX t ≤ muXD lam L b α_max r_α * M_D + cX := fun t ↦
    (l2PartialNorm_mono uX (Nat.le_succ t)).trans (hX_succ_bdd t)
  have hZ_bdd : ∀ t, l2PartialNorm uZ t ≤ muZD lam L b α_max r_α * M_D + cZ := fun t ↦
    (l2PartialNorm_mono uZ (Nat.le_succ t)).trans
      ((hsg_bds t).2.trans (by linarith [mul_le_mul_of_nonneg_left (hD_bdd t) hmuZ_nn]))
  have hDs_bdd : ∀ t, l2PartialNorm uDs t ≤
      gammaLam b * L * (2 * (muXD lam L b α_max r_α * M_D + cX) + M_D) +
        uDs 0 * Real.sqrt (2 / (1 - b ^ 2)) := fun t ↦ by
    have h1 := l2PartialNorm_s_diff_le hW hsmooth α β X₀ hb0 hb1 hβ t; dsimp only at h1
    linarith [mul_le_mul_of_nonneg_left
      (show 2 * l2PartialNorm uX (t + 1) + l2PartialNorm uD t ≤
          2 * (muXD lam L b α_max r_α * M_D + cX) + M_D by linarith [hX_succ_bdd t, hD_bdd t])
      (mul_nonneg (gammaLam_nonneg hb1) hL.le)]
  have hobj_bdd : ∀ k, aggObj f (rowMean (st k).x) ≤
      aggObj f (rowMean X₀) + (N : ℝ)⁻¹ * (a₂ * M_D) := fun k ↦ by
    cases k with
    | zero =>
      have : 0 ≤ (N : ℝ)⁻¹ * (a₂ * M_D) := by
        have hM_D_nn : 0 ≤ M_D := le_trans (l2PartialNorm_nonneg uD 0) (hD_bdd 0); positivity
      change aggObj f (rowMean X₀) ≤ _; linarith
    | succ t =>
      have h1 := hquad_obj t
      have h2 := mul_nonpos_of_nonpos_of_nonneg hlyap.le (sq_nonneg (l2PartialNorm uD t))
      have h3 := mul_le_mul_of_nonneg_left (hD_bdd t) ha₂
      have h5 := mul_le_mul_of_nonneg_left
        (show (N : ℝ) * (aggObj f (rowMean (st (t + 1)).x) - aggObj f (rowMean X₀)) ≤ a₂ * M_D by
          linarith) (inv_nonneg.mpr hN.le)
      rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] at h5; linarith
  exact ⟨⟨M_D, hD_bdd⟩, ⟨_, hX_bdd⟩, ⟨_, hZ_bdd⟩, ⟨_, hDs_bdd⟩, ⟨_, hobj_bdd⟩⟩

end SmallGainAndLyapunov

end Papers.arxiv_2309_12235
