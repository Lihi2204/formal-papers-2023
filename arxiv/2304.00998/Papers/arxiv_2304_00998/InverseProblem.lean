module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "Forward and Inverse Problems for Subdiffusion Equation with Time-Dependent
   Coefficients", arXiv:2304.00998 (v2), https://arxiv.org/abs/2304.00998. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00998.Basic
public import Papers.arxiv_2304_00998.ForwardProblem

import PaperLib.Analysis.SpecialFunctions.KilbasSaigoBounds
import PaperLib.Analysis.SpecialFunctions.KilbasSaigoLower
import PaperLib.Analysis.SpecialFunctions.KilbasSaigoMonotonicity

/-!
# Inverse Source Problem: Series Convergence, Existence, and Uniqueness

Formalizes Section 4 (`Proof of Theorem \ref{th4}`, `main.tex:504-610`) and Theorem 1.4
(`\label{th4}`, `\label{ux}`, `\label{fk}`, `\label{uff}`, `main.tex:265-291`) of
`arXiv:2304.00998v2`: given $\varphi, \Psi \in D(A)$, the inverse problem `(1.2)`, `(1.6)` of
determining the pair $\{u(t), f\}$ satisfying
$\partial_t^\alpha u(t) + t^\beta A u(t) = t^\mu f$ on $(0, T]$,
$\lim_{t \to 0^+} J^{\alpha - 1}_t u(t) = \varphi$, and $u(T) = \Psi$ admits a unique strong
solution given by the Fourier–Kilbas–Saigo expansions for $f$ and $u(t)$.

## Main declarations

- `Papers.«arxiv-2304.00998».inverseSourceCoeff₁` and
  `Papers.«arxiv-2304.00998».inverseSourceCoeff₂`: decomposition $f_k = f_{k,1} + f_{k,2}$
  from Section 4 (`main.tex`, eq. `(4.1)`, line 522).
- `Papers.«arxiv-2304.00998».inverseSourceSeries`: Fourier series
  $f = \sum_{k=0}^\infty f_k v_k$ (`\label{uff}`, eq. `(1.9)`).
- `Papers.«arxiv-2304.00998».summable_inverseSourceCoeff_sq`,
  `Papers.«arxiv-2304.00998».hasSum_inverseSourceSeries`, and
  `Papers.«arxiv-2304.00998».repr_inverseSourceSeries`: $\ell^2$ and Hilbert-space convergence
  of the source series for $\varphi, \Psi \in D(A)$ (`main.tex:529-561`, eq. `(4.2)`).
- `Papers.«arxiv-2304.00998».forwardSolutionSeries_at_T_eq` and
  `Papers.«arxiv-2304.00998».forwardSolutionSeries_isInverseSolution`: verification of the
  final-time overdetermination condition $u(T) = \Psi$ and Definition 1.3 (`main.tex:512-516`,
  `563-566`).
- `Papers.«arxiv-2304.00998».eq_inverseSolution_of_isInverseSolution`: uniqueness of the
  solution pair $\{u, f\}$ (`main.tex:568-609`, eqs. `(4.3)`–`(4.6)`).
- `Papers.«arxiv-2304.00998».existsUnique_inverseSolution`: Theorem 1.4 (`\label{th4}`).
- `Papers.«arxiv-2304.00998».nonvacuity_forward_and_inverse`: unconditional non-degenerate
  joint-hypothesis witness on $\ell^2(\mathbb{N}, \mathbb{R})$.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2304_00998

section InverseSeriesDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First summand $f_{k,1}$ in the Fourier coefficient decomposition $f_k = f_{k,1} + f_{k,2}$
of the unknown source term (`main.tex`, Section 4, eq. `(4.1)`, line 522):
$$f_{k,1} = \frac{\Psi_k \Gamma(\mu + \alpha + 1)}
{\Gamma(\mu + 1) T^{\alpha + \mu}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta + \mu}{\alpha}}
(-\lambda_k T^{\alpha + \beta})}.
$$ -/
noncomputable def inverseSourceCoeff₁ (α β μ T lam Ψk : ℝ) : ℝ :=
  (Ψk * Real.Gamma (μ + α + 1)) /
    (Real.Gamma (μ + 1) * T ^ (α + μ) *
      Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β)))

/-- Definitional unfolding of `inverseSourceCoeff₁`. -/
theorem inverseSourceCoeff₁_def (α β μ T lam Ψk : ℝ) :
    inverseSourceCoeff₁ α β μ T lam Ψk =
      (Ψk * Real.Gamma (μ + α + 1)) /
        (Real.Gamma (μ + 1) * T ^ (α + μ) *
          Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β))) :=
  rfl

/-- Second summand $f_{k,2}$ in the Fourier coefficient decomposition $f_k = f_{k,1} + f_{k,2}$
of the unknown source term (`main.tex`, Section 4, eq. `(4.1)`, line 522):
$$f_{k,2} = -\frac{\varphi_k T^{\alpha - 1}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta - 1}{\alpha}}(-\lambda_k T^{\alpha + \beta})
\Gamma(\mu + \alpha + 1)}
{\Gamma(\alpha)\Gamma(\mu + 1) T^{\alpha + \mu}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta + \mu}{\alpha}}
(-\lambda_k T^{\alpha + \beta})}.
$$ -/
noncomputable def inverseSourceCoeff₂ (α β μ T lam φk : ℝ) : ℝ :=
  -((φk * T ^ (α - 1) *
      Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * T ^ (α + β)) *
      Real.Gamma (μ + α + 1)) /
    (Real.Gamma α * Real.Gamma (μ + 1) * T ^ (α + μ) *
      Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β))))

/-- Definitional unfolding of `inverseSourceCoeff₂`. -/
theorem inverseSourceCoeff₂_def (α β μ T lam φk : ℝ) :
    inverseSourceCoeff₂ α β μ T lam φk =
      -((φk * T ^ (α - 1) *
          Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * T ^ (α + β)) *
          Real.Gamma (μ + α + 1)) /
        (Real.Gamma α * Real.Gamma (μ + 1) * T ^ (α + μ) *
          Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β)))) :=
  rfl

/-- Decomposition $f_k = f_{k,1} + f_{k,2}$ (`main.tex`, Section 4, eq. `(4.1)`, line 522). -/
theorem inverseSourceCoeff_eq_add (α β μ T lam φk Ψk : ℝ) :
    inverseSourceCoeff α β μ T lam φk Ψk =
      inverseSourceCoeff₁ α β μ T lam Ψk + inverseSourceCoeff₂ α β μ T lam φk :=
  sub_eq_add_neg _ _

/-- Formal Fourier series $f = \sum_{k=0}^\infty f_k v_k$ reconstructing the spatial source term
from initial datum $\varphi$ and final-time datum $\Psi$
(`main.tex`, Theorem 1.4, `\label{uff}`, eq. `(1.9)`). -/
noncomputable def inverseSourceSeries (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (α β μ T : ℝ) (φ Ψ : H) : H :=
  ∑' k : ℕ, inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) • v k

/-- Definitional unfolding of `inverseSourceSeries`. -/
theorem inverseSourceSeries_def (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (α β μ T : ℝ) (φ Ψ : H) :
    inverseSourceSeries v ev α β μ T φ Ψ =
      ∑' k : ℕ, inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) • v k :=
  rfl

end InverseSeriesDefs

/-! ### Convergence of the Inverse Source Series for Data in $D(A)$ -/

section InverseSeriesConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma kilbasSaigo_inhom_at_T_pos {α β μ T lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T) (hlam : 0 ≤ lam) :
    0 < Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β)) := by
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]
    exact div_pos hαβ hα0
  have hl : (1 + β / α) - 1 / α ≤ 1 + (β + μ) / α := by
    have hdiff : 1 + (β + μ) / α - ((1 + β / α) - 1 / α) = (μ + 1) / α := by
      field_simp [hα0.ne']
      ring
    have hpos : 0 < (μ + 1) / α := div_pos (by linarith) hα0
    linarith
  have ht : 0 ≤ lam * T ^ (α + β) := mul_nonneg hlam (Real.rpow_nonneg hT.le _)
  rw [neg_mul]
  exact Real.kilbasSaigo_neg_pos_of_sub_inv_le hα0 hα1 hm hl ht

private lemma kilbasSaigo_hom_at_T_abs_le_one {α β T lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hT : 0 < T) (hlam : 0 ≤ lam) :
    |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * T ^ (α + β))| ≤ 1 := by
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]
    exact div_pos hαβ hα0
  have hl : (1 + β / α) - 1 / α ≤ 1 + (β - 1) / α := by
    have heq : (1 + β / α) - 1 / α = 1 + (β - 1) / α := by
      field_simp [hα0.ne']
      ring
    exact heq.le
  have ht : 0 ≤ lam * T ^ (α + β) := mul_nonneg hlam (Real.rpow_nonneg hT.le _)
  rw [neg_mul]
  have hnn := Real.kilbasSaigo_neg_nonneg hα0 hα1 hm hl ht
  have hle := Real.kilbasSaigo_neg_le_one_of_sub_inv_le hα0 hα1 hm hl ht
  rw [abs_of_nonneg hnn]
  exact hle

private lemma inv_kilbasSaigo_inhom_at_T_le {ev : ℕ → ℝ} (hev : IsDiscretePositiveSpectrum ev)
    {α β μ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ k : ℕ,
      (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹ ≤
        K₀ * ev k := by
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]
    exact div_pos hαβ hα0
  have hl : (1 + β / α) - 1 / α < 1 + (β + μ) / α := by
    have hdiff : 1 + (β + μ) / α - ((1 + β / α) - 1 / α) = (μ + 1) / α := by
      field_simp [hα0.ne']
      ring
    have hpos : 0 < (μ + 1) / α := div_pos (by linarith) hα0
    linarith
  obtain ⟨C, hC, hlow_all⟩ := Real.exists_rational_lower_bound_kilbasSaigo_neg hα0 hα1 hm hl
  let K₀ : ℝ := (ev 0)⁻¹ + C * T ^ (α + β)
  have hK₀ : 0 ≤ K₀ := by
    have h0 : 0 < ev 0 := hev.1 0
    have hTpow : 0 < T ^ (α + β) := Real.rpow_pos_of_pos hT _
    positivity
  refine ⟨K₀, hK₀, fun k ↦ ?_⟩
  have hk : 0 < ev k := hev.1 k
  have ht : 0 ≤ ev k * T ^ (α + β) := mul_nonneg hk.le (Real.rpow_nonneg hT.le _)
  have hlow := hlow_all ht
  have hden_pos : 0 < 1 + C * (ev k * T ^ (α + β)) := by positivity
  rw [one_div, ← neg_mul] at hlow
  have hinv_le :
      (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹ ≤
        1 + C * (ev k * T ^ (α + β)) := by
    have h := inv_anti₀ (inv_pos.mpr hden_pos) hlow
    simpa [inv_inv] using h
  have h1_le : 1 ≤ (ev 0)⁻¹ * ev k := by
    have h0 : 0 < ev 0 := hev.1 0
    have hmono : ev 0 ≤ ev k := hev.2.1 (Nat.zero_le k)
    calc
      (1 : ℝ) = (ev 0)⁻¹ * ev 0 := (inv_mul_cancel₀ h0.ne').symm
      _ ≤ (ev 0)⁻¹ * ev k := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h0.le)
  calc
    (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹
      ≤ 1 + C * (ev k * T ^ (α + β)) := hinv_le
    _ ≤ (ev 0)⁻¹ * ev k + C * (ev k * T ^ (α + β)) := by linarith
    _ = K₀ * ev k := by dsimp [K₀]; ring

private lemma inverseSourceCoeff₁_sq_le {ev : ℕ → ℝ} (hev : IsDiscretePositiveSpectrum ev)
    {α β μ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ k : ℕ, ∀ Ψk : ℝ,
      (inverseSourceCoeff₁ α β μ T (ev k) Ψk) ^ 2 ≤
        C₁ * ((ev k) ^ (2 * (1 : ℝ)) * Ψk ^ 2) := by
  obtain ⟨K₀, hK₀, hinvE⟩ := inv_kilbasSaigo_inhom_at_T_le hev hα0 hα1 hαβ hmu hT
  let A₁ : ℝ := Real.Gamma (μ + α + 1) / (Real.Gamma (μ + 1) * T ^ (α + μ))
  have hA₁ : 0 < A₁ := by
    have hG1 : 0 < Real.Gamma (μ + α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hTp : 0 < T ^ (α + μ) := Real.rpow_pos_of_pos hT _
    positivity
  refine ⟨(A₁ * K₀) ^ 2, sq_nonneg _, fun k Ψk ↦ ?_⟩
  have hk : 0 < ev k := hev.1 k
  have hE : 0 < Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)) :=
    kilbasSaigo_inhom_at_T_pos hα0 hα1 hαβ hmu hT hk.le
  have hform :
      inverseSourceCoeff₁ α β μ T (ev k) Ψk =
        (A₁ * (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹) *
          Ψk := by
    rw [inverseSourceCoeff₁_def]
    dsimp [A₁]
    ring
  have habs :
      |inverseSourceCoeff₁ α β μ T (ev k) Ψk| ≤ (A₁ * K₀) * (ev k * |Ψk|) := by
    rw [hform, abs_mul, abs_of_nonneg (mul_nonneg hA₁.le (inv_nonneg.mpr hE.le))]
    calc
      A₁ * (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹ * |Ψk|
        ≤ A₁ * (K₀ * ev k) * |Ψk| := by gcongr; exact hinvE k
      _ = (A₁ * K₀) * (ev k * |Ψk|) := by ring
  have hsq :
      (inverseSourceCoeff₁ α β μ T (ev k) Ψk) ^ 2 ≤ ((A₁ * K₀) * (ev k * |Ψk|)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hrpow : (ev k) ^ (2 * (1 : ℝ)) = (ev k) ^ 2 := by
    have : (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  calc
    (inverseSourceCoeff₁ α β μ T (ev k) Ψk) ^ 2
      ≤ ((A₁ * K₀) * (ev k * |Ψk|)) ^ 2 := hsq
    _ = (A₁ * K₀) ^ 2 * ((ev k) ^ 2 * |Ψk| ^ 2) := by ring
    _ = (A₁ * K₀) ^ 2 * ((ev k) ^ (2 * (1 : ℝ)) * Ψk ^ 2) := by rw [hrpow, sq_abs]

private lemma inverseSourceCoeff₂_sq_le {ev : ℕ → ℝ} (hev : IsDiscretePositiveSpectrum ev)
    {α β μ T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ k : ℕ, ∀ φk : ℝ,
      (inverseSourceCoeff₂ α β μ T (ev k) φk) ^ 2 ≤
        C₂ * ((ev k) ^ (2 * (1 : ℝ)) * φk ^ 2) := by
  obtain ⟨K₀, hK₀, hinvE⟩ := inv_kilbasSaigo_inhom_at_T_le hev hα0 hα1 hαβ hmu hT
  let A₂ : ℝ :=
    (T ^ (α - 1) * Real.Gamma (μ + α + 1)) /
      (Real.Gamma α * Real.Gamma (μ + 1) * T ^ (α + μ))
  have hA₂ : 0 < A₂ := by
    have hTp1 : 0 < T ^ (α - 1) := Real.rpow_pos_of_pos hT _
    have hG1 : 0 < Real.Gamma (μ + α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hG2 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hTp2 : 0 < T ^ (α + μ) := Real.rpow_pos_of_pos hT _
    positivity
  refine ⟨(A₂ * K₀) ^ 2, sq_nonneg _, fun k φk ↦ ?_⟩
  have hk : 0 < ev k := hev.1 k
  have hE₁ : |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-ev k * T ^ (α + β))| ≤ 1 :=
    kilbasSaigo_hom_at_T_abs_le_one hα0 hα1 hαβ hT hk.le
  have hE₂ : 0 < Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)) :=
    kilbasSaigo_inhom_at_T_pos hα0 hα1 hαβ hmu hT hk.le
  have hform :
      inverseSourceCoeff₂ α β μ T (ev k) φk =
        -(A₂ *
          Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-ev k * T ^ (α + β)) *
          (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹ *
          φk) := by
    rw [inverseSourceCoeff₂_def]
    dsimp [A₂]
    ring
  have habs :
      |inverseSourceCoeff₂ α β μ T (ev k) φk| ≤ (A₂ * K₀) * (ev k * |φk|) := by
    rw [hform, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hA₂.le, abs_of_nonneg (inv_nonneg.mpr hE₂.le)]
    calc
      A₂ * |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-ev k * T ^ (α + β))| *
          (Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)))⁻¹ * |φk|
        ≤ A₂ * 1 * (K₀ * ev k) * |φk| := by gcongr; exact hinvE k
      _ = (A₂ * K₀) * (ev k * |φk|) := by ring
  have hsq :
      (inverseSourceCoeff₂ α β μ T (ev k) φk) ^ 2 ≤ ((A₂ * K₀) * (ev k * |φk|)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hrpow : (ev k) ^ (2 * (1 : ℝ)) = (ev k) ^ 2 := by
    have : (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  calc
    (inverseSourceCoeff₂ α β μ T (ev k) φk) ^ 2
      ≤ ((A₂ * K₀) * (ev k * |φk|)) ^ 2 := hsq
    _ = (A₂ * K₀) ^ 2 * ((ev k) ^ 2 * |φk| ^ 2) := by ring
    _ = (A₂ * K₀) ^ 2 * ((ev k) ^ (2 * (1 : ℝ)) * φk ^ 2) := by rw [hrpow, sq_abs]

/-- Square-summability $\sum_{k=0}^\infty |f_k|^2 < \infty$ of the reconstructed source Fourier
coefficients whenever $\varphi, \Psi \in D(A)$ (`main.tex`, Section 4, eq. `(4.2)`,
lines 533–561). -/
theorem summable_inverseSourceCoeff_sq (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) :
    Summable fun k : ℕ ↦
      (inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k)) ^ 2 := by
  rw [inFractionalDomain_iff] at hφ hΨ
  obtain ⟨C₁, _, hbound₁⟩ := inverseSourceCoeff₁_sq_le hev hα0 hα1 hαβ hmu hT
  obtain ⟨C₂, _, hbound₂⟩ := inverseSourceCoeff₂_sq_le hev hα0 hα1 hαβ hmu hT
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (((hΨ.mul_left C₁).mul_left 2).add ((hφ.mul_left C₂).mul_left 2))
  rw [inverseSourceCoeff_eq_add]
  have hsq :
      (inverseSourceCoeff₁ α β μ T (ev k) (v.repr Ψ k) +
        inverseSourceCoeff₂ α β μ T (ev k) (v.repr φ k)) ^ 2 ≤
      2 * (inverseSourceCoeff₁ α β μ T (ev k) (v.repr Ψ k)) ^ 2 +
        2 * (inverseSourceCoeff₂ α β μ T (ev k) (v.repr φ k)) ^ 2 := by
    nlinarith [sq_nonneg (inverseSourceCoeff₁ α β μ T (ev k) (v.repr Ψ k) -
      inverseSourceCoeff₂ α β μ T (ev k) (v.repr φ k))]
  have h1 := hbound₁ k (v.repr Ψ k)
  have h2 := hbound₂ k (v.repr φ k)
  linarith

/-- Unconditional convergence of the Fourier series $\sum_{k=0}^\infty f_k v_k$ to
`inverseSourceSeries v ev α β μ T φ Ψ` in $H$ for $\varphi, \Psi \in D(A)$
(`main.tex`, Section 4, line 561). -/
theorem hasSum_inverseSourceSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) :
    HasSum
      (fun k : ℕ ↦ inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) • v k)
      (inverseSourceSeries v ev α β μ T φ Ψ) := by
  have hc := summable_inverseSourceCoeff_sq v hev hα0 hα1 hαβ hmu hT hφ hΨ
  let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun k : ℕ ↦ inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k),
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr
        (by simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hc)⟩
  have hsum : HasSum
      (fun k : ℕ ↦ inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) • v k)
      (v.repr.symm y) := by
    simpa [y] using v.hasSum_repr (v.repr.symm y)
  exact hsum.summable.hasSum

/-- Fourier coefficients of `inverseSourceSeries`: $(f, v_k) = f_k$ for all $k \in \mathbb{N}$. -/
theorem repr_inverseSourceSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) (k : ℕ) :
    v.repr (inverseSourceSeries v ev α β μ T φ Ψ) k =
      inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) := by
  have hc := summable_inverseSourceCoeff_sq v hev hα0 hα1 hαβ hmu hT hφ hΨ
  let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun j : ℕ ↦ inverseSourceCoeff α β μ T (ev j) (v.repr φ j) (v.repr Ψ j),
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr
        (by simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hc)⟩
  have hsum : HasSum
      (fun j : ℕ ↦ inverseSourceCoeff α β μ T (ev j) (v.repr φ j) (v.repr Ψ j) • v j)
      (v.repr.symm y) := by
    simpa [y] using v.hasSum_repr (v.repr.symm y)
  have htsum : inverseSourceSeries v ev α β μ T φ Ψ = v.repr.symm y := hsum.tsum_eq
  rw [htsum, v.repr.apply_symm_apply]

/-- Inner product projection $\langle v_k, f \rangle = f_k$ of `inverseSourceSeries`. -/
theorem inner_basis_inverseSourceSeries (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) (k : ℕ) :
    ⟪v k, inverseSourceSeries v ev α β μ T φ Ψ⟫_ℝ =
      inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) := by
  rw [← v.repr_apply_apply]
  exact repr_inverseSourceSeries v hev hα0 hα1 hαβ hmu hT hφ hΨ k

end InverseSeriesConvergence

/-! ### Existence, Uniqueness, and Theorem 1.4 -/

section InverseExistenceUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Verification of the final-time overdetermination condition $u(T) = \Psi$ when $u$ is the
forward solution series driven by `inverseSourceSeries v ev α β μ T φ Ψ`
(`main.tex`, Section 4, lines 512–516). -/
theorem forwardSolutionSeries_at_T_eq (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) :
    forwardSolutionSeries v ev α β μ φ (inverseSourceSeries v ev α β μ T φ Ψ) T = Ψ := by
  rw [forwardSolutionSeries_def]
  have hterm :
      (fun k : ℕ ↦ modeKernelSolution α β μ (ev k) (v.repr φ k)
        (v.repr (inverseSourceSeries v ev α β μ T φ Ψ) k) T • v k) =
      fun k : ℕ ↦ v.repr Ψ k • v k := by
    ext k
    congr 1
    have hE :
        Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)) ≠ 0 :=
      (kilbasSaigo_inhom_at_T_pos hα0 hα1 hαβ hmu hT (hev.1 k).le).ne'
    exact (modeKernelSolution_at_T_eq_iff hα0 hmu hT hE).mpr
      (repr_inverseSourceSeries v hev hα0 hα1 hαβ hmu hT hφ hΨ k)
  rw [hterm]
  exact (v.hasSum_repr Ψ).tsum_eq

/-- The explicit series pair `(forwardSolutionSeries ..., inverseSourceSeries ...)` is a strong
solution to the inverse source problem in the sense of Definition 1.3
(`main.tex`, Section 4, lines 563–566). -/
theorem forwardSolutionSeries_isInverseSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) :
    IsInverseSolution v (fun k ↦ (hev.1 k).le) α β μ T φ Ψ
      (forwardSolutionSeries v ev α β μ φ (inverseSourceSeries v ev α β μ T φ Ψ))
      (inverseSourceSeries v ev α β μ T φ Ψ) :=
  ⟨forwardSolutionSeries_isForwardSolution v hev hα0 hα1 (by linarith) hmu φ
      (inverseSourceSeries v ev α β μ T φ Ψ),
    forwardSolutionSeries_at_T_eq v hev hα0 hα1 hαβ hmu hT hφ hΨ⟩

/-- Uniqueness of the inverse source solution (`main.tex`, Section 4, lines 568–609, eqs.
`(4.3)`–`(4.6)`): any strong solution pair $\{u, f\}$ of `(1.2)`, `(1.6)` satisfies
$f = \sum_{k=0}^\infty f_k v_k$ and $u(t) = \sum_{k=0}^\infty u_k(t) v_k$ for all $t \in (0, T]$. -/
theorem eq_inverseSolution_of_isInverseSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} {u : ℝ → H} {f : H}
    (hinv : IsInverseSolution v (fun k ↦ (hev.1 k).le) α β μ T φ Ψ u f) :
    (∀ t ∈ Ioc 0 T,
      u t = forwardSolutionSeries v ev α β μ φ (inverseSourceSeries v ev α β μ T φ Ψ) t) ∧
      f = inverseSourceSeries v ev α β μ T φ Ψ := by
  have hu_eq : ∀ t ∈ Ioc 0 T, u t = forwardSolutionSeries v ev α β μ φ f t :=
    eq_forwardSolutionSeries_of_isForwardSolution v hev hα0 hα1 (by linarith) hmu hT hinv.forward
  have hcoeff : ∀ k : ℕ,
      v.repr f k = inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) := by
    intro k
    have hT_eq : forwardSolutionSeries v ev α β μ φ f T = Ψ := by
      rw [← hu_eq T ⟨hT, le_rfl⟩, hinv.final_cond]
    have hproj := congrArg (fun x : H ↦ v.repr x k) hT_eq
    rw [repr_forwardSolutionSeries v hev hα0 hα1 (by linarith) hmu φ f hT k] at hproj
    have hE :
        Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-ev k * T ^ (α + β)) ≠ 0 :=
      (kilbasSaigo_inhom_at_T_pos hα0 hα1 hαβ hmu hT (hev.1 k).le).ne'
    exact (modeKernelSolution_at_T_eq_iff hα0 hmu hT hE).mp hproj
  have hf_eq : f = inverseSourceSeries v ev α β μ T φ Ψ := by
    have hc : Summable fun k : ℕ ↦
        (inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k)) ^ 2 := by
      have hf2 : Summable fun k : ℕ ↦ (v.repr f k) ^ 2 := by
        simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mp (v.repr f).2
      exact hf2.congr fun k ↦ by rw [hcoeff k]
    let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
      ⟨fun k : ℕ ↦ inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k),
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < ENNReal.toReal 2)).mpr
          (by simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hc)⟩
    have hsum : HasSum
        (fun k : ℕ ↦ inverseSourceCoeff α β μ T (ev k) (v.repr φ k) (v.repr Ψ k) • v k)
        (v.repr.symm y) := by
      simpa [y] using v.hasSum_repr (v.repr.symm y)
    have htsum : inverseSourceSeries v ev α β μ T φ Ψ = v.repr.symm y := hsum.tsum_eq
    rw [htsum]
    apply v.repr.injective
    ext k
    rw [v.repr.apply_symm_apply]
    exact hcoeff k
  refine ⟨fun t ht ↦ ?_, hf_eq⟩
  rw [hu_eq t ht, hf_eq]

/-- Existence and uniqueness of a strong solution $\{u(t), f\}$ to the inverse source problem
(`main.tex`, Theorem 1.4, `\label{th4}`, eqs. `(1.7)`–`(1.9)`): for $\varphi, \Psi \in D(A)$,
there exists a unique pair $\{u, f\}$ solving `(1.2)`, `(1.6)` (up to values of $u(t)$ for
$t > T$), given explicitly on $(0, T]$ by the Fourier–Kilbas–Saigo series
`forwardSolutionSeries` and `inverseSourceSeries`. -/
theorem existsUnique_inverseSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {α β μ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (hT : 0 < T)
    {φ Ψ : H} (hφ : InFractionalDomain v ev 1 φ) (hΨ : InFractionalDomain v ev 1 Ψ) :
    ∃ u : ℝ → H, ∃ f : H,
      IsInverseSolution v (fun k ↦ (hev.1 k).le) α β μ T φ Ψ u f ∧
      (∀ u' : ℝ → H, ∀ f' : H,
        IsInverseSolution v (fun k ↦ (hev.1 k).le) α β μ T φ Ψ u' f' →
        (∀ t ∈ Ioc 0 T, u' t = u t) ∧ f' = f) := by
  refine ⟨forwardSolutionSeries v ev α β μ φ (inverseSourceSeries v ev α β μ T φ Ψ),
    inverseSourceSeries v ev α β μ T φ Ψ,
    forwardSolutionSeries_isInverseSolution v hev hα0 hα1 hαβ hmu hT hφ hΨ, ?_⟩
  intro u' f' hinv'
  exact eq_inverseSolution_of_isInverseSolution v hev hα0 hα1 hαβ hmu hT hinv'

/-- Unconditional non-degenerate joint-hypothesis witness on the infinite-dimensional separable
Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ with unbounded positive discrete eigenvalues
$\lambda_k = k + 1$ and nonzero data $\varphi, \Psi \in D(A)$, $f \in H$: proves all standing and
theorem hypotheses of `existsUnique_forwardSolution` (Theorem 1.2) and
`existsUnique_inverseSolution` (Theorem 1.4) hold simultaneously and yield concrete unique forward
and inverse solutions. -/
theorem nonvacuity_forward_and_inverse :
    ∃ (v : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (ev : ℕ → ℝ)
      (hev : IsDiscretePositiveSpectrum ev)
      (α β μ T : ℝ) (φ Ψ f : lp (fun _ : ℕ ↦ ℝ) 2),
      ev 0 < ev 1 ∧
      0 < α ∧ α < 1 ∧ -α < β ∧ -1 < μ ∧ 0 < T ∧
      InFractionalDomain v ev 1 φ ∧ InFractionalDomain v ev 1 Ψ ∧
      φ ≠ 0 ∧ Ψ ≠ 0 ∧ f ≠ 0 ∧
      (∃ u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        IsForwardSolution v (fun k ↦ (hev.1 k).le) α β μ T φ f u) ∧
      (∃ u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2, ∃ f' : lp (fun _ : ℕ ↦ ℝ) 2,
        IsInverseSolution v (fun k ↦ (hev.1 k).le) α β μ T φ Ψ u f') := by
  let v : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  let ev : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hev : IsDiscretePositiveSpectrum ev := by
    refine ⟨fun k ↦ by dsimp [ev]; positivity, ?_, ?_⟩
    · intro a b hab
      dsimp [ev]
      gcongr
    · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let φ : lp (fun _ : ℕ ↦ ℝ) 2 := v 0 + (1 / 2 : ℝ) • v 1
  let Ψ : lp (fun _ : ℕ ↦ ℝ) 2 := v 1
  let f : lp (fun _ : ℕ ↦ ℝ) 2 := v 0
  have hev_nn : ∀ k : ℕ, 0 ≤ ev k := fun k ↦ (hev.1 k).le
  have hφ_dom : InFractionalDomain v ev 1 φ :=
    v.inSpectralSpace_add hev_nn (2 * 1) (v.inSpectralSpace_basis ev (2 * 1) 0)
      (v.inSpectralSpace_smul ev (2 * 1) (1 / 2 : ℝ) (v.inSpectralSpace_basis ev (2 * 1) 1))
  have hΨ_dom : InFractionalDomain v ev 1 Ψ := v.inSpectralSpace_basis ev (2 * 1) 1
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hproj := congrArg (fun x ↦ ⟪v 0, x⟫_ℝ) h0
    have h00 : ⟪v 0, v 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, v.orthonormal.1 0, one_pow]
    have h01 : ⟪v 0, v 1⟫_ℝ = 0 := v.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)
    simp only [φ, inner_add_right, inner_smul_right, h00, h01, mul_zero, add_zero,
      inner_zero_right] at hproj
    norm_num at hproj
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hn : ‖v 1‖ = 1 := v.orthonormal.1 1
    simp [Ψ, h0] at hn
  have hf_ne : f ≠ 0 := by
    intro h0
    have hn : ‖v 0‖ = 1 := v.orthonormal.1 0
    simp [f, h0] at hn
  obtain ⟨u₁, hu₁, _⟩ := existsUnique_forwardSolution v hev
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : -(1 / 2 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    φ f
  obtain ⟨u₂, f₂, hinv₂, _⟩ := existsUnique_inverseSolution v hev
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2 + 1) (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    hφ_dom hΨ_dom
  exact ⟨v, ev, hev, 1 / 2, 1, 0, 1, φ, Ψ, f, by norm_num [ev],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hφ_dom, hΨ_dom, hφ_ne, hΨ_ne, hf_ne, ⟨u₁, hu₁⟩, ⟨u₂, f₂, hinv₂⟩⟩

end InverseExistenceUniqueness

end Papers.arxiv_2304_00998
