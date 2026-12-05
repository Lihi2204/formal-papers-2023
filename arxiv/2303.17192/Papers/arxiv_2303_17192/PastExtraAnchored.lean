module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Sublinear Convergence
   Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments",
   arXiv:2303.17192, https://arxiv.org/abs/2303.17192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17192.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Past Extra-Anchored Gradient Method (Section 7.3)

Formalization of Section 7.3 of Quoc Tran-Dinh's survey *Sublinear
Convergence Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments*
(`arXiv:2303.17192v1`):

- Scheme `\label{eq:PEAG4NI}`, reformulation `\label{eq:PEAG4NI_ex3}`, and resolvent form
  `\label{eq:EAG4NI_impl}` with $y^{-1} = x^0$ under $\rho$-co-hypomonotonicity of $\Phi = F + T$
  and $2\sqrt{34} L \rho < 1$.
- Potential function `\label{eq:PEAG4NI_potential_func}`, one-step descent
  (`\label{eq:PEAG4NI_proof3_b}` / `\label{eq:PEAG4NI_proof4}`), and **Theorem 7.3**
  (`\label{th:cPEAG_convergence}`, repaired).

## Main declarations

- `Papers.arxiv_2303_17192.IsPEAG2Step`,
  `Papers.arxiv_2303_17192.isPEAG2Step_iff_setResolvent`,
  `Papers.arxiv_2303_17192.peagPotential`
- `Papers.arxiv_2303_17192.peag2_potential_descent`
- `Papers.arxiv_2303_17192.peag2_convergence` (Theorem 7.3)
- `Papers.arxiv_2303_17192.peag2_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 7.3:
  - `\label{eq:PEAG4NI}`, `\label{eq:EAG4NI_impl}`:
    `IsPEAG2Step`, `isPEAG2Step_iff_setResolvent`
  - `\label{eq:PEAG4NI_potential_func}`: `peagPotential`
  - `\label{th:cPEAG_convergence}`: `peag2_potential_descent`, `peag2_convergence`

## Formalization notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for Section 7.3:
- In Theorem 7.3, the statement uses
  $\eta = \sqrt{2}/(\sqrt{17} L)$ matching the proof and Remark 7.3 (rather than
  $\sqrt{2/(17 L)}$).
- In the lower bound for $\hat{\mathcal{V}}_k$,
  $a_k - \rho b_k - (\eta - 4\rho) b_k^2 / (4 b_0) \ge \frac{1}{4} b_0 (\eta - 4\rho)(k+1)^2$
  holds directly, so both terms of `\label{eq:PEAG4NI_convergence1}` carry coefficients
  $4 / (\eta - 4\rho)^2$ and $2(3\eta - 2\rho) / (3(\eta - 4\rho))$ without an extra $1/3$
  factor.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section PEAG2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the past extra-anchored gradient method (PEAG2) (`\label{eq:PEAG4NI}` /
`\label{eq:PEAG4NI_ex3}`):
$y_k = x_k + \tau_k (x_0 - x_k) - (\hat{\eta}_k - \beta_k) (F(y_{k-1}) + \xi_k)$ and
$x_{k+1} = x_k + \tau_k (x_0 - x_k) - \eta (F(y_k) + \xi_{k+1}) + \beta_k (F(y_{k-1}) + \xi_k)$
with $\xi_{k+1} \in T(x_{k+1})$. -/
def IsPEAG2Step (F : H → H) (T : H → Set H) (τ η ηHat β : ℝ)
    (x₀ yPrev x y xNext ξ ξNext : H) : Prop :=
  ξNext ∈ T xNext ∧
    y = x + τ • (x₀ - x) - (ηHat - β) • (F yPrev + ξ) ∧
    xNext = x + τ • (x₀ - x) - η • (F y + ξNext) + β • (F yPrev + ξ)

/-- Definitional unfolding of `IsPEAG2Step`. -/
theorem isPEAG2Step_def (F : H → H) (T : H → Set H) (τ η ηHat β : ℝ)
    (x₀ yPrev x y xNext ξ ξNext : H) :
    IsPEAG2Step F T τ η ηHat β x₀ yPrev x y xNext ξ ξNext ↔
      ξNext ∈ T xNext ∧
        y = x + τ • (x₀ - x) - (ηHat - β) • (F yPrev + ξ) ∧
        xNext = x + τ • (x₀ - x) - η • (F y + ξNext) + β • (F yPrev + ξ) := Iff.rfl

/-- Equivalence of `IsPEAG2Step` with the resolvent formulation `\label{eq:EAG4NI_impl}`. -/
theorem isPEAG2Step_iff_setResolvent {F : H → H} {T : H → Set H} {τ η ηHat β : ℝ}
    {x₀ yPrev x y xNext ξ : H} :
    (∃ ξNext, IsPEAG2Step F T τ η ηHat β x₀ yPrev x y xNext ξ ξNext) ↔
      y = x + τ • (x₀ - x) - (ηHat - β) • (F yPrev + ξ) ∧
      xNext ∈ MonotoneOperator.setResolvent T η (y - η • F y + ηHat • (F yPrev + ξ)) := by
  simp only [IsPEAG2Step, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ξNext, hξNext, hy, hxNext⟩
    refine ⟨hy, ξNext, hξNext, ?_⟩
    have hy' : x + τ • (x₀ - x) = y + (ηHat - β) • (F yPrev + ξ) := by rw [hy]; abel
    rw [hxNext, hy']; module
  · rintro ⟨hy, ξNext, hξNext, hres⟩
    refine ⟨ξNext, hξNext, hy, ?_⟩
    have h1 : xNext = y - η • F y + ηHat • (F yPrev + ξ) - η • ξNext := eq_sub_of_add_eq hres
    rw [h1, hy]; module

/-- Potential function `\label{eq:PEAG4NI_potential_func}` for PEAG2:
$$\hat{\mathcal{V}}_k = a_k \|w^k\|^2 + b_k \langle w^k, x^k - x^0 \rangle
  + c_k \|w^k - \hat{w}^k\|^2.$$ -/
def peagPotential (a b c : ℝ) (x₀ x w wHat : H) : ℝ :=
  a * ‖w‖ ^ 2 + b * ⟪w, x - x₀⟫_ℝ + c * ‖w - wHat‖ ^ 2

/-- Definitional unfolding of `peagPotential`. -/
theorem peagPotential_def (a b c : ℝ) (x₀ x w wHat : H) :
    peagPotential a b c x₀ x w wHat =
      a * ‖w‖ ^ 2 + b * ⟪w, x - x₀⟫_ℝ + c * ‖w - wHat‖ ^ 2 := rfl

/-- One-step potential descent for PEAG2:
under $\rho$-co-hypomonotonicity of $\Phi = F + T$ ($\rho \ge 0$), $L$-Lipschitz continuity of $F$,
and parameters $\omega > 0$, $\eta > 0$ satisfying $M \eta^2 \le 1$ and
$\omega \eta \ge M \eta^3 + 9 \rho$ where $M = 2 (1 + \omega) L^2$, the potential
$\hat{\mathcal{V}}_k$ is nonincreasing: $\hat{\mathcal{V}}_{k+1} \le \hat{\mathcal{V}}_k$. -/
theorem peag2_potential_descent {F : H → H} {T : H → Set H} {L ρ η ω : ℝ}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hω : 0 < ω)
    (hM1 : 2 * (1 + ω) * L ^ 2 * η ^ 2 ≤ 1)
    (hM2 : 2 * (1 + ω) * L ^ 2 * η ^ 3 + 9 * ρ ≤ ω * η)
    (k : ℕ) {x₀ yPrev x y xNext ξ ξNext : H}
    (hξ : ξ ∈ T x)
    (hstep : IsPEAG2Step F T (1 / ((k : ℝ) + 2)) η
      ((1 - 1 / ((k : ℝ) + 2)) * η)
      (4 * ρ * (1 - 1 / ((k : ℝ) + 2)) / (1 + 1 / ((k : ℝ) + 2)))
      x₀ yPrev x y xNext ξ ξNext) :
    let M := 2 * (1 + ω) * L ^ 2
    let b : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
    let a : ℕ → ℝ := fun j ↦ b j / 2 * (η * ((j : ℝ) + 1) - 4 * ρ * (j : ℝ) +
      2 * ρ * ((j : ℝ) - 1) / ((j : ℝ) + 3))
    let c : ℕ → ℝ := fun j ↦ b j / 2 * (M * η ^ 3 * ((j : ℝ) + 1) +
      8 * ρ * ((j : ℝ) + 2) ^ 2 / ((j : ℝ) + 3))
    peagPotential (a (k + 1)) (b (k + 1)) (c (k + 1)) x₀ xNext
        (F xNext + ξNext) (F y + ξNext) ≤
      peagPotential (a k) (b k) (c k) x₀ x (F x + ξ) (F yPrev + ξ) := by
  intro M b a c
  obtain ⟨hξNext, hy, hxNext⟩ := hstep
  set τ : ℝ := 1 / ((k : ℝ) + 2)
  set β : ℝ := 4 * ρ * (1 - τ) / (1 + τ)
  set ηHat : ℝ := (1 - τ) * η
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by simp only [τ]; rw [div_lt_one hk2]; linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have h1pτ : 0 < 1 + τ := by linarith
  have h1mτ_eq : 1 - τ = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    simp only [τ]; field_simp [hk2.ne']; ring
  have h1pτ_eq : 1 + τ = ((k : ℝ) + 3) / ((k : ℝ) + 2) := by
    simp only [τ]; field_simp [hk2.ne']; ring
  have hβ_nn : 0 ≤ β := by positivity
  set w := F x + ξ
  set wNext := F xNext + ξNext
  set wHat := F yPrev + ξ
  set wHatNext := F y + ξNext
  have hw_mem : w ∈ compositeOp F T x := mem_compositeOp_iff.mpr ⟨ξ, hξ, rfl⟩
  have hwNext_mem : wNext ∈ compositeOp F T xNext := mem_compositeOp_iff.mpr ⟨ξNext, hξNext, rfl⟩
  have hchm : 0 ≤ ⟪wNext - w, xNext - x⟫_ℝ + ρ * ‖wNext - w‖ ^ 2 := by
    have hm := hΦ_chm hwNext_mem hw_mem
    linarith
  have hdx1 : xNext - x = -(τ • (x - x₀)) - η • wHatNext + β • w + β • (wHat - w) := by
    rw [hxNext]; simp only [wHatNext, w, wHat]; module
  have hdx2 : xNext - x = -((τ / (1 - τ)) • (xNext - x₀)) -
      (η / (1 - τ)) • wHatNext + (β / (1 - τ)) • w + (β / (1 - τ)) • (wHat - w) := by
    have h1 : (1 - τ) • (xNext - x) =
        -(τ • (xNext - x₀)) - η • wHatNext + β • w + β • (wHat - w) := by
      have h2 : xNext - x - τ • (x₀ - x) = -(η • wHatNext) + β • wHat := by
        rw [hxNext]; simp only [wHatNext, wHat]; abel
      calc
        (1 - τ) • (xNext - x) = (xNext - x - τ • (x₀ - x)) - τ • (xNext - x₀) := by module
        _ = (-(η • wHatNext) + β • wHat) - τ • (xNext - x₀) := by rw [h2]
        _ = -(τ • (xNext - x₀)) - η • wHatNext + β • w + β • (wHat - w) := by module
    calc
      xNext - x = (1 - τ)⁻¹ • ((1 - τ) • (xNext - x)) := by
        rw [smul_smul, inv_mul_cancel₀ h1mτ.ne', one_smul]
      _ = (1 - τ)⁻¹ • (-(τ • (xNext - x₀)) - η • wHatNext + β • w + β • (wHat - w)) := by
        rw [h1]
      _ = -((τ / (1 - τ)) • (xNext - x₀)) - (η / (1 - τ)) • wHatNext + (β / (1 - τ)) • w +
          (β / (1 - τ)) • (wHat - w) := by
        simp only [smul_add, smul_sub, smul_neg, smul_smul, div_eq_inv_mul]
  have hyoung_beta :
      ⟪wNext - (1 - τ) • w, wHat - w⟫_ℝ ≤
        1 / 4 * ‖wNext - (1 - τ) • w‖ ^ 2 + ‖wHat - w‖ ^ 2 := by
    have h1 := two_inner_le_young (show (0 : ℝ) < 1 / 2 by norm_num)
      (wNext - (1 - τ) • w) (wHat - w)
    norm_num at h1
    linarith
  have hT1 :
      τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ ≥
        η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪w, wHatNext⟫_ℝ -
          ρ * (2 + τ) / (1 + τ) * ‖wNext‖ ^ 2 +
          ρ * (2 - 3 * τ - τ ^ 2) / (1 + τ) * ‖w‖ ^ 2 -
          4 * ρ / (1 + τ) * ‖w - wHat‖ ^ 2 := by
    have h1 : ⟪wNext, xNext - x⟫_ℝ =
        -(τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ) - η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ +
          β / (1 - τ) * ⟪wNext, w⟫_ℝ + β / (1 - τ) * ⟪wNext, wHat - w⟫_ℝ := by
      rw [hdx2, inner_add_right, inner_add_right, inner_sub_right, inner_neg_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
    have h2 : ⟪w, xNext - x⟫_ℝ =
        -(τ * ⟪w, x - x₀⟫_ℝ) - η * ⟪w, wHatNext⟫_ℝ + β * ‖w‖ ^ 2 +
          β * ⟪w, wHat - w⟫_ℝ := by
      rw [hdx1, inner_add_right, inner_add_right, inner_sub_right, inner_neg_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h3 : ‖wNext - w‖ ^ 2 = ‖wNext‖ ^ 2 - 2 * ⟪wNext, w⟫_ℝ + ‖w‖ ^ 2 :=
      norm_sub_sq_real wNext w
    have h4 : ‖wNext - (1 - τ) • w‖ ^ 2 =
        ‖wNext‖ ^ 2 - 2 * (1 - τ) * ⟪wNext, w⟫_ℝ + (1 - τ) ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    have h5 : β / (1 - τ) * ⟪wNext, wHat - w⟫_ℝ - β * ⟪w, wHat - w⟫_ℝ =
        β / (1 - τ) * ⟪wNext - (1 - τ) • w, wHat - w⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]; field_simp [h1mτ.ne']
    have h6 := mul_le_mul_of_nonneg_left hyoung_beta (div_nonneg hβ_nn h1mτ.le)
    rw [norm_sub_rev wHat w] at h6
    have hβ_div : β / (1 - τ) = 4 * ρ / (1 + τ) := by
      simp only [β]; field_simp [h1mτ.ne', h1pτ.ne']
    rw [inner_sub_left, h1, h2, h3] at hchm
    have halg_wNext : ρ + β / (1 - τ) * (1 / 4) = ρ * (2 + τ) / (1 + τ) := by
      rw [hβ_div]; field_simp [h1pτ.ne']; ring
    have halg_w : β - ρ - β / (1 - τ) * (1 / 4) * (1 - τ) ^ 2 =
        ρ * (2 - 3 * τ - τ ^ 2) / (1 + τ) := by
      rw [hβ_div]; simp only [β]; field_simp [h1pτ.ne']; ring
    have halg_cross : β / (1 - τ) - 2 * ρ - β / (1 - τ) * (1 / 4) * (2 * (1 - τ)) = 0 := by
      rw [hβ_div]; field_simp [h1pτ.ne']; ring
    have hcomb_chm :
        τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ ≥
          η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪w, wHatNext⟫_ℝ -
            (ρ + β / (1 - τ) * (1 / 4)) * ‖wNext‖ ^ 2 +
            (β - ρ - β / (1 - τ) * (1 / 4) * (1 - τ) ^ 2) * ‖w‖ ^ 2 -
            (β / (1 - τ) - 2 * ρ - β / (1 - τ) * (1 / 4) * (2 * (1 - τ))) * ⟪wNext, w⟫_ℝ -
            β / (1 - τ) * ‖w - wHat‖ ^ 2 := by
      have h7 : β / (1 - τ) * (1 / 4 * ‖wNext - (1 - τ) • w‖ ^ 2 + ‖w - wHat‖ ^ 2) =
          β / (1 - τ) * (1 / 4) * ‖wNext‖ ^ 2 -
          β / (1 - τ) * (1 / 4) * (2 * (1 - τ)) * ⟪wNext, w⟫_ℝ +
          β / (1 - τ) * (1 / 4) * (1 - τ) ^ 2 * ‖w‖ ^ 2 +
          β / (1 - τ) * ‖w - wHat‖ ^ 2 := by rw [h4]; ring
      have h8 : (ρ + β / (1 - τ) * (1 / 4)) * ‖wNext‖ ^ 2 =
          ρ * ‖wNext‖ ^ 2 + β / (1 - τ) * (1 / 4) * ‖wNext‖ ^ 2 := by ring
      have h9 : (β - ρ - β / (1 - τ) * (1 / 4) * (1 - τ) ^ 2) * ‖w‖ ^ 2 =
          β * ‖w‖ ^ 2 - ρ * ‖w‖ ^ 2 - β / (1 - τ) * (1 / 4) * (1 - τ) ^ 2 * ‖w‖ ^ 2 := by ring
      have h10 : (β / (1 - τ) - 2 * ρ - β / (1 - τ) * (1 / 4) * (2 * (1 - τ))) * ⟪wNext, w⟫_ℝ =
          β / (1 - τ) * ⟪wNext, w⟫_ℝ - 2 * ρ * ⟪wNext, w⟫_ℝ -
          β / (1 - τ) * (1 / 4) * (2 * (1 - τ)) * ⟪wNext, w⟫_ℝ := by ring
      linarith
    rw [halg_wNext, halg_w, halg_cross, hβ_div] at hcomb_chm
    linarith
  have hxny : xNext - y = -(η • wHatNext) + ηHat • wHat := by
    rw [hxNext, hy]; simp only [wHatNext, wHat]; module
  have hlip_raw : ‖wNext - wHatNext‖ ^ 2 ≤
      2 * L ^ 2 * ‖η • wHatNext - ηHat • w‖ ^ 2 + 2 * L ^ 2 * ηHat ^ 2 * ‖w - wHat‖ ^ 2 := by
    have hdw : wNext - wHatNext = F xNext - F y := by simp only [wNext, wHatNext]; abel
    have hnx : xNext - y = -((η • wHatNext - ηHat • w) + ηHat • (w - wHat)) := by
      rw [hxny]; module
    have hl := hF_lip.norm_sub_sq_le xNext y
    rw [← hdw, hnx, norm_neg] at hl
    have htri := norm_add_sq_le_young zero_lt_one (η • wHatNext - ηHat • w) (ηHat • (w - wHat))
    norm_num at htri
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at htri
    have hmul := mul_le_mul_of_nonneg_left htri (sq_nonneg L)
    linarith
  have hlip_exp :
      ω * ‖wNext - wHatNext‖ ^ 2 + ‖wNext‖ ^ 2 + (1 - M * η ^ 2) * ‖wHatNext‖ ^ 2 -
        2 * ⟪wNext, wHatNext⟫_ℝ + 2 * M * η * ηHat * ⟪wHatNext, w⟫_ℝ -
        M * ηHat ^ 2 * ‖w‖ ^ 2 - M * ηHat ^ 2 * ‖w - wHat‖ ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hlip_raw (show 0 ≤ 1 + ω by linarith)
    have hL1 := norm_sub_sq_real wNext wHatNext
    have hR1 := norm_sub_sq_real (η • wHatNext) (ηHat • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hR1
    have h1 : (1 + ω) * ‖wNext - wHatNext‖ ^ 2 =
        ω * ‖wNext - wHatNext‖ ^ 2 + ‖wNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ + ‖wHatNext‖ ^ 2 := by
      rw [hL1]; ring
    have h2 : (1 + ω) * (2 * L ^ 2 * ‖η • wHatNext - ηHat • w‖ ^ 2 +
          2 * L ^ 2 * ηHat ^ 2 * ‖w - wHat‖ ^ 2) =
        M * η ^ 2 * ‖wHatNext‖ ^ 2 - 2 * M * η * ηHat * ⟪wHatNext, w⟫_ℝ +
          M * ηHat ^ 2 * ‖w‖ ^ 2 + M * ηHat ^ 2 * ‖w - wHat‖ ^ 2 := by
      rw [hR1]; simp only [M]; ring
    linarith
  have hexp_sq : ‖wHatNext - (1 - τ) • w‖ ^ 2 =
      ‖wHatNext‖ ^ 2 - 2 * (1 - τ) * ⟪wHatNext, w⟫_ℝ + (1 - τ) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hcomm : ⟪w, wHatNext⟫_ℝ = ⟪wHatNext, w⟫_ℝ := real_inner_comm _ _
  have hcoeff1 : 0 < b k / τ := by simp only [b]; positivity
  have hcoeff2 : 0 < b (k + 1) * η / (2 * τ) := by simp only [b]; positivity
  have hmul_T1 := mul_le_mul_of_nonneg_left hT1 hcoeff1.le
  have hmul_lip : b (k + 1) * η / (2 * τ) *
      (ω * ‖wNext - wHatNext‖ ^ 2 + ‖wNext‖ ^ 2 + (1 - M * η ^ 2) * ‖wHatNext‖ ^ 2 -
        2 * ⟪wNext, wHatNext⟫_ℝ + 2 * M * η * ηHat * ⟪wHatNext, w⟫_ℝ -
        M * ηHat ^ 2 * ‖w‖ ^ 2 - M * ηHat ^ 2 * ‖w - wHat‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff2.le hlip_exp
  have hrem_nn : 0 ≤
      η * (1 - M * η ^ 2) * b (k + 1) / (2 * τ) * ‖wHatNext - (1 - τ) • w‖ ^ 2 +
        2 * ρ * b (k + 1) * ((k : ℝ) + 2) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) * ‖wNext‖ ^ 2 +
        b (k + 1) * ((k : ℝ) + 2) / 2 *
          (ω * η - M * η ^ 3 - 8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4))) *
          ‖wNext - wHatNext‖ ^ 2 := by
    have h1 : 0 ≤ 1 - M * η ^ 2 := by simp only [M]; linarith only [hM1]
    have h2 : 8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4)) ≤ 9 * ρ := by
      have hden : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 4) := by positivity
      rw [div_le_iff₀ hden]
      have hquad : 8 * ((k : ℝ) + 3) ^ 2 ≤ 9 * (((k : ℝ) + 2) * ((k : ℝ) + 4)) := by
        have hdiff : 9 * (((k : ℝ) + 2) * ((k : ℝ) + 4)) - 8 * ((k : ℝ) + 3) ^ 2 =
            (k : ℝ) * ((k : ℝ) + 6) := by ring
        have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) + 6) := by positivity
        linarith only [hdiff, hnn]
      nlinarith only [hquad, hρ]
    have h3 : 0 ≤ ω * η - M * η ^ 3 -
        8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4)) := by
      simp only [M]; linarith only [hM2, h2]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (by simp only [b]; positivity) (sq_nonneg _)
    · exact mul_nonneg (by simp only [b]; positivity) (sq_nonneg _)
    · exact mul_nonneg (by simp only [b]; positivity) (sq_nonneg _)
  have hid :
      peagPotential (a k) (b k) (c k) x₀ x w wHat -
        peagPotential (a (k + 1)) (b (k + 1)) (c (k + 1)) x₀ xNext wNext wHatNext -
        (η * (1 - M * η ^ 2) * b (k + 1) / (2 * τ) * ‖wHatNext - (1 - τ) • w‖ ^ 2 +
          2 * ρ * b (k + 1) * ((k : ℝ) + 2) / (((k : ℝ) + 3) * ((k : ℝ) + 4)) * ‖wNext‖ ^ 2 +
          b (k + 1) * ((k : ℝ) + 2) / 2 *
            (ω * η - M * η ^ 3 - 8 * ρ * ((k : ℝ) + 3) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 4))) *
            ‖wNext - wHatNext‖ ^ 2) =
      b k / τ * (τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ -
        (η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪w, wHatNext⟫_ℝ -
          ρ * (2 + τ) / (1 + τ) * ‖wNext‖ ^ 2 +
          ρ * (2 - 3 * τ - τ ^ 2) / (1 + τ) * ‖w‖ ^ 2 -
          4 * ρ / (1 + τ) * ‖w - wHat‖ ^ 2)) -
      b (k + 1) * η / (2 * τ) *
        (ω * ‖wNext - wHatNext‖ ^ 2 + ‖wNext‖ ^ 2 + (1 - M * η ^ 2) * ‖wHatNext‖ ^ 2 -
          2 * ⟪wNext, wHatNext⟫_ℝ + 2 * M * η * ηHat * ⟪wHatNext, w⟫_ℝ -
          M * ηHat ^ 2 * ‖w‖ ^ 2 - M * ηHat ^ 2 * ‖w - wHat‖ ^ 2) := by
    rw [hexp_sq, hcomm]
    simp only [peagPotential_def, a, b, c, ηHat, h1mτ_eq, h1pτ_eq, τ, Nat.cast_add, Nat.cast_one]
    field_simp [hk1.ne', hk2.ne', hk3.ne', hk4.ne']
    ring
  linarith only [hmul_T1, hmul_lip, hrem_nn, hid]

/-- **Theorem 7.3** (`\label{th:cPEAG_convergence}`, repaired):
for a PEAG2 sequence generated by `\label{eq:PEAG4NI}` with $y^{-1} = x^0$,
$\eta = \sqrt{2} / (\sqrt{17} L)$ (repaired from $\sqrt{2 / (17 L)}$),
$\tau_k = 1 / (k + 2)$, $\beta_k = 4 \rho (1 - \tau_k) / (1 + \tau_k)$, and
$\hat{\eta}_k = (1 - \tau_k) \eta$, where $\Phi = F + T$ is $\rho$-co-hypomonotone ($\rho \ge 0$),
$F$ is $L$-Lipschitz continuous ($L > 0$) with $2\sqrt{34} L \rho < 1$, and
$x^\star \in \mathrm{zer}(F + T)$, we have for all $k \ge 0$ (repaired
`\label{eq:PEAG4NI_convergence1}` without the spurious $1/3$ factor):
$$\|F(x^k) + \xi^k\|^2 \le \frac{1}{(k + 1)^2}
  \left[\frac{4}{(\eta - 4\rho)^2} \|x^0 - x^\star\|^2
    + \frac{2 (3\eta - 2\rho)}{3 (\eta - 4\rho)} \|F(x^0) + \xi^0\|^2\right].$$ -/
theorem peag2_convergence {F : H → H} {T : H → Set H} {L ρ : ℝ} {xStar : H}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hLρ : 2 * Real.sqrt 34 * L * ρ < 1)
    {x y ξ : ℕ → H}
    (hξ0 : ξ 0 ∈ T (x 0))
    (hstep0 : IsPEAG2Step F T (1 / (2 : ℝ)) (Real.sqrt 2 / (Real.sqrt 17 * L))
      ((1 - 1 / (2 : ℝ)) * (Real.sqrt 2 / (Real.sqrt 17 * L)))
      (4 * ρ * (1 - 1 / (2 : ℝ)) / (1 + 1 / (2 : ℝ)))
      (x 0) (x 0) (x 0) (y 0) (x 1) (ξ 0) (ξ 1))
    (hstep : ∀ k : ℕ, IsPEAG2Step F T (1 / (((k + 1 : ℕ) : ℝ) + 2))
      (Real.sqrt 2 / (Real.sqrt 17 * L))
      ((1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) * (Real.sqrt 2 / (Real.sqrt 17 * L)))
      (4 * ρ * (1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) / (1 + 1 / (((k + 1 : ℕ) : ℝ) + 2)))
      (x 0) (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 1)) (ξ (k + 2))) :
    let η := Real.sqrt 2 / (Real.sqrt 17 * L)
    0 < η - 4 * ρ ∧
    ∀ k : ℕ,
      ‖F (x k) + ξ k‖ ^ 2 ≤
        1 / ((k : ℝ) + 1) ^ 2 *
          (4 / (η - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
            2 * (3 * η - 2 * ρ) / (3 * (η - 4 * ρ)) * ‖F (x 0) + ξ 0‖ ^ 2) := by
  intro η
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hs34 : Real.sqrt 34 = Real.sqrt 2 * Real.sqrt 17 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hη_pos : 0 < η := by positivity
  have hη4ρ : 0 < η - 4 * ρ := by
    have hmul : 4 * ρ * (Real.sqrt 17 * L) < Real.sqrt 2 := by
      have h1 : 2 * Real.sqrt 2 * Real.sqrt 17 * L * ρ < 1 := by rw [hs34] at hLρ; linarith
      have h2 := mul_lt_mul_of_pos_left h1 hs2
      nlinarith [hsq2]
    have hdiv : 4 * ρ < η := by
      simp only [η]; rw [lt_div_iff₀ (by positivity)]; exact hmul
    linarith
  set ω : ℝ := 13 / 4
  have hω_pos : 0 < ω := by norm_num [ω]
  have hM1_eq : 2 * (1 + ω) * L ^ 2 * η ^ 2 = 1 := by
    simp only [ω, η]
    rw [div_pow, mul_pow, hsq2, hsq17]
    field_simp [hL.ne']; ring
  have hM1 : 2 * (1 + ω) * L ^ 2 * η ^ 2 ≤ 1 := hM1_eq.le
  have hM2 : 2 * (1 + ω) * L ^ 2 * η ^ 3 + 9 * ρ ≤ ω * η := by
    have h1 : 2 * (1 + ω) * L ^ 2 * η ^ 3 = η := by
      calc
        2 * (1 + ω) * L ^ 2 * η ^ 3 = (2 * (1 + ω) * L ^ 2 * η ^ 2) * η := by ring
        _ = 1 * η := by rw [hM1_eq]
        _ = η := one_mul η
    rw [h1]
    simp only [ω]
    linarith
  let yPrev : ℕ → H := fun j ↦ match j with | 0 => x 0 | m + 1 => y m
  have hξ : ∀ k, ξ k ∈ T (x k) := by
    intro k; cases k with
    | zero => exact hξ0
    | succ m =>
      cases m with
      | zero => exact hstep0.1
      | succ n => exact (hstep n).1
  have hstep_all : ∀ k : ℕ, IsPEAG2Step F T (1 / ((k : ℝ) + 2)) η
      ((1 - 1 / ((k : ℝ) + 2)) * η)
      (4 * ρ * (1 - 1 / ((k : ℝ) + 2)) / (1 + 1 / ((k : ℝ) + 2)))
      (x 0) (yPrev k) (x k) (y k) (x (k + 1)) (ξ k) (ξ (k + 1)) := by
    intro k; cases k with
    | zero => simpa [yPrev, η] using hstep0
    | succ m => simpa [yPrev, η] using hstep m
  set M := 2 * (1 + ω) * L ^ 2
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  let a : ℕ → ℝ := fun j ↦ b j / 2 * (η * ((j : ℝ) + 1) - 4 * ρ * (j : ℝ) +
    2 * ρ * ((j : ℝ) - 1) / ((j : ℝ) + 3))
  let c : ℕ → ℝ := fun j ↦ b j / 2 * (M * η ^ 3 * ((j : ℝ) + 1) +
    8 * ρ * ((j : ℝ) + 2) ^ 2 / ((j : ℝ) + 3))
  let V : ℕ → ℝ := fun k ↦
    peagPotential (a k) (b k) (c k) (x 0) (x k) (F (x k) + ξ k) (F (yPrev k) + ξ k)
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦
    peag2_potential_descent hΦ_chm hF_lip hρ hη_pos hω_pos hM1 hM2 k (hξ k) (hstep_all k)
  refine ⟨hη4ρ, fun k ↦ ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hV_le : V k ≤ V 0 := hV_anti (Nat.zero_le k)
  have hV0 : V 0 = (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2 := by
    simp only [V, peagPotential_def, a, b, c, yPrev, Nat.cast_zero, zero_add, sub_self,
      inner_zero_right, mul_zero, add_zero, norm_zero, sq]
    ring
  have hw_chm : -ρ * ‖F (x k) + ξ k‖ ^ 2 ≤ ⟪F (x k) + ξ k, x k - xStar⟫_ℝ := by
    have hwk : F (x k) + ξ k ∈ compositeOp F T (x k) := mem_compositeOp_iff.mpr ⟨ξ k, hξ k, rfl⟩
    simpa only [sub_zero] using hΦ_chm hwk hxStar
  have hV_lower : (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 -
      1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤ V k := by
    have hy := anchor_inner_young_le (c := η - 4 * ρ) (b := b k) hη4ρ
      (F (x k) + ξ k) (x 0) (x k) xStar
    have h3 : -(b k * ρ * ‖F (x k) + ξ k‖ ^ 2) ≤ b k * ⟪F (x k) + ξ k, x k - xStar⟫_ℝ := by
      nlinarith
    have hc_nn : 0 ≤ c k * ‖(F (x k) + ξ k) - (F (yPrev k) + ξ k)‖ ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _)
      simp only [c, b, M]; positivity
    have ha_ge : (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 ≤
        a k - b k * ρ - (η - 4 * ρ) * (b k) ^ 2 / 4 := by
      have hdiff : a k - b k * ρ - (η - 4 * ρ) * (b k) ^ 2 / 4 -
          (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 =
          ρ * ((k : ℝ) + 1) * (2 * (k : ℝ) + 2) / ((k : ℝ) + 3) := by
        simp only [a, b]; field_simp [hk3.ne']; ring
      have hnn : 0 ≤ ρ * ((k : ℝ) + 1) * (2 * (k : ℝ) + 2) / ((k : ℝ) + 3) := by positivity
      linarith
    have ha_mul : (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 ≤
        (a k - b k * ρ - (η - 4 * ρ) * (b k) ^ 2 / 4) * ‖F (x k) + ξ k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ha_ge (sq_nonneg _)
    simp only [V, peagPotential_def]
    linarith
  have hcomb : (η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 ≤
      1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 + (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 / ((η - 4 * ρ) * ((k : ℝ) + 1) ^ 2) by
    positivity)
  have hL_eq : 4 / ((η - 4 * ρ) * ((k : ℝ) + 1) ^ 2) *
      ((η - 4 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2) =
      ‖F (x k) + ξ k‖ ^ 2 := by
    field_simp [hη4ρ.ne', hk1.ne']
  have hR_eq : 4 / ((η - 4 * ρ) * ((k : ℝ) + 1) ^ 2) *
      (1 / (η - 4 * ρ) * ‖x 0 - xStar‖ ^ 2 + (η / 2 - ρ / 3) * ‖F (x 0) + ξ 0‖ ^ 2) =
      1 / ((k : ℝ) + 1) ^ 2 *
        (4 / (η - 4 * ρ) ^ 2 * ‖x 0 - xStar‖ ^ 2 +
          2 * (3 * η - 2 * ρ) / (3 * (η - 4 * ρ)) * ‖F (x 0) + ξ 0‖ ^ 2) := by
    field_simp [hη4ρ.ne', hk1.ne']; ring
  linarith

end PEAG2

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `peag2_convergence` (`IsPEAG2Step`)
on `ℝ` with `F = id`, `T = 0`, `L = 1`, `ρ = 0`, `η = Real.sqrt 2 / (Real.sqrt 17 * 1)`,
and non-stationary `x 0 = 1`. -/
theorem peag2_nonempty_witness :
    let F : ℝ → ℝ := id
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let L : ℝ := 1
    let ρ : ℝ := 0
    let η : ℝ := Real.sqrt 2 / (Real.sqrt 17 * 1)
    let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ηHat : ℕ → ℝ := fun k ↦ (1 - τ k) * η
    let β : ℕ → ℝ := fun k ↦ 4 * ρ * (1 - τ k) / (1 + τ k)
    let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun k s ↦
      let xCur := s.1; let yPrevCur := s.2
      let yCur := xCur + τ k * (1 - xCur) - (ηHat k - β k) * F yPrevCur
      let xNext := xCur + τ k * (1 - xCur) - η * F yCur + β k * F yPrevCur
      (xNext, yCur)
    let state : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (1, 1) step k
    let x : ℕ → ℝ := fun k ↦ (state k).1
    let yPrev : ℕ → ℝ := fun k ↦ (state k).2
    let y : ℕ → ℝ := fun k ↦ x k + τ k * (1 - x k) - (ηHat k - β k) * F (yPrev k)
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (0 : ℝ) < L ∧ 0 ≤ ρ ∧ 2 * Real.sqrt 34 * L * ρ < 1 ∧
    x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ (0 : ℝ) ∈ T (x 0) ∧
    IsPEAG2Step F T (1 / (2 : ℝ)) (Real.sqrt 2 / (Real.sqrt 17 * L))
      ((1 - 1 / (2 : ℝ)) * (Real.sqrt 2 / (Real.sqrt 17 * L)))
      (4 * ρ * (1 - 1 / (2 : ℝ)) / (1 + 1 / (2 : ℝ)))
      (x 0) (x 0) (x 0) (y 0) (x 1) 0 0 ∧
    ∀ k : ℕ, IsPEAG2Step F T (1 / (((k + 1 : ℕ) : ℝ) + 2))
      (Real.sqrt 2 / (Real.sqrt 17 * L))
      ((1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) * (Real.sqrt 2 / (Real.sqrt 17 * L)))
      (4 * ρ * (1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) / (1 + 1 / (((k + 1 : ℕ) : ℝ) + 2)))
      (x 0) (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) 0 0 := by
  intro F T L ρ η τ ηHat β step state x yPrev y
  have hx0 : x 0 = 1 := rfl
  refine ⟨fun u v s t hs ht ↦ ?_, fun u v ↦ ?_, ?_,
    by norm_num [L], by norm_num [ρ], by norm_num [L, ρ],
    by norm_num [hx0], by norm_num [F, hx0], rfl, ?_, fun k ↦ ?_⟩
  · rw [mem_compositeOp_iff] at hs ht
    rcases hs with ⟨ξ₁, hξ₁, rfl⟩
    rcases ht with ⟨ξ₂, hξ₂, rfl⟩
    have e1 : ξ₁ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ₁
    have e2 : ξ₂ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ₂
    subst e1; subst e2
    simp only [F, id_eq, add_zero, ρ, zero_mul, neg_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u - v)]
  · simp only [F, id_eq, L, one_mul, le_refl]
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · refine ⟨rfl, ?_, ?_⟩
    · dsimp only [y, τ, ηHat, β, η, F]
      rw [hx0, show yPrev 0 = 1 from rfl]
      norm_num
    · change x 0 + τ 0 * (1 - x 0) - η * F (y 0) + β 0 * F (yPrev 0) = _
      dsimp only [τ, ηHat, β, η, F]
      rw [hx0, show yPrev 0 = 1 from rfl]
      norm_num
  · refine ⟨rfl, ?_, ?_⟩
    · change x (k + 1) + τ (k + 1) * (1 - x (k + 1)) -
        (ηHat (k + 1) - β (k + 1)) * F (y k) = _
      simp only [hx0, add_zero, smul_eq_mul, τ, ηHat, β, η, L]
    · change x (k + 1) + τ (k + 1) * (1 - x (k + 1)) -
        η * F (y (k + 1)) + β (k + 1) * F (y k) = _
      simp only [hx0, add_zero, smul_eq_mul, τ, β, η, L]

end Witnesses

end Papers.arxiv_2303_17192
