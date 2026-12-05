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

import Papers.arxiv_2303_17192.NesterovAEG

/-!
# Nesterov's Accelerated Past-Extragradient Method (Section 8.2)

Formalization of Section 8.2 of Quoc Tran-Dinh's survey *Sublinear
Convergence Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments*
(`arXiv:2303.17192v1`):

- Scheme `\label{eq:APEG4NI}` with $z^0 = y^0$, $\hat{w}^{-1} = 0$, $t_k = k + 2$,
  $\eta = 2 (3\gamma + 2\rho)$, $\hat{\eta}_k = \frac{t_k - 1}{t_k} \eta$,
  $\theta_k = \frac{t_k - 1}{t_{k+1}}$, $\nu_k = \frac{t_k}{t_{k+1}}$, and
  $16 L^2 (3 (3\gamma + 2\rho)^2 + \gamma (2\gamma + \rho)) \le 1$.
- Existence lemma `apeg_exists_gamma` under $8\sqrt{3} L \rho < 1$.
- Potential function `\label{eq:APEG4NI_potential_func}`, one-step descent for $k \ge 1$, and
  direct base bound $\hat{\mathcal{P}}_1 \le \|y^0 - x^\star\|^2$ at $k = 0$.
- **Theorem 8.2** (`\label{th:APEG4NI_convergence}`, exact verbatim bound):
  $$\|F(x^k) + \xi^k\|^2 \le \frac{4 \|y^0 - x^\star\|^2}{\gamma^2 (k + 2)(k + 4)}.$$

## Main declarations

- `Papers.arxiv_2303_17192.IsAPEGStep`,
  `Papers.arxiv_2303_17192.isAPEGStep_iff_setResolvent`,
  `Papers.arxiv_2303_17192.apegPotential`
- `Papers.arxiv_2303_17192.apeg_exists_gamma`,
  `Papers.arxiv_2303_17192.apeg_potential_descent`
- `Papers.arxiv_2303_17192.apeg_convergence` (Theorem 8.2)
- `Papers.arxiv_2303_17192.apeg_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 8.2:
  - `\label{eq:APEG4NI}`, `\label{eq:APEG4NI_potential_func}`:
    `IsAPEGStep`, `isAPEGStep_iff_setResolvent`, `apegPotential`
  - `\label{eq:APEG4NI_proof8_c}`: `apeg_potential_descent`
  - `\label{th:APEG4NI_convergence}`: `apeg_exists_gamma`, `apeg_convergence`

## Formalization notes

None (the formalization follows algorithm `\label{eq:APEG4NI}` directly, where
$\hat{w}^k = F(y^k) + \xi^k$, under which Theorem 8.2 holds verbatim for all $k \ge 0$; see
`Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`)).
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section APEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of Nesterov's accelerated past-extragradient method (APEG):
$\xi_k \in T(x_k)$, $x_k = y_k - \eta (F(y_k) + \xi_k) + \hat{\eta}_k \hat{w}_{k-1}$,
$z_{k+1} = x_k - \gamma (F(y_k) + \xi_k)$, and
$y_{k+1} = z_{k+1} + \theta_k (z_{k+1} - z_k) + \nu_k (y_k - z_{k+1})$. -/
def IsAPEGStep (F : H → H) (T : H → Set H) (η ηHat γ θ ν : ℝ)
    (wHatPrev y z x ξ zNext yNext : H) : Prop :=
  ξ ∈ T x ∧
    x = y - η • (F y + ξ) + ηHat • wHatPrev ∧
    zNext = x - γ • (F y + ξ) ∧
    yNext = zNext + θ • (zNext - z) + ν • (y - zNext)

/-- Definitional unfolding of `IsAPEGStep`. -/
theorem isAPEGStep_def (F : H → H) (T : H → Set H) (η ηHat γ θ ν : ℝ)
    (wHatPrev y z x ξ zNext yNext : H) :
    IsAPEGStep F T η ηHat γ θ ν wHatPrev y z x ξ zNext yNext ↔
      ξ ∈ T x ∧
        x = y - η • (F y + ξ) + ηHat • wHatPrev ∧
        zNext = x - γ • (F y + ξ) ∧
        yNext = zNext + θ • (zNext - z) + ν • (y - zNext) := Iff.rfl

/-- Equivalence of `IsAPEGStep` with the resolvent formulation `\label{eq:APEG4NI}` for `η ≠ 0`,
with `wHat = η⁻¹ • (y - x + ηHat • wHatPrev)`. -/
theorem isAPEGStep_iff_setResolvent {F : H → H} {T : H → Set H} {η ηHat γ θ ν : ℝ}
    (hη : η ≠ 0) {wHatPrev y z x zNext yNext : H} :
    (∃ ξ, IsAPEGStep F T η ηHat γ θ ν wHatPrev y z x ξ zNext yNext) ↔
      x ∈ MonotoneOperator.setResolvent T η (y - η • F y + ηHat • wHatPrev) ∧
      let wHat := η⁻¹ • (y - x + ηHat • wHatPrev)
      zNext = x - γ • wHat ∧ yNext = zNext + θ • (zNext - z) + ν • (y - zNext) := by
  simp only [IsAPEGStep, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ξ, hξ, hx, hzNext, hyNext⟩
    have hw : F y + ξ = η⁻¹ • (y - x + ηHat • wHatPrev) := by
      have hsub : η • (F y + ξ) = y - x + ηHat • wHatPrev := by rw [hx]; abel
      have hinv := congrArg (η⁻¹ • ·) hsub
      rwa [smul_smul, inv_mul_cancel₀ hη, one_smul] at hinv
    refine ⟨⟨ξ, hξ, ?_⟩, ?_, hyNext⟩
    · rw [hx, smul_add]; abel
    · rw [← hw]; exact hzNext
  · rintro ⟨⟨ξ, hξ, hxres⟩, hzNext, hyNext⟩
    have hx : x = y - η • (F y + ξ) + ηHat • wHatPrev := by
      have h1 : x = y - η • F y + ηHat • wHatPrev - η • ξ := eq_sub_of_add_eq hxres
      rw [h1, smul_add]; abel
    have hw : η⁻¹ • (y - x + ηHat • wHatPrev) = F y + ξ := by
      have hsub : η • (F y + ξ) = y - x + ηHat • wHatPrev := by rw [hx]; abel
      have hinv := congrArg (η⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ hη, one_smul] at hinv
      exact hinv.symm
    refine ⟨ξ, hξ, hx, ?_, hyNext⟩
    rw [← hw]; exact hzNext

/-- Potential function `\label{eq:APEG4NI_potential_func}` for APEG:
$$\hat{\mathcal{P}}_k = a_k \|w^{k-1}\|^2 + b_k \langle w^{k-1}, z^k - y^k \rangle
  + \|z^k + t_k (y^k - z^k) - x^\star\|^2 + c_k \|w^{k-1} - \hat{w}^{k-1}\|^2.$$ -/
def apegPotential (a b c t : ℝ) (xStar wPrev wHatPrev y z : H) : ℝ :=
  a * ‖wPrev‖ ^ 2 + b * ⟪wPrev, z - y⟫_ℝ + ‖z + t • (y - z) - xStar‖ ^ 2 +
    c * ‖wPrev - wHatPrev‖ ^ 2

/-- Definitional unfolding of `apegPotential`. -/
theorem apegPotential_def (a b c t : ℝ) (xStar wPrev wHatPrev y z : H) :
    apegPotential a b c t xStar wPrev wHatPrev y z =
      a * ‖wPrev‖ ^ 2 + b * ⟪wPrev, z - y⟫_ℝ + ‖z + t • (y - z) - xStar‖ ^ 2 +
        c * ‖wPrev - wHatPrev‖ ^ 2 := rfl

/-- Existence of a positive parameter `γ > 0` satisfying the APEG stepsize condition
$16 L^2 (3 (3\gamma + 2\rho)^2 + \gamma (2\gamma + \rho)) \le 1$ whenever
$8\sqrt{3} L \rho < 1$, $L > 0$, and $\rho \ge 0$ (Theorem 8.2). -/
theorem apeg_exists_gamma {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ)
    (hLρ : 8 * Real.sqrt 3 * L * ρ < 1) :
    ∃ γ : ℝ, 0 < γ ∧ 16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1 := by
  have h192 : 192 * L ^ 2 * ρ ^ 2 < 1 := by
    have hnonneg : 0 ≤ 8 * Real.sqrt 3 * L * ρ := by positivity
    have hsq : (8 * Real.sqrt 3 * L * ρ) ^ 2 < 1 ^ 2 := by nlinarith
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [mul_pow (8 * Real.sqrt 3) (L * ρ) 2]
  let γ : ℝ := min 1 ((1 - 192 * L ^ 2 * ρ ^ 2) / (16 * L ^ 2 * (37 * ρ + 29) + 1))
  have hden_pos : 0 < 16 * L ^ 2 * (37 * ρ + 29) + 1 := by positivity
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos (by linarith) hden_pos)
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_le_frac : γ ≤ (1 - 192 * L ^ 2 * ρ ^ 2) / (16 * L ^ 2 * (37 * ρ + 29) + 1) :=
    min_le_right _ _
  have hlin : (16 * L ^ 2 * (37 * ρ + 29) + 1) * γ ≤ 1 - 192 * L ^ 2 * ρ ^ 2 := by
    rwa [mul_comm, ← le_div_iff₀ hden_pos]
  have hγ_sq : γ ^ 2 ≤ γ := by nlinarith
  have hquad : 16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) =
      192 * L ^ 2 * ρ ^ 2 + 16 * L ^ 2 * (29 * γ ^ 2 + 37 * ρ * γ) := by ring
  have hpoly : 29 * γ ^ 2 + 37 * ρ * γ ≤ (37 * ρ + 29) * γ := by nlinarith
  have hmul : 16 * L ^ 2 * (29 * γ ^ 2 + 37 * ρ * γ) ≤ 16 * L ^ 2 * (37 * ρ + 29) * γ := by
    have hnn : 0 ≤ 16 * L ^ 2 := by positivity
    nlinarith
  refine ⟨γ, hγ_pos, ?_⟩
  linarith

/-- One-step potential descent for APEG at any step $k$ where
$z_k = x_{k-1} - \gamma \hat{w}_{k-1}$ and $w_{k-1} \in \Phi(x_{k-1})$ (so all $k \ge 1$). -/
theorem apeg_potential_descent {F : H → H} {T : H → Set H} {L ρ γ : ℝ} {xStar : H}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hL : 0 < L) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hcond : 16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1)
    (k : ℕ) {xPrev wPrev wHatPrev y z x ξ zNext yNext : H}
    (hwPrev_mem : wPrev ∈ compositeOp F T xPrev)
    (hz : z = xPrev - γ • wHatPrev)
    (hstep : IsAPEGStep F T (2 * (3 * γ + 2 * ρ))
      ((((k : ℝ) + 2) - 1) * (2 * (3 * γ + 2 * ρ)) / ((k : ℝ) + 2))
      γ ((((k : ℝ) + 2) - 1) / (((k + 1 : ℕ) : ℝ) + 2))
      (((k : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 2))
      wHatPrev y z x ξ zNext yNext) :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
    let η : ℝ := 2 * (3 * γ + 2 * ρ)
    let b : ℕ → ℝ := fun j ↦ γ * ((j : ℝ) + 1) * ((j : ℝ) + 2)
    let a : ℕ → ℝ := fun j ↦ b j * (2 * γ * t j + η) / (4 * t j)
    let c : ℕ → ℝ := fun j ↦ b j * (γ * t j + 5 * η * (t j - 1)) / (2 * t j)
    apegPotential (a (k + 1)) (b (k + 1)) (c (k + 1)) (t (k + 1)) xStar
        (F x + ξ) (F y + ξ) yNext zNext ≤
      apegPotential (a k) (b k) (c k) (t k) xStar wPrev wHatPrev y z := by
  intro t η b a c
  obtain ⟨hξ, hx, hzNext, hyNext⟩ := hstep
  set β : ℝ := 3 * γ + 2 * ρ
  set tk : ℝ := t k
  set tk1 : ℝ := t (k + 1)
  set θ : ℝ := (tk - 1) / tk1
  set ν : ℝ := tk / tk1
  set ηHat : ℝ := (tk - 1) * η / tk
  set M : ℝ := 12 * L ^ 2
  have hβ_pos : 0 < β := by simp only [β]; linarith
  have hη_pos : 0 < η := by simp only [η]; linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have htk : 0 < tk := by simp only [tk, t]; positivity
  have htk1 : 0 < tk1 := by simp only [tk1, t]; positivity
  have htk_m1 : 0 < tk - 1 := by simp only [tk, t]; linarith
  have hθ_pos : 0 < θ := div_pos htk_m1 htk1
  have hν_pos : 0 < ν := div_pos htk htk1
  have hηHat_pos : 0 < ηHat := by positivity
  have hM_pos : 0 < M := by positivity
  have hθ_id : tk - 1 = tk1 * θ := by simp only [θ]; field_simp [htk1.ne']
  have hν_id : tk = tk1 * ν := by simp only [ν]; field_simp [htk1.ne']
  have hb_id : b (k + 1) * θ = b k := by
    simp only [b, θ, tk, tk1, t, Nat.cast_add, Nat.cast_one]
    field_simp [htk1.ne']; ring
  set w := F x + ξ
  set wHat := F y + ξ
  have hw_mem : w ∈ compositeOp F T x := mem_compositeOp_iff.mpr ⟨ξ, hξ, rfl⟩
  have hdiff_id :
      apegPotential (a k) (b k) (c k) tk xStar wPrev wHatPrev y z -
        apegPotential (a (k + 1)) (b (k + 1)) (c (k + 1)) tk1 xStar w wHat yNext zNext =
      a k * ‖wPrev‖ ^ 2 - a (k + 1) * ‖w‖ ^ 2 +
        c k * ‖wPrev - wHatPrev‖ ^ 2 - c (k + 1) * ‖w - wHat‖ ^ 2 +
        b k * ⟪w - wPrev, zNext - z⟫_ℝ +
        b (k + 1) * ⟪ν • w - θ • wPrev, y - zNext⟫_ℝ := by
    have h0 := aeg_potential_diff_id (a := a k) (aNext := a (k + 1)) hθ_id hν_id hb_id
      xStar wPrev w y z zNext yNext hyNext
    simp only [apegPotential_def, aegPotential_def] at h0 ⊢
    linarith
  have hchm_bound :
      -((2 * γ + ρ) * ‖w - wPrev‖ ^ 2) - γ / 2 * ‖w - wHat‖ ^ 2 -
          γ / 2 * ‖wPrev - wHatPrev‖ ^ 2 ≤
        ⟪w - wPrev, zNext - z⟫_ℝ := by
    have hm := hΦ_chm hw_mem hwPrev_mem
    have hdz : zNext - z = (x - xPrev) - γ • (w - wPrev) +
        γ • ((w - wHat) - (wPrev - wHatPrev)) := by
      rw [hzNext, hz]; simp only [w, wHat]; module
    have hdz_inner : ⟪w - wPrev, zNext - z⟫_ℝ =
        ⟪w - wPrev, x - xPrev⟫_ℝ - γ * ‖w - wPrev‖ ^ 2 +
          γ * (⟪w - wPrev, w - wHat⟫_ℝ - ⟪w - wPrev, wPrev - wHatPrev⟫_ℝ) := by
      rw [hdz, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right]
    have h3 : -(‖w - wPrev‖ ^ 2 + 1 / 2 * ‖w - wHat‖ ^ 2 + 1 / 2 * ‖wPrev - wHatPrev‖ ^ 2) ≤
        ⟪w - wPrev, w - wHat⟫_ℝ - ⟪w - wPrev, wPrev - wHatPrev⟫_ℝ := by
      have h1a : -(⟪w - wPrev, w - wHat⟫_ℝ) ≤
          1 / 2 * ‖w - wPrev‖ ^ 2 + 1 / 2 * ‖w - wHat‖ ^ 2 := by
        have hy := two_inner_le_young zero_lt_one (-(w - wPrev)) (w - wHat)
        rw [inner_neg_left, norm_neg] at hy; linarith
      have h2a : ⟪w - wPrev, wPrev - wHatPrev⟫_ℝ ≤
          1 / 2 * ‖w - wPrev‖ ^ 2 + 1 / 2 * ‖wPrev - wHatPrev‖ ^ 2 := by
        have hy := two_inner_le_young zero_lt_one (w - wPrev) (wPrev - wHatPrev); linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3 hγ.le
    have hmul_eq : γ * -(‖w - wPrev‖ ^ 2 + 1 / 2 * ‖w - wHat‖ ^ 2 +
          1 / 2 * ‖wPrev - wHatPrev‖ ^ 2) =
        -(γ * ‖w - wPrev‖ ^ 2) - γ / 2 * ‖w - wHat‖ ^ 2 -
          γ / 2 * ‖wPrev - wHatPrev‖ ^ 2 := by ring
    linarith
  have hyz : y - zNext = γ • w + η • wHat - ηHat • wPrev +
      γ • (wHat - w) - ηHat • (wHatPrev - wPrev) := by
    have h1 : y - x = η • wHat - ηHat • wHatPrev := by rw [hx]; simp only [wHat]; abel
    have h2 : x - zNext = γ • wHat := by rw [hzNext]; simp only [wHat]; abel
    calc
      y - zNext = (y - x) + (x - zNext) := by abel
      _ = (η • wHat - ηHat • wHatPrev) + γ • wHat := by rw [h1, h2]
      _ = γ • w + η • wHat - ηHat • wPrev + γ • (wHat - w) - ηHat • (wHatPrev - wPrev) := by
          module
  have hterm3 :
      γ * ν * ‖w‖ ^ 2 + ηHat * θ * ‖wPrev‖ ^ 2 - (ηHat * ν + γ * θ) * ⟪w, wPrev⟫_ℝ -
          η * θ * ⟪wHat, wPrev⟫_ℝ + η * ν * ⟪w, wHat⟫_ℝ -
          β / (2 * ν) * ‖ν • w - θ • wPrev‖ ^ 2 -
          γ ^ 2 * ν / β * ‖w - wHat‖ ^ 2 -
          ηHat ^ 2 * ν / β * ‖wPrev - wHatPrev‖ ^ 2 ≤
        ⟪ν • w - θ • wPrev, y - zNext⟫_ℝ := by
    set u := ν • w - θ • wPrev
    have hsplit_inner : ⟪u, y - zNext⟫_ℝ =
        ⟪u, γ • w + η • wHat - ηHat • wPrev⟫_ℝ +
          ⟪u, γ • (wHat - w)⟫_ℝ - ⟪u, ηHat • (wHatPrev - wPrev)⟫_ℝ := by
      rw [hyz, inner_sub_right, inner_add_right]
    have hbase : ⟪u, γ • w + η • wHat - ηHat • wPrev⟫_ℝ =
        γ * ν * ‖w‖ ^ 2 + ηHat * θ * ‖wPrev‖ ^ 2 - (ηHat * ν + γ * θ) * ⟪w, wPrev⟫_ℝ -
          η * θ * ⟪wHat, wPrev⟫_ℝ + η * ν * ⟪w, wHat⟫_ℝ := by
      simp only [u]
      rw [inner_sub_left, inner_sub_right, inner_add_right, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm w wPrev, real_inner_comm wHat wPrev]
      ring
    have hy_a : -(⟪u, γ • (wHat - w)⟫_ℝ) ≤
        β / (4 * ν) * ‖u‖ ^ 2 + γ ^ 2 * ν / β * ‖w - wHat‖ ^ 2 := by
      have h1 := two_inner_le_young (show 0 < β / (2 * ν) by positivity) (-u) (γ • (wHat - w))
      rw [inner_neg_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_sub_rev wHat w] at h1
      have hcomb : β / (2 * ν) * ‖u‖ ^ 2 + γ ^ 2 * ‖w - wHat‖ ^ 2 / (β / (2 * ν)) =
          2 * (β / (4 * ν) * ‖u‖ ^ 2 + γ ^ 2 * ν / β * ‖w - wHat‖ ^ 2) := by
        field_simp [hβ_pos.ne', hν_pos.ne']; ring
      linarith
    have hy_b : ⟪u, ηHat • (wHatPrev - wPrev)⟫_ℝ ≤
        β / (4 * ν) * ‖u‖ ^ 2 + ηHat ^ 2 * ν / β * ‖wPrev - wHatPrev‖ ^ 2 := by
      have h1 := two_inner_le_young (show 0 < β / (2 * ν) by positivity) u
        (ηHat • (wHatPrev - wPrev))
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev wHatPrev wPrev] at h1
      have hcomb : β / (2 * ν) * ‖u‖ ^ 2 + ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2 / (β / (2 * ν)) =
          2 * (β / (4 * ν) * ‖u‖ ^ 2 + ηHat ^ 2 * ν / β * ‖wPrev - wHatPrev‖ ^ 2) := by
        field_simp [hβ_pos.ne', hν_pos.ne']; ring
      linarith
    have hβ_sum : β / (4 * ν) * ‖u‖ ^ 2 + β / (4 * ν) * ‖u‖ ^ 2 = β / (2 * ν) * ‖u‖ ^ 2 := by
      field_simp [hν_pos.ne']; ring
    linarith
  have hlip_raw : ‖w - wHat‖ ^ 2 ≤
      2 * L ^ 2 * ‖η • wHat - ηHat • wPrev‖ ^ 2 +
        2 * L ^ 2 * ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2 := by
    have hdw : w - wHat = F x - F y := by simp only [w, wHat]; abel
    have hxy : x - y = -((η • wHat - ηHat • wPrev) + ηHat • (wPrev - wHatPrev)) := by
      rw [hx]; simp only [wHat]; module
    have hl := hF_lip.norm_sub_sq_le x y
    rw [← hdw, hxy, norm_neg] at hl
    have htri := norm_add_sq_le_young zero_lt_one (η • wHat - ηHat • wPrev)
      (ηHat • (wPrev - wHatPrev))
    norm_num at htri
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at htri
    have hmul := mul_le_mul_of_nonneg_left htri (sq_nonneg L)
    linarith
  have hlip_exp :
      5 * ‖w - wHat‖ ^ 2 + ‖w‖ ^ 2 + (1 - M * η ^ 2) * ‖wHat‖ ^ 2 -
        2 * (1 - M * η * ηHat) * ⟪w, wHat⟫_ℝ - 2 * M * η * ηHat * ⟪wHat, w - wPrev⟫_ℝ -
        M * ηHat ^ 2 * ‖wPrev‖ ^ 2 - M * ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hlip_raw (show (0 : ℝ) ≤ 6 by norm_num)
    have hL1 := norm_sub_sq_real w wHat
    have hR1 := norm_sub_sq_real (η • wHat) (ηHat • wPrev)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hR1
    rw [inner_sub_right, real_inner_comm w wHat]
    have hR2 : 6 * (2 * L ^ 2 * ‖η • wHat - ηHat • wPrev‖ ^ 2 +
          2 * L ^ 2 * ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2) =
        M * η ^ 2 * ‖wHat‖ ^ 2 - 2 * M * η * ηHat * ⟪wHat, wPrev⟫_ℝ +
          M * ηHat ^ 2 * ‖wPrev‖ ^ 2 + M * ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2 := by
      rw [hR1]; simp only [M]; ring
    rw [hR2] at hmul
    have h5 : 6 * ‖w - wHat‖ ^ 2 =
        5 * ‖w - wHat‖ ^ 2 + (‖w‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ + ‖wHat‖ ^ 2) := by
      rw [hL1]; ring
    linarith
  have hMη_le : M * η ^ 2 ≤ 1 := by
    have h1 : 48 * L ^ 2 * (3 * γ + 2 * ρ) ^ 2 ≤
        16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) := by
      have hnn : 0 ≤ 16 * L ^ 2 * (γ * (2 * γ + ρ)) := by positivity
      linarith
    have h2 : M * η ^ 2 = 48 * L ^ 2 * (3 * γ + 2 * ρ) ^ 2 := by simp only [M, η]; ring
    linarith
  have hsq_u : ‖ν • w - θ • wPrev‖ ^ 2 =
      ν ^ 2 * ‖w‖ ^ 2 - 2 * ν * θ * ⟪w, wPrev⟫_ℝ + θ ^ 2 * ‖wPrev‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsq_wp : ‖w - wPrev‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wPrev⟫_ℝ + ‖wPrev‖ ^ 2 :=
    norm_sub_sq_real w wPrev
  have hsq_wh : ‖w - wHat‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ + ‖wHat‖ ^ 2 :=
    norm_sub_sq_real w wHat
  have hbk_pos : 0 < b k := by simp only [b]; positivity
  have hbk1_pos : 0 < b (k + 1) := by simp only [b]; positivity
  have hcoeff_lip : 0 < b k / (2 * M * ηHat) := by positivity
  have hmul_chm := mul_le_mul_of_nonneg_left hchm_bound hbk_pos.le
  have hmul_t3 := mul_le_mul_of_nonneg_left hterm3 hbk1_pos.le
  have hmul_lip : b k / (2 * M * ηHat) *
      (5 * ‖w - wHat‖ ^ 2 + ‖w‖ ^ 2 + (1 - M * η ^ 2) * ‖wHat‖ ^ 2 -
        2 * (1 - M * η * ηHat) * ⟪w, wHat⟫_ℝ - 2 * M * η * ηHat * ⟪wHat, w - wPrev⟫_ℝ -
        M * ηHat ^ 2 * ‖wPrev‖ ^ 2 - M * ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff_lip.le hlip_exp
  have hc_rem_nn : 0 ≤ b k / (2 * θ) *
      ((1 - 2 * L ^ 2 * η ^ 2) * ν / (2 * L ^ 2 * η) - γ * θ - 4 * γ ^ 2 * ν / η) - c (k + 1) := by
    have hmain : 5 * η + 2 * γ + 4 * γ ^ 2 / η ≤ (1 - 2 * L ^ 2 * η ^ 2) / (2 * L ^ 2 * η) := by
      have hden : 0 < 2 * L ^ 2 * η := by positivity
      rw [le_div_iff₀ hden]
      have hid_cond : (5 * η + 2 * γ + 4 * γ ^ 2 / η) * (2 * L ^ 2 * η) + 2 * L ^ 2 * η ^ 2 =
          16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) := by
        simp only [η]; field_simp [hη_pos.ne']; ring
      linarith
    have hdiff_c :
        b k / (2 * θ) *
          ((1 - 2 * L ^ 2 * η ^ 2) * ν / (2 * L ^ 2 * η) - γ * θ - 4 * γ ^ 2 * ν / η) -
          c (k + 1) =
        b k * ν / (2 * θ) *
          ((1 - 2 * L ^ 2 * η ^ 2) / (2 * L ^ 2 * η) - (5 * η + 2 * γ + 4 * γ ^ 2 / η)) := by
      simp only [b, c, θ, ν, tk, tk1, t, Nat.cast_add, Nat.cast_one]
      have h1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'
      have h1_ne' : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
      have h2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      have h3_ne : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
      have h3_ne' : (k : ℝ) + 3 ≠ 0 := by positivity
      have hsub_ne : (k : ℝ) + 2 - 1 ≠ 0 := by linarith
      field_simp [hL.ne', hη_pos.ne', h1_ne, h1_ne', h2_ne, h3_ne, h3_ne', hsub_ne]
      ring
    rw [hdiff_c]
    exact mul_nonneg (by positivity) (by linarith)
  have hrem_nn :
      0 ≤ (b k / (2 * θ) *
          ((1 - 2 * L ^ 2 * η ^ 2) * ν / (2 * L ^ 2 * η) - γ * θ - 4 * γ ^ 2 * ν / η) -
          c (k + 1)) * ‖w - wHat‖ ^ 2 :=
    mul_nonneg hc_rem_nn (sq_nonneg _)
  have hid :
      a k * ‖wPrev‖ ^ 2 - a (k + 1) * ‖w‖ ^ 2 +
          c k * ‖wPrev - wHatPrev‖ ^ 2 - c (k + 1) * ‖w - wHat‖ ^ 2 +
          b k * (-((2 * γ + ρ) * ‖w - wPrev‖ ^ 2) - γ / 2 * ‖w - wHat‖ ^ 2 -
            γ / 2 * ‖wPrev - wHatPrev‖ ^ 2) +
          b (k + 1) * (γ * ν * ‖w‖ ^ 2 + ηHat * θ * ‖wPrev‖ ^ 2 -
            (ηHat * ν + γ * θ) * ⟪w, wPrev⟫_ℝ - η * θ * ⟪wHat, wPrev⟫_ℝ +
            η * ν * ⟪w, wHat⟫_ℝ - β / (2 * ν) * ‖ν • w - θ • wPrev‖ ^ 2 -
            γ ^ 2 * ν / β * ‖w - wHat‖ ^ 2 - ηHat ^ 2 * ν / β * ‖wPrev - wHatPrev‖ ^ 2) +
          b k / (2 * M * ηHat) *
            (5 * ‖w - wHat‖ ^ 2 + ‖w‖ ^ 2 + (1 - M * η ^ 2) * ‖wHat‖ ^ 2 -
              2 * (1 - M * η * ηHat) * ⟪w, wHat⟫_ℝ - 2 * M * η * ηHat * ⟪wHat, w - wPrev⟫_ℝ -
              M * ηHat ^ 2 * ‖wPrev‖ ^ 2 - M * ηHat ^ 2 * ‖wPrev - wHatPrev‖ ^ 2) =
        (b k / (2 * θ) *
          ((1 - 2 * L ^ 2 * η ^ 2) * ν / (2 * L ^ 2 * η) - γ * θ - 4 * γ ^ 2 * ν / η) -
          c (k + 1)) * ‖w - wHat‖ ^ 2 := by
    rw [hsq_u, hsq_wp, hsq_wh, inner_sub_right, real_inner_comm w wHat]
    simp only [a, b, c, M, ηHat, θ, ν, tk, tk1, t, η, β, Nat.cast_add, Nat.cast_one]
    have h1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'
    have h1_ne' : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have h2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3_ne : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h3_ne' : (k : ℝ) + 3 ≠ 0 := by positivity
    have hsub_ne : (k : ℝ) + 2 - 1 ≠ 0 := by linarith
    have hβ_ne : 3 * γ + 2 * ρ ≠ 0 := hβ_pos.ne'
    have hη_ne : 2 * (3 * γ + 2 * ρ) ≠ 0 := by linarith
    field_simp [hL.ne', hβ_ne, hη_ne, h1_ne, h1_ne', h2_ne, h3_ne, h3_ne', hsub_ne]
    ring
  rw [hsq_wh] at hdiff_id
  rw [hsq_wp, hsq_wh] at hmul_chm
  rw [hsq_u, hsq_wh] at hmul_t3
  rw [hsq_wh, inner_sub_right, real_inner_comm w wHat] at hmul_lip
  rw [hsq_wh] at hrem_nn
  rw [hsq_u, hsq_wp, hsq_wh, inner_sub_right, real_inner_comm w wHat] at hid
  linarith only [hdiff_id, hmul_chm, hmul_t3, hmul_lip, hrem_nn, hid]

/-- **Theorem 8.2** (`\label{th:APEG4NI_convergence}`, verbatim bound):
for an APEG sequence generated by `\label{eq:APEG4NI}` with $z^0 = y^0$, $\hat{w}^{-1} = 0$,
$t_k = k + 2$, $\eta = 2 (3\gamma + 2\rho)$, $\hat{\eta}_k = \frac{t_k - 1}{t_k} \eta$,
$\theta_k = \frac{t_k - 1}{t_{k+1}}$, $\nu_k = \frac{t_k}{t_{k+1}}$, where $\Phi = F + T$ is
$\rho$-co-hypomonotone ($\rho \ge 0$), $F$ is $L$-Lipschitz continuous ($L > 0$), $\gamma > 0$,
$16 L^2 (3 (3\gamma + 2\rho)^2 + \gamma (2\gamma + \rho)) \le 1$, and
$x^\star \in \mathrm{zer}(F + T)$, we have for all $k \ge 0$:
$$\|F(x^k) + \xi^k\|^2 \le \frac{4 \|y^0 - x^\star\|^2}{\gamma^2 (k + 2)(k + 4)}.$$ -/
theorem apeg_convergence {F : H → H} {T : H → Set H} {L ρ γ : ℝ} {xStar : H}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hcond : 16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1)
    {x y z ξ : ℕ → H}
    (hz0 : z 0 = y 0)
    (hstep0 : IsAPEGStep F T (2 * (3 * γ + 2 * ρ))
      ((2 - 1) * (2 * (3 * γ + 2 * ρ)) / 2) γ ((2 - 1) / 3) (2 / 3)
      0 (y 0) (z 0) (x 0) (ξ 0) (z 1) (y 1))
    (hstep : ∀ k : ℕ, IsAPEGStep F T (2 * (3 * γ + 2 * ρ))
      (((((k + 1 : ℕ) : ℝ) + 2) - 1) * (2 * (3 * γ + 2 * ρ)) / (((k + 1 : ℕ) : ℝ) + 2))
      γ (((((k + 1 : ℕ) : ℝ) + 2) - 1) / (((k + 2 : ℕ) : ℝ) + 2))
      ((((k + 1 : ℕ) : ℝ) + 2) / (((k + 2 : ℕ) : ℝ) + 2))
      (F (y k) + ξ k) (y (k + 1)) (z (k + 1)) (x (k + 1)) (ξ (k + 1)) (z (k + 2)) (y (k + 2))) :
    ∀ k : ℕ,
      ‖F (x k) + ξ k‖ ^ 2 ≤
        4 * ‖y 0 - xStar‖ ^ 2 / (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4)) := by
  set η : ℝ := 2 * (3 * γ + 2 * ρ)
  let t : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
  let b : ℕ → ℝ := fun j ↦ γ * ((j : ℝ) + 1) * ((j : ℝ) + 2)
  let a : ℕ → ℝ := fun j ↦ b j * (2 * γ * t j + η) / (4 * t j)
  let c : ℕ → ℝ := fun j ↦ b j * (γ * t j + 5 * η * (t j - 1)) / (2 * t j)
  let w : ℕ → H := fun j ↦ F (x j) + ξ j
  let wHat : ℕ → H := fun j ↦ F (y j) + ξ j
  have hη_pos : 0 < η := by simp only [η]; linarith
  have hw_mem : ∀ j, w j ∈ compositeOp F T (x j) := by
    intro j; cases j with
    | zero => exact mem_compositeOp_iff.mpr ⟨ξ 0, hstep0.1, rfl⟩
    | succ m => exact mem_compositeOp_iff.mpr ⟨ξ (m + 1), (hstep m).1, rfl⟩
  have hz_succ : ∀ j, z (j + 1) = x j - γ • wHat j := by
    intro j; cases j with
    | zero => exact hstep0.2.2.1
    | succ m => exact (hstep m).2.2.1
  let P : ℕ → ℝ := fun k ↦
    apegPotential (a (k + 1)) (b (k + 1)) (c (k + 1)) (t (k + 1)) xStar
      (w k) (wHat k) (y (k + 1)) (z (k + 1))
  have hP_anti : Antitone P := antitone_nat_of_succ_le fun k ↦ by
    have hd := apeg_potential_descent (xStar := xStar) hΦ_chm hF_lip hL hγ hρ hcond (k + 1)
      (hw_mem k) (hz_succ k) (hstep k)
    simpa only [P, w, wHat, t, b, a, c, η] using hd
  have hP0_bound : P 0 ≤ ‖y 0 - xStar‖ ^ 2 := by
    obtain ⟨hξ0, hx0, hz1, hy1⟩ := hstep0
    have hnorm_simp : z 1 + t 1 • (y 1 - z 1) - xStar = y 0 - xStar := by
      have h1 : y 1 - z 1 = ((1 : ℝ) / 3) • (z 1 - y 0) + ((2 : ℝ) / 3) • (y 0 - z 1) := by
        rw [hy1, hz0]; module
      have ht1 : t 1 = 3 := by simp [t]; norm_num
      rw [ht1, h1]; module
    have hzy1 : z 1 - y 1 = -((1 : ℝ) / 3) • (y 0 - z 1) := by
      rw [hy1, hz0]; module
    have hy0_x0 : y 0 - x 0 = η • wHat 0 := by
      rw [hx0, smul_zero, add_zero]; simp only [wHat]; abel
    have hy0_z1 : y 0 - z 1 = (γ + η) • wHat 0 := by
      have h1 : x 0 - z 1 = γ • wHat 0 := by rw [hz1]; simp only [wHat]; abel
      calc
        y 0 - z 1 = (y 0 - x 0) + (x 0 - z 1) := by abel
        _ = η • wHat 0 + γ • wHat 0 := by rw [hy0_x0, h1]
        _ = (γ + η) • wHat 0 := by module
    have hlip0 : ‖w 0 - wHat 0‖ ^ 2 ≤ L ^ 2 * η ^ 2 * ‖wHat 0‖ ^ 2 := by
      have hdw : w 0 - wHat 0 = F (x 0) - F (y 0) := by simp only [w, wHat]; abel
      have hl := hF_lip.norm_sub_sq_le (x 0) (y 0)
      rw [← hdw, norm_sub_rev (x 0) (y 0), hy0_x0, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hl
      linarith
    have h12L : 12 * L ^ 2 * η ^ 2 ≤ 1 := by
      have h1 : 48 * L ^ 2 * (3 * γ + 2 * ρ) ^ 2 ≤
          16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) := by
        have hnn : 0 ≤ 16 * L ^ 2 * (γ * (2 * γ + ρ)) := by positivity
        linarith
      have h2 : 12 * L ^ 2 * η ^ 2 = 48 * L ^ 2 * (3 * γ + 2 * ρ) ^ 2 := by simp only [η]; ring
      linarith
    have ha1 : a 1 = γ * (6 * γ + η) / 2 := by simp only [a, b, t]; norm_num; ring
    have hb1 : b 1 = 6 * γ := by simp only [b]; norm_num; ring
    have hc1 : c 1 = γ * (3 * γ + 10 * η) := by simp only [c, b, t]; norm_num; ring
    have hP0_eq : P 0 = a 1 * ‖w 0‖ ^ 2 + b 1 * ⟪w 0, z 1 - y 1⟫_ℝ + ‖y 0 - xStar‖ ^ 2 +
        c 1 * ‖w 0 - wHat 0‖ ^ 2 := by
      simp only [P, apegPotential_def, hnorm_simp]
    set u := w 0 - wHat 0
    set v := wHat 0
    have hw0_eq : w 0 = u + v := by simp only [u, v]; abel
    have hinner_zy : b 1 * ⟪w 0, z 1 - y 1⟫_ℝ =
        -(2 * γ * (γ + η) * (⟪u, v⟫_ℝ + ‖v‖ ^ 2)) := by
      rw [hb1, hzy1, hy0_z1, hw0_eq, real_inner_smul_right, real_inner_smul_right,
        inner_add_left, real_inner_self_eq_norm_sq]
      ring
    have hnorm_w0 : ‖w 0‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
      rw [hw0_eq, norm_add_sq_real]
    have hquad_inner :
        a 1 * ‖w 0‖ ^ 2 + b 1 * ⟪w 0, z 1 - y 1⟫_ℝ + c 1 * ‖u‖ ^ 2 =
          (a 1 + c 1) * ‖u‖ ^ 2 + (2 * a 1 - 2 * γ * (γ + η)) * ⟪u, v⟫_ℝ +
            (a 1 - 2 * γ * (γ + η)) * ‖v‖ ^ 2 := by
      rw [hnorm_w0, hinner_zy]; ring
    have hcoeff_u : a 1 + c 1 = γ * (12 * γ + 21 * η) / 2 := by rw [ha1, hc1]; ring
    have hcoeff_uv : 2 * a 1 - 2 * γ * (γ + η) = -(γ * (η - 4 * γ)) := by rw [ha1]; ring
    have hcoeff_v : a 1 - 2 * γ * (γ + η) = γ ^ 2 - 3 / 2 * γ * η := by rw [ha1]; ring
    have hη_ge6γ : 6 * γ ≤ η := by simp only [η]; linarith
    have hηm4γ : 0 < η - 4 * γ := by linarith
    have hyoung_uv :
        (2 * a 1 - 2 * γ * (γ + η)) * ⟪u, v⟫_ℝ ≤
          γ * (η - 4 * γ) * (3 / 2 * ‖u‖ ^ 2 + 1 / 6 * ‖v‖ ^ 2) := by
      have h1 : -⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm u v)
      have hy : ‖u‖ * ‖v‖ ≤ 3 / 2 * ‖u‖ ^ 2 + 1 / 6 * ‖v‖ ^ 2 := by
        have hsq : 0 ≤ (3 * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
        nlinarith
      rw [hcoeff_uv]
      have hmul := mul_le_mul_of_nonneg_left (h1.trans hy) (mul_nonneg hγ.le hηm4γ.le)
      linarith
    have h_u_le : 12 * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : 12 * ‖u‖ ^ 2 ≤ 12 * L ^ 2 * η ^ 2 * ‖v‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hlip0 (show (0 : ℝ) ≤ 12 by norm_num)
        linarith
      have h2 : 12 * L ^ 2 * η ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h12L (sq_nonneg _)
      linarith
    have h12_mul : 12 * γ * η * ‖u‖ ^ 2 ≤ γ * η * ‖v‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h_u_le (mul_nonneg hγ.le hη_pos.le)
      linarith
    have hcomb_uv :
        (a 1 + c 1) * ‖u‖ ^ 2 + γ * (η - 4 * γ) * (3 / 2 * ‖u‖ ^ 2 + 1 / 6 * ‖v‖ ^ 2) +
          (a 1 - 2 * γ * (γ + η)) * ‖v‖ ^ 2 =
        12 * γ * η * ‖u‖ ^ 2 + (1 / 3 * γ ^ 2 - 4 / 3 * γ * η) * ‖v‖ ^ 2 := by
      rw [hcoeff_u, hcoeff_v]; ring
    have hneg_final : γ * η * ‖v‖ ^ 2 + (1 / 3 * γ ^ 2 - 4 / 3 * γ * η) * ‖v‖ ^ 2 ≤ 0 := by
      have h1 : γ * η * ‖v‖ ^ 2 + (1 / 3 * γ ^ 2 - 4 / 3 * γ * η) * ‖v‖ ^ 2 =
          -(1 / 3 * γ * (η - γ) * ‖v‖ ^ 2) := by ring
      have h2 : 0 ≤ 1 / 3 * γ * (η - γ) * ‖v‖ ^ 2 := by
        have hηg : 0 ≤ η - γ := by linarith
        positivity
      linarith
    change P 0 = a 1 * ‖w 0‖ ^ 2 + b 1 * ⟪w 0, z 1 - y 1⟫_ℝ + ‖y 0 - xStar‖ ^ 2 +
      c 1 * ‖u‖ ^ 2 at hP0_eq
    linarith only [hP0_eq, hquad_inner, hyoung_uv, h12_mul, hcomb_uv, hneg_final]
  intro k
  have hP_le : P k ≤ ‖y 0 - xStar‖ ^ 2 := (hP_anti (Nat.zero_le k)).trans hP0_bound
  have hw_chm : -ρ * ‖w k‖ ^ 2 ≤ ⟪w k, x k - xStar⟫_ℝ := by
    simpa only [sub_zero] using hΦ_chm (hw_mem k) hxStar
  have hP_lower : γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) / 4 * ‖w k‖ ^ 2 ≤ P k := by
    set u := z (k + 1) + t (k + 1) • (y (k + 1) - z (k + 1)) - xStar
    set d := b (k + 1) / (2 * t (k + 1))
    have ht_ne : t (k + 1) ≠ 0 := by simp only [t]; positivity
    have hsq : 0 ≤ ‖u - d • w k‖ ^ 2 := sq_nonneg _
    have hexp : ‖u - d • w k‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * d * ⟪u, w k⟫_ℝ + d ^ 2 * ‖w k‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    have hu_inner : 2 * d * ⟪u, w k⟫_ℝ =
        b (k + 1) / t (k + 1) * ⟪w k, x k - xStar⟫_ℝ -
          γ * b (k + 1) / t (k + 1) * ⟪w k, wHat k⟫_ℝ -
          b (k + 1) * ⟪w k, z (k + 1) - y (k + 1)⟫_ℝ := by
      have hu_rew : u = (x k - xStar) - γ • wHat k - t (k + 1) • (z (k + 1) - y (k + 1)) := by
        simp only [u]; rw [hz_succ k]; module
      rw [hu_rew, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (w k) (x k - xStar), real_inner_comm (w k) (wHat k),
        real_inner_comm (w k) (z (k + 1) - y (k + 1))]
      simp only [d]
      field_simp [ht_ne]
    have hwh_bound : -(3 / 2 * ‖w k‖ ^ 2) - 1 / 2 * ‖w k - wHat k‖ ^ 2 ≤ -(⟪w k, wHat k⟫_ℝ) := by
      have h1 := two_inner_le_young zero_lt_one (w k) (wHat k - w k)
      have h2 : ⟪w k, wHat k⟫_ℝ = ‖w k‖ ^ 2 + ⟪w k, wHat k - w k⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
      rw [norm_sub_rev (wHat k) (w k)] at h1
      linarith
    have hbt_nn : 0 ≤ b (k + 1) / t (k + 1) := by simp only [b, t]; positivity
    have hchm_mul : -(ρ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2) ≤
        b (k + 1) / t (k + 1) * ⟪w k, x k - xStar⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hw_chm hbt_nn; linarith
    have hwh_mul :
        -(3 / 2 * γ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2) -
            γ / 2 * (b (k + 1) / t (k + 1)) * ‖w k - wHat k‖ ^ 2 ≤
          -(γ * b (k + 1) / t (k + 1) * ⟪w k, wHat k⟫_ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hwh_bound (mul_nonneg hγ.le hbt_nn)
      have hl : γ * (b (k + 1) / t (k + 1)) * (-(3 / 2 * ‖w k‖ ^ 2) - 1 / 2 * ‖w k - wHat k‖ ^ 2) =
          -(3 / 2 * γ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2) -
            γ / 2 * (b (k + 1) / t (k + 1)) * ‖w k - wHat k‖ ^ 2 := by ring
      have hr : γ * (b (k + 1) / t (k + 1)) * -⟪w k, wHat k⟫_ℝ =
          -(γ * b (k + 1) / t (k + 1) * ⟪w k, wHat k⟫_ℝ) := by ring
      linarith only [hm, hl, hr]
    have hcoeff_w :
        a (k + 1) - d ^ 2 - (3 * γ + 2 * ρ) * b (k + 1) / (2 * t (k + 1)) =
          γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) / 4 := by
      simp only [a, b, d, t, η, Nat.cast_add, Nat.cast_one]
      field_simp [ht_ne]; ring
    have hcoeff_c_nn : 0 ≤ c (k + 1) - γ / 2 * (b (k + 1) / t (k + 1)) := by
      have heq : c (k + 1) - γ / 2 * (b (k + 1) / t (k + 1)) =
          b (k + 1) * ((γ + 5 * η) * (t (k + 1) - 1)) / (2 * t (k + 1)) := by
        simp only [c]; field_simp [ht_ne]; ring
      rw [heq]
      have h1 : 0 ≤ t (k + 1) - 1 := by simp only [t]; linarith
      have hb1_nn : 0 ≤ b (k + 1) := by simp only [b]; positivity
      have ht1_nn : 0 ≤ t (k + 1) := by simp only [t]; positivity
      positivity
    have hc_term_nn : 0 ≤ (c (k + 1) - γ / 2 * (b (k + 1) / t (k + 1))) * ‖w k - wHat k‖ ^ 2 :=
      mul_nonneg hcoeff_c_nn (sq_nonneg _)
    have hP_eq : P k = a (k + 1) * ‖w k‖ ^ 2 + b (k + 1) * ⟪w k, z (k + 1) - y (k + 1)⟫_ℝ +
        ‖u‖ ^ 2 + c (k + 1) * ‖w k - wHat k‖ ^ 2 := rfl
    rw [hP_eq]
    have h_alg1 :
        (a (k + 1) - d ^ 2 - (3 * γ + 2 * ρ) * b (k + 1) / (2 * t (k + 1))) * ‖w k‖ ^ 2 =
          a (k + 1) * ‖w k‖ ^ 2 - d ^ 2 * ‖w k‖ ^ 2 -
            3 / 2 * γ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2 -
            ρ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2 := by
      field_simp [ht_ne]; ring
    have h_alg2 :
        (c (k + 1) - γ / 2 * (b (k + 1) / t (k + 1))) * ‖w k - wHat k‖ ^ 2 =
          c (k + 1) * ‖w k - wHat k‖ ^ 2 -
            γ / 2 * (b (k + 1) / t (k + 1)) * ‖w k - wHat k‖ ^ 2 := by ring
    have hstep_comb :
        (a (k + 1) - d ^ 2 - (3 * γ + 2 * ρ) * b (k + 1) / (2 * t (k + 1))) * ‖w k‖ ^ 2 +
          (c (k + 1) - γ / 2 * (b (k + 1) / t (k + 1))) * ‖w k - wHat k‖ ^ 2 ≤
        a (k + 1) * ‖w k‖ ^ 2 + b (k + 1) * ⟪w k, z (k + 1) - y (k + 1)⟫_ℝ + ‖u‖ ^ 2 +
          c (k + 1) * ‖w k - wHat k‖ ^ 2 := by
      linarith only [hsq, hexp, hu_inner, hchm_mul, hwh_mul, h_alg1, h_alg2]
    rw [hcoeff_w] at hstep_comb
    linarith only [hc_term_nn, hstep_comb]
  have hden : 0 < γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) := by positivity
  rw [le_div_iff₀ hden]
  have halg : 4 * (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) / 4 * ‖w k‖ ^ 2) =
      ‖w k‖ ^ 2 * (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4)) := by ring
  linarith only [hP_le, hP_lower, halg]

end APEG

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `apeg_convergence` (`IsAPEGStep`)
on `ℝ` with `F = id`, `T = 0`, `L = 1`, `ρ = 0`, `γ = 1 / 32`, and `y 0 = 1`. -/
theorem apeg_nonempty_witness :
    let F : ℝ → ℝ := id
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let L : ℝ := 1
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 32
    let η : ℝ := 2 * (3 * γ + 2 * ρ)
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
    let ηHat : ℕ → ℝ := fun k ↦ (t k - 1) * η / t k
    let θ : ℕ → ℝ := fun k ↦ (t k - 1) / t (k + 1)
    let ν : ℕ → ℝ := fun k ↦ t k / t (k + 1)
    let step : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k s ↦
      let wHatPrev := s.1; let yCur := s.2.1; let zCur := s.2.2
      let xCur := yCur - η * F yCur + ηHat k * wHatPrev
      let wHat := F yCur
      let zNext := xCur - γ * wHat
      let yNext := zNext + θ k * (zNext - zCur) + ν k * (yCur - zNext)
      (wHat, yNext, zNext)
    let state : ℕ → ℝ × ℝ × ℝ := fun k ↦ Nat.rec (0, 1, 1) step k
    let y : ℕ → ℝ := fun k ↦ (state k).2.1
    let z : ℕ → ℝ := fun k ↦ (state k).2.2
    let wHatPrev : ℕ → ℝ := fun k ↦ (state k).1
    let x : ℕ → ℝ := fun k ↦ y k - η * F (y k) + ηHat k * wHatPrev k
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (0 : ℝ) < L ∧ 0 < γ ∧ 0 ≤ ρ ∧
    16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1 ∧
    z 0 = y 0 ∧ y 0 ≠ 0 ∧ F (y 0) ≠ 0 ∧
    IsAPEGStep F T (2 * (3 * γ + 2 * ρ))
      ((2 - 1) * (2 * (3 * γ + 2 * ρ)) / 2) γ ((2 - 1) / 3) (2 / 3)
      0 (y 0) (z 0) (x 0) 0 (z 1) (y 1) ∧
    ∀ k : ℕ, IsAPEGStep F T (2 * (3 * γ + 2 * ρ))
      (((((k + 1 : ℕ) : ℝ) + 2) - 1) * (2 * (3 * γ + 2 * ρ)) / (((k + 1 : ℕ) : ℝ) + 2))
      γ (((((k + 1 : ℕ) : ℝ) + 2) - 1) / (((k + 2 : ℕ) : ℝ) + 2))
      ((((k + 1 : ℕ) : ℝ) + 2) / (((k + 2 : ℕ) : ℝ) + 2))
      (F (y k) + 0) (y (k + 1)) (z (k + 1)) (x (k + 1)) 0 (z (k + 2)) (y (k + 2)) := by
  intro F T L ρ γ η t ηHat θ ν step state y z wHatPrev x
  refine ⟨fun u v s t hs ht ↦ ?_, fun u v ↦ ?_, ?_,
    by norm_num [L], by norm_num [γ], by norm_num [ρ], by norm_num [L, γ, ρ],
    rfl, by norm_num [y, state], by norm_num [F, y, state], ?_, fun k ↦ ?_⟩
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
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [x, y, wHatPrev, state, add_zero, smul_eq_mul, η, ηHat, t]; norm_num
    · simp only [z, x, y, wHatPrev, state, step, add_zero, smul_eq_mul]; rfl
    · simp only [y, z, state, step, smul_eq_mul, θ, ν, t]; norm_num
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · change x (k + 1) = y (k + 1) - η * (F (y (k + 1)) + 0) +
        ηHat (k + 1) * (F (y k) + 0)
      rw [add_zero, add_zero]
    · change z (k + 2) = x (k + 1) - γ * (F (y (k + 1)) + 0)
      rw [add_zero]
    · change y (k + 2) = z (k + 2) + θ (k + 1) * (z (k + 2) - z (k + 1)) +
        ν (k + 1) * (y (k + 1) - z (k + 2))
      rfl

end Witnesses

end Papers.arxiv_2303_17192
