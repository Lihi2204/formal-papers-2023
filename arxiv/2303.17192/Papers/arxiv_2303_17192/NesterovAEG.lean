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

/-!
# Nesterov's Accelerated Extragradient Method (Section 8.1)

Formalization of Section 8.1 of Quoc Tran-Dinh's survey *Sublinear
Convergence Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments*
(`arXiv:2303.17192v1`):

- Scheme `\label{eq:AEG4NI}` with $z^0 = y^0$, $w^{-1} = 0$, $t_k = k + 2$,
  $\eta = \gamma + 2\rho$, $\hat{\eta}_k = \frac{t_k - 1}{t_k} \eta$,
  $\theta_k = \frac{t_k - 1}{t_{k+1}}$, and $\nu_k = \frac{t_k}{t_{k+1}}$.
- Potential function `\label{eq:AEG4NI_potential_func}` and one-step descent
  `\label{eq:AEG4NI_proof10_v1}` for all $k \ge 1$.
- **Theorem 8.1** (`\label{th:AEG4NI_convergence}`, repaired): under the paper's initialization
  $z^0 = y^0$, $w^{-1} = 0$, the bound $\mathcal{P}_1 \le \|y^0 - x^\star\|^2 +
  \gamma^2 \|F(x^0) + \xi^0\|^2$ holds at $k = 0$, yielding for all $k \ge 0$:
  $$\|F(x^k) + \xi^k\|^2 \le \frac{4 \|y^0 - x^\star\|^2 + 4 \gamma^2 \|F(x^0) + \xi^0\|^2}
    {\gamma^2 (k + 2)^2}.$$

(See `NesterovAPEG.lean` for Section 8.2 APEG.)

## Main declarations

- `Papers.arxiv_2303_17192.IsAEGStep`,
  `Papers.arxiv_2303_17192.isAEGStep_iff_setResolvent`,
  `Papers.arxiv_2303_17192.aegPotential`,
  `Papers.arxiv_2303_17192.aeg_potential_diff_id`
- `Papers.arxiv_2303_17192.aeg_potential_descent`
- `Papers.arxiv_2303_17192.aeg_convergence` (Theorem 8.1)
- `Papers.arxiv_2303_17192.aeg_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 8.1:
  - `\label{eq:AEG4NI}`, `\label{eq:AEG4NI_potential_func}`:
    `IsAEGStep`, `isAEGStep_iff_setResolvent`, `aegPotential`
  - `\label{eq:AEG4NI_proof5}`: `aeg_potential_diff_id`
  - `\label{eq:AEG4NI_proof10_v1}`: `aeg_potential_descent`
  - `\label{th:AEG4NI_convergence}`: `aeg_convergence`

## Formalization notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for Section 8.1:
- Theorem 8.1 invokes $\rho$-co-hypomonotonicity on
  $(x^k, w^k)$ and $(x^{k-1}, w^{k-1})$ at $k = 0$, where $w^{-1} = 0$ is not a valid selection of
  $\Phi(z^0)$ unless $z^0 \in \mathrm{zer}(\Phi)$. Consequently, the bound
  $\|F(x^k) + \xi^k\| \le 2 \|y^0 - x^\star\| / (\gamma (k + 2))$ does not hold at $k = 0$ in
  general (witnessed in `CounterexamplesAccelerated.lean`), and the formalized theorem includes
  $4 \gamma^2 \|F(x^0) + \xi^0\|^2$ in the numerator.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section AEG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of Nesterov's accelerated extragradient method (AEG):
$\xi_k \in T(x_k)$, $x_k = y_k - \eta (F(y_k) + \xi_k) + \hat{\eta}_k w_{k-1}$,
$z_{k+1} = x_k - \gamma (F(x_k) + \xi_k)$, and
$y_{k+1} = z_{k+1} + \theta_k (z_{k+1} - z_k) + \nu_k (y_k - z_{k+1})$. -/
def IsAEGStep (F : H → H) (T : H → Set H) (η ηHat γ θ ν : ℝ)
    (wPrev y z x ξ zNext yNext : H) : Prop :=
  ξ ∈ T x ∧
    x = y - η • (F y + ξ) + ηHat • wPrev ∧
    zNext = x - γ • (F x + ξ) ∧
    yNext = zNext + θ • (zNext - z) + ν • (y - zNext)

/-- Definitional unfolding of `IsAEGStep`. -/
theorem isAEGStep_def (F : H → H) (T : H → Set H) (η ηHat γ θ ν : ℝ)
    (wPrev y z x ξ zNext yNext : H) :
    IsAEGStep F T η ηHat γ θ ν wPrev y z x ξ zNext yNext ↔
      ξ ∈ T x ∧
        x = y - η • (F y + ξ) + ηHat • wPrev ∧
        zNext = x - γ • (F x + ξ) ∧
        yNext = zNext + θ • (zNext - z) + ν • (y - zNext) := Iff.rfl

/-- Equivalence of `IsAEGStep` with the resolvent formulation `\label{eq:AEG4NI}` for `η ≠ 0`,
with `w = η⁻¹ • (y - x + ηHat • wPrev) - (F y - F x)` as in `\label{eq:AEG4NI}`. -/
theorem isAEGStep_iff_setResolvent {F : H → H} {T : H → Set H} {η ηHat γ θ ν : ℝ}
    (hη : η ≠ 0) {wPrev y z x zNext yNext : H} :
    (∃ ξ, IsAEGStep F T η ηHat γ θ ν wPrev y z x ξ zNext yNext) ↔
      x ∈ MonotoneOperator.setResolvent T η (y - η • F y + ηHat • wPrev) ∧
      let w := η⁻¹ • (y - x + ηHat • wPrev) - (F y - F x)
      zNext = x - γ • w ∧ yNext = zNext + θ • (zNext - z) + ν • (y - zNext) := by
  simp only [IsAEGStep, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ξ, hξ, hx, hzNext, hyNext⟩
    have hw : F x + ξ = η⁻¹ • (y - x + ηHat • wPrev) - (F y - F x) := by
      have hsub : η • (F y + ξ) = y - x + ηHat • wPrev := by rw [hx]; abel
      have hinv := congrArg (η⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ hη, one_smul] at hinv
      calc
        F x + ξ = (F y + ξ) - (F y - F x) := by abel
        _ = η⁻¹ • (y - x + ηHat • wPrev) - (F y - F x) := by rw [hinv]
    refine ⟨⟨ξ, hξ, ?_⟩, ?_, hyNext⟩
    · rw [hx, smul_add]; abel
    · rw [← hw]; exact hzNext
  · rintro ⟨⟨ξ, hξ, hxres⟩, hzNext, hyNext⟩
    have hx : x = y - η • (F y + ξ) + ηHat • wPrev := by
      have h1 : x = y - η • F y + ηHat • wPrev - η • ξ := eq_sub_of_add_eq hxres
      rw [h1, smul_add]; abel
    have hw : η⁻¹ • (y - x + ηHat • wPrev) - (F y - F x) = F x + ξ := by
      have hsub : η • (F y + ξ) = y - x + ηHat • wPrev := by rw [hx]; abel
      have hinv := congrArg (η⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ hη, one_smul] at hinv
      rw [← hinv]; abel
    refine ⟨ξ, hξ, hx, ?_, hyNext⟩
    rw [← hw]; exact hzNext

/-- Potential function `\label{eq:AEG4NI_potential_func}` for AEG:
$$\mathcal{P}_k = a_k \|w^{k-1}\|^2 + b_k \langle w^{k-1}, z^k - y^k \rangle
  + \|z^k + t_k (y^k - z^k) - x^\star\|^2.$$ -/
def aegPotential (a b t : ℝ) (xStar wPrev y z : H) : ℝ :=
  a * ‖wPrev‖ ^ 2 + b * ⟪wPrev, z - y⟫_ℝ + ‖z + t • (y - z) - xStar‖ ^ 2

/-- Definitional unfolding of `aegPotential`. -/
theorem aegPotential_def (a b t : ℝ) (xStar wPrev y z : H) :
    aegPotential a b t xStar wPrev y z =
      a * ‖wPrev‖ ^ 2 + b * ⟪wPrev, z - y⟫_ℝ + ‖z + t • (y - z) - xStar‖ ^ 2 := rfl

/-- Algebraic identity `\label{eq:AEG4NI_proof5}` for the potential difference
$\mathcal{P}_k - \mathcal{P}_{k+1}$ when $t_k - 1 = t_{k+1} \theta_k$,
$t_k = t_{k+1} \nu_k$, and $b_{k+1} \theta_k = b_k$. -/
theorem aeg_potential_diff_id {a aNext b bNext t tNext θ ν : ℝ}
    (hθ : t - 1 = tNext * θ) (hν : t = tNext * ν) (hb : bNext * θ = b)
    (xStar wPrev w y z zNext yNext : H)
    (hyNext : yNext = zNext + θ • (zNext - z) + ν • (y - zNext)) :
    aegPotential a b t xStar wPrev y z - aegPotential aNext bNext tNext xStar w yNext zNext =
      a * ‖wPrev‖ ^ 2 - aNext * ‖w‖ ^ 2 +
        b * ⟪w - wPrev, zNext - z⟫_ℝ +
        bNext * ⟪ν • w - θ • wPrev, y - zNext⟫_ℝ := by
  have hnorm_eq : z + t • (y - z) - xStar = zNext + tNext • (yNext - zNext) - xStar := by
    have h1 : yNext - zNext = θ • (zNext - z) + ν • (y - zNext) := by rw [hyNext]; abel
    rw [h1, smul_add, smul_smul, smul_smul, ← hθ, ← hν]
    module
  have hzy_next : zNext - yNext = -(θ • (zNext - z)) - ν • (y - zNext) := by
    rw [hyNext]; abel
  have hzy : z - y = -((zNext - z) + (y - zNext)) := by abel
  have hinner_diff :
      b * ⟪wPrev, z - y⟫_ℝ - bNext * ⟪w, zNext - yNext⟫_ℝ =
        b * ⟪w - wPrev, zNext - z⟫_ℝ + bNext * ⟪ν • w - θ • wPrev, y - zNext⟫_ℝ := by
    simp only [hzy, hzy_next, inner_neg_right, inner_add_right, inner_sub_right,
      real_inner_smul_right, inner_sub_left, real_inner_smul_left]
    rw [← hb]
    ring
  simp only [aegPotential_def, hnorm_eq]
  linarith

/-- One-step potential descent for AEG at any step $k$ where
$z_k = x_{k-1} - \gamma w_{k-1}$ and $w_{k-1} \in \Phi(x_{k-1})$ (so all $k \ge 1$). -/
theorem aeg_potential_descent {F : H → H} {T : H → Set H} {L ρ γ : ℝ} {xStar : H}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hL : 0 < L) (hγ : 0 < γ) (hη_pos : 0 < γ + 2 * ρ) (hLη : L * (γ + 2 * ρ) ≤ 1)
    (k : ℕ) {xPrev wPrev y z x ξ zNext yNext : H}
    (hwPrev_mem : wPrev ∈ compositeOp F T xPrev)
    (hz : z = xPrev - γ • wPrev)
    (hstep : IsAEGStep F T (γ + 2 * ρ)
      ((((k : ℝ) + 2) - 1) * (γ + 2 * ρ) / ((k : ℝ) + 2))
      γ ((((k : ℝ) + 2) - 1) / (((k + 1 : ℕ) : ℝ) + 2))
      (((k : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 2))
      wPrev y z x ξ zNext yNext) :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
    let b : ℕ → ℝ := fun j ↦ γ * ((j : ℝ) + 1) * ((j : ℝ) + 2)
    let a : ℕ → ℝ := fun j ↦ b j * (γ * t j + (γ + 2 * ρ)) / (2 * t j)
    aegPotential (a (k + 1)) (b (k + 1)) (t (k + 1)) xStar (F x + ξ) yNext zNext ≤
      aegPotential (a k) (b k) (t k) xStar wPrev y z := by
  intro t b a
  obtain ⟨hξ, hx, hzNext, hyNext⟩ := hstep
  set η : ℝ := γ + 2 * ρ
  set tk : ℝ := t k
  set tk1 : ℝ := t (k + 1)
  set θ : ℝ := (tk - 1) / tk1
  set ν : ℝ := tk / tk1
  set ηHat : ℝ := (tk - 1) * η / tk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have htk : 0 < tk := by simp only [tk, t]; positivity
  have htk1 : 0 < tk1 := by simp only [tk1, t]; positivity
  have htk_m1 : 0 < tk - 1 := by simp only [tk, t]; linarith
  have hηHat_pos : 0 < ηHat := by positivity
  have hθ_id : tk - 1 = tk1 * θ := by simp only [θ]; field_simp [htk1.ne']
  have hν_id : tk = tk1 * ν := by simp only [ν]; field_simp [htk1.ne']
  have hb_id : b (k + 1) * θ = b k := by
    simp only [b, θ, tk, tk1, t, Nat.cast_add, Nat.cast_one]
    field_simp [htk1.ne']; ring
  set w := F x + ξ
  set wHat := F y + ξ
  have hw_mem : w ∈ compositeOp F T x := mem_compositeOp_iff.mpr ⟨ξ, hξ, rfl⟩
  have hdiff_id := aeg_potential_diff_id (a := a k) (aNext := a (k + 1))
    hθ_id hν_id hb_id xStar wPrev w y z zNext yNext hyNext
  have hchm : -((γ + ρ) * ‖w - wPrev‖ ^ 2) ≤ ⟪w - wPrev, zNext - z⟫_ℝ := by
    have hm := hΦ_chm hw_mem hwPrev_mem
    have hdz : zNext - z = (x - xPrev) - γ • (w - wPrev) := by
      rw [hzNext, hz]; simp only [w]; module
    rw [hdz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hchm_exp :
      -((γ + ρ) * (‖w‖ ^ 2 + ‖wPrev‖ ^ 2 - 2 * ⟪w, wPrev⟫_ℝ)) ≤ ⟪w - wPrev, zNext - z⟫_ℝ := by
    have hns := norm_sub_sq_real w wPrev
    rw [hns] at hchm
    linarith
  have hyz : y - zNext = γ • w + η • wHat - ηHat • wPrev := by
    have h1 : y - x = η • wHat - ηHat • wPrev := by rw [hx]; simp only [wHat]; abel
    have h2 : x - zNext = γ • w := by rw [hzNext]; simp only [w]; abel
    calc
      y - zNext = (y - x) + (x - zNext) := by abel
      _ = (η • wHat - ηHat • wPrev) + γ • w := by rw [h1, h2]
      _ = γ • w + η • wHat - ηHat • wPrev := by abel
  have hterm2 :
      ⟪ν • w - θ • wPrev, y - zNext⟫_ℝ =
        ν * γ * ‖w‖ ^ 2 + θ * ηHat * ‖wPrev‖ ^ 2 + ν * η * ⟪w, wHat⟫_ℝ -
          η * θ * ⟪wPrev, wHat⟫_ℝ - (ν * ηHat + γ * θ) * ⟪wPrev, w⟫_ℝ := by
    rw [hyz, inner_sub_left, inner_sub_right, inner_add_right, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm wPrev w]
    ring
  have hlip : ‖wHat - w‖ ^ 2 ≤ L ^ 2 * ‖η • wHat - ηHat • wPrev‖ ^ 2 := by
    have hdw : wHat - w = F y - F x := by simp only [wHat, w]; abel
    have hxy : y - x = η • wHat - ηHat • wPrev := by rw [hx]; simp only [wHat]; abel
    rw [hdw, ← hxy]
    exact hF_lip.norm_sub_sq_le y x
  have hlip_exp :
      ‖w‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHat‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ +
        2 * L ^ 2 * η * ηHat * ⟪wPrev, wHat⟫_ℝ - L ^ 2 * ηHat ^ 2 * ‖wPrev‖ ^ 2 ≤ 0 := by
    have hL1 := norm_sub_sq_real wHat w
    have hR1 := norm_sub_sq_real (η • wHat) (ηHat • wPrev)
    rw [real_inner_comm w wHat] at hL1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm wPrev wHat] at hR1
    have hR2 : L ^ 2 * ‖η • wHat - ηHat • wPrev‖ ^ 2 =
        L ^ 2 * η ^ 2 * ‖wHat‖ ^ 2 - 2 * L ^ 2 * η * ηHat * ⟪wPrev, wHat⟫_ℝ +
          L ^ 2 * ηHat ^ 2 * ‖wPrev‖ ^ 2 := by
      rw [hR1]; ring
    rw [hL1, hR2] at hlip
    linarith
  have hLη_sq : 0 ≤ 1 - L ^ 2 * η ^ 2 := by
    have h0 : 0 ≤ L * η := mul_nonneg hL.le hη_pos.le
    nlinarith
  have hb_pos : 0 < b k := by simp only [b]; positivity
  have hcoeff_lip : 0 < b k / (2 * L ^ 2 * ηHat) := by positivity
  have hmul_chm := mul_le_mul_of_nonneg_left hchm_exp hb_pos.le
  rw [hterm2] at hdiff_id
  have hmul_lip : b k / (2 * L ^ 2 * ηHat) *
      (‖w‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHat‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ +
        2 * L ^ 2 * η * ηHat * ⟪wPrev, wHat⟫_ℝ - L ^ 2 * ηHat ^ 2 * ‖wPrev‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff_lip.le hlip_exp
  have hsq_nn : 0 ≤ b k * (1 - L ^ 2 * η ^ 2) * tk / (2 * L ^ 2 * η * (tk - 1)) *
      ‖w - wHat‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hexp_w : ‖w - wHat‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ + ‖wHat‖ ^ 2 :=
    norm_sub_sq_real w wHat
  have hcomm_wwp : ⟪wPrev, w⟫_ℝ = ⟪w, wPrev⟫_ℝ := real_inner_comm _ _
  have hid :
      a k * ‖wPrev‖ ^ 2 - a (k + 1) * ‖w‖ ^ 2 +
          b k * -((γ + ρ) * (‖w‖ ^ 2 + ‖wPrev‖ ^ 2 - 2 * ⟪w, wPrev⟫_ℝ)) +
          b (k + 1) * (ν * γ * ‖w‖ ^ 2 + θ * ηHat * ‖wPrev‖ ^ 2 + ν * η * ⟪w, wHat⟫_ℝ -
            η * θ * ⟪wPrev, wHat⟫_ℝ - (ν * ηHat + γ * θ) * ⟪wPrev, w⟫_ℝ) +
          b k / (2 * L ^ 2 * ηHat) *
            (‖w‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHat‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ +
              2 * L ^ 2 * η * ηHat * ⟪wPrev, wHat⟫_ℝ - L ^ 2 * ηHat ^ 2 * ‖wPrev‖ ^ 2) =
        b k * (1 - L ^ 2 * η ^ 2) * tk / (2 * L ^ 2 * η * (tk - 1)) * ‖w - wHat‖ ^ 2 := by
    rw [hexp_w, hcomm_wwp]
    simp only [a, b, ηHat, θ, ν, tk, tk1, t, η, Nat.cast_add, Nat.cast_one]
    have hL_ne : L ≠ 0 := hL.ne'
    have hη_ne : γ + 2 * ρ ≠ 0 := hη_pos.ne'
    have h1_ne : (k : ℝ) + 1 ≠ 0 := hk1.ne'
    have h1_ne' : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have h2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    have h2_ne' : (2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have h3_ne : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h3_ne' : (k : ℝ) + 3 ≠ 0 := by positivity
    have hsub_ne : (k : ℝ) + 2 - 1 ≠ 0 := by linarith
    field_simp [hL_ne, hη_ne, h1_ne, h1_ne', h2_ne, h2_ne', h3_ne, h3_ne', hsub_ne]
    ring
  linarith only [hdiff_id, hmul_chm, hmul_lip, hsq_nn, hid]

/-- **Theorem 8.1** (`\label{th:AEG4NI_convergence}`, repaired for initialization
$z^0 = y^0, w^{-1} = 0$):
for an AEG sequence generated by `\label{eq:AEG4NI}` with $z^0 = y^0$, $w^{-1} = 0$,
$t_k = k + 2$, $\eta = \gamma + 2\rho$, $\hat{\eta}_k = \frac{t_k - 1}{t_k} \eta$,
$\theta_k = \frac{t_k - 1}{t_{k+1}}$, $\nu_k = \frac{t_k}{t_{k+1}}$, where $\Phi = F + T$ is
$\rho$-co-hypomonotone, $F$ is $L$-Lipschitz continuous ($L > 0$), $\gamma > 0$, $\eta > 0$,
$L (\gamma + 2\rho) \le 1$, and $x^\star \in \mathrm{zer}(F + T)$, we have for all $k \ge 0$:
$$\|F(x^k) + \xi^k\|^2 \le \frac{4 \|y^0 - x^\star\|^2 + 4 \gamma^2 \|F(x^0) + \xi^0\|^2}
  {\gamma^2 (k + 2)^2}.$$ -/
theorem aeg_convergence {F : H → H} {T : H → Set H} {L ρ γ : ℝ} {xStar : H}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hγ : 0 < γ) (hη_pos : 0 < γ + 2 * ρ) (hLη : L * (γ + 2 * ρ) ≤ 1)
    {x y z ξ : ℕ → H}
    (hz0 : z 0 = y 0)
    (hstep0 : IsAEGStep F T (γ + 2 * ρ)
      ((2 - 1) * (γ + 2 * ρ) / 2) γ ((2 - 1) / 3) (2 / 3)
      0 (y 0) (z 0) (x 0) (ξ 0) (z 1) (y 1))
    (hstep : ∀ k : ℕ, IsAEGStep F T (γ + 2 * ρ)
      (((((k + 1 : ℕ) : ℝ) + 2) - 1) * (γ + 2 * ρ) / (((k + 1 : ℕ) : ℝ) + 2))
      γ (((((k + 1 : ℕ) : ℝ) + 2) - 1) / (((k + 2 : ℕ) : ℝ) + 2))
      ((((k + 1 : ℕ) : ℝ) + 2) / (((k + 2 : ℕ) : ℝ) + 2))
      (F (x k) + ξ k) (y (k + 1)) (z (k + 1)) (x (k + 1)) (ξ (k + 1)) (z (k + 2)) (y (k + 2))) :
    ∀ k : ℕ,
      ‖F (x k) + ξ k‖ ^ 2 ≤
        (4 * ‖y 0 - xStar‖ ^ 2 + 4 * γ ^ 2 * ‖F (x 0) + ξ 0‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) ^ 2) := by
  set η : ℝ := γ + 2 * ρ
  let t : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
  let b : ℕ → ℝ := fun j ↦ γ * ((j : ℝ) + 1) * ((j : ℝ) + 2)
  let a : ℕ → ℝ := fun j ↦ b j * (γ * t j + η) / (2 * t j)
  let w : ℕ → H := fun j ↦ F (x j) + ξ j
  have hw_mem : ∀ j, w j ∈ compositeOp F T (x j) := by
    intro j; cases j with
    | zero => exact mem_compositeOp_iff.mpr ⟨ξ 0, hstep0.1, rfl⟩
    | succ m => exact mem_compositeOp_iff.mpr ⟨ξ (m + 1), (hstep m).1, rfl⟩
  have hz_succ : ∀ j, z (j + 1) = x j - γ • w j := by
    intro j; cases j with
    | zero => exact hstep0.2.2.1
    | succ m => exact (hstep m).2.2.1
  let P : ℕ → ℝ := fun k ↦
    aegPotential (a (k + 1)) (b (k + 1)) (t (k + 1)) xStar (w k) (y (k + 1)) (z (k + 1))
  have hP_anti : Antitone P := antitone_nat_of_succ_le fun k ↦ by
    have hd := aeg_potential_descent (xStar := xStar) hΦ_chm hF_lip hL hγ hη_pos hLη (k + 1)
      (hw_mem k) (hz_succ k) (hstep k)
    simpa only [P, w, t, b, a, η] using hd
  have hP0_bound : P 0 ≤ ‖y 0 - xStar‖ ^ 2 + γ ^ 2 * ‖w 0‖ ^ 2 := by
    obtain ⟨hξ0, hx0, hz1, hy1⟩ := hstep0
    have hnorm_simp : z 1 + t 1 • (y 1 - z 1) - xStar = y 0 - xStar := by
      have ht1 : t 1 = 3 := by simp [t]; norm_num
      rw [ht1, hy1, hz0]
      module
    have hzy1 : z 1 - y 1 = -((1 : ℝ) / 3) • (y 0 - z 1) := by
      rw [hy1, hz0]; module
    have hy0_x0 : y 0 - x 0 = η • (F (y 0) + ξ 0) := by
      rw [hx0, smul_zero, add_zero]; abel
    have hy0_z1 : y 0 - z 1 = γ • w 0 + η • (F (y 0) + ξ 0) := by
      rw [hz1, ← hy0_x0]; simp only [w]; abel
    have hlip0 : ‖(F (y 0) + ξ 0) - w 0‖ ^ 2 ≤ L ^ 2 * η ^ 2 * ‖F (y 0) + ξ 0‖ ^ 2 := by
      have hdw : (F (y 0) + ξ 0) - w 0 = F (y 0) - F (x 0) := by simp only [w]; abel
      have hl := hF_lip.norm_sub_sq_le (y 0) (x 0)
      rw [← hdw, hy0_x0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hl
      linarith
    have hLη_le1 : L ^ 2 * η ^ 2 ≤ 1 := by
      have h0 : 0 ≤ L * η := mul_nonneg hL.le hη_pos.le
      nlinarith
    have hinner_w0 : ‖w 0‖ ^ 2 ≤ 2 * ⟪w 0, F (y 0) + ξ 0⟫_ℝ := by
      have h1 := norm_sub_sq_real (F (y 0) + ξ 0) (w 0)
      rw [real_inner_comm (w 0) (F (y 0) + ξ 0)] at h1
      have h2 : 0 ≤ (1 - L ^ 2 * η ^ 2) * ‖F (y 0) + ξ 0‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hb1 : b 1 = 6 * γ := by simp only [b]; norm_num; ring
    have ha1 : a 1 = γ * (3 * γ + η) := by simp only [a, b, t]; norm_num; ring
    have hP0_eq : P 0 = a 1 * ‖w 0‖ ^ 2 + b 1 * ⟪w 0, z 1 - y 1⟫_ℝ + ‖y 0 - xStar‖ ^ 2 := by
      simp only [P, aegPotential_def, hnorm_simp]
    have hinner_zy : b 1 * ⟪w 0, z 1 - y 1⟫_ℝ =
        -(2 * γ ^ 2 * ‖w 0‖ ^ 2) - 2 * γ * η * ⟪w 0, F (y 0) + ξ 0⟫_ℝ := by
      rw [hb1, hzy1, hy0_z1, real_inner_smul_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hneg_inner : -(2 * γ * η * ⟪w 0, F (y 0) + ξ 0⟫_ℝ) ≤ -(γ * η * ‖w 0‖ ^ 2) := by
      nlinarith [mul_pos hγ hη_pos]
    rw [hP0_eq, ha1, hinner_zy]
    linarith
  intro k
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hP_le : P k ≤ ‖y 0 - xStar‖ ^ 2 + γ ^ 2 * ‖w 0‖ ^ 2 :=
    (hP_anti (Nat.zero_le k)).trans hP0_bound
  have hw_chm : -ρ * ‖w k‖ ^ 2 ≤ ⟪w k, x k - xStar⟫_ℝ := by
    simpa only [sub_zero] using hΦ_chm (hw_mem k) hxStar
  have hP_lower : γ ^ 2 * ((k : ℝ) + 2) ^ 2 / 4 * ‖w k‖ ^ 2 ≤ P k := by
    set u := z (k + 1) + t (k + 1) • (y (k + 1) - z (k + 1)) - xStar
    set c := b (k + 1) / (2 * t (k + 1))
    have hsq : 0 ≤ ‖u - c • w k‖ ^ 2 := sq_nonneg _
    have hexp : ‖u - c • w k‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * c * ⟪u, w k⟫_ℝ + c ^ 2 * ‖w k‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    have hu_inner : 2 * c * ⟪u, w k⟫_ℝ =
        b (k + 1) / t (k + 1) * ⟪w k, x k - xStar⟫_ℝ -
          γ * b (k + 1) / t (k + 1) * ‖w k‖ ^ 2 -
          b (k + 1) * ⟪w k, z (k + 1) - y (k + 1)⟫_ℝ := by
      have ht_ne : t (k + 1) ≠ 0 := by simp only [t]; positivity
      have hu_rew : u = (x k - xStar) - γ • w k - t (k + 1) • (z (k + 1) - y (k + 1)) := by
        simp only [u]; rw [hz_succ k]; module
      rw [hu_rew, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm (w k) (x k - xStar),
        real_inner_comm (w k) (z (k + 1) - y (k + 1))]
      simp only [c]
      field_simp [ht_ne]
    have hcoeff_eq :
        a (k + 1) - c ^ 2 - (γ + ρ) * (b (k + 1) / t (k + 1)) =
          γ ^ 2 * ((k : ℝ) + 2) ^ 2 / 4 := by
      have ht_ne : t (k + 1) ≠ 0 := by simp only [t]; positivity
      simp only [a, b, c, t, η, Nat.cast_add, Nat.cast_one]
      field_simp [ht_ne]; ring
    have hbt_nn : 0 ≤ b (k + 1) / t (k + 1) := by simp only [b, t]; positivity
    have hchm_mul : -(ρ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2) ≤
        b (k + 1) / t (k + 1) * ⟪w k, x k - xStar⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hw_chm hbt_nn
      linarith
    have hP_eq : P k = a (k + 1) * ‖w k‖ ^ 2 + b (k + 1) * ⟪w k, z (k + 1) - y (k + 1)⟫_ℝ +
        ‖u‖ ^ 2 := rfl
    rw [hP_eq]
    have halg : (a (k + 1) - c ^ 2 - (γ + ρ) * (b (k + 1) / t (k + 1))) * ‖w k‖ ^ 2 =
        a (k + 1) * ‖w k‖ ^ 2 - c ^ 2 * ‖w k‖ ^ 2 - γ * b (k + 1) / t (k + 1) * ‖w k‖ ^ 2 -
          ρ * (b (k + 1) / t (k + 1)) * ‖w k‖ ^ 2 := by ring
    have hstep_comb : (a (k + 1) - c ^ 2 - (γ + ρ) * (b (k + 1) / t (k + 1))) * ‖w k‖ ^ 2 ≤
        a (k + 1) * ‖w k‖ ^ 2 + b (k + 1) * ⟪w k, z (k + 1) - y (k + 1)⟫_ℝ + ‖u‖ ^ 2 := by
      linarith
    rwa [hcoeff_eq] at hstep_comb
  have hden : 0 < γ ^ 2 * ((k : ℝ) + 2) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  linarith

end AEG

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `aeg_convergence` (`IsAEGStep`)
on `ℝ` with `F = id`, `T = 0`, `L = 1`, `ρ = 0`, `γ = 1 / 2`, and `y 0 = 1`. -/
theorem aeg_nonempty_witness :
    let F : ℝ → ℝ := id
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let L : ℝ := 1
    let ρ : ℝ := 0
    let γ : ℝ := 1 / 2
    let η : ℝ := γ + 2 * ρ
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
    let ηHat : ℕ → ℝ := fun k ↦ (t k - 1) * η / t k
    let θ : ℕ → ℝ := fun k ↦ (t k - 1) / t (k + 1)
    let ν : ℕ → ℝ := fun k ↦ t k / t (k + 1)
    let step : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k s ↦
      let wPrev := s.1; let yCur := s.2.1; let zCur := s.2.2
      let xCur := yCur - η * F yCur + ηHat k * wPrev
      let w := F xCur
      let zNext := xCur - γ * w
      let yNext := zNext + θ k * (zNext - zCur) + ν k * (yCur - zNext)
      (w, yNext, zNext)
    let state : ℕ → ℝ × ℝ × ℝ := fun k ↦ Nat.rec (0, 1, 1) step k
    let wPrev : ℕ → ℝ := fun k ↦ (state k).1
    let y : ℕ → ℝ := fun k ↦ (state k).2.1
    let z : ℕ → ℝ := fun k ↦ (state k).2.2
    let x : ℕ → ℝ := fun k ↦ y k - η * F (y k) + ηHat k * wPrev k
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (0 : ℝ) < L ∧ 0 < γ ∧ 0 < γ + 2 * ρ ∧ L * (γ + 2 * ρ) ≤ 1 ∧
    z 0 = y 0 ∧ y 0 ≠ 0 ∧ F (y 0) ≠ 0 ∧
    IsAEGStep F T (γ + 2 * ρ)
      ((2 - 1) * (γ + 2 * ρ) / 2) γ ((2 - 1) / 3) (2 / 3)
      0 (y 0) (z 0) (x 0) 0 (z 1) (y 1) ∧
    ∀ k : ℕ, IsAEGStep F T (γ + 2 * ρ)
      (((((k + 1 : ℕ) : ℝ) + 2) - 1) * (γ + 2 * ρ) / (((k + 1 : ℕ) : ℝ) + 2))
      γ (((((k + 1 : ℕ) : ℝ) + 2) - 1) / (((k + 2 : ℕ) : ℝ) + 2))
      ((((k + 1 : ℕ) : ℝ) + 2) / (((k + 2 : ℕ) : ℝ) + 2))
      (F (x k) + 0) (y (k + 1)) (z (k + 1)) (x (k + 1)) 0 (z (k + 2)) (y (k + 2)) := by
  intro F T L ρ γ η t ηHat θ ν step state wPrev y z x
  refine ⟨fun u v s t hs ht ↦ ?_, fun u v ↦ ?_, ?_,
    by norm_num [L], by norm_num [γ], by norm_num [γ, ρ], by norm_num [L, γ, ρ],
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
    · simp only [x, y, wPrev, state, add_zero, smul_eq_mul, η, ηHat, t]; norm_num
    · simp only [z, x, y, wPrev, state, step, add_zero, smul_eq_mul]; rfl
    · simp only [y, z, state, step, smul_eq_mul, θ, ν, t]; norm_num
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · change x (k + 1) = y (k + 1) - η * (F (y (k + 1)) + 0) +
        ηHat (k + 1) * (F (x k) + 0)
      rw [add_zero, add_zero]
    · change z (k + 2) = x (k + 1) - γ * (F (x (k + 1)) + 0)
      rw [add_zero]
    · change y (k + 2) = z (k + 2) + θ (k + 1) * (z (k + 2) - z (k + 1)) +
        ν (k + 1) * (y (k + 1) - z (k + 2))
      rfl

end Witnesses

end Papers.arxiv_2303_17192
