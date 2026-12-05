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
# Extra-Anchored and Fast Extragradient Methods (Sections 7.1–7.2)

Formalization of Sections 7.1–7.2 of Quoc Tran-Dinh's survey *Sublinear Convergence Rates of
Extragradient-Type Methods: A Survey on Classical and Recent Developments* (`arXiv:2303.17192v1`):

- **Section 7.1 — Extra-anchored gradient method (EAG2)**:
  - Scheme `\label{eq:EAG4MVIP}` and reformulation `\label{eq:EAG4MVIP_reform}` on a real Hilbert
    space $H$ for $0 \in F(x) + T(x)$ with monotone $L$-Lipschitz $F$ and $3$-cyclically monotone
    $T$.
  - Potential function `\label{eq:EAG4MVIP_potential_func}` and **Theorem 7.1**:
    $\mathcal{O}(1/k)$ last-iterate residual rate `\label{eq:EAG4MVIP_convergence1}`.
- **Section 7.2 — Fast extragradient method (FEG2)**:
  - Scheme `\label{eq:EAG4NI}`, reformulation `\label{eq:EAG4NI_ex3}`, and resolvent form
    `\label{eq:EAG4NI_impl}` under $\rho$-co-hypomonotonicity of $\Phi = F + T$ and $2 L \rho < 1$.
  - **Theorem 7.2**: $\mathcal{O}(1/k)$ last-iterate residual rate
    `\label{eq:EAG4NI_convergence1}`.

(See `PastExtraAnchored.lean` for Section 7.3 PEAG2.)

## Main declarations

- `Papers.arxiv_2303_17192.IsEAG2Step`,
  `Papers.arxiv_2303_17192.isEAG2Step_iff_setResolvent`,
  `Papers.arxiv_2303_17192.eagPotential`
- `Papers.arxiv_2303_17192.eag2_potential_descent`,
  `Papers.arxiv_2303_17192.eag2_convergence` (Theorem 7.1)
- `Papers.arxiv_2303_17192.IsFEG2Step`,
  `Papers.arxiv_2303_17192.isFEG2Step_iff_setResolvent`,
  `Papers.arxiv_2303_17192.feg2_potential_descent`,
  `Papers.arxiv_2303_17192.feg2_convergence` (Theorem 7.2)
- `Papers.arxiv_2303_17192.eag2_nonempty_witness`,
  `Papers.arxiv_2303_17192.feg2_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 7:
  - `\label{eq:EAG4MVIP}`, `\label{eq:EAG4MVIP_potential_func}`:
    `IsEAG2Step`, `isEAG2Step_iff_setResolvent`, `eagPotential`
  - `\label{th:EAG4MVIP_convergence}`: `eag2_potential_descent`, `eag2_convergence`
  - `\label{eq:EAG4NI}`, `\label{eq:EAG4NI_impl}`:
    `IsFEG2Step`, `isFEG2Step_iff_setResolvent`
  - `\label{th:cEAG_convergence}`: `feg2_potential_descent`, `feg2_convergence`

## Formalization notes

None in Sections 7.1–7.2 (see `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`)
and `PastExtraAnchored.lean` for Section 7.3).
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section EAG2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the extra-anchored gradient method (EAG2) (`\label{eq:EAG4MVIP}` /
`\label{eq:EAG4MVIP_reform}`):
$y_k = \tau_k x_0 + (1 - \tau_k) x_k - \hat{\eta}_k (F(x_k) + \zeta_k)$ with $\zeta_k \in T(y_k)$,
and $x_{k+1} = \tau_k x_0 + (1 - \tau_k) x_k - \eta_k (F(y_k) + \xi_{k+1})$ with
$\xi_{k+1} \in T(x_{k+1})$. -/
def IsEAG2Step (F : H → H) (T : H → Set H) (τ η ηHat : ℝ)
    (x₀ x y xNext ζ ξNext : H) : Prop :=
  ζ ∈ T y ∧ ξNext ∈ T xNext ∧
    y = τ • x₀ + (1 - τ) • x - ηHat • (F x + ζ) ∧
    xNext = τ • x₀ + (1 - τ) • x - η • (F y + ξNext)

/-- Definitional unfolding of `IsEAG2Step`. -/
theorem isEAG2Step_def (F : H → H) (T : H → Set H) (τ η ηHat : ℝ)
    (x₀ x y xNext ζ ξNext : H) :
    IsEAG2Step F T τ η ηHat x₀ x y xNext ζ ξNext ↔
      ζ ∈ T y ∧ ξNext ∈ T xNext ∧
        y = τ • x₀ + (1 - τ) • x - ηHat • (F x + ζ) ∧
        xNext = τ • x₀ + (1 - τ) • x - η • (F y + ξNext) := Iff.rfl

/-- Equivalence of `IsEAG2Step` with the resolvent formulation `\label{eq:EAG4MVIP}`. -/
theorem isEAG2Step_iff_setResolvent {F : H → H} {T : H → Set H} {τ η ηHat : ℝ}
    {x₀ x y xNext : H} :
    (∃ ζ ξNext, IsEAG2Step F T τ η ηHat x₀ x y xNext ζ ξNext) ↔
      y ∈ MonotoneOperator.setResolvent T ηHat (τ • x₀ + (1 - τ) • x - ηHat • F x) ∧
      xNext ∈ MonotoneOperator.setResolvent T η (τ • x₀ + (1 - τ) • x - η • F y) := by
  simp only [IsEAG2Step, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ζ, ξNext, hζ, hξNext, hy, hxNext⟩
    refine ⟨⟨ζ, hζ, ?_⟩, ⟨ξNext, hξNext, ?_⟩⟩
    · rw [hy, smul_add]; abel
    · rw [hxNext, smul_add]; abel
  · rintro ⟨⟨ζ, hζ, hy⟩, ⟨ξNext, hξNext, hxNext⟩⟩
    refine ⟨ζ, ξNext, hζ, hξNext, ?_, ?_⟩
    · have : y = τ • x₀ + (1 - τ) • x - ηHat • F x - ηHat • ζ := eq_sub_of_add_eq hy
      rw [this, smul_add]; abel
    · have : xNext = τ • x₀ + (1 - τ) • x - η • F y - η • ξNext := eq_sub_of_add_eq hxNext
      rw [this, smul_add]; abel

/-- Potential function `\label{eq:EAG4MVIP_potential_func}` for EAG2 and FEG2:
$$\mathcal{V}_k = a_k \|w^k\|^2 + b_k \langle w^k, x^k - x^0 \rangle.$$ -/
def eagPotential (a b : ℝ) (x₀ x w : H) : ℝ :=
  a * ‖w‖ ^ 2 + b * ⟪w, x - x₀⟫_ℝ

/-- Definitional unfolding of `eagPotential`. -/
theorem eagPotential_def (a b : ℝ) (x₀ x w : H) :
    eagPotential a b x₀ x w = a * ‖w‖ ^ 2 + b * ⟪w, x - x₀⟫_ℝ := rfl

/-- One-step potential descent for EAG2 (from the proof of Theorem 7.1):
when $b_{k+1} = b_k / (1 - \tau_k)$, $\hat{\eta}_k = (1 - \tau_k) \eta$,
$a_k = \frac{b_k \eta (1 - \tau_k)}{2 \tau_k}$, and $a_{k+1} = \frac{b_{k+1} \eta}{2 \tau_k}$,
we have $\mathcal{V}_{k+1} \le \mathcal{V}_k$. -/
theorem eag2_potential_descent {F : H → H} {T : H → Set H} {L η τ b : ℝ}
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hL : 0 ≤ L) (hη : 0 < η) (hLη : L * η ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hb : 0 < b)
    {x₀ x y xNext ξ ζ ξNext : H}
    (hξ : ξ ∈ T x) (hstep : IsEAG2Step F T τ η ((1 - τ) * η) x₀ x y xNext ζ ξNext) :
    let bNext := b / (1 - τ)
    let a := b * η * (1 - τ) / (2 * τ)
    let aNext := bNext * η / (2 * τ)
    eagPotential aNext bNext x₀ xNext (F xNext + ξNext) ≤
      eagPotential a b x₀ x (F x + ξ) := by
  intro bNext a aNext
  obtain ⟨hζ, hξNext, hy, hxNext⟩ := hstep
  have h1mτ : 0 < 1 - τ := by linarith
  have hbNext_pos : 0 < bNext := div_pos hb h1mτ
  set w := F x + ξ
  set wNext := F xNext + ξNext
  set wHatNext := F y + ξNext
  set wTilde := F x + ζ
  have hcomb_mono : 0 ≤ ⟪wNext, xNext - x⟫_ℝ - ⟪wTilde, xNext - x⟫_ℝ +
      ⟪w - wTilde, x - y⟫_ℝ := by
    have hcyc := three_cyclic_ineq hT hξNext hξ hζ
    have hFm : 0 ≤ ⟪F xNext - F x, xNext - x⟫_ℝ := hF_mono xNext x
    have hrew : ⟪wNext, xNext - x⟫_ℝ - ⟪wTilde, xNext - x⟫_ℝ + ⟪w - wTilde, x - y⟫_ℝ =
        (⟪ξNext, xNext - x⟫_ℝ + ⟪ξ, x - y⟫_ℝ + ⟪ζ, y - xNext⟫_ℝ) +
          ⟪F xNext - F x, xNext - x⟫_ℝ := by
      have ha : y - xNext = -((xNext - x) + (x - y)) := by abel
      have hw_wt : w - wTilde = ξ - ζ := by simp only [w, wTilde]; abel
      have hwN_wt : wNext - wTilde = (F xNext - F x) + (ξNext - ζ) := by
        simp only [wNext, wTilde]; abel
      have h1 : ⟪wNext, xNext - x⟫_ℝ - ⟪wTilde, xNext - x⟫_ℝ =
          ⟪wNext - wTilde, xNext - x⟫_ℝ := by rw [inner_sub_left]
      rw [h1, hwN_wt, hw_wt, ha, inner_add_left, inner_sub_left, inner_sub_left,
        inner_sub_left, inner_neg_right, inner_add_right]
      ring
    linarith
  have hdx1 : xNext - x = -((τ / (1 - τ)) • (xNext - x₀)) - (η / (1 - τ)) • wHatNext := by
    have h1 : (1 - τ) • (xNext - x) = -(τ • (xNext - x₀)) - η • wHatNext := by
      have h2 : xNext - τ • x₀ - (1 - τ) • x = -(η • wHatNext) := by
        rw [hxNext]; simp only [wHatNext]; abel
      calc
        (1 - τ) • (xNext - x) = (xNext - τ • x₀ - (1 - τ) • x) - τ • (xNext - x₀) := by module
        _ = -(η • wHatNext) - τ • (xNext - x₀) := by rw [h2]
        _ = -(τ • (xNext - x₀)) - η • wHatNext := by abel
    calc
      xNext - x = (1 - τ)⁻¹ • ((1 - τ) • (xNext - x)) := by
        rw [smul_smul, inv_mul_cancel₀ h1mτ.ne', one_smul]
      _ = (1 - τ)⁻¹ • (-(τ • (xNext - x₀)) - η • wHatNext) := by rw [h1]
      _ = -((τ / (1 - τ)) • (xNext - x₀)) - (η / (1 - τ)) • wHatNext := by
        simp only [smul_sub, smul_neg, smul_smul, div_eq_inv_mul]
  have hdx2 : xNext - x = -(τ • (x - x₀)) - η • wHatNext := by
    rw [hxNext]; simp only [wHatNext]; module
  have hxy : x - y = τ • (x - x₀) + ((1 - τ) * η) • wTilde := by
    rw [hy]; simp only [wTilde]; module
  have hinner_ineq :
      τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ ≥
        η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪wTilde, wHatNext⟫_ℝ -
          (1 - τ) * η * ⟪w, wTilde⟫_ℝ + (1 - τ) * η * ‖wTilde‖ ^ 2 := by
    have h1 : ⟪wNext, xNext - x⟫_ℝ =
        -(τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ) - η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ := by
      rw [hdx1, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    have h2 : ⟪wTilde, xNext - x⟫_ℝ =
        -(τ * ⟪wTilde, x - x₀⟫_ℝ) - η * ⟪wTilde, wHatNext⟫_ℝ := by
      rw [hdx2, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    have h3 : ⟪w - wTilde, x - y⟫_ℝ =
        τ * ⟪w, x - x₀⟫_ℝ - τ * ⟪wTilde, x - x₀⟫_ℝ +
          (1 - τ) * η * ⟪w, wTilde⟫_ℝ - (1 - τ) * η * ‖wTilde‖ ^ 2 := by
      rw [hxy, inner_add_right, inner_sub_left, inner_sub_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    linarith
  have hxny : xNext - y = -(η • wHatNext) + ((1 - τ) * η) • wTilde := by
    rw [hxNext, hy]; simp only [wHatNext, wTilde]; abel
  have hlip : ‖wNext - wHatNext‖ ^ 2 ≤
      L ^ 2 * ‖η • wHatNext - ((1 - τ) * η) • wTilde‖ ^ 2 := by
    have hdw : wNext - wHatNext = F xNext - F y := by simp only [wNext, wHatNext]; abel
    have hnx : xNext - y = -(η • wHatNext - ((1 - τ) * η) • wTilde) := by rw [hxny]; abel
    rw [hdw, ← norm_neg (η • wHatNext - ((1 - τ) * η) • wTilde), ← hnx]
    exact hF_lip.norm_sub_sq_le xNext y
  have hlip_exp :
      ‖wNext‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHatNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ +
        2 * L ^ 2 * η ^ 2 * (1 - τ) * ⟪wHatNext, wTilde⟫_ℝ -
        L ^ 2 * (1 - τ) ^ 2 * η ^ 2 * ‖wTilde‖ ^ 2 ≤ 0 := by
    have hL1 := norm_sub_sq_real wNext wHatNext
    have hR1 := norm_sub_sq_real (η • wHatNext) (((1 - τ) * η) • wTilde)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hR1
    nlinarith
  have hsq1 : 0 ≤ ‖wHatNext - (1 - τ) • wTilde‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖w - wTilde‖ ^ 2 := sq_nonneg _
  have hexp1 : ‖wHatNext - (1 - τ) • wTilde‖ ^ 2 =
      ‖wHatNext‖ ^ 2 - 2 * (1 - τ) * ⟪wHatNext, wTilde⟫_ℝ + (1 - τ) ^ 2 * ‖wTilde‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hexp2 : ‖w - wTilde‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, wTilde⟫_ℝ + ‖wTilde‖ ^ 2 :=
    norm_sub_sq_real w wTilde
  have hLη_sq : 0 ≤ 1 - L ^ 2 * η ^ 2 := by
    have h0 : 0 ≤ L * η := mul_nonneg hL hη.le
    nlinarith
  have hcoeff_pos : 0 < b / τ := div_pos hb hτ0
  have hcoeff2_pos : 0 < bNext * η / (2 * τ) := by positivity
  have hmul_inner := mul_le_mul_of_nonneg_left hinner_ineq hcoeff_pos.le
  have hmul_lip : bNext * η / (2 * τ) *
      (‖wNext‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHatNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ +
        2 * L ^ 2 * η ^ 2 * (1 - τ) * ⟪wHatNext, wTilde⟫_ℝ -
        L ^ 2 * (1 - τ) ^ 2 * η ^ 2 * ‖wTilde‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff2_pos.le hlip_exp
  have hsum_sq_nn : 0 ≤
      bNext * η * (1 - L ^ 2 * η ^ 2) / (2 * τ) * ‖wHatNext - (1 - τ) • wTilde‖ ^ 2 +
        bNext * η * (1 - τ) ^ 2 / (2 * τ) * ‖w - wTilde‖ ^ 2 := by
    apply add_nonneg
    · exact mul_nonneg (by positivity) hsq1
    · exact mul_nonneg (by positivity) hsq2
  have hcomm : ⟪wTilde, wHatNext⟫_ℝ = ⟪wHatNext, wTilde⟫_ℝ := real_inner_comm _ _
  have hid :
      eagPotential a b x₀ x w - eagPotential aNext bNext x₀ xNext wNext -
        (bNext * η * (1 - L ^ 2 * η ^ 2) / (2 * τ) * ‖wHatNext - (1 - τ) • wTilde‖ ^ 2 +
          bNext * η * (1 - τ) ^ 2 / (2 * τ) * ‖w - wTilde‖ ^ 2) =
        b / τ * (τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ -
          (η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪wTilde, wHatNext⟫_ℝ -
            (1 - τ) * η * ⟪w, wTilde⟫_ℝ + (1 - τ) * η * ‖wTilde‖ ^ 2)) -
        bNext * η / (2 * τ) *
          (‖wNext‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHatNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ +
            2 * L ^ 2 * η ^ 2 * (1 - τ) * ⟪wHatNext, wTilde⟫_ℝ -
            L ^ 2 * (1 - τ) ^ 2 * η ^ 2 * ‖wTilde‖ ^ 2) := by
    simp only [eagPotential_def, a, aNext, bNext]
    rw [hexp1, hexp2, hcomm]
    field_simp [hτ0.ne', h1mτ.ne']
    ring
  linarith

/-- **Theorem 7.1**:
for an EAG2 sequence generated by `\label{eq:EAG4MVIP}` with $\tau_k = 1 / (k + 2)$,
$\eta \in (0, 1 / L]$, and $\hat{\eta}_k = (1 - \tau_k) \eta$, where $F$ is $L$-Lipschitz
continuous and monotone, $T$ is $3$-cyclically monotone, and $x^\star \in \mathrm{zer}(F + T)$,
we have for all $k \ge 0$:
$$\|F(x^k) + \xi^k\|^2 \le \frac{4 \|x^0 - x^\star\|^2 + 2 \eta^2 \|F(x^0) + \xi^0\|^2}
  {\eta^2 (k + 1)^2}.$$ -/
theorem eag2_convergence {F : H → H} {T : H → Set H} {L η : ℝ} {xStar : H}
    (hF_mono : IsMonotoneOperator F) (hF_lip : IsLipschitzOp L F)
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 ≤ L) (hη : 0 < η) (hLη : L * η ≤ 1)
    {x y ξ ζ : ℕ → H}
    (hξ0 : ξ 0 ∈ T (x 0))
    (hstep : ∀ k : ℕ, IsEAG2Step F T (1 / ((k : ℝ) + 2)) η
      ((1 - 1 / ((k : ℝ) + 2)) * η) (x 0) (x k) (y k) (x (k + 1)) (ζ k) (ξ (k + 1))) :
    ∀ k : ℕ,
      ‖F (x k) + ξ k‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η ^ 2 * ‖F (x 0) + ξ 0‖ ^ 2) /
          (η ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hξ : ∀ k, ξ k ∈ T (x k) := by
    intro k; cases k with
    | zero => exact hξ0
    | succ m => exact (hstep m).2.1
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let a : ℕ → ℝ := fun k ↦ η * ((k : ℝ) + 1) ^ 2 / 2
  let V : ℕ → ℝ := fun k ↦ eagPotential (a k) (b k) (x 0) (x k) (F (x k) + ξ k)
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hτ0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hτ1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk2]; linarith
    have hd := eag2_potential_descent hF_mono hF_lip hT hL hη hLη hτ0 hτ1 hk1 (hξ k) (hstep k)
    dsimp only at hd
    have hb_eq : b k / (1 - 1 / ((k : ℝ) + 2)) = b (k + 1) := by
      simp only [b, Nat.cast_add, Nat.cast_one]
      have h1 : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        field_simp [hk2.ne']; ring
      rw [h1]; field_simp [hk1.ne', hk2.ne']; ring
    have ha_eq : b k * η * (1 - 1 / ((k : ℝ) + 2)) / (2 * (1 / ((k : ℝ) + 2))) = a k := by
      simp only [a, b]; field_simp [hk2.ne']; ring
    have haNext_eq : b (k + 1) * η / (2 * (1 / ((k : ℝ) + 2))) = a (k + 1) := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]; field_simp [hk2.ne']; ring
    rw [hb_eq, ha_eq, haNext_eq] at hd
    exact hd
  intro k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hV_le : V k ≤ V 0 := hV_anti (Nat.zero_le k)
  have hV0 : V 0 = η / 2 * ‖F (x 0) + ξ 0‖ ^ 2 := by
    simp only [V, eagPotential_def, a, b, Nat.cast_zero, zero_add, one_pow, mul_one,
      sub_self, inner_zero_right, mul_zero, add_zero]
  have hΦ_mono : MonotoneOperator.IsSetMonotone (compositeOp F T) := by
    intro u₁ v₁ _ _ h1 h2
    obtain ⟨ξ₁, hξ₁, rfl⟩ := mem_compositeOp_iff.mp h1
    obtain ⟨ξ₂, hξ₂, rfl⟩ := mem_compositeOp_iff.mp h2
    have hTm : MonotoneOperator.IsSetMonotone T := fun x₁ y₁ x₂ y₂ hx₁ hx₂ ↦ by
      have hcyc := three_cyclic_ineq hT hx₁ hx₂ hx₂
      rw [sub_self, inner_zero_right, add_zero] at hcyc
      have hneg : y₁ - x₁ = -(x₁ - y₁) := by abel
      rw [hneg, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, real_inner_comm] at hcyc
      exact hcyc
    have hFm := hF_mono u₁ v₁
    rw [real_inner_comm] at hFm
    have hTm' := hTm hξ₁ hξ₂
    have hsplit : (F u₁ + ξ₁) - (F v₁ + ξ₂) = (F u₁ - F v₁) + (ξ₁ - ξ₂) := by abel
    rw [hsplit, inner_add_right]
    linarith
  have hw_mono : 0 ≤ ⟪F (x k) + ξ k, x k - xStar⟫_ℝ := by
    have hwk : F (x k) + ξ k ∈ compositeOp F T (x k) := mem_compositeOp_iff.mpr ⟨ξ k, hξ k, rfl⟩
    have hm := hΦ_mono hwk hxStar
    rwa [sub_zero, real_inner_comm] at hm
  have hV_lower : η * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 -
      1 / η * ‖x 0 - xStar‖ ^ 2 ≤ V k := by
    have hy := anchor_inner_young_le (c := η) (b := b k) hη (F (x k) + ξ k) (x 0) (x k) xStar
    have h3 : 0 ≤ b k * ⟪F (x k) + ξ k, x k - xStar⟫_ℝ := mul_nonneg hk1.le hw_mono
    have ha_sub : a k * ‖F (x k) + ξ k‖ ^ 2 - η * (b k) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 =
        η * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 := by
      simp only [a, b]; ring
    simp only [V, eagPotential_def]
    linarith
  have hcomb : η * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 ≤
      1 / η * ‖x 0 - xStar‖ ^ 2 + η / 2 * ‖F (x 0) + ξ 0‖ ^ 2 := by linarith
  have hden : 0 < η ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * η by positivity)
  have hL_eq : 4 * η * (η * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2) =
      ‖F (x k) + ξ k‖ ^ 2 * (η ^ 2 * ((k : ℝ) + 1) ^ 2) := by ring
  have hR_eq : 4 * η * (1 / η * ‖x 0 - xStar‖ ^ 2 + η / 2 * ‖F (x 0) + ξ 0‖ ^ 2) =
      4 * ‖x 0 - xStar‖ ^ 2 + 2 * η ^ 2 * ‖F (x 0) + ξ 0‖ ^ 2 := by
    field_simp [hη.ne']; ring
  linarith

end EAG2

section FEG2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the fast extragradient method (FEG2) (`\label{eq:EAG4NI}` /
`\label{eq:EAG4NI_ex3}`):
$y_k = x_k + \tau_k (x_0 - x_k) - (\hat{\eta}_k - \beta_k) (F(x_k) + \xi_k)$ and
$x_{k+1} = x_k + \tau_k (x_0 - x_k) - \eta (F(y_k) + \xi_{k+1}) + \beta_k (F(x_k) + \xi_k)$ with
$\xi_{k+1} \in T(x_{k+1})$. -/
def IsFEG2Step (F : H → H) (T : H → Set H) (τ η ηHat β : ℝ)
    (x₀ x y xNext ξ ξNext : H) : Prop :=
  ξNext ∈ T xNext ∧
    y = x + τ • (x₀ - x) - (ηHat - β) • (F x + ξ) ∧
    xNext = x + τ • (x₀ - x) - η • (F y + ξNext) + β • (F x + ξ)

/-- Definitional unfolding of `IsFEG2Step`. -/
theorem isFEG2Step_def (F : H → H) (T : H → Set H) (τ η ηHat β : ℝ)
    (x₀ x y xNext ξ ξNext : H) :
    IsFEG2Step F T τ η ηHat β x₀ x y xNext ξ ξNext ↔
      ξNext ∈ T xNext ∧
        y = x + τ • (x₀ - x) - (ηHat - β) • (F x + ξ) ∧
        xNext = x + τ • (x₀ - x) - η • (F y + ξNext) + β • (F x + ξ) := Iff.rfl

/-- Equivalence of `IsFEG2Step` with the resolvent formulation `\label{eq:EAG4NI_impl}`. -/
theorem isFEG2Step_iff_setResolvent {F : H → H} {T : H → Set H} {τ η ηHat β : ℝ}
    {x₀ x y xNext ξ : H} :
    (∃ ξNext, IsFEG2Step F T τ η ηHat β x₀ x y xNext ξ ξNext) ↔
      y = x + τ • (x₀ - x) - (ηHat - β) • (F x + ξ) ∧
      xNext ∈ MonotoneOperator.setResolvent T η (y - η • F y + ηHat • (F x + ξ)) := by
  simp only [IsFEG2Step, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ξNext, hξNext, hy, hxNext⟩
    refine ⟨hy, ξNext, hξNext, ?_⟩
    have hy' : x + τ • (x₀ - x) = y + (ηHat - β) • (F x + ξ) := by rw [hy]; abel
    rw [hxNext, hy']; module
  · rintro ⟨hy, ξNext, hξNext, hres⟩
    refine ⟨ξNext, hξNext, hy, ?_⟩
    have h1 : xNext = y - η • F y + ηHat • (F x + ξ) - η • ξNext := eq_sub_of_add_eq hres
    rw [h1, hy]; module

/-- One-step potential descent for FEG2 (from the proof of Theorem 7.2):
with $\tau_k = 1 / (k + 2)$, $\beta_k = 2 \rho (1 - \tau_k)$, $\hat{\eta}_k = (1 - \tau_k) \eta$,
$b_k = k + 1$, and $a_k = ((\eta - 2\rho)(k + 1) + 2\rho)(k + 1) / 2$, under
$\rho$-co-hypomonotonicity of $\Phi = F + T$, $L$-Lipschitz continuity of $F$, and $L \eta \le 1$,
we have $\mathcal{V}_{k+1} \le \mathcal{V}_k$. -/
theorem feg2_potential_descent {F : H → H} {T : H → Set H} {L ρ η : ℝ}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hL : 0 ≤ L) (hη : 0 < η) (hLη : L * η ≤ 1)
    (k : ℕ) {x₀ x y xNext ξ ξNext : H}
    (hξ : ξ ∈ T x)
    (hstep : IsFEG2Step F T (1 / ((k : ℝ) + 2)) η
      ((1 - 1 / ((k : ℝ) + 2)) * η) (2 * ρ * (1 - 1 / ((k : ℝ) + 2)))
      x₀ x y xNext ξ ξNext) :
    let b : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
    let a : ℕ → ℝ := fun j ↦ ((η - 2 * ρ) * ((j : ℝ) + 1) + 2 * ρ) * ((j : ℝ) + 1) / 2
    eagPotential (a (k + 1)) (b (k + 1)) x₀ xNext (F xNext + ξNext) ≤
      eagPotential (a k) (b k) x₀ x (F x + ξ) := by
  intro b a
  obtain ⟨hξNext, hy, hxNext⟩ := hstep
  set τ : ℝ := 1 / ((k : ℝ) + 2)
  set β : ℝ := 2 * ρ * (1 - τ)
  set ηHat : ℝ := (1 - τ) * η
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by simp only [τ]; rw [div_lt_one hk2]; linarith
  have h1mτ : 0 < 1 - τ := by linarith
  have h1mτ_eq : 1 - τ = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    simp only [τ]; field_simp [hk2.ne']; ring
  have hbNext : b (k + 1) = b k / (1 - τ) := by
    rw [h1mτ_eq]; simp only [b, Nat.cast_add, Nat.cast_one]
    field_simp [hk1.ne', hk2.ne']; ring
  set w := F x + ξ
  set wNext := F xNext + ξNext
  set wHatNext := F y + ξNext
  have hw_mem : w ∈ compositeOp F T x := mem_compositeOp_iff.mpr ⟨ξ, hξ, rfl⟩
  have hwNext_mem : wNext ∈ compositeOp F T xNext := mem_compositeOp_iff.mpr ⟨ξNext, hξNext, rfl⟩
  have hchm : 0 ≤ ⟪wNext - w, xNext - x⟫_ℝ + ρ * ‖wNext - w‖ ^ 2 := by
    have hm := hΦ_chm hwNext_mem hw_mem
    linarith
  have hdx1 : xNext - x = -(τ • (x - x₀)) - η • wHatNext + β • w := by
    rw [hxNext]; simp only [wHatNext, w]; module
  have hdx2 : xNext - x = -((τ / (1 - τ)) • (xNext - x₀)) -
      (η / (1 - τ)) • wHatNext + (β / (1 - τ)) • w := by
    have h1 : (1 - τ) • (xNext - x) =
        -(τ • (xNext - x₀)) - η • wHatNext + β • w := by
      have h2 : xNext - x - τ • (x₀ - x) = -(η • wHatNext) + β • w := by
        rw [hxNext]; simp only [wHatNext, w]; abel
      calc
        (1 - τ) • (xNext - x) = (xNext - x - τ • (x₀ - x)) - τ • (xNext - x₀) := by module
        _ = (-(η • wHatNext) + β • w) - τ • (xNext - x₀) := by rw [h2]
        _ = -(τ • (xNext - x₀)) - η • wHatNext + β • w := by abel
    calc
      xNext - x = (1 - τ)⁻¹ • ((1 - τ) • (xNext - x)) := by
        rw [smul_smul, inv_mul_cancel₀ h1mτ.ne', one_smul]
      _ = (1 - τ)⁻¹ • (-(τ • (xNext - x₀)) - η • wHatNext + β • w) := by rw [h1]
      _ = -((τ / (1 - τ)) • (xNext - x₀)) - (η / (1 - τ)) • wHatNext + (β / (1 - τ)) • w := by
        simp only [smul_add, smul_sub, smul_neg, smul_smul, div_eq_inv_mul]
  have hinner_chm :
      τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ ≥
        η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪w, wHatNext⟫_ℝ -
          ρ * ‖wNext‖ ^ 2 + ρ * (1 - 2 * τ) * ‖w‖ ^ 2 := by
    have h1 : ⟪wNext, xNext - x⟫_ℝ =
        -(τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ) - η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ +
          β / (1 - τ) * ⟪wNext, w⟫_ℝ := by
      rw [hdx2, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
    have h2 : ⟪w, xNext - x⟫_ℝ =
        -(τ * ⟪w, x - x₀⟫_ℝ) - η * ⟪w, wHatNext⟫_ℝ + β * ‖w‖ ^ 2 := by
      rw [hdx1, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h3 : ‖wNext - w‖ ^ 2 = ‖wNext‖ ^ 2 - 2 * ⟪wNext, w⟫_ℝ + ‖w‖ ^ 2 :=
      norm_sub_sq_real wNext w
    have hβ_div : β / (1 - τ) = 2 * ρ := by simp only [β]; field_simp [h1mτ.ne']
    rw [inner_sub_left, h1, h2, h3, hβ_div] at hchm
    simp only [β] at hchm
    linarith
  have hxny : xNext - y = -(η • wHatNext) + ηHat • w := by
    rw [hxNext, hy]; simp only [wHatNext, w]; module
  have hlip : ‖wNext - wHatNext‖ ^ 2 ≤ L ^ 2 * ‖η • wHatNext - ηHat • w‖ ^ 2 := by
    have hdw : wNext - wHatNext = F xNext - F y := by simp only [wNext, wHatNext]; abel
    have hnx : xNext - y = -(η • wHatNext - ηHat • w) := by rw [hxny]; abel
    rw [hdw, ← norm_neg (η • wHatNext - ηHat • w), ← hnx]
    exact hF_lip.norm_sub_sq_le xNext y
  have hlip_exp :
      ‖wNext‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHatNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ +
        2 * L ^ 2 * η * ηHat * ⟪wHatNext, w⟫_ℝ - L ^ 2 * ηHat ^ 2 * ‖w‖ ^ 2 ≤ 0 := by
    have hL1 := norm_sub_sq_real wNext wHatNext
    have hR1 := norm_sub_sq_real (η • wHatNext) (ηHat • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hR1
    nlinarith
  have hLη_sq : 0 ≤ 1 - L ^ 2 * η ^ 2 := by
    have h0 : 0 ≤ L * η := mul_nonneg hL hη.le
    nlinarith
  have hexp_sq : ‖wHatNext - (1 - τ) • w‖ ^ 2 =
      ‖wHatNext‖ ^ 2 - 2 * (1 - τ) * ⟪wHatNext, w⟫_ℝ + (1 - τ) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hcomm : ⟪w, wHatNext⟫_ℝ = ⟪wHatNext, w⟫_ℝ := real_inner_comm _ _
  have hcoeff1 : 0 < b k / τ := by simp only [b]; positivity
  have hcoeff2 : 0 < b (k + 1) * η / (2 * τ) := by simp only [b]; positivity
  have hmul_chm := mul_le_mul_of_nonneg_left hinner_chm hcoeff1.le
  have hmul_lip : b (k + 1) * η / (2 * τ) *
      (‖wNext‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHatNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ +
        2 * L ^ 2 * η * ηHat * ⟪wHatNext, w⟫_ℝ - L ^ 2 * ηHat ^ 2 * ‖w‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff2.le hlip_exp
  have hsq_nn : 0 ≤ η * (1 - L ^ 2 * η ^ 2) * b (k + 1) / (2 * τ) *
      ‖wHatNext - (1 - τ) • w‖ ^ 2 :=
    mul_nonneg (by simp only [b]; positivity) (sq_nonneg _)
  have hid :
      eagPotential (a k) (b k) x₀ x w - eagPotential (a (k + 1)) (b (k + 1)) x₀ xNext wNext -
        η * (1 - L ^ 2 * η ^ 2) * b (k + 1) / (2 * τ) * ‖wHatNext - (1 - τ) • w‖ ^ 2 =
      b k / τ * (τ * ⟪w, x - x₀⟫_ℝ - τ / (1 - τ) * ⟪wNext, xNext - x₀⟫_ℝ -
        (η / (1 - τ) * ⟪wNext, wHatNext⟫_ℝ - η * ⟪w, wHatNext⟫_ℝ -
          ρ * ‖wNext‖ ^ 2 + ρ * (1 - 2 * τ) * ‖w‖ ^ 2)) -
      b (k + 1) * η / (2 * τ) *
        (‖wNext‖ ^ 2 + (1 - L ^ 2 * η ^ 2) * ‖wHatNext‖ ^ 2 - 2 * ⟪wNext, wHatNext⟫_ℝ +
          2 * L ^ 2 * η * ηHat * ⟪wHatNext, w⟫_ℝ - L ^ 2 * ηHat ^ 2 * ‖w‖ ^ 2) := by
    rw [hexp_sq, hcomm]
    simp only [eagPotential_def, a, b, ηHat, h1mτ_eq, τ, Nat.cast_add, Nat.cast_one]
    field_simp [hk1.ne', hk2.ne']
    ring
  linarith

/-- **Theorem 7.2**:
for an FEG2 sequence generated by `\label{eq:EAG4NI}` with $\tau_k = 1 / (k + 2)$,
$\beta_k = 2 \rho (1 - \tau_k)$, $\eta \in (2\rho, 1/L]$, and $\hat{\eta}_k = (1 - \tau_k) \eta$,
where $\Phi = F + T$ is $\rho$-co-hypomonotone, $F$ is $L$-Lipschitz continuous, and
$x^\star \in \mathrm{zer}(F + T)$, we have for all $k \ge 0$:
$$\|F(x^k) + \xi^k\|^2 \le
  \frac{4 \|x^0 - x^\star\|^2 + 2 \eta (\eta - 2\rho) \|F(x^0) + \xi^0\|^2}
    {(\eta - 2\rho)^2 (k + 1)^2}.$$ -/
theorem feg2_convergence {F : H → H} {T : H → Set H} {L ρ η : ℝ} {xStar : H}
    (hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T))
    (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 ≤ L) (hη_lo : 2 * ρ < η) (hη_pos : 0 < η) (hLη : L * η ≤ 1)
    {x y ξ : ℕ → H}
    (hξ0 : ξ 0 ∈ T (x 0))
    (hstep : ∀ k : ℕ, IsFEG2Step F T (1 / ((k : ℝ) + 2)) η
      ((1 - 1 / ((k : ℝ) + 2)) * η) (2 * ρ * (1 - 1 / ((k : ℝ) + 2)))
      (x 0) (x k) (y k) (x (k + 1)) (ξ k) (ξ (k + 1))) :
    ∀ k : ℕ,
      ‖F (x k) + ξ k‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2) /
          ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have hξ : ∀ k, ξ k ∈ T (x k) := by
    intro k; cases k with
    | zero => exact hξ0
    | succ m => exact (hstep m).1
  have hη2ρ : 0 < η - 2 * ρ := by linarith
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
  let a : ℕ → ℝ := fun j ↦ ((η - 2 * ρ) * ((j : ℝ) + 1) + 2 * ρ) * ((j : ℝ) + 1) / 2
  let V : ℕ → ℝ := fun k ↦ eagPotential (a k) (b k) (x 0) (x k) (F (x k) + ξ k)
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦
    feg2_potential_descent hΦ_chm hF_lip hL hη_pos hLη k (hξ k) (hstep k)
  intro k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hV_le : V k ≤ V 0 := hV_anti (Nat.zero_le k)
  have hV0 : V 0 = η / 2 * ‖F (x 0) + ξ 0‖ ^ 2 := by
    simp only [V, eagPotential_def, a, b, Nat.cast_zero, zero_add, sub_self, inner_zero_right,
      mul_zero, add_zero]
    ring
  have hw_chm : -ρ * ‖F (x k) + ξ k‖ ^ 2 ≤ ⟪F (x k) + ξ k, x k - xStar⟫_ℝ := by
    have hwk : F (x k) + ξ k ∈ compositeOp F T (x k) := mem_compositeOp_iff.mpr ⟨ξ k, hξ k, rfl⟩
    simpa only [sub_zero] using hΦ_chm hwk hxStar
  have hV_lower : (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 -
      1 / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2 ≤ V k := by
    have hy := anchor_inner_young_le (c := η - 2 * ρ) (b := b k) hη2ρ
      (F (x k) + ξ k) (x 0) (x k) xStar
    have h3 : -(b k * ρ * ‖F (x k) + ξ k‖ ^ 2) ≤ b k * ⟪F (x k) + ξ k, x k - xStar⟫_ℝ := by
      nlinarith
    have ha_sub : a k * ‖F (x k) + ξ k‖ ^ 2 - b k * ρ * ‖F (x k) + ξ k‖ ^ 2 -
        (η - 2 * ρ) * (b k) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 =
        (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 := by
      simp only [a, b]; ring
    simp only [V, eagPotential_def]
    linarith
  have hcomb : (η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2 ≤
      1 / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2 + η / 2 * ‖F (x 0) + ξ 0‖ ^ 2 := by linarith
  have hden : 0 < (η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * (η - 2 * ρ) by positivity)
  have hL_eq : 4 * (η - 2 * ρ) * ((η - 2 * ρ) * ((k : ℝ) + 1) ^ 2 / 4 * ‖F (x k) + ξ k‖ ^ 2) =
      ‖F (x k) + ξ k‖ ^ 2 * ((η - 2 * ρ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by ring
  have hR_eq : 4 * (η - 2 * ρ) *
      (1 / (η - 2 * ρ) * ‖x 0 - xStar‖ ^ 2 + η / 2 * ‖F (x 0) + ξ 0‖ ^ 2) =
      4 * ‖x 0 - xStar‖ ^ 2 + 2 * η * (η - 2 * ρ) * ‖F (x 0) + ξ 0‖ ^ 2 := by
    field_simp [hη2ρ.ne']; ring
  linarith
end FEG2

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `eag2_convergence` (`IsEAG2Step`)
on `ℝ` with `F = id`, `T = 0`, `L = 1`, `η = 1`, and non-stationary initial point `x 0 = 1`. -/
theorem eag2_nonempty_witness :
    let F : ℝ → ℝ := id
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let L : ℝ := 1
    let η : ℝ := 1
    let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ηHat : ℕ → ℝ := fun k ↦ (1 - τ k) * η
    let x : ℕ → ℝ := fun k ↦
      Nat.rec (1 : ℝ) (fun m xCur ↦
        let yCur := τ m * 1 + (1 - τ m) * xCur - ηHat m * xCur
        τ m * 1 + (1 - τ m) * xCur - η * yCur) k
    let y : ℕ → ℝ := fun k ↦ τ k * 1 + (1 - τ k) * x k - ηHat k * x k
    IsMonotoneOperator F ∧
    IsLipschitzOp L F ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (0 : ℝ) ≤ L ∧ (0 : ℝ) < η ∧ L * η ≤ 1 ∧
    x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ (0 : ℝ) ∈ T (x 0) ∧
    ∀ k : ℕ, IsEAG2Step F T (1 / ((k : ℝ) + 2)) η ((1 - 1 / ((k : ℝ) + 2)) * η)
      (x 0) (x k) (y k) (x (k + 1)) 0 0 := by
  intro F T L η τ ηHat x y
  have hx0 : x 0 = 1 := rfl
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u w hw ↦ ?_, ?_,
    by norm_num [L], by norm_num [η], by norm_num [L, η],
    by norm_num [hx0], by norm_num [F, hx0], rfl, fun k ↦ ?_⟩
  · simp only [F, id_eq, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (u - v)]
  · simp only [F, id_eq, L, one_mul, le_refl]
  · have h0 : ∀ i, w i = 0 := fun i ↦ MonotoneOperator.mem_ofFun_iff.mp (hw i)
    simp [h0]
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [y, hx0, F, id_eq, add_zero, smul_eq_mul, τ, ηHat]
    · simp only [x, y, F, id_eq, add_zero, smul_eq_mul, τ]; rfl

/-- Unconditional non-degenerate joint-hypothesis witness for `feg2_convergence` (`IsFEG2Step`)
on `ℝ` with `F = id`, `T = 0`, `L = 1`, `ρ = 0`, `η = 1`, and non-stationary `x 0 = 1`. -/
theorem feg2_nonempty_witness :
    let F : ℝ → ℝ := id
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let L : ℝ := 1
    let ρ : ℝ := 0
    let η : ℝ := 1
    let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ηHat : ℕ → ℝ := fun k ↦ (1 - τ k) * η
    let β : ℕ → ℝ := fun k ↦ 2 * ρ * (1 - τ k)
    let x : ℕ → ℝ := fun k ↦
      Nat.rec (1 : ℝ) (fun m xCur ↦
        let yCur := xCur + τ m * (1 - xCur) - (ηHat m - β m) * xCur
        xCur + τ m * (1 - xCur) - η * yCur + β m * xCur) k
    let y : ℕ → ℝ := fun k ↦ x k + τ k * (1 - x k) - (ηHat k - β k) * x k
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (0 : ℝ) ≤ L ∧ 2 * ρ < η ∧ 0 < η ∧ L * η ≤ 1 ∧
    x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ (0 : ℝ) ∈ T (x 0) ∧
    ∀ k : ℕ, IsFEG2Step F T (1 / ((k : ℝ) + 2)) η
      ((1 - 1 / ((k : ℝ) + 2)) * η) (2 * ρ * (1 - 1 / ((k : ℝ) + 2)))
      (x 0) (x k) (y k) (x (k + 1)) 0 0 := by
  intro F T L ρ η τ ηHat β x y
  have hx0 : x 0 = 1 := rfl
  refine ⟨fun u v s t hs ht ↦ ?_, fun u v ↦ ?_, ?_,
    by norm_num [L], by norm_num [ρ, η], by norm_num [η], by norm_num [L, η],
    by norm_num [hx0], by norm_num [F, hx0], rfl, fun k ↦ ?_⟩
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
    · simp only [y, hx0, F, id_eq, add_zero, smul_eq_mul, τ, ηHat, β]
    · change x k + τ k * (1 - x k) - η * y k + β k * x k = _
      simp only [hx0, F, id_eq, add_zero, smul_eq_mul, τ, β]

end Witnesses

end Papers.arxiv_2303_17192
