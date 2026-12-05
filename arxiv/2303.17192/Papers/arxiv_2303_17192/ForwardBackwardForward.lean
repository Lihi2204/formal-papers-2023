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
import Papers.arxiv_2303_17192.NonlinearEquations

/-!
# Forward–Backward–Forward Splitting Methods for Nonlinear Inclusions (Section 5)

Formalization of Section 5 of Quoc Tran-Dinh's survey *Sublinear Convergence Rates of
Extragradient-Type Methods: A Survey on Classical and Recent Developments* (`arXiv:2303.17192v1`):

- General forward–backward–forward splitting (FBFS) template `\label{eq:FBFS4NI}`:
  $y^k \in J_{(\eta / \beta) T}(x^k - (\eta / \beta) u^k)$,
  $x^{k+1} = \beta y^k + (1 - \beta) x^k - \eta (F(y^k) - u^k)$ with Option 1 ($u^k = F(x^k)$,
  Tseng's FBFS) and Option 2 ($u^k = F(y^{k-1})$, past-FBFS / optimistic gradient / FRBS),
  together with its inclusion reformulation `\label{eq:FBFS4NI_reform}`.
- Lemma 5.1: one-step distance inequality
  `\label{eq:FBFS4NI_key_est1}` without monotonicity of $T$.
- Theorem 5.1: $\mathcal{O}(1/\sqrt{k})$ best-iterate
  convergence rates under $\rho$-star co-hypomonotonicity of $\Phi = F + T$, stated faithfully on
  the valid midpoint inclusion residuals $\|F(y^k) + \zeta^k\|^2$ ($\zeta^k \in T(y^k)$) and the
  displacements $\|x^k - y^{k-1}\|^2$, forward–backward residual bounds
  `\label{eq:FBFS4NI_convergence_02_03}` for both Option 1 and Option 2, and finite-dimensional
  strong convergence when $T$ has closed graph (not necessarily monotone),
  $\mathrm{zer}(F + T) \ne \emptyset$, and $F + T$ is $\rho$-star co-hypomonotone at every
  solution in $\mathrm{zer}(F + T)$.

## Main declarations

- `Papers.arxiv_2303_17192.IsFBFS2Step`,
  `Papers.arxiv_2303_17192.isFBFS2Step_iff_setResolvent`,
  `Papers.arxiv_2303_17192.pfbfsNI_eq_frbs_of_beta_one`
- `Papers.arxiv_2303_17192.fbfsNI_key_estimate` (`\label{le:FBFS4NI_key_estimate}`, eq.
  `\label{eq:FBFS4NI_key_est1}`)
- `Papers.arxiv_2303_17192.fbfsNI_stepsize_pos`,
  `Papers.arxiv_2303_17192.pfbfsNI_stepsize_pos`
- `Papers.arxiv_2303_17192.fbfsNI_best_iterate`,
  `Papers.arxiv_2303_17192.pfbfsNI_best_iterate` (Theorem 5.1(a)–(b))
- `Papers.arxiv_2303_17192.fbfsNI_fbResidual_rate_and_tendsto`,
  `Papers.arxiv_2303_17192.pfbfsNI_fbResidual_rate_and_tendsto`
- `Papers.arxiv_2303_17192.fbfsNI_tendsto_finiteDimensional`,
  `Papers.arxiv_2303_17192.pfbfsNI_tendsto_finiteDimensional`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 5:
  - `\label{eq:FBFS4NI}`, `\label{eq:FRBS4NI2}`: `IsFBFS2Step`,
    `isFBFS2Step_iff_setResolvent`, `IsFBFS2Step.xNext_eq`, `pfbfsNI_eq_frbs_of_beta_one`
  - `\label{le:FBFS4NI_key_estimate}`: `fbfsNI_key_estimate`
  - `\label{th:FBFS4NI_convergence}`: `fbfsNI_stepsize_pos`, `pfbfsNI_stepsize_pos`,
    `fbfsNI_best_iterate`, `pfbfsNI_best_iterate`, `fbfsNI_fbResidual_rate_and_tendsto`,
    `pfbfsNI_fbResidual_rate_and_tendsto`, `fbfsNI_tendsto_finiteDimensional`,
    `pfbfsNI_tendsto_finiteDimensional`

## Formalization notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) and
`CounterexamplesInclusions.lean` for Theorem 5.1:
- $x^{k+1}$ need not lie in $\mathrm{dom}(T)$ ($T = N_{\mathbb{R}\times\{0\}}$), so the valid
  inclusion residual is $F(y^k) + \zeta^k \in \Phi(y^k)$.
- Part (a): $1 - 24 L\rho(3L\rho + 1) > 0$ requires $L\rho < (\sqrt{6} - 2)/12$, and
  `\label{eq:FBFS4NI_th41_proof2}` omitted $\eta^2$ in $(3 + 2 L^2)$.
- Strong convergence $x^k \to \bar{x} \in \mathrm{zer}(\Phi)$ requires closedness of
  $\mathrm{gra}(T)$ and star co-hypomonotonicity across all of $\mathrm{zer}(\Phi)$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section FBFS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the forward–backward–forward splitting scheme `\label{eq:FBFS4NI}` /
`\label{eq:FBFS4NI_reform}`:
$\zeta \in T(y)$, $y = x - (\eta / \beta) (u + \zeta)$, and
$x^+ = x + \beta (y - x) - \eta (F(y) - u)$. -/
def IsFBFS2Step (F : H → H) (T : H → Set H) (η β : ℝ)
    (x y xNext u ζ : H) : Prop :=
  ζ ∈ T y ∧ y = x - (η / β) • (u + ζ) ∧ xNext = x + β • (y - x) - η • (F y - u)

/-- Definitional unfolding of `IsFBFS2Step`. -/
theorem isFBFS2Step_def (F : H → H) (T : H → Set H) (η β : ℝ)
    (x y xNext u ζ : H) :
    IsFBFS2Step F T η β x y xNext u ζ ↔
      ζ ∈ T y ∧ y = x - (η / β) • (u + ζ) ∧ xNext = x + β • (y - x) - η • (F y - u) := Iff.rfl

/-- Equivalence with the resolvent formulation `\label{eq:FBFS4NI}`:
a step `IsFBFS2Step` holds if and only if $y \in J_{(\eta/\beta) T}(x - (\eta/\beta) u)$ and
$x^+ = x + \beta (y - x) - \eta (F(y) - u)$. -/
theorem isFBFS2Step_iff_setResolvent {F : H → H} {T : H → Set H} {η β : ℝ} {x y xNext u : H} :
    (∃ ζ, IsFBFS2Step F T η β x y xNext u ζ) ↔
      y ∈ MonotoneOperator.setResolvent T (η / β) (x - (η / β) • u) ∧
      xNext = x + β • (y - x) - η • (F y - u) := by
  simp only [isFBFS2Step_def, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ζ, hζ, hy, hxNext⟩
    exact ⟨⟨ζ, hζ, by rw [hy, smul_add]; abel⟩, hxNext⟩
  · rintro ⟨⟨ζ, hζ, hy⟩, hxNext⟩
    refine ⟨ζ, hζ, ?_, hxNext⟩
    have : y = x - (η / β) • u - (η / β) • ζ := eq_sub_of_add_eq hy
    rw [this, smul_add]; abel

/-- Combined update identity for FBFS2: $x^+ = x - \eta (F(y) + \zeta)$. -/
theorem IsFBFS2Step.xNext_eq {F : H → H} {T : H → Set H} {η β : ℝ} (hβ : β ≠ 0)
    {x y xNext u ζ : H} (hstep : IsFBFS2Step F T η β x y xNext u ζ) :
    xNext = x - η • (F y + ζ) := by
  obtain ⟨_, hy, hxNext⟩ := hstep
  have h1 : β • (y - x) = -(η • (u + ζ)) := by
    rw [hy, sub_sub_cancel_left, smul_neg, smul_smul, mul_div_cancel₀ _ hβ]
  rw [hxNext, h1, smul_add, smul_sub, smul_add]
  abel

/-- Equivalence with Malitsky–Tam's forward–reflected–backward splitting
for Option 2 ($u^k = F(y^{k-1})$) when $\beta = 1$:
$y^{k+1} \in J_{\eta T}(y^k - \eta (2 F(y^k) - F(y^{k-1})))$. -/
theorem pfbfsNI_eq_frbs_of_beta_one {F : H → H} {T : H → Set H} {η : ℝ}
    {x y xNext yNext yPrev ζ ζNext xNext2 : H}
    (h1 : IsFBFS2Step F T η 1 x y xNext (F yPrev) ζ)
    (h2 : IsFBFS2Step F T η 1 xNext yNext xNext2 (F y) ζNext) :
    yNext ∈ MonotoneOperator.setResolvent T η (y - η • ((2 : ℝ) • F y - F yPrev)) := by
  rw [MonotoneOperator.mem_setResolvent_iff]
  refine ⟨ζNext, h2.1, ?_⟩
  have hxNext : xNext = y - η • (F y - F yPrev) := by
    have h := h1.2.2; rw [one_smul] at h; rw [h]; abel
  have hyNext : yNext = xNext - η • (F y + ζNext) := by simpa [div_one] using h2.2.1
  rw [hyNext, hxNext]
  module

/-! ### Lemma 5.1 -/

/-- **Lemma 5.1** (`\label{le:FBFS4NI_key_estimate}`, eq. `\label{eq:FBFS4NI_key_est1}`):
if $(x, y, x^+, u, \zeta)$ satisfies `\label{eq:FBFS4NI_reform}`, then for any $\gamma > 0$ and any
$x^\star \in H$ (without requiring monotonicity of $T$):
$$\|x^+ - x^\star\|^2 \le \|x - x^\star\|^2 - (1 - \beta) \|x^+ - x\|^2
  - (\beta - \gamma) \|x^+ - y\|^2 - \beta \|x - y\|^2
  + \frac{\eta^2}{\gamma} \|F(y) - u\|^2 - 2\eta \langle F(y) + \zeta, y - x^\star \rangle.$$ -/
theorem fbfsNI_key_estimate {F : H → H} {T : H → Set H} {η β γ : ℝ}
    (hβ : β ≠ 0) (hγ : 0 < γ)
    {x y xNext u ζ : H} (hstep : IsFBFS2Step F T η β x y xNext u ζ) (xStar : H) :
    ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - β) * ‖xNext - x‖ ^ 2 - (β - γ) * ‖xNext - y‖ ^ 2
      - β * ‖x - y‖ ^ 2 + η ^ 2 / γ * ‖F y - u‖ ^ 2
      - 2 * η * ⟪F y + ζ, y - xStar⟫_ℝ := by
  have hxNext := hstep.xNext_eq hβ
  have hy := hstep.2.1
  have hdist := norm_sub_sq_step x xNext xStar
  have hdiff : xNext - x = -(η • (F y + ζ)) := by rw [hxNext]; abel
  have hinner1 : 2 * ⟪xNext - x, xNext - xStar⟫_ℝ =
      -(2 * η * ⟪F y + ζ, xNext - y⟫_ℝ) - 2 * η * ⟪F y + ζ, y - xStar⟫_ℝ := by
    have ha : xNext - xStar = (xNext - y) + (y - xStar) := by abel
    rw [hdiff, ha, inner_neg_left, real_inner_smul_left, inner_add_right]; ring
  have hu : η • (F y + ζ) = β • (x - y) + η • (F y - u) := by
    have h1 : β • (x - y) = η • (u + ζ) := by
      rw [hy, sub_sub_cancel, smul_smul, mul_div_cancel₀ _ hβ]
    rw [h1, ← smul_add]; congr 1; abel
  have hcross : 2 * η * ⟪F y + ζ, xNext - y⟫_ℝ =
      2 * β * ⟪x - y, xNext - y⟫_ℝ + 2 * ⟪η • (F y - u), xNext - y⟫_ℝ := by
    calc
      2 * η * ⟪F y + ζ, xNext - y⟫_ℝ
        = 2 * ⟪η • (F y + ζ), xNext - y⟫_ℝ := by rw [real_inner_smul_left]; ring
      _ = 2 * β * ⟪x - y, xNext - y⟫_ℝ + 2 * ⟪η • (F y - u), xNext - y⟫_ℝ := by
          rw [hu, inner_add_left, real_inner_smul_left]; ring
  have hpol : 2 * ⟪x - y, xNext - y⟫_ℝ =
      ‖x - y‖ ^ 2 + ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2 :=
    two_inner_sub_sub_eq x y xNext
  have hβpol : 2 * β * ⟪x - y, xNext - y⟫_ℝ =
      β * (‖x - y‖ ^ 2 + ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2) := by
    rw [← hpol]; ring
  have hyoung : -(2 * ⟪η • (F y - u), xNext - y⟫_ℝ) ≤
      γ * ‖xNext - y‖ ^ 2 + η ^ 2 / γ * ‖F y - u‖ ^ 2 := by
    have h1 := two_inner_le_young hγ (xNext - y) (-(η • (F y - u)))
    rw [real_inner_comm, inner_neg_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_right_comm] at h1
    linarith
  linarith

/-! ### Stepsize Positivity Lemmas for Theorem 5.1 -/

/-- Positivity of the Part (a) FBFS stepsize quadratic
$\beta \eta - 6 \beta^2 \rho - (3 L \rho + 1) L \eta^2 > 0$ from the open-interval stepsize
condition `\label{eq:FBFS4NI_stepsize}` under $1 - 24 L\rho (3L\rho + 1) > 0$ (equivalently
$L\rho < (\sqrt{6} - 2) / 12$). -/
theorem fbfsNI_stepsize_pos {L ρ η β : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β)
    (hdisc : 0 < 1 - 24 * L * ρ * (3 * L * ρ + 1))
    (hη_lo : β * (1 - Real.sqrt (1 - 24 * L * ρ * (3 * L * ρ + 1))) /
        (2 * L * (3 * L * ρ + 1)) < η)
    (hη_hi : η < β * (1 + Real.sqrt (1 - 24 * L * ρ * (3 * L * ρ + 1))) /
        (2 * L * (3 * L * ρ + 1))) :
    0 < η ∧ L * η < β ∧ 0 < β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 := by
  simpa [mul_comm η β] using egNE_stepsize_pos hL hρ hβ0 hdisc hη_lo hη_hi

/-- Positivity of the Part (b) past-FBFS stepsize quadratic
$\beta \eta - 4 \beta^2 \rho - 3 (4 L \rho + 1) L \eta^2 > 0$ from the open-interval stepsize
condition `\label{eq:FBFS4NI_stepsize}` under $1 - 48 L\rho (4L\rho + 1) > 0$ (equivalently
$L\rho < (2\sqrt{3} - 3) / 24$). -/
theorem pfbfsNI_stepsize_pos {L ρ η β : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β)
    (hdisc : 0 < 1 - 48 * L * ρ * (4 * L * ρ + 1))
    (hη_lo : β * (1 - Real.sqrt (1 - 48 * L * ρ * (4 * L * ρ + 1))) /
        (6 * L * (4 * L * ρ + 1)) < η)
    (hη_hi : η < β * (1 + Real.sqrt (1 - 48 * L * ρ * (4 * L * ρ + 1))) /
        (6 * L * (4 * L * ρ + 1))) :
    0 < η ∧ 3 * L * η < β ∧
      0 < β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2 := by
  set D := 1 - 48 * L * ρ * (4 * L * ρ + 1)
  have hA : 0 < 6 * L * (4 * L * ρ + 1) := by positivity
  have hsqrt_le : Real.sqrt D ≤ 1 := by
    have hD_le : D ≤ 1 := by nlinarith
    exact (Real.sqrt_le_sqrt hD_le).trans_eq Real.sqrt_one
  have hη_pos : 0 < η := by
    have hlo_nn : 0 ≤ β * (1 - Real.sqrt D) / (6 * L * (4 * L * ρ + 1)) :=
      div_nonneg (mul_nonneg hβ0.le (by linarith)) hA.le
    linarith
  have h3Lη : 3 * L * η < β := by
    have hhi_le : β * (1 + Real.sqrt D) / (6 * L * (4 * L * ρ + 1)) ≤ β / (3 * L) := by
      rw [div_le_div_iff₀ hA (by positivity)]
      have h1 : 1 + Real.sqrt D ≤ 2 := by linarith
      have h2 : 1 ≤ 4 * L * ρ + 1 := by nlinarith [mul_nonneg hL.le hρ]
      nlinarith [mul_nonneg hβ0.le hL.le]
    have h1 : η < β / (3 * L) := hη_hi.trans_le hhi_le
    linarith [(lt_div_iff₀ (show 0 < 3 * L by positivity)).mp h1]
  have hquad : 0 < β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2 := by
    have h1 : β * (1 - Real.sqrt D) < 6 * L * (4 * L * ρ + 1) * η := by
      linarith [(div_lt_iff₀ hA).mp hη_lo]
    have h2 : 6 * L * (4 * L * ρ + 1) * η < β * (1 + Real.sqrt D) := by
      linarith [(lt_div_iff₀ hA).mp hη_hi]
    have hprod : 0 < (6 * L * (4 * L * ρ + 1) * η - β * (1 - Real.sqrt D)) *
        (β * (1 + Real.sqrt D) - 6 * L * (4 * L * ρ + 1) * η) :=
      mul_pos (by linarith) (by linarith)
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc.le
    have hfactor :
        (6 * L * (4 * L * ρ + 1) * η - β * (1 - Real.sqrt D)) *
          (β * (1 + Real.sqrt D) - 6 * L * (4 * L * ρ + 1) * η) =
          12 * L * (4 * L * ρ + 1) *
            (β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2) := by
      have : β ^ 2 * (Real.sqrt D ^ 2 - 1) =
          -48 * β ^ 2 * L * ρ * (4 * L * ρ + 1) := by
        rw [hsq]; simp only [D]; ring
      nlinarith
    rw [hfactor] at hprod
    exact pos_of_mul_pos_right hprod (by positivity)
  exact ⟨hη_pos, h3Lη, hquad⟩

/-! ### Theorem 5.1(a): FBFS Method for Nonmonotone Inclusions -/

omit [InnerProductSpace ℝ H] in
private lemma tendsto_pair_norms_zero {x y : ℕ → H} {B : ℝ}
    (hsum : ∀ n, ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) ≤ B) :
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) := by
  have htend_pair : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity) hsum
  refine ⟨?_, ?_⟩
  · have hsq : Tendsto (fun k ↦ ‖x k - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x (k + 1) - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  · have hsq : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [sq_nonneg ‖x k - y k‖])
        htend_pair
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt

/-- **Theorem 5.1(a)** (`\label{th:FBFS4NI_convergence}`, FBFS method):
for any sequence $(x^k, y^k, \zeta^k)$ generated by `\label{eq:FBFS4NI}` with Option 1
($u^k = F(x^k)$), $F$ $L$-Lipschitz continuous, $\Phi = F + T$ $\rho$-star co-hypomonotone at
$x^\star \in H$ ($\rho \ge 0$), $\beta \in (0, 1]$, and $\eta > 0$ satisfying
$\beta\eta - 6\beta^2\rho - (3L\rho + 1)L\eta^2 > 0$:
- Fejér monotonicity `‖x^{k+1} - x*‖ ≤ ‖x^k - x*‖`;
- Average displacement bound on `‖x^{l+1} - y^l‖^2 + ‖x^l - y^l‖^2` with constant $1 / \psi$;
- Best-iterate and average bound on the valid midpoint inclusion residuals
  `‖F(y^l) + ζ^l‖^2` ($\zeta^l \in T(y^l)$):
  $\frac{1}{k+1} \sum_{l=0}^k \|F(y^l) + \zeta^l\|^2 \le
    \frac{3(L^2\eta^2 + 2\beta^2)}{2\eta(\beta\eta - 6\beta^2\rho - (3L\rho + 1)L\eta^2)}
    \frac{\|x^0 - x^\star\|^2}{k+1}$;
- Vanishing limits `‖x^k - y^k‖ → 0`, `‖x^{k+1} - y^k‖ → 0`, and `‖F(y^k) + ζ^k‖ → 0`. -/
theorem fbfsNI_best_iterate {F : H → H} {T : H → Set H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hΦ_star : IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2)
    {x y ζ : ℕ → H}
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k)) :
    let ψ := (β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / η
    let Cy := 3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) /
        (2 * η * (β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2))
    0 < ψ ∧ 0 < Cy ∧
    (∀ k, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖) ∧
    (∀ k, (∑ j ∈ Finset.range (k + 1), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2)) /
        ((k : ℝ) + 1) ≤ (1 / ψ) * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k, ∃ l ∈ Finset.range (k + 1),
      ‖F (y l) + ζ l‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1), ‖F (y j) + ζ j‖ ^ 2) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1), ‖F (y j) + ζ j‖ ^ 2) / ((k : ℝ) + 1) ≤
        Cy * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) := by
  intro ψ Cy
  have hψ_pos : 0 < ψ := div_pos hdenom hη
  have hCy_pos : 0 < Cy := by positivity
  have hFyk_bd : ∀ k, ‖F (y k) + ζ k‖ ^ 2 ≤
      3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) * ‖x k - y k‖ ^ 2 := fun k ↦ by
    have hy1 := norm_add_sq_le_young (show (0 : ℝ) < 1 / 2 by norm_num)
      (F (y k) - F (x k)) (F (x k) + ζ k)
    rw [show (F (y k) - F (x k)) + (F (x k) + ζ k) = F (y k) + ζ k by abel] at hy1
    have hlip := hF_lip.norm_sub_sq_le (y k) (x k)
    rw [norm_sub_rev (y k) (x k)] at hlip
    have hFxζ : ‖F (x k) + ζ k‖ ^ 2 = β ^ 2 / η ^ 2 * ‖x k - y k‖ ^ 2 := by
      have h1 : F (x k) + ζ k = (β / η) • (x k - y k) := by
        rw [(hseq k).2.1, sub_sub_cancel, smul_smul, div_mul_div_cancel₀ hη.ne',
          div_self hβ0.ne', one_smul]
      rw [h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    have halg : (1 + (1 / 2 : ℝ)) * (L ^ 2 * ‖x k - y k‖ ^ 2) +
          (1 + 1 / (1 / 2 : ℝ)) * (β ^ 2 / η ^ 2 * ‖x k - y k‖ ^ 2) =
        3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) * ‖x k - y k‖ ^ 2 := by
      field_simp [hη.ne']; ring
    linarith
  have hstep : ∀ k, ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 - ψ * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := fun k ↦ by
    have hkey := fbfsNI_key_estimate hβ0.ne' (mul_pos hL hη) (hseq k) xStar
    have hlip := hF_lip.norm_sub_sq_le (y k) (x k)
    rw [norm_sub_rev (y k) (x k)] at hlip
    have hlip_s : η ^ 2 / (L * η) * ‖F (y k) - F (x k)‖ ^ 2 ≤ L * η * ‖x k - y k‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq (by field_simp [hL.ne', hη.ne'])
    have hstar := hΦ_star (mem_compositeOp_iff.mpr ⟨ζ k, (hseq k).1, rfl⟩)
    have hrho_bd : 2 * η * ρ * ‖F (y k) + ζ k‖ ^ 2 ≤
        3 * ρ * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / η * ‖x k - y k‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hFyk_bd k) (by positivity)).trans_eq (by field_simp [hη.ne'])
    have hψ_eq : β - L * η - 3 * ρ * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / η = ψ := by
      simp only [ψ]; field_simp [hη.ne']; ring
    have hβmL_ge : ψ ≤ β - L * η := by
      rw [← hψ_eq]; linarith [show 0 ≤ 3 * ρ * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / η by positivity]
    have h1mβ : 0 ≤ (1 - β) * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hdiff_nn : 0 ≤ (β - L * η - ψ) * ‖x (k + 1) - y k‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hrew_xy : (β - L * η - 3 * ρ * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / η) * ‖x k - y k‖ ^ 2 =
        ψ * ‖x k - y k‖ ^ 2 := by rw [hψ_eq]
    nlinarith [norm_nonneg (F (y k) + ζ k), norm_nonneg (y k - xStar)]
  have hfejer : ∀ k, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ := fun k ↦ by
    have hs := hstep k
    have hnn : 0 ≤ ψ * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by positivity
    nlinarith [norm_nonneg (x (k + 1) - xStar), norm_nonneg (x k - xStar)]
  have hsum_xy : ∀ n,
      ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) ≤
        ‖x 0 - xStar‖ ^ 2 / ψ := fun n ↦ by
    have htel := sum_le_sub_of_step_le (V := fun k ↦ ‖x k - xStar‖ ^ 2)
      (d := fun k ↦ ψ * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2)) hstep n
    rw [← Finset.mul_sum] at htel
    exact (le_div_iff₀' hψ_pos).mpr (by linarith [sq_nonneg ‖x n - xStar‖])
  have havg_xy : ∀ k,
      (∑ j ∈ Finset.range (k + 1), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        (1 / ψ) * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦
    div_le_div_of_nonneg_right ((hsum_xy (k + 1)).trans_eq (by ring)) (by positivity)
  have hsum_Fy : ∀ n, ∑ k ∈ Finset.range n, ‖F (y k) + ζ k‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 := by
    intro n
    have hle1 : ∑ k ∈ Finset.range n, ‖F (y k) + ζ k‖ ^ 2 ≤
        3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) / (2 * η ^ 2) *
          ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        (hFyk_bd k).trans (mul_le_mul_of_nonneg_left
          (by linarith [sq_nonneg ‖x (k + 1) - y k‖]) (by positivity))
    exact hle1.trans ((mul_le_mul_of_nonneg_left (hsum_xy n) (by positivity)).trans_eq
      (by simp only [Cy, ψ]; field_simp [hη.ne', hdenom.ne']))
  obtain ⟨htend_xy, htend_x1y⟩ := tendsto_pair_norms_zero hsum_xy
  have htend_Fy : Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖F (y k) + ζ k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_zero_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_Fy
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  exact ⟨hψ_pos, hCy_pos, hfejer, havg_xy, fun k ↦ exists_le_avg_of_sum_le k (hsum_Fy (k + 1)),
    htend_xy, htend_x1y, htend_Fy⟩

/-! ### Theorem 5.1(b): Past-FBFS / Optimistic Gradient Method -/

private lemma pfbfsNI_Fyk_bound {F : H → H} {T : H → Set H} {L η β : ℝ}
    (hF_lip : IsLipschitzOp L F) (hβ0 : 0 < β) (hη : 0 < η)
    {x y yPrev xNext ζ : H}
    (hstep : IsFBFS2Step F T η β x y xNext (F yPrev) ζ) :
    ‖F y + ζ‖ ^ 2 ≤
      2 * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η ^ 2 * ‖x - y‖ ^ 2 +
        4 * L ^ 2 * ‖x - yPrev‖ ^ 2 := by
  have h1 : η • (F y + ζ) = β • (x - y) + η • (F y - F yPrev) := by
    have ha : β • (x - y) = η • (F yPrev + ζ) := by
      rw [hstep.2.1, sub_sub_cancel, smul_smul, mul_div_cancel₀ _ hβ0.ne']
    rw [ha, ← smul_add]; congr 1; abel
  have hsq1 : η ^ 2 * ‖F y + ζ‖ ^ 2 ≤
      2 * β ^ 2 * ‖x - y‖ ^ 2 + 2 * η ^ 2 * ‖F y - F yPrev‖ ^ 2 := by
    have hn : η ^ 2 * ‖F y + ζ‖ ^ 2 = ‖β • (x - y) + η • (F y - F yPrev)‖ ^ 2 := by
      rw [← h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hy := norm_add_sq_le_young zero_lt_one (β • (x - y)) (η • (F y - F yPrev))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at hy
    norm_num at hy; linarith
  have hsq2 : ‖F y - F yPrev‖ ^ 2 ≤ 2 * L ^ 2 * ‖x - y‖ ^ 2 + 2 * L ^ 2 * ‖x - yPrev‖ ^ 2 := by
    have htri := norm_add_sq_le_young zero_lt_one (F y - F x) (F x - F yPrev)
    rw [show (F y - F x) + (F x - F yPrev) = F y - F yPrev by abel] at htri
    norm_num at htri
    have hl1 := hF_lip.norm_sub_sq_le y x
    rw [norm_sub_rev y x] at hl1
    linarith [hF_lip.norm_sub_sq_le x yPrev]
  have hcomb : η ^ 2 * ‖F y + ζ‖ ^ 2 ≤
      (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) * ‖x - y‖ ^ 2 + 4 * L ^ 2 * η ^ 2 * ‖x - yPrev‖ ^ 2 := by
    nlinarith [sq_nonneg η]
  refine (div_le_div_of_nonneg_right hcomb (sq_nonneg η)).trans_eq' ?_ |>.trans_eq ?_
  · field_simp [hη.ne']
  · field_simp [hη.ne']; ring

private lemma pfbfsNI_lyapunov_step {F : H → H} {T : H → Set H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hΦ_star : IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η)
    {x y yPrev ζ : ℕ → H} (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k)) (k : ℕ) :
    let ψHat := (β * η - 4 * β ^ 2 * ρ - (8 * L * ρ + 3) * L * η ^ 2) / η
    let V : ℕ → ℝ := fun j ↦ ‖x j - xStar‖ ^ 2 + L * η * (3 / 2 + 8 * ρ * L) * ‖x j - yPrev j‖ ^ 2
    V (k + 1) ≤ V k - ψHat * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by
  intro ψHat V
  have hkey := fbfsNI_key_estimate hβ0.ne' (mul_pos hL hη) (hseq k) xStar
  have hFy_diff : ‖F (y k) - F (yPrev k)‖ ^ 2 ≤
      3 * L ^ 2 * ‖x k - y k‖ ^ 2 + 3 * L ^ 2 / 2 * ‖x k - yPrev k‖ ^ 2 := by
    have htri := norm_add_sq_le_young (show (0 : ℝ) < 2 by norm_num)
      (F (y k) - F (x k)) (F (x k) - F (yPrev k))
    rw [show (F (y k) - F (x k)) + (F (x k) - F (yPrev k)) = F (y k) - F (yPrev k) by abel] at htri
    have hl1 := hF_lip.norm_sub_sq_le (y k) (x k)
    rw [norm_sub_rev (y k) (x k)] at hl1
    linarith [hF_lip.norm_sub_sq_le (x k) (yPrev k)]
  have hlip_s : η ^ 2 / (L * η) * ‖F (y k) - F (yPrev k)‖ ^ 2 ≤
      3 * L * η * ‖x k - y k‖ ^ 2 + 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hFy_diff (by positivity)).trans_eq (by field_simp [hL.ne', hη.ne'])
  have hstar : -2 * η * ⟪F (y k) + ζ k, y k - xStar⟫_ℝ ≤ 2 * η * ρ * ‖F (y k) + ζ k‖ ^ 2 := by
    have h := hΦ_star (mem_compositeOp_iff.mpr ⟨ζ k, (hseq k).1, rfl⟩); nlinarith
  have hrho_s : 2 * η * ρ * ‖F (y k) + ζ k‖ ^ 2 ≤
      4 * ρ * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η * ‖x k - y k‖ ^ 2 +
        8 * ρ * L ^ 2 * η * ‖x k - yPrev k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (pfbfsNI_Fyk_bound hF_lip hβ0 hη (hseq k))
      (by positivity)).trans_eq (by field_simp [hη.ne']; ring)
  have hψ_eq : β - 3 * L * η - 4 * ρ * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η = ψHat := by
    simp only [ψHat]; field_simp [hη.ne']; ring
  have hφ_ge : ψHat ≤ β - 5 * L * η / 2 - 8 * ρ * L ^ 2 * η := by
    rw [← hψ_eq]
    have hnn : 0 ≤ L * η / 2 + 4 * β ^ 2 * ρ / η := by positivity
    linarith [show (β - 5 * L * η / 2 - 8 * ρ * L ^ 2 * η) -
        (β - 3 * L * η - 4 * ρ * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η) =
        L * η / 2 + 4 * β ^ 2 * ρ / η by field_simp [hη.ne']; ring]
  have h1mβ : 0 ≤ (1 - β) * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hdiff_nn : 0 ≤ (β - 5 * L * η / 2 - 8 * ρ * L ^ 2 * η - ψHat) *
      ‖x (k + 1) - y k‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hrew_xy : (β - 3 * L * η - 4 * ρ * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η) * ‖x k - y k‖ ^ 2 =
      ψHat * ‖x k - y k‖ ^ 2 := by rw [hψ_eq]
  have hrew_V1 : (β - L * η) * ‖x (k + 1) - y k‖ ^ 2 -
      L * η * (3 / 2 + 8 * ρ * L) * ‖x (k + 1) - y k‖ ^ 2 =
      (β - 5 * L * η / 2 - 8 * ρ * L ^ 2 * η) * ‖x (k + 1) - y k‖ ^ 2 := by ring
  have hrew_V0 : 3 * L * η / 2 * ‖x k - yPrev k‖ ^ 2 + 8 * ρ * L ^ 2 * η * ‖x k - yPrev k‖ ^ 2 =
      L * η * (3 / 2 + 8 * ρ * L) * ‖x k - yPrev k‖ ^ 2 := by ring
  have hVsucc : V (k + 1) = ‖x (k + 1) - xStar‖ ^ 2 +
      L * η * (3 / 2 + 8 * ρ * L) * ‖x (k + 1) - y k‖ ^ 2 := by simp [V, hyPrev_succ]
  simp only [V] at hVsucc ⊢; linarith

/-- **Theorem 5.1(b)** (`\label{th:FBFS4NI_convergence}`, past-FBFS / optimistic gradient method):
for any sequence $(x^k, y^k, \zeta^k)$ generated by `\label{eq:FBFS4NI}` with Option 2
($u^k = F(y^{k-1})$ with $y^{-1} = x^0$), $F$ $L$-Lipschitz continuous, $\Phi = F + T$
$\rho$-star co-hypomonotone at $x^\star \in H$ ($\rho \ge 0$), $\beta \in (0, 1]$,
and $\eta > 0$ satisfying $\beta\eta - 4\beta^2\rho - 3(4L\rho + 1)L\eta^2 > 0$:
- Average displacement bound on `‖x^{l+1} - y^l‖^2 + ‖x^l - y^l‖^2` with constant $1 / \hat{\psi}$;
- Best-iterate and average bound on the midpoint inclusion residual `‖F(y^l) + ζ^l‖^2`
  ($\zeta^l \in T(y^l)$) together with the displacement term `(2β² / η²) ‖x^l - y^{l-1}‖^2`;
- Vanishing limits `‖x^k - y^k‖ → 0`, `‖x^{k+1} - y^k‖ → 0`, and `‖F(y^k) + ζ^k‖ → 0`. -/
theorem pfbfsNI_best_iterate {F : H → H} {T : H → Set H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hΦ_star : IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2)
    {x y yPrev ζ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k)) :
    let ψHat := (β * η - 4 * β ^ 2 * ρ - (8 * L * ρ + 3) * L * η ^ 2) / η
    let CyHat := (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / (η ^ 2 * ψHat)
    0 < ψHat ∧ 0 < CyHat ∧
    (∀ k, (∑ j ∈ Finset.range (k + 1), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2)) /
        ((k : ℝ) + 1) ≤ (1 / ψHat) * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k, ∃ l ∈ Finset.range (k + 1),
      ‖F (y l) + ζ l‖ ^ 2 + 2 * β ^ 2 / η ^ 2 * ‖x l - yPrev l‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1),
          (‖F (y j) + ζ j‖ ^ 2 + 2 * β ^ 2 / η ^ 2 * ‖x j - yPrev j‖ ^ 2)) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1),
        (‖F (y j) + ζ j‖ ^ 2 + 2 * β ^ 2 / η ^ 2 * ‖x j - yPrev j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        CyHat * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) := by
  intro ψHat CyHat
  have hnum_pos : 0 < β * η - 4 * β ^ 2 * ρ - (8 * L * ρ + 3) * L * η ^ 2 := by
    linarith [show 0 ≤ 4 * L ^ 2 * ρ * η ^ 2 by positivity]
  have hψHat_pos : 0 < ψHat := div_pos hnum_pos hη
  have hCyHat_pos : 0 < CyHat := by positivity
  let V : ℕ → ℝ := fun k ↦
    ‖x k - xStar‖ ^ 2 + L * η * (3 / 2 + 8 * ρ * L) * ‖x k - yPrev k‖ ^ 2
  have hV0 : V 0 = ‖x 0 - xStar‖ ^ 2 := by simp [V, hyPrev0]
  have hVnn : ∀ k, 0 ≤ V k := fun _ ↦ by positivity
  have hstep : ∀ k, V (k + 1) ≤ V k - ψHat * (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) :=
    pfbfsNI_lyapunov_step hF_lip hΦ_star hL hρ hβ0 hβ1 hη hyPrev_succ hseq
  have hsum_xy : ∀ n,
      ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) ≤
        ‖x 0 - xStar‖ ^ 2 / ψHat := fun n ↦ by
    have htel := sum_le_sub_of_step_le hstep n
    rw [← Finset.mul_sum, hV0] at htel
    exact (le_div_iff₀' hψHat_pos).mpr (by linarith [hVnn n])
  have havg_xy : ∀ k,
      (∑ j ∈ Finset.range (k + 1), (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        (1 / ψHat) * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦
    div_le_div_of_nonneg_right ((hsum_xy (k + 1)).trans_eq (by ring)) (by positivity)
  have hsum_prev : ∀ n,
      ∑ k ∈ Finset.range n, ‖x k - yPrev k‖ ^ 2 ≤
        ∑ k ∈ Finset.range n, ‖x (k + 1) - y k‖ ^ 2 := fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, hyPrev0, sub_self, norm_zero,
        zero_pow two_ne_zero, add_zero]
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hyPrev_succ]]
      linarith [sq_nonneg ‖x (m + 1) - y m‖]
  have hsum_comb : ∀ n,
      ∑ k ∈ Finset.range n, (‖F (y k) + ζ k‖ ^ 2 + 2 * β ^ 2 / η ^ 2 * ‖x k - yPrev k‖ ^ 2) ≤
        CyHat * ‖x 0 - xStar‖ ^ 2 := fun n ↦ by
    have hpt : ∀ k, ‖F (y k) + ζ k‖ ^ 2 + 2 * β ^ 2 / η ^ 2 * ‖x k - yPrev k‖ ^ 2 ≤
        2 * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η ^ 2 * (‖x k - y k‖ ^ 2 + ‖x k - yPrev k‖ ^ 2) :=
      fun k ↦ by
        have hb := pfbfsNI_Fyk_bound hF_lip hβ0 hη (hseq k)
        have halg : 4 * L ^ 2 + 2 * β ^ 2 / η ^ 2 = 2 * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η ^ 2 := by
          field_simp [hη.ne']; ring
        nlinarith
    have hle1 :
        ∑ k ∈ Finset.range n, (‖F (y k) + ζ k‖ ^ 2 + 2 * β ^ 2 / η ^ 2 * ‖x k - yPrev k‖ ^ 2) ≤
          2 * (β ^ 2 + 2 * L ^ 2 * η ^ 2) / η ^ 2 *
            (∑ k ∈ Finset.range n, ‖x k - y k‖ ^ 2 +
              ∑ k ∈ Finset.range n, ‖x k - yPrev k‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hpt k
    have hle2 : ∑ k ∈ Finset.range n, ‖x k - y k‖ ^ 2 + ∑ k ∈ Finset.range n, ‖x k - yPrev k‖ ^ 2 ≤
        ∑ k ∈ Finset.range n, (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := by
      rw [Finset.sum_add_distrib]; linarith [hsum_prev n]
    exact hle1.trans ((mul_le_mul_of_nonneg_left (hle2.trans (hsum_xy n)) (by positivity)).trans_eq
      (by simp only [CyHat]; field_simp [hη.ne', hψHat_pos.ne']; ring))
  have hsum_Fy : ∀ n, ∑ k ∈ Finset.range n, ‖F (y k) + ζ k‖ ^ 2 ≤ CyHat * ‖x 0 - xStar‖ ^ 2 :=
    fun n ↦ (Finset.sum_le_sum fun k _ ↦ by
      linarith [show 0 ≤ 2 * β ^ 2 / η ^ 2 * ‖x k - yPrev k‖ ^ 2 by positivity]).trans (hsum_comb n)
  obtain ⟨htend_xy, htend_x1y⟩ := tendsto_pair_norms_zero hsum_xy
  have htend_Fy : Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖F (y k) + ζ k‖ ^ 2) atTop (𝓝 0) :=
      tendsto_zero_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_Fy
    simpa [Real.sqrt_sq, norm_nonneg] using hsq.sqrt
  exact ⟨hψHat_pos, hCyHat_pos, havg_xy, fun k ↦ exists_le_avg_of_sum_le k (hsum_comb (k + 1)),
    htend_xy, htend_x1y, htend_Fy⟩

private lemma fbfs_fbResidual_helper {F : H → H} {T : H → Set H} {L η ψ Cy : ℝ}
    (hF_lip : IsLipschitzOp L F) (hη : 0 < η)
    (hJ_single : ∀ u : H, (MonotoneOperator.setResolvent T η u).Subsingleton)
    (hJ_lip : ∀ u v : H,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖)
    {x y ζ : ℕ → H} {xStar : H} (hζ : ∀ k, ζ k ∈ T (y k))
    (havg_xy : ∀ k, (∑ j ∈ Finset.range (k + 1),
        (‖x (j + 1) - y j‖ ^ 2 + ‖x j - y j‖ ^ 2)) / ((k : ℝ) + 1) ≤
      (1 / ψ) * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1))
    (hsum_Fy : ∀ k, ∑ j ∈ Finset.range (k + 1), ‖F (y j) + ζ j‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2)
    (htend_xy : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0))
    (htend_Fy : Tendsto (fun k ↦ ‖F (y k) + ζ k‖) atTop (𝓝 0)) :
    let Cx := 2 * (2 / η + L) ^ 2 / ψ + 2 * Cy
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ Cx * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (x k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (y k)‖) atTop (𝓝 0) := by
  intro Cx
  have hbd_y : ∀ k, ‖fbResidual F T η (y k)‖ ≤ ‖F (y k) + ζ k‖ :=
    fun k ↦ norm_fbResidual_le_of_nonexpansive hη hJ_single hJ_lip (hζ k)
  have hG_lip := fbResidual_sub_norm_le_of_nonexpansive hF_lip hη hJ_lip
  have hsub : ∀ k, Finset.Icc 1 (k + 1) ⊆ Finset.range (k + 2) := fun k j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  have hrate_y : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have h1 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (y j)‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd_y j) 2
    have h2 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 ≤
        ∑ j ∈ Finset.range (k + 2), ‖F (y j) + ζ j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub k) fun _ _ _ ↦ sq_nonneg _
    obtain ⟨l, hl, hmin, hle⟩ :=
      exists_le_avg_of_sum_Icc_le k (h1.trans (h2.trans (hsum_Fy (k + 1))))
    exact ⟨l, hl, hmin.trans hle⟩
  have hrate_x : ∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ Cx * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hxy := havg_xy (k + 1)
    rw [div_le_div_iff_of_pos_right hk2] at hxy
    have hpt : ∀ j, ‖fbResidual F T η (x j)‖ ^ 2 ≤
        2 * (2 / η + L) ^ 2 * ‖x j - y j‖ ^ 2 + 2 * ‖F (y j) + ζ j‖ ^ 2 := fun j ↦ by
      have hy := norm_add_sq_le_young zero_lt_one
        (fbResidual F T η (x j) - fbResidual F T η (y j)) (fbResidual F T η (y j))
      rw [sub_add_cancel, show (1 + (1 : ℝ)) = 2 by norm_num,
        show (1 + 1 / (1 : ℝ)) = 2 by norm_num] at hy
      have hg := (pow_le_pow_left₀ (norm_nonneg _) (hG_lip (x j) (y j)) 2).trans_eq (mul_pow _ _ 2)
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hbd_y j) 2
      nlinarith
    have hsum1 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (x j)‖ ^ 2 ≤
        2 * (2 / η + L) ^ 2 * ∑ j ∈ Finset.Icc 1 (k + 1), ‖x j - y j‖ ^ 2 +
          2 * ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hpt j
    have hs1 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖x j - y j‖ ^ 2 ≤ (1 / ψ) * ‖x 0 - xStar‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub k) fun _ _ _ ↦ sq_nonneg _).trans
        ((Finset.sum_le_sum fun j _ ↦ by linarith [sq_nonneg ‖x (j + 1) - y j‖]).trans hxy)
    have hs2 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖F (y j) + ζ j‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub k) fun _ _ _ ↦ sq_nonneg _).trans
        (hsum_Fy (k + 1))
    have hsum2 : ∑ j ∈ Finset.Icc 1 (k + 1), ‖fbResidual F T η (x j)‖ ^ 2 ≤
        Cx * ‖x 0 - xStar‖ ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2 * (2 / η + L) ^ 2 by positivity)
      nlinarith [show 2 * (2 / η + L) ^ 2 * ((1 / ψ) * ‖x 0 - xStar‖ ^ 2) +
          2 * (Cy * ‖x 0 - xStar‖ ^ 2) = Cx * ‖x 0 - xStar‖ ^ 2 by simp only [Cx]; ring]
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_Icc_le k hsum2
    exact ⟨l, hl, hmin.trans hle⟩
  have ht_y : Tendsto (fun k ↦ ‖fbResidual F T η (y k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbd_y htend_Fy
  have ht_x : Tendsto (fun k ↦ ‖fbResidual F T η (x k)‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun k ↦ (2 / η + L) * ‖x k - y k‖ + ‖fbResidual F T η (y k)‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ by
        have htri : ‖fbResidual F T η (x k)‖ ≤
            ‖fbResidual F T η (x k) - fbResidual F T η (y k)‖ + ‖fbResidual F T η (y k)‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (fbResidual F T η (x k) - fbResidual F T η (y k)) (fbResidual F T η (y k))
        linarith [hG_lip (x k) (y k)]) (by simpa using (htend_xy.const_mul (2 / η + L)).add ht_y)
  exact ⟨hrate_x, hrate_y, ht_x, ht_y⟩

/-- Forward–backward residual rate and convergence for FBFS2 Option 1
(`\label{eq:FBFS4NI_convergence_02_03}`, Theorem 5.1(a)):
when $J_{\eta T}$ is single-valued and nonexpansive, both $G_{\eta\Phi}(x^l)$ and
$G_{\eta\Phi}(y^l)$ achieve the $\mathcal{O}(1/\sqrt{k})$ best-iterate rate on
$\{1, \dots, k + 1\}$ and converge to $0$. -/
theorem fbfsNI_fbResidual_rate_and_tendsto {F : H → H} {T : H → Set H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hΦ_star : IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2)
    (hJ_single : ∀ u : H, (MonotoneOperator.setResolvent T η u).Subsingleton)
    (hJ_lip : ∀ u v : H,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖)
    {x y ζ : ℕ → H}
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k)) :
    let ψ := (β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / η
    let Cy := 3 * (L ^ 2 * η ^ 2 + 2 * β ^ 2) /
        (2 * η * (β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2))
    let Cx := 2 * (2 / η + L) ^ 2 / ψ + 2 * Cy
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ Cx * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ Cy * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (x k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (y k)‖) atTop (𝓝 0) := by
  intro ψ Cy Cx
  obtain ⟨_, _, _, havg_xy, havg_Fy, htend_xy, _, htend_Fy⟩ :=
    fbfsNI_best_iterate hF_lip hΦ_star hL hρ hβ0 hβ1 hη hdenom hseq
  refine fbfs_fbResidual_helper hF_lip hη hJ_single hJ_lip (fun k ↦ (hseq k).1) havg_xy
    (fun k ↦ ?_) htend_xy htend_Fy
  obtain ⟨_, _, _, hle⟩ := havg_Fy k
  rwa [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hle

/-- Forward–backward residual rate and convergence for past-FBFS / FBFS2 Option 2
(`\label{eq:FBFS4NI_convergence_02_03}`, Theorem 5.1(b)):
when $J_{\eta T}$ is single-valued and nonexpansive, both $G_{\eta\Phi}(x^l)$ and
$G_{\eta\Phi}(y^l)$ achieve the $\mathcal{O}(1/\sqrt{k})$ best-iterate rate on
$\{1, \dots, k + 1\}$ and converge to $0$. -/
theorem pfbfsNI_fbResidual_rate_and_tendsto {F : H → H} {T : H → Set H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hΦ_star : IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2)
    (hJ_single : ∀ u : H, (MonotoneOperator.setResolvent T η u).Subsingleton)
    (hJ_lip : ∀ u v : H,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖)
    {x y yPrev ζ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k)) :
    let ψHat := (β * η - 4 * β ^ 2 * ρ - (8 * L * ρ + 3) * L * η ^ 2) / η
    let CyHat := (2 * β ^ 2 + 4 * L ^ 2 * η ^ 2) / (η ^ 2 * ψHat)
    let CxHat := 2 * (2 / η + L) ^ 2 / ψHat + 2 * CyHat
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (x l)‖ ^ 2 ≤ CxHat * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (∀ k : ℕ, ∃ l ∈ Finset.Icc 1 (k + 1),
      ‖fbResidual F T η (y l)‖ ^ 2 ≤ CyHat * ‖x 0 - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (x k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖fbResidual F T η (y k)‖) atTop (𝓝 0) := by
  intro ψHat CyHat CxHat
  obtain ⟨_, _, havg_xy, havg_Fy, htend_xy, _, htend_Fy⟩ :=
    pfbfsNI_best_iterate hF_lip hΦ_star hL hρ hβ0 hβ1 hη hdenom hyPrev0 hyPrev_succ hseq
  refine fbfs_fbResidual_helper hF_lip hη hJ_single hJ_lip (fun k ↦ (hseq k).1) havg_xy
    (fun k ↦ ?_) htend_xy htend_Fy
  obtain ⟨_, _, _, hle⟩ := havg_Fy k
  rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hle
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hle
  linarith [show 0 ≤ 2 * β ^ 2 / η ^ 2 * ‖x j - yPrev j‖ ^ 2 by positivity]

/-- Strong convergence of the FBFS iterates `\label{eq:FBFS4NI}` (Option 1) in a
finite-dimensional real inner product space when `T` has closed graph (not necessarily monotone),
`zer(F + T)` is nonempty, and `F + T` is `ρ`-star co-hypomonotone at every solution in
`zer(F + T)` (`\label{th:FBFS4NI_convergence}`, Part (a)). -/
theorem fbfsNI_tendsto_finiteDimensional [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L ρ η β : ℝ}
    (hT_closed : IsClosed (MonotoneOperator.graph T))
    (hF_lip : IsLipschitzOp L F)
    (hΦ_star : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      IsStarCoHypomonotoneAt ρ (compositeOp F T) z)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2)
    {x y ζ : ℕ → H}
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k)) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨_, _, _, _, _, htend_xy, _, htend_Fy⟩ :=
    fbfsNI_best_iterate hF_lip (hΦ_star z₀ hz₀) hL hρ hβ0 hβ1 hη hdenom hseq
  have hnorm_conv : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖ ^ 2) atTop (𝓝 l) := fun z hz ↦ by
    have hfejer_z :=
      (fbfsNI_best_iterate hF_lip (hΦ_star z hz) hL hρ hβ0 hβ1 hη hdenom hseq).2.2.1
    have hanti : Antitone (fun k ↦ ‖x k - z‖ ^ 2) := antitone_nat_of_succ_le fun k ↦ by
      have hz_k := hfejer_z k
      nlinarith [norm_nonneg (x (k + 1) - z), norm_nonneg (x k - z)]
    exact ⟨⨅ k, ‖x k - z‖ ^ 2, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩⟩
  exact tendsto_of_norm_sub_converges_tendsto_residual hT_closed hF_lip ⟨z₀, hz₀⟩
    hnorm_conv htend_xy (fun k ↦ (hseq k).1) htend_Fy

/-- Strong convergence of the past-FBFS / optimistic gradient iterates `\label{eq:FBFS4NI}`
(Option 2) in a finite-dimensional real inner product space when `T` has closed graph (not
necessarily monotone), `zer(F + T)` is nonempty, and `F + T` is `ρ`-star co-hypomonotone at every
solution in `zer(F + T)` (`\label{th:FBFS4NI_convergence}`, Part (b)). -/
theorem pfbfsNI_tendsto_finiteDimensional [FiniteDimensional ℝ H]
    {F : H → H} {T : H → Set H} {L ρ η β : ℝ}
    (hT_closed : IsClosed (MonotoneOperator.graph T))
    (hF_lip : IsLipschitzOp L F)
    (hΦ_star : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      IsStarCoHypomonotoneAt ρ (compositeOp F T) z)
    (hne : (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2)
    {x y yPrev ζ : ℕ → H}
    (hyPrev0 : yPrev 0 = x 0) (hyPrev_succ : ∀ k, yPrev (k + 1) = y k)
    (hseq : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k)) :
    ∃! xBar : H, xBar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
      Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ψHat_pos, _, _, _, htend_xy, htend_x1y, htend_Fy⟩ :=
    pfbfsNI_best_iterate hF_lip (hΦ_star z₀ hz₀) hL hρ hβ0 hβ1 hη hdenom hyPrev0 hyPrev_succ hseq
  have htend_xyp : Tendsto (fun k ↦ ‖x k - yPrev k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [hyPrev_succ] using htend_x1y
  let V : H → ℕ → ℝ := fun z k ↦
    ‖x k - z‖ ^ 2 + L * η * (3 / 2 + 8 * ρ * L) * ‖x k - yPrev k‖ ^ 2
  have hV_anti : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), Antitone (V z) := fun z hz ↦
    antitone_nat_of_succ_le fun k ↦ by
      have hs := pfbfsNI_lyapunov_step hF_lip (hΦ_star z hz) hL hρ hβ0 hβ1 hη hyPrev_succ hseq k
      have hnn : 0 ≤ (β * η - 4 * β ^ 2 * ρ - (8 * L * ρ + 3) * L * η ^ 2) / η *
          (‖x (k + 1) - y k‖ ^ 2 + ‖x k - y k‖ ^ 2) := mul_nonneg ψHat_pos.le (by positivity)
      dsimp only [V] at *; linarith
  have hnorm_conv : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖ ^ 2) atTop (𝓝 l) := fun z hz ↦ by
    have hV_lim : Tendsto (V z) atTop (𝓝 (⨅ k, V z k)) :=
      tendsto_atTop_ciInf (hV_anti z hz) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
    have hxyp_sq : Tendsto (fun k ↦ L * η * (3 / 2 + 8 * ρ * L) * ‖x k - yPrev k‖ ^ 2)
        atTop (𝓝 0) := by simpa using (htend_xyp.pow 2).const_mul (L * η * (3 / 2 + 8 * ρ * L))
    have hsub := hV_lim.sub hxyp_sq
    rw [sub_zero] at hsub
    exact ⟨⨅ k, V z k, hsub.congr fun k ↦ by simp only [V, add_sub_cancel_right]⟩
  exact tendsto_of_norm_sub_converges_tendsto_residual hT_closed hF_lip ⟨z₀, hz₀⟩
    hnorm_conv htend_xy (fun k ↦ (hseq k).1) htend_Fy

end FBFS

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for FBFS2 Option 1. -/
theorem fbfsNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1; let ρ : ℝ := 0; let η : ℝ := 1 / 2; let β : ℝ := 1; let xStar : ℝ := 0
    let x : ℕ → ℝ := fun k ↦ (2 / 3 : ℝ) ^ k
    let y : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) * x k
    let ζ : ℕ → ℝ := y
    x 0 ≠ 0 ∧ β ≠ 0 ∧ 0 < (1 : ℝ) ∧ IsLipschitzOp L F ∧
    IsClosed (MonotoneOperator.graph T) ∧ MonotoneOperator.IsMaximalMonotone T ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty ∧
    IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      IsStarCoHypomonotoneAt ρ (compositeOp F T) z) ∧
    0 < L ∧ 0 ≤ ρ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧
    0 < β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 ∧
    (∀ u : ℝ, (MonotoneOperator.setResolvent T η u).Subsingleton) ∧
    (∀ u v : ℝ,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖) ∧
    (∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k)) := by
  intro F T L ρ η β xStar x y ζ
  have hT_max : MonotoneOperator.IsMaximalMonotone T := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hΦ_mono : MonotoneOperator.IsSetMonotone (compositeOp F T) := by
    intro a b u v hu hv
    obtain ⟨ξ', hξ', rfl⟩ := mem_compositeOp_iff.mp hu
    obtain ⟨η', hη', rfl⟩ := mem_compositeOp_iff.mp hv
    rw [MonotoneOperator.mem_ofFun_iff] at hξ' hη'
    rw [hξ', hη']
    simp only [F, id_eq, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (a - b)]
  have hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T) :=
    isSetCoHypomonotone_of_isSetMonotone le_rfl hΦ_mono
  have hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar])
  have hJ_lip : ∀ u v : ℝ,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖ := by
    have h1 := (hT_max.isFirmlyNonexpansive_resolvent (γ := η) (by norm_num [η])).lipschitzWith_one
    intro u v; simpa [dist_eq_norm] using h1.dist_le_mul u v
  refine ⟨by norm_num [x], by norm_num [β], zero_lt_one, fun a b ↦ by simp [F, L],
    isClosed_graph_of_isMaximalMonotone hT_max, hT_max, hxStar, ⟨xStar, hxStar⟩,
    hΦ_chm.isStarCoHypomonotoneAt hxStar, fun z hz ↦ hΦ_chm.isStarCoHypomonotoneAt hz,
    by norm_num [L], le_rfl, by norm_num [β], by norm_num [β], by norm_num [η],
    by norm_num [L, ρ, η, β],
    (hT_max.hasSingleValuedResolvent (η := η) (by norm_num [η])).isAtMostSingleValued, hJ_lip,
    fun k ↦ ⟨rfl, ?_, ?_⟩⟩
  · dsimp only [F, η, β, y, ζ]; simp only [id_eq, smul_eq_mul]; ring
  · dsimp only [F, η, β, x, y]; simp only [id_eq, smul_eq_mul]; rw [pow_succ]; ring

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for past-FBFS (Option 2). -/
theorem pfbfsNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1; let ρ : ℝ := 0; let η : ℝ := 1 / 6; let β : ℝ := 1; let xStar : ℝ := 0
    let st : ℕ → ℝ × ℝ := Nat.rec (1, 1) fun _ p ↦
      let y := (p.1 - η * p.2) / (1 + η)
      (y - η * (y - p.2), y)
    let x : ℕ → ℝ := fun k ↦ (st k).1
    let yPrev : ℕ → ℝ := fun k ↦ (st k).2
    let y : ℕ → ℝ := fun k ↦ (x k - η * yPrev k) / (1 + η)
    let ζ : ℕ → ℝ := y
    x 0 ≠ 0 ∧ yPrev 0 = x 0 ∧ (∀ k, yPrev (k + 1) = y k) ∧ IsLipschitzOp L F ∧
    IsClosed (MonotoneOperator.graph T) ∧ MonotoneOperator.IsMaximalMonotone T ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (MonotoneOperator.zeroSet (compositeOp F T)).Nonempty ∧
    IsStarCoHypomonotoneAt ρ (compositeOp F T) xStar ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T),
      IsStarCoHypomonotoneAt ρ (compositeOp F T) z) ∧
    0 < L ∧ 0 ≤ ρ ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧
    0 < β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2 ∧
    (∀ u : ℝ, (MonotoneOperator.setResolvent T η u).Subsingleton) ∧
    (∀ u v : ℝ,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖) ∧
    (∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k)) := by
  intro F T L ρ η β xStar st x yPrev y ζ
  have hT_max : MonotoneOperator.IsMaximalMonotone T := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hΦ_mono : MonotoneOperator.IsSetMonotone (compositeOp F T) := by
    intro a b u v hu hv
    obtain ⟨ξ', hξ', rfl⟩ := mem_compositeOp_iff.mp hu
    obtain ⟨η', hη', rfl⟩ := mem_compositeOp_iff.mp hv
    rw [MonotoneOperator.mem_ofFun_iff] at hξ' hη'
    rw [hξ', hη']
    simp only [F, id_eq, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (a - b)]
  have hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T) :=
    isSetCoHypomonotone_of_isSetMonotone le_rfl hΦ_mono
  have hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) :=
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar])
  have hJ_lip : ∀ u v : ℝ,
      ‖MonotoneOperator.resolvent T η u - MonotoneOperator.resolvent T η v‖ ≤ ‖u - v‖ := by
    have h1 := (hT_max.isFirmlyNonexpansive_resolvent (γ := η) (by norm_num [η])).lipschitzWith_one
    intro u v; simpa [dist_eq_norm] using h1.dist_le_mul u v
  refine ⟨by norm_num [x, st], rfl, fun _ ↦ rfl, fun a b ↦ by simp [F, L],
    isClosed_graph_of_isMaximalMonotone hT_max, hT_max, hxStar, ⟨xStar, hxStar⟩,
    hΦ_chm.isStarCoHypomonotoneAt hxStar, fun z hz ↦ hΦ_chm.isStarCoHypomonotoneAt hz,
    by norm_num [L], le_rfl, by norm_num [β], by norm_num [β], by norm_num [η],
    by norm_num [L, ρ, η, β],
    (hT_max.hasSingleValuedResolvent (η := η) (by norm_num [η])).isAtMostSingleValued, hJ_lip,
    fun k ↦ ⟨rfl, ?_, ?_⟩⟩
  · dsimp only [F, η, β, y, ζ]; simp only [id_eq, smul_eq_mul]; ring
  · dsimp only [F, η, β, x, yPrev, y, st]; simp only [id_eq, smul_eq_mul]; ring

end Witnesses

end Papers.arxiv_2303_17192
