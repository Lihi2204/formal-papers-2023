module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.EnergyAndBootstrap

/-!
# Null-Form Identities and Wired Nonlinearity Bootstrap Bounds

Formalization of Subsection 6.2 (`supersonic.tex:622-680`, `\eqref{boot1}`–`\eqref{boot7}`,
`\eqref{boot:non1}`–`\eqref{boot:non3}`, repaired `\eqref{boot:lx}`, and repaired
`\eqref{boot:non4}`) of Yannis Angelopoulos, *Supersonic flow past an airfoil*
(`arXiv:2312.17408v1`, `supersonic.tex`):

1. **Null-form bracket and volume-form gradient contraction identities**
   (`nullBracket_eq_nullFrame`, `dynInvMetric_grad_contract_eq_nullFrame`, `nullBracket_abs_le`,
   `nullBracket_bootstrap_bound`, `dynInvMetric_grad_contract_abs_le`): algebraic cancellation of
   $\underline{\check{L}} \cdot \underline{\check{L}}$ terms in Jacobian brackets and inverse
   dynamical metric gradient contractions, together with interior bootstrap bounds.
2. **Wired bootstrap bounds on connection coefficients and wave nonlinearities**
   (`frameDerivL`, `frameDerivLBarCheck`, `acousticInvMetricA`, `acousticInvMetricB`,
   `omega1True_abs_le`, `omega2True_abs_le`, `riccatiMu_bootstrap_bound`,
   `waveNonlinearity2_bootstrap_bound`, `waveNonlinearity1_bootstrap_bound`,
   `waveNonlinearity2_near_infinity_repaired_bound`): triangle estimates for
   $\omega_1^{\mathrm{true}}$ and $\omega_2^{\mathrm{true}}$ and wired $O(\epsilon\delta)$ and
   near-infinity $O(\epsilon^2)$ bootstrap estimates for the wave nonlinearities.

## Main declarations

- `Papers.arxiv_2312_17408.nullBracket_eq_nullFrame`,
  `dynInvMetric_grad_contract_eq_nullFrame`, `nullBracket_abs_le`,
  `nullBracket_bootstrap_bound`, `dynInvMetric_grad_contract_abs_le`.
- `Papers.arxiv_2312_17408.frameDerivL`, `frameDerivLBarCheck`, `acousticInvMetricA`,
  `acousticInvMetricB`, `omega1True_abs_le`, `omega2True_abs_le`, `riccatiMu_bootstrap_bound`,
  `waveNonlinearity2_bootstrap_bound`, `waveNonlinearity1_bootstrap_bound`,
  `waveNonlinearity2_near_infinity_repaired_bound`.

## Source correspondence

- Subsection 6.2 (`supersonic.tex`, lines 622–680,
  `\eqref{boot1}`–`\eqref{boot7}`, `\eqref{boot:non1}`–`\eqref{boot:non3}`, repaired
  `\eqref{boot:lx}`, and repaired `\eqref{boot:non4}`, `arXiv:2312.17408v1`):
  `nullBracket_eq_nullFrame`, `dynInvMetric_grad_contract_eq_nullFrame`, `nullBracket_abs_le`,
  `nullBracket_bootstrap_bound`, `dynInvMetric_grad_contract_abs_le`, `frameDerivL`,
  `frameDerivLBarCheck`, `acousticInvMetricA`, `acousticInvMetricB`, `omega1True_abs_le`,
  `omega2True_abs_le`, `riccatiMu_bootstrap_bound`, `waveNonlinearity2_bootstrap_bound`,
  `waveNonlinearity1_bootstrap_bound`, `waveNonlinearity2_near_infinity_repaired_bound`.

## Formalization Notes

- In `supersonic.tex` (`arXiv:2312.17408v1`) line 665,
  `\eqref{boot:non4}` fails at $O(\epsilon^2 |L\Psi_i|)$ ($O(\epsilon^3)$) around $K \ne 0$, where
  the true near-infinity scaling is $\Theta(\epsilon^2)$ (repaired in
  `waveNonlinearity2_near_infinity_repaired_bound`; see `ErrataCounterexamples.lean` and
  `README.md`, `## Formalization Notes`).
- In `supersonic.tex` (`arXiv:2312.17408v1`) line 674,
  `\eqref{boot:lx}` prints $|X^i| \le c_X$, whereas dividing by $2 X^1$ in `\eqref{xytotu}`
  requires a lower bound $|X^1| \ge c_X > 0$ (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Filter Set

open scoped Topology

/-! ### 1. Null-Form Identities and Interior Bootstrap Bounds -/

section NullForms

/-- **Exact null-condition identity for Jacobian brackets** (`\eqref{xytotu}` and `\eqref{eq:Psi}`,
lines 356, 604–609, 670–671): under the dynamical frame expansion `\eqref{xytotu}` with
$X^1 \ne 0$, any Jacobian bracket $\partial_y A\,\partial_x B - \partial_x A\,\partial_y B$
factors purely into cross-null products, eliminating $\underline{\check{L}}\cdot
\underline{\check{L}}$:
$$\partial_y A\,\partial_x B - \partial_x A\,\partial_y B =
\frac{1}{2 X^1}\bigl((LA)(\underline{\check{L}} B) - (\underline{\check{L}} A)(LB)\bigr).$$ -/
theorem nullBracket_eq_nullFrame
    {μ L1 X1 dyA dxA dyB dxB LA LBarCheckA LB LBarCheckB : ℝ}
    (hX : X1 ≠ 0)
    (hdyA : dyA = (1 + μ * L1 / (2 * X1)) * LA - (L1 / (2 * X1)) * LBarCheckA)
    (hdxA : dxA = -(μ / (2 * X1)) * LA + (1 / (2 * X1)) * LBarCheckA)
    (hdyB : dyB = (1 + μ * L1 / (2 * X1)) * LB - (L1 / (2 * X1)) * LBarCheckB)
    (hdxB : dxB = -(μ / (2 * X1)) * LB + (1 / (2 * X1)) * LBarCheckB) :
    dyA * dxB - dxA * dyB = (1 / (2 * X1)) * (LA * LBarCheckB - LBarCheckA * LB) := by
  rw [hdyA, hdxA, hdyB, hdxB]
  field_simp [hX]
  ring

/-- **Exact null-condition identity for the volume-form gradient contraction** (`\eqref{eq:Psi}`,
lines 605, 608): for $\mu \ne 0$, contracting two coordinate gradients $dF, d\psi$ against
`dynInvMetric μ` eliminates $(\underline{\check{L}} F)(\underline{\check{L}} \psi)$:
$$g_{\mathrm{dyn}}^{\alpha\beta} dF_\alpha\,d\psi_\beta =
-\frac{1}{2\mu}\bigl((LF)(\underline{\check{L}}\psi) + (\underline{\check{L}} F)(L\psi)\bigr),$$
where $\underline{\check{L}}\psi = \mu\,d\psi_0 + 2\,d\psi_1$. -/
theorem dynInvMetric_grad_contract_eq_nullFrame {μ : ℝ} (hμ : μ ≠ 0) (dF dψ : Fin 2 → ℝ) :
    ∑ α : Fin 2, ∑ β : Fin 2, dynInvMetric μ α β * dF α * dψ β =
      -(1 / (2 * μ)) * (dF 0 * (μ * dψ 0 + 2 * dψ 1) + (μ * dF 0 + 2 * dF 1) * dψ 0) := by
  rw [dynInvMetric_def]
  simp only [Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
  field_simp [hμ]
  ring

/-- Pointwise bound on a Jacobian null bracket under `\eqref{xytotu}`:
$$|\partial_y A\,\partial_x B - \partial_x A\,\partial_y B| \le
\frac{|LA|\,|\underline{\check{L}} B| + |\underline{\check{L}} A|\,|LB|}{2 |X^1|}.$$ -/
theorem nullBracket_abs_le
    {μ L1 X1 dyA dxA dyB dxB LA LBarCheckA LB LBarCheckB : ℝ}
    (hX : X1 ≠ 0)
    (hdyA : dyA = (1 + μ * L1 / (2 * X1)) * LA - (L1 / (2 * X1)) * LBarCheckA)
    (hdxA : dxA = -(μ / (2 * X1)) * LA + (1 / (2 * X1)) * LBarCheckA)
    (hdyB : dyB = (1 + μ * L1 / (2 * X1)) * LB - (L1 / (2 * X1)) * LBarCheckB)
    (hdxB : dxB = -(μ / (2 * X1)) * LB + (1 / (2 * X1)) * LBarCheckB) :
    |dyA * dxB - dxA * dyB| ≤
      (|LA| * |LBarCheckB| + |LBarCheckA| * |LB|) / (2 * |X1|) := by
  rw [nullBracket_eq_nullFrame hX hdyA hdxA hdyB hdxB, one_div_mul_eq_div, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  calc |LA * LBarCheckB - LBarCheckA * LB|
      ≤ |LA * LBarCheckB| + |LBarCheckA * LB| := abs_sub _ _
    _ = |LA| * |LBarCheckB| + |LBarCheckA| * |LB| := by rw [abs_mul, abs_mul]

/-- **Interior bootstrap bound on Jacobian null brackets** (`\eqref{boot:non1}` and
`\eqref{boot:non3}`, lines 653, 661): when $|X^1| \ge c_X > 0$ (where $c_X > 0$ is the explicit
uniform bootstrap lower-bound constant on the spatial Jacobian component across the bootstrap strip,
repaired from `supersonic.tex` line 674 `\eqref{boot:lx}`), $|LA|, |LB| \le C_L \epsilon$, and
$|\underline{\check{L}} A|, |\underline{\check{L}} B| \le C_B \delta$, the null bracket satisfies
both the linear-in-$L$ estimate and the $O(\epsilon\delta)$ bound:
$$|\partial_y A\,\partial_x B - \partial_x A\,\partial_y B| \le
\frac{C_B \delta}{2 c_X} (|LA| + |LB|) \le \frac{C_L C_B \epsilon \delta}{c_X}.$$ -/
theorem nullBracket_bootstrap_bound
    {μ L1 X1 dyA dxA dyB dxB LA LBarCheckA LB LBarCheckB CL CB ε δ cX : ℝ}
    (hcX : 0 < cX) (hX : cX ≤ |X1|)
    (hdyA : dyA = (1 + μ * L1 / (2 * X1)) * LA - (L1 / (2 * X1)) * LBarCheckA)
    (hdxA : dxA = -(μ / (2 * X1)) * LA + (1 / (2 * X1)) * LBarCheckA)
    (hdyB : dyB = (1 + μ * L1 / (2 * X1)) * LB - (L1 / (2 * X1)) * LBarCheckB)
    (hdxB : dxB = -(μ / (2 * X1)) * LB + (1 / (2 * X1)) * LBarCheckB)
    (hLA : |LA| ≤ CL * ε) (hLB : |LB| ≤ CL * ε)
    (hLBA : |LBarCheckA| ≤ CB * δ) (hLBB : |LBarCheckB| ≤ CB * δ) :
    |dyA * dxB - dxA * dyB| ≤ (CB * δ / (2 * cX)) * (|LA| + |LB|) ∧
      |dyA * dxB - dxA * dyB| ≤ CL * CB * ε * δ / cX := by
  have hXne : X1 ≠ 0 := abs_pos.mp (hcX.trans_le hX)
  have hCBδ : 0 ≤ CB * δ := (abs_nonneg LBarCheckA).trans hLBA
  have hlin : |dyA * dxB - dxA * dyB| ≤ (CB * δ / (2 * cX)) * (|LA| + |LB|) := by
    calc |dyA * dxB - dxA * dyB|
        ≤ (|LA| * |LBarCheckB| + |LBarCheckA| * |LB|) / (2 * |X1|) :=
          nullBracket_abs_le hXne hdyA hdxA hdyB hdxB
      _ ≤ (|LA| * (CB * δ) + (CB * δ) * |LB|) / (2 * cX) := by gcongr
      _ = (CB * δ / (2 * cX)) * (|LA| + |LB|) := by ring
  refine ⟨hlin, ?_⟩
  calc |dyA * dxB - dxA * dyB|
      ≤ (CB * δ / (2 * cX)) * (|LA| + |LB|) := hlin
    _ ≤ (CB * δ / (2 * cX)) * (CL * ε + CL * ε) := by gcongr
    _ = CL * CB * ε * δ / cX := by field_simp [hcX.ne']; ring

/-- Pointwise bound on the volume-form gradient contraction from
`dynInvMetric_grad_contract_eq_nullFrame`:
$$\bigl|g_{\mathrm{dyn}}^{\alpha\beta} dF_\alpha\,d\psi_\beta\bigr| \le
\frac{|LF|\,|\underline{\check{L}}\psi| + |\underline{\check{L}} F|\,|L\psi|}{2 |\mu|}.$$ -/
theorem dynInvMetric_grad_contract_abs_le {μ : ℝ} (hμ : μ ≠ 0) (dF dψ : Fin 2 → ℝ) :
    |∑ α : Fin 2, ∑ β : Fin 2, dynInvMetric μ α β * dF α * dψ β| ≤
      (|dF 0| * |μ * dψ 0 + 2 * dψ 1| + |μ * dF 0 + 2 * dF 1| * |dψ 0|) / (2 * |μ|) := by
  rw [dynInvMetric_grad_contract_eq_nullFrame hμ dF dψ, abs_mul, abs_neg, one_div, abs_inv,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), inv_mul_eq_div]
  gcongr
  calc |dF 0 * (μ * dψ 0 + 2 * dψ 1) + (μ * dF 0 + 2 * dF 1) * dψ 0|
      ≤ |dF 0 * (μ * dψ 0 + 2 * dψ 1)| + |(μ * dF 0 + 2 * dF 1) * dψ 0| := abs_add_le _ _
    _ = |dF 0| * |μ * dψ 0 + 2 * dψ 1| + |μ * dF 0 + 2 * dF 1| * |dψ 0| := by
        rw [abs_mul, abs_mul]

end NullForms

/-! ### 2. Wired Bootstrap Bounds on Connection Coefficients and Wave Nonlinearities -/

section WiredBootstrapBounds

/-- Outgoing null directional derivative $L f(p) = \partial_y f(p) + L^1 \partial_x f(p)$ in
$(y, x)$ coordinates for a null vector $L = (1, L^1)$ (`\eqref{jacobian}`, lines 343–353). -/
def frameDerivL (L1 : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialY f p + L1 * partialX f p

/-- Rescaled incoming null directional derivative
$\underline{\check{L}} f(p) = \mu L f(p) + 2 X^1 \partial_x f(p)$ in $(y, x)$ coordinates
(`\eqref{xytotu}`, lines 350–361). -/
def frameDerivLBarCheck (μ L1 X1 : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  μ * frameDerivL L1 f p + 2 * X1 * partialX f p

/-- Off-diagonal inverse acoustic metric coefficient
$a(\Phi) = \frac{\Phi_1 \Phi_2}{c^2 - \Phi_1^2} = g^{01}(\Phi)$ evaluated on
$(\Phi_1, \Phi_2) = (\partial_y \varphi, \partial_x \varphi)$ (`\eqref{eq:Phi}`, line 279). -/
def acousticInvMetricA (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialY φ q * partialX φ q /
    (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)

/-- Negative $(1, 1)$ inverse acoustic metric coefficient
$b(\Phi) = \frac{c^2 - \Phi_2^2}{c^2 - \Phi_1^2} = -g^{11}(\Phi)$ evaluated on
$(\Phi_1, \Phi_2) = (\partial_y \varphi, \partial_x \varphi)$ (`\eqref{eq:Phi}`, line 280). -/
def acousticInvMetricB (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialX φ q ^ 2) /
    (eos.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)

private lemma abs_sum_fin2_triple_le {f : Fin 2 → Fin 2 → Fin 2 → ℝ} {B : ℝ}
    (hf : ∀ lam α β, |f lam α β| ≤ B) :
    |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, f lam α β| ≤ 8 * B := by
  calc |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, f lam α β|
      ≤ ∑ lam : Fin 2, |∑ α : Fin 2, ∑ β : Fin 2, f lam α β| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ lam : Fin 2, ∑ α : Fin 2, |∑ β : Fin 2, f lam α β| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, |f lam α β| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _lam : Fin 2, ∑ _α : Fin 2, ∑ _β : Fin 2, B :=
        Finset.sum_le_sum fun lam _ ↦ Finset.sum_le_sum fun α _ ↦
          Finset.sum_le_sum fun β _ ↦ hf lam α β
    _ = 8 * B := by simp only [Fin.sum_univ_two]; ring

/-- Pointwise triangle bound on the connection coefficient `omega1True`
(`\eqref{boot:non2}`, line 658):
$|\omega_1^{\mathrm{true}}| \le 4 C_H C_L^2 C_{X\Phi}$. -/
theorem omega1True_abs_le {H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {L XΦ : Fin 2 → ℝ}
    {CH CLvec CXΦ : ℝ}
    (hH : ∀ lam α β, |H lam α β| ≤ CH)
    (hL : ∀ α, |L α| ≤ CLvec)
    (hXΦ : ∀ lam, |XΦ lam| ≤ CXΦ) :
    |omega1True H L XΦ| ≤ 4 * CH * CLvec ^ 2 * CXΦ := by
  have hCH : 0 ≤ CH := (abs_nonneg _).trans (hH 0 0 0)
  have hCL : 0 ≤ CLvec := (abs_nonneg _).trans (hL 0)
  have hsum :
      |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * XΦ lam| ≤
        8 * (CH * CLvec * CLvec * CXΦ) := by
    refine abs_sum_fin2_triple_le fun lam α β ↦ ?_
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hH lam α β) (hL α) (abs_nonneg _) hCH)
      (hL β) (abs_nonneg _) (mul_nonneg hCH hCL))
      (hXΦ lam) (abs_nonneg _) (mul_nonneg (mul_nonneg hCH hCL) hCL)
  rw [omega1True_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * XΦ lam|
      ≤ (1 / 2) * (8 * (CH * CLvec * CLvec * CXΦ)) := by gcongr
    _ = 4 * CH * CLvec ^ 2 * CXΦ := by ring

/-- Pointwise triangle bound on the connection coefficient `omega2True`
(`\eqref{boot:non2}`, line 658):
$|\omega_2^{\mathrm{true}}| \le (4 C_L + 8 C_{\check{X}}) C_H C_L C_{L\Phi}$. -/
theorem omega2True_abs_le {H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {L XCheck LΦ : Fin 2 → ℝ}
    {CH CLvec CXCheck CLΦ : ℝ}
    (hH : ∀ lam α β, |H lam α β| ≤ CH)
    (hL : ∀ α, |L α| ≤ CLvec)
    (hXCheck : ∀ α, |XCheck α| ≤ CXCheck)
    (hLΦ : ∀ lam, |LΦ lam| ≤ CLΦ) :
    |omega2True H L XCheck LΦ| ≤ (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ := by
  have hCH : 0 ≤ CH := (abs_nonneg _).trans (hH 0 0 0)
  have hCL : 0 ≤ CLvec := (abs_nonneg _).trans (hL 0)
  have hCX : 0 ≤ CXCheck := (abs_nonneg _).trans (hXCheck 0)
  have hsum1 :
      |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam| ≤
        8 * (CH * CLvec * CLvec * CLΦ) := by
    refine abs_sum_fin2_triple_le fun lam α β ↦ ?_
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hH lam α β) (hL α) (abs_nonneg _) hCH)
      (hL β) (abs_nonneg _) (mul_nonneg hCH hCL))
      (hLΦ lam) (abs_nonneg _) (mul_nonneg (mul_nonneg hCH hCL) hCL)
  have hsum2 :
      |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XCheck α * L β * LΦ lam| ≤
        8 * (CH * CXCheck * CLvec * CLΦ) := by
    refine abs_sum_fin2_triple_le fun lam α β ↦ ?_
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hH lam α β) (hXCheck α) (abs_nonneg _) hCH)
      (hL β) (abs_nonneg _) (mul_nonneg hCH hCX))
      (hLΦ lam) (abs_nonneg _) (mul_nonneg (mul_nonneg hCH hCX) hCL)
  rw [omega2True_def]
  calc |-(1 / 2) * (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam) -
          (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XCheck α * L β * LΦ lam)|
      ≤ |-(1 / 2) * (∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam)| +
          |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XCheck α * L β * LΦ lam| :=
        abs_sub _ _
    _ = (1 / 2) * |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * L α * L β * LΦ lam| +
          |∑ lam : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, H lam α β * XCheck α * L β * LΦ lam| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * (8 * (CH * CLvec * CLvec * CLΦ)) + 8 * (CH * CXCheck * CLvec * CLΦ) := by
        gcongr
    _ = (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ := by ring

/-- **Wired bootstrap bound `\eqref{boot:non2}` on `omega1True` and `omega2True`**
(`supersonic.tex` line 658): combining `omega1True_abs_le` and `omega2True_abs_le` yields both the
split `O(δ) + O(ε)` bound and, when `ε ≤ δ`, the factored `O(δ)` estimate on
$|\omega_1^{\mathrm{true}}| + |\mu|\,|\omega_2^{\mathrm{true}}|$. -/
theorem riccatiMu_bootstrap_bound {μ : ℝ} {H : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {L XCheck XΦ LΦ : Fin 2 → ℝ} {CH CLvec CXCheck Cμ CXΦ CLΦ ε δ : ℝ}
    (hH : ∀ lam α β, |H lam α β| ≤ CH)
    (hL : ∀ α, |L α| ≤ CLvec)
    (hXCheck : ∀ α, |XCheck α| ≤ CXCheck)
    (hμ : |μ| ≤ Cμ)
    (hXΦ : ∀ lam, |XΦ lam| ≤ CXΦ * δ)
    (hLΦ : ∀ lam, |LΦ lam| ≤ CLΦ * ε)
    (hCLΦ : 0 ≤ CLΦ) (hεδ : ε ≤ δ) :
    |omega1True H L XΦ| + |μ| * |omega2True H L XCheck LΦ| ≤
        4 * CH * CLvec ^ 2 * (CXΦ * δ) +
          Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * (CLΦ * ε) ∧
      |omega1True H L XΦ| + |μ| * |omega2True H L XCheck LΦ| ≤
        (4 * CH * CLvec ^ 2 * CXΦ +
          Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ) * δ := by
  have hCH : 0 ≤ CH := (abs_nonneg _).trans (hH 0 0 0)
  have hCL : 0 ≤ CLvec := (abs_nonneg _).trans (hL 0)
  have hCX : 0 ≤ CXCheck := (abs_nonneg _).trans (hXCheck 0)
  have hCμ : 0 ≤ Cμ := (abs_nonneg _).trans hμ
  have h1 := omega1True_abs_le hH hL hXΦ
  have h2 := omega2True_abs_le hH hL hXCheck hLΦ
  have hmul : |μ| * |omega2True H L XCheck LΦ| ≤
      Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * (CLΦ * ε) := by
    calc |μ| * |omega2True H L XCheck LΦ|
        ≤ Cμ * ((4 * CLvec + 8 * CXCheck) * CH * CLvec * (CLΦ * ε)) :=
          mul_le_mul hμ h2 (abs_nonneg _) hCμ
      _ = Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * (CLΦ * ε) := by ring
  have hsplit :
      |omega1True H L XΦ| + |μ| * |omega2True H L XCheck LΦ| ≤
        4 * CH * CLvec ^ 2 * (CXΦ * δ) +
          Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * (CLΦ * ε) :=
    add_le_add h1 hmul
  refine ⟨hsplit, ?_⟩
  have hfac : 0 ≤ Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ := by positivity
  calc |omega1True H L XΦ| + |μ| * |omega2True H L XCheck LΦ|
      ≤ 4 * CH * CLvec ^ 2 * (CXΦ * δ) +
          Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * (CLΦ * ε) := hsplit
    _ = 4 * CH * CLvec ^ 2 * (CXΦ * δ) +
          (Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ) * ε := by ring
    _ ≤ 4 * CH * CLvec ^ 2 * (CXΦ * δ) +
          (Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ) * δ := by gcongr
    _ = (4 * CH * CLvec ^ 2 * CXΦ +
          Cμ * (4 * CLvec + 8 * CXCheck) * CH * CLvec * CLΦ) * δ := by ring

private lemma frameDeriv_partialY_eq {μ L1 X1 : ℝ} (hX : X1 ≠ 0) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY f p = (1 + μ * L1 / (2 * X1)) * frameDerivL L1 f p -
      (L1 / (2 * X1)) * frameDerivLBarCheck μ L1 X1 f p := by
  dsimp only [frameDerivL, frameDerivLBarCheck]
  field_simp [hX]; ring

private lemma frameDeriv_partialX_eq {μ L1 X1 : ℝ} (hX : X1 ≠ 0) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = -(μ / (2 * X1)) * frameDerivL L1 f p +
      (1 / (2 * X1)) * frameDerivLBarCheck μ L1 X1 f p := by
  dsimp only [frameDerivL, frameDerivLBarCheck]
  field_simp [hX]; ring

private lemma acoustic_grad_contract_bootstrap_bound
    {gInv : Matrix (Fin 2) (Fin 2) ℝ} {F ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {μ L1 X1 Vp CL CB ε δ cμ cV : ℝ}
    (hpush : invDynamicalJacobian L1 X1 * gInv * (invDynamicalJacobian L1 X1).transpose =
      dynInvMetric μ)
    (hX : X1 ≠ 0)
    (hcμ : 0 < cμ) (hμ : cμ ≤ |μ|)
    (hcV : 0 < cV) (hV : cV ≤ Vp)
    (hLF : |frameDerivL L1 F p| ≤ CL * ε)
    (hLψ : |frameDerivL L1 ψ p| ≤ CL * ε)
    (hLBF : |frameDerivLBarCheck μ L1 X1 F p| ≤ CB * δ)
    (hLBψ : |frameDerivLBarCheck μ L1 X1 ψ p| ≤ CB * δ) :
    |(1 / Vp) *
        (partialY F p * (gInv 0 0 * partialY ψ p + gInv 0 1 * partialX ψ p) +
          partialX F p * (gInv 1 0 * partialY ψ p + gInv 1 1 * partialX ψ p))| ≤
        (CB * δ / (2 * cV * cμ)) * (|frameDerivL L1 F p| + |frameDerivL L1 ψ p|) ∧
      |(1 / Vp) *
          (partialY F p * (gInv 0 0 * partialY ψ p + gInv 0 1 * partialX ψ p) +
            partialX F p * (gInv 1 0 * partialY ψ p + gInv 1 1 * partialX ψ p))| ≤
        (1 / (cV * cμ)) * (CL * CB * ε * δ) := by
  have hμne : μ ≠ 0 := abs_pos.mp (hcμ.trans_le hμ)
  have hVpos : 0 < Vp := hcV.trans_le hV
  have hCBδ : 0 ≤ CB * δ := (abs_nonneg _).trans hLBF
  let dF : Fin 2 → ℝ := fun i ↦ if i = 0 then frameDerivL L1 F p else X1 * partialX F p
  let dψ : Fin 2 → ℝ := fun i ↦ if i = 0 then frameDerivL L1 ψ p else X1 * partialX ψ p
  have hcontract :
      partialY F p * (gInv 0 0 * partialY ψ p + gInv 0 1 * partialX ψ p) +
          partialX F p * (gInv 1 0 * partialY ψ p + gInv 1 1 * partialX ψ p) =
        ∑ α : Fin 2, ∑ β : Fin 2, dynInvMetric μ α β * dF α * dψ β := by
    rw [← hpush]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      invDynamicalJacobian_def, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
      dF, dψ, frameDerivL, Fin.reduceEq, ↓reduceIte]
    field_simp [hX]; ring
  have hdyn_bd :
      |∑ α : Fin 2, ∑ β : Fin 2, dynInvMetric μ α β * dF α * dψ β| ≤
        (|frameDerivL L1 F p| * |frameDerivLBarCheck μ L1 X1 ψ p| +
          |frameDerivLBarCheck μ L1 X1 F p| * |frameDerivL L1 ψ p|) / (2 * |μ|) := by
    simpa only [dF, dψ, frameDerivLBarCheck, Fin.reduceEq, ↓reduceIte, mul_assoc] using
      dynInvMetric_grad_contract_abs_le hμne dF dψ
  have hlin :
      |(1 / Vp) *
          (partialY F p * (gInv 0 0 * partialY ψ p + gInv 0 1 * partialX ψ p) +
            partialX F p * (gInv 1 0 * partialY ψ p + gInv 1 1 * partialX ψ p))| ≤
        (CB * δ / (2 * cV * cμ)) * (|frameDerivL L1 F p| + |frameDerivL L1 ψ p|) := by
    rw [hcontract, abs_mul, abs_of_pos (one_div_pos.mpr hVpos)]
    calc (1 / Vp) * |∑ α : Fin 2, ∑ β : Fin 2, dynInvMetric μ α β * dF α * dψ β|
        ≤ (1 / cV) * ((|frameDerivL L1 F p| * |frameDerivLBarCheck μ L1 X1 ψ p| +
            |frameDerivLBarCheck μ L1 X1 F p| * |frameDerivL L1 ψ p|) / (2 * |μ|)) := by
          gcongr
      _ ≤ (1 / cV) * ((|frameDerivL L1 F p| * (CB * δ) +
            (CB * δ) * |frameDerivL L1 ψ p|) / (2 * cμ)) := by
          gcongr
      _ = (CB * δ / (2 * cV * cμ)) * (|frameDerivL L1 F p| + |frameDerivL L1 ψ p|) := by
          field_simp [hcV.ne', hcμ.ne']
  refine ⟨hlin, ?_⟩
  calc |(1 / Vp) *
          (partialY F p * (gInv 0 0 * partialY ψ p + gInv 0 1 * partialX ψ p) +
            partialX F p * (gInv 1 0 * partialY ψ p + gInv 1 1 * partialX ψ p))|
      ≤ (CB * δ / (2 * cV * cμ)) * (|frameDerivL L1 F p| + |frameDerivL L1 ψ p|) := hlin
    _ ≤ (CB * δ / (2 * cV * cμ)) * (CL * ε + CL * ε) := by gcongr
    _ = (1 / (cV * cμ)) * (CL * CB * ε * δ) := by field_simp [hcV.ne', hcμ.ne']; ring

/-- **Wired bootstrap bounds `\eqref{boot:non1}` and `\eqref{boot:non3}` for `waveNonlinearity2`**
(`supersonic.tex` lines 653, 661, 670–680): under the null-frame pushforward
`invDynamicalJacobian_pushforward_acousticInvMetric`, explicit uniform bootstrap lower-bound
constants `0 < cX ≤ |X1|` (`supersonic.tex` line 674, repaired `\eqref{boot:lx}`),
`0 < cμ ≤ |μ|` (`supersonic.tex` line 750, `\eqref{est:muboot}`), and
`0 < cV ≤ acousticVolFactor eos φ p` (volume density lower bound $\sqrt{-\det g} \ge c_V > 0$),
and bootstrap derivative bounds `O(ε)` along $L$ and `O(δ)` along $\underline{\check{L}}$,
`waveNonlinearity2 eos φ p` satisfies both the linear-in-$L$ estimate and the
$O(\epsilon\delta)$ bound. -/
theorem waveNonlinearity2_bootstrap_bound
    {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {μ X1 : ℝ} {L : Fin 2 → ℝ}
    {CL CB ε δ cX cμ cV : ℝ}
    (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0)
    (h1 : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0)
    (hsup : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 - partialX φ p ^ 2 ≠ 0)
    (hL0 : L 0 = 1)
    (hnull : lorentzInner
      (acousticMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
      L L = 0)
    (hX1 : X1 = μ * radialXRaw
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
      L 1)
    (hcX : 0 < cX) (hX : cX ≤ |X1|)
    (hcμ : 0 < cμ) (hμ : cμ ≤ |μ|)
    (hcV : 0 < cV) (hV : cV ≤ acousticVolFactor eos φ p)
    (hLa : |frameDerivL (L 1) (acousticInvMetricA eos φ) p| ≤ CL * ε)
    (hLV : |frameDerivL (L 1) (acousticVolFactor eos φ) p| ≤ CL * ε)
    (hLΦ₂ : |frameDerivL (L 1) (partialX φ) p| ≤ CL * ε)
    (hLBa : |frameDerivLBarCheck μ (L 1) X1 (acousticInvMetricA eos φ) p| ≤ CB * δ)
    (hLBV : |frameDerivLBarCheck μ (L 1) X1 (acousticVolFactor eos φ) p| ≤ CB * δ)
    (hLBΦ₂ : |frameDerivLBarCheck μ (L 1) X1 (partialX φ) p| ≤ CB * δ) :
    |waveNonlinearity2 eos φ p| ≤
        (CB * δ / (2 * cX)) *
            (|frameDerivL (L 1) (acousticInvMetricA eos φ) p| +
              |frameDerivL (L 1) (partialX φ) p|) +
          (CB * δ / (2 * cV * cμ)) *
            (|frameDerivL (L 1) (acousticVolFactor eos φ) p| +
              |frameDerivL (L 1) (partialX φ) p|) ∧
      |waveNonlinearity2 eos φ p| ≤ (1 / cX + 1 / (cV * cμ)) * (CL * CB * ε * δ) := by
  have hXne : X1 ≠ 0 := abs_pos.mp (hcX.trans_le hX)
  have hμne : μ ≠ 0 := abs_pos.mp (hcμ.trans_le hμ)
  have hXRawne :
      radialXRaw
        (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
        L 1 ≠ 0 := by
    intro h0
    apply hXne
    rw [hX1, h0, mul_zero]
  have hpush :
      invDynamicalJacobian (L 1) X1 *
          acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p) *
          (invDynamicalJacobian (L 1) X1).transpose =
        dynInvMetric μ := by
    rw [hX1]
    exact invDynamicalJacobian_pushforward_acousticInvMetric hc h1 hsup hL0 hnull hμne hXRawne
  have hbr := nullBracket_bootstrap_bound hcX hX
    (frameDeriv_partialY_eq hXne (acousticInvMetricA eos φ) p)
    (frameDeriv_partialX_eq hXne (acousticInvMetricA eos φ) p)
    (frameDeriv_partialY_eq hXne (partialX φ) p)
    (frameDeriv_partialX_eq hXne (partialX φ) p)
    hLa hLΦ₂ hLBa hLBΦ₂
  have hvol := acoustic_grad_contract_bootstrap_bound hpush hXne hcμ hμ hcV hV
    hLV hLΦ₂ hLBV hLBΦ₂
  have hsplit :
      |waveNonlinearity2 eos φ p| ≤
        |partialY (acousticInvMetricA eos φ) p * partialX (partialX φ) p -
          partialX (acousticInvMetricA eos φ) p * partialY (partialX φ) p| +
        |(1 / acousticVolFactor eos φ p) *
          (partialY (acousticVolFactor eos φ) p *
              (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p)
                  (partialX φ p) 0 0 * partialY (partialX φ) p +
                acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p)
                  (partialX φ p) 0 1 * partialX (partialX φ) p) +
            partialX (acousticVolFactor eos φ) p *
              (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p)
                  (partialX φ p) 1 0 * partialY (partialX φ) p +
                acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p)
                  (partialX φ p) 1 1 * partialX (partialX φ) p))| := by
    rw [waveNonlinearity2_def]
    exact abs_add_le _ _
  refine ⟨hsplit.trans (add_le_add hbr.1 hvol.1), ?_⟩
  calc |waveNonlinearity2 eos φ p|
      ≤ CL * CB * ε * δ / cX + (1 / (cV * cμ)) * (CL * CB * ε * δ) :=
        hsplit.trans (add_le_add hbr.2 hvol.2)
    _ = (1 / cX + 1 / (cV * cμ)) * (CL * CB * ε * δ) := by ring

/-- **Wired bootstrap bounds `\eqref{boot:non1}` and `\eqref{boot:non3}` for `waveNonlinearity1`**
(`supersonic.tex` lines 653, 661, 670–680): for a $C^2$ velocity potential $\varphi$ at $p$
(using `partialYX_eq_partialXY` to rewrite the $b$-bracket as an exact Jacobian bracket), under
explicit uniform bootstrap lower-bound constants `0 < cX ≤ |X1|` (`supersonic.tex` line 674,
repaired `\eqref{boot:lx}`), `0 < cμ ≤ |μ|` (`supersonic.tex` line 750, `\eqref{est:muboot}`), and
`0 < cV ≤ acousticVolFactor eos φ p` (volume density lower bound $\sqrt{-\det g} \ge c_V > 0$),
`waveNonlinearity1 eos φ p` satisfies both the linear-in-$L$ estimate and the $O(\epsilon\delta)$
bound directly from `nullBracket_bootstrap_bound` and `dynInvMetric_grad_contract_abs_le`. -/
theorem waveNonlinearity1_bootstrap_bound
    {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {μ X1 : ℝ} {L : Fin 2 → ℝ}
    {CL CB ε δ cX cμ cV : ℝ}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0)
    (h1 : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0)
    (hsup : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 - partialX φ p ^ 2 ≠ 0)
    (hL0 : L 0 = 1)
    (hnull : lorentzInner
      (acousticMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
      L L = 0)
    (hX1 : X1 = μ * radialXRaw
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
      L 1)
    (hcX : 0 < cX) (hX : cX ≤ |X1|)
    (hcμ : 0 < cμ) (hμ : cμ ≤ |μ|)
    (hcV : 0 < cV) (hV : cV ≤ acousticVolFactor eos φ p)
    (hLa : |frameDerivL (L 1) (acousticInvMetricA eos φ) p| ≤ CL * ε)
    (hLb : |frameDerivL (L 1) (acousticInvMetricB eos φ) p| ≤ CL * ε)
    (hLV : |frameDerivL (L 1) (acousticVolFactor eos φ) p| ≤ CL * ε)
    (hLΦ₁ : |frameDerivL (L 1) (partialY φ) p| ≤ CL * ε)
    (hLΦ₂ : |frameDerivL (L 1) (partialX φ) p| ≤ CL * ε)
    (hLBa : |frameDerivLBarCheck μ (L 1) X1 (acousticInvMetricA eos φ) p| ≤ CB * δ)
    (hLBb : |frameDerivLBarCheck μ (L 1) X1 (acousticInvMetricB eos φ) p| ≤ CB * δ)
    (hLBV : |frameDerivLBarCheck μ (L 1) X1 (acousticVolFactor eos φ) p| ≤ CB * δ)
    (hLBΦ₁ : |frameDerivLBarCheck μ (L 1) X1 (partialY φ) p| ≤ CB * δ)
    (hLBΦ₂ : |frameDerivLBarCheck μ (L 1) X1 (partialX φ) p| ≤ CB * δ) :
    |waveNonlinearity1 eos φ p| ≤
        (CB * δ / (2 * cX)) *
            (|frameDerivL (L 1) (acousticInvMetricA eos φ) p| +
              |frameDerivL (L 1) (partialY φ) p| +
              |frameDerivL (L 1) (acousticInvMetricB eos φ) p| +
              |frameDerivL (L 1) (partialX φ) p|) +
          (CB * δ / (2 * cV * cμ)) *
            (|frameDerivL (L 1) (acousticVolFactor eos φ) p| +
              |frameDerivL (L 1) (partialY φ) p|) ∧
      |waveNonlinearity1 eos φ p| ≤ (2 / cX + 1 / (cV * cμ)) * (CL * CB * ε * δ) := by
  have hXne : X1 ≠ 0 := abs_pos.mp (hcX.trans_le hX)
  have hμne : μ ≠ 0 := abs_pos.mp (hcμ.trans_le hμ)
  have hXRawne :
      radialXRaw
        (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
        L 1 ≠ 0 := by
    intro h0
    apply hXne
    rw [hX1, h0, mul_zero]
  have hpush :
      invDynamicalJacobian (L 1) X1 *
          acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p) *
          (invDynamicalJacobian (L 1) X1).transpose =
        dynInvMetric μ := by
    rw [hX1]
    exact invDynamicalJacobian_pushforward_acousticInvMetric hc h1 hsup hL0 hnull hμne hXRawne
  have hxy : partialX (partialY φ) p = partialY (partialX φ) p := by
    rw [← partialXY_def, ← partialYX_def]
    exact (partialYX_eq_partialXY hφ).symm
  have hbrA := nullBracket_bootstrap_bound hcX hX
    (frameDeriv_partialY_eq hXne (acousticInvMetricA eos φ) p)
    (frameDeriv_partialX_eq hXne (acousticInvMetricA eos φ) p)
    (frameDeriv_partialY_eq hXne (partialY φ) p)
    (frameDeriv_partialX_eq hXne (partialY φ) p)
    hLa hLΦ₁ hLBa hLBΦ₁
  have hbrB := nullBracket_bootstrap_bound hcX hX
    (frameDeriv_partialY_eq hXne (acousticInvMetricB eos φ) p)
    (frameDeriv_partialX_eq hXne (acousticInvMetricB eos φ) p)
    (frameDeriv_partialY_eq hXne (partialX φ) p)
    (frameDeriv_partialX_eq hXne (partialX φ) p)
    hLb hLΦ₂ hLBb hLBΦ₂
  have hvol := acoustic_grad_contract_bootstrap_bound hpush hXne hcμ hμ hcV hV
    hLV hLΦ₁ hLBV hLBΦ₁
  set a := acousticInvMetricA eos φ
  set b := acousticInvMetricB eos φ
  set V := acousticVolFactor eos φ
  set gInv :=
    acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p)
  have hrew :
      waveNonlinearity1 eos φ p =
        -(partialY a p * partialX (partialY φ) p - partialX a p * partialY (partialY φ) p) +
          (partialY b p * partialX (partialX φ) p - partialX b p * partialY (partialX φ) p) +
          (1 / V p) *
            (partialY V p *
                (gInv 0 0 * partialY (partialY φ) p + gInv 0 1 * partialX (partialY φ) p) +
              partialX V p *
                (gInv 1 0 * partialY (partialY φ) p + gInv 1 1 * partialX (partialY φ) p)) := by
    rw [waveNonlinearity1_def]
    change partialX a p * partialY (partialY φ) p - partialY a p * partialX (partialY φ) p +
        partialY b p * partialX (partialX φ) p - partialX b p * partialX (partialY φ) p + _ = _
    rw [hxy]; ring
  have hsplit :
      |waveNonlinearity1 eos φ p| ≤
        |partialY a p * partialX (partialY φ) p - partialX a p * partialY (partialY φ) p| +
          |partialY b p * partialX (partialX φ) p - partialX b p * partialY (partialX φ) p| +
          |(1 / V p) *
            (partialY V p *
                (gInv 0 0 * partialY (partialY φ) p + gInv 0 1 * partialX (partialY φ) p) +
              partialX V p *
                (gInv 1 0 * partialY (partialY φ) p + gInv 1 1 * partialX (partialY φ) p))| := by
    rw [hrew]
    set t1 := partialY a p * partialX (partialY φ) p - partialX a p * partialY (partialY φ) p
    set t2 := partialY b p * partialX (partialX φ) p - partialX b p * partialY (partialX φ) p
    set t3 := (1 / V p) *
      (partialY V p *
          (gInv 0 0 * partialY (partialY φ) p + gInv 0 1 * partialX (partialY φ) p) +
        partialX V p *
          (gInv 1 0 * partialY (partialY φ) p + gInv 1 1 * partialX (partialY φ) p))
    calc |-t1 + t2 + t3| ≤ |-t1 + t2| + |t3| := abs_add_le _ _
      _ ≤ |-t1| + |t2| + |t3| := by gcongr; exact abs_add_le _ _
      _ = |t1| + |t2| + |t3| := by rw [abs_neg]
  refine ⟨?_, ?_⟩
  · calc |waveNonlinearity1 eos φ p|
        ≤ (CB * δ / (2 * cX)) * (|frameDerivL (L 1) a p| + |frameDerivL (L 1) (partialY φ) p|) +
            (CB * δ / (2 * cX)) * (|frameDerivL (L 1) b p| + |frameDerivL (L 1) (partialX φ) p|) +
            (CB * δ / (2 * cV * cμ)) *
              (|frameDerivL (L 1) V p| + |frameDerivL (L 1) (partialY φ) p|) :=
          hsplit.trans (add_le_add (add_le_add hbrA.1 hbrB.1) hvol.1)
      _ = (CB * δ / (2 * cX)) *
              (|frameDerivL (L 1) a p| + |frameDerivL (L 1) (partialY φ) p| +
                |frameDerivL (L 1) b p| + |frameDerivL (L 1) (partialX φ) p|) +
            (CB * δ / (2 * cV * cμ)) *
              (|frameDerivL (L 1) V p| + |frameDerivL (L 1) (partialY φ) p|) := by ring
  · calc |waveNonlinearity1 eos φ p|
        ≤ CL * CB * ε * δ / cX + CL * CB * ε * δ / cX + (1 / (cV * cμ)) * (CL * CB * ε * δ) :=
          hsplit.trans (add_le_add (add_le_add hbrA.2 hbrB.2) hvol.2)
      _ = (2 / cX + 1 / (cV * cμ)) * (CL * CB * ε * δ) := by ring

/-- **Sharp repaired near-infinity bootstrap bound for `waveNonlinearity2`** (repaired
`\eqref{boot:non4}`, `supersonic.tex` line 665): specializing `waveNonlinearity2_bootstrap_bound`
to the near-infinity regime $\delta = \epsilon$ (`\eqref{boot5}`–`\eqref{boot7}`) under explicit
uniform bootstrap lower-bound constants `0 < cX ≤ |X1|` (`supersonic.tex` line 674, repaired
`\eqref{boot:lx}`), `0 < cμ ≤ |μ|` (`supersonic.tex` line 750, `\eqref{est:muboot}`), and
`0 < cV ≤ acousticVolFactor eos φ p` (volume density lower bound $\sqrt{-\det g} \ge c_V > 0$)
yields the sharp $O(\epsilon (|La| + |LV| + |L\Phi_2|))$ and $O(\epsilon^2)$ bounds matching the
true $\Theta(\epsilon^2)$ scaling around $K \ne 0$ (rather than the false
$O(\epsilon^2 |L\Psi_i|) = O(\epsilon^3)$ printed in line 665; see `README.md`). -/
theorem waveNonlinearity2_near_infinity_repaired_bound
    {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {μ X1 : ℝ} {L : Fin 2 → ℝ}
    {CL CB ε cX cμ cV : ℝ}
    (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0)
    (h1 : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0)
    (hsup : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 - partialX φ p ^ 2 ≠ 0)
    (hL0 : L 0 = 1)
    (hnull : lorentzInner
      (acousticMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
      L L = 0)
    (hX1 : X1 = μ * radialXRaw
      (acousticInvMetric (eos.soundSpeed (potentialSpeed φ p)) (partialY φ p) (partialX φ p))
      L 1)
    (hcX : 0 < cX) (hX : cX ≤ |X1|)
    (hcμ : 0 < cμ) (hμ : cμ ≤ |μ|)
    (hcV : 0 < cV) (hV : cV ≤ acousticVolFactor eos φ p)
    (hLa : |frameDerivL (L 1) (acousticInvMetricA eos φ) p| ≤ CL * ε)
    (hLV : |frameDerivL (L 1) (acousticVolFactor eos φ) p| ≤ CL * ε)
    (hLΦ₂ : |frameDerivL (L 1) (partialX φ) p| ≤ CL * ε)
    (hLBa : |frameDerivLBarCheck μ (L 1) X1 (acousticInvMetricA eos φ) p| ≤ CB * ε)
    (hLBV : |frameDerivLBarCheck μ (L 1) X1 (acousticVolFactor eos φ) p| ≤ CB * ε)
    (hLBΦ₂ : |frameDerivLBarCheck μ (L 1) X1 (partialX φ) p| ≤ CB * ε) :
    |waveNonlinearity2 eos φ p| ≤
        (CB * ε / (2 * cX)) *
            (|frameDerivL (L 1) (acousticInvMetricA eos φ) p| +
              |frameDerivL (L 1) (partialX φ) p|) +
          (CB * ε / (2 * cV * cμ)) *
            (|frameDerivL (L 1) (acousticVolFactor eos φ) p| +
              |frameDerivL (L 1) (partialX φ) p|) ∧
      |waveNonlinearity2 eos φ p| ≤ (1 / cX + 1 / (cV * cμ)) * (CL * CB * ε ^ 2) := by
  have h := waveNonlinearity2_bootstrap_bound hc h1 hsup hL0 hnull hX1 hcX hX hcμ hμ hcV hV
    hLa hLV hLΦ₂ hLBa hLBV hLBΦ₂
  refine ⟨h.1, ?_⟩
  simpa only [show CL * CB * ε ^ 2 = CL * CB * ε * ε by ring] using h.2

end WiredBootstrapBounds

end Papers.arxiv_2312_17408
