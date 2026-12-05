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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_17192.CounterexamplesStarMono
public import Papers.arxiv_2303_17192.Defs
public import Papers.arxiv_2303_17192.GoldenRatioSplitting
public import Papers.arxiv_2303_17192.NesterovAEG
public import Papers.arxiv_2303_17192.PastExtraAnchored
public import Papers.arxiv_2303_17192.ReflectedSplitting

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for Sections 6, 7, and 8 (`arXiv:2303.17192v1`)

Machine-checked counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)` documenting the formalization
notes (see `README.md`, `## Formalization Notes`) for Sections 6–8 of Quoc Tran-Dinh's survey
(`arXiv:2303.17192v1`):

## Main declarations

- `Papers.arxiv_2303_17192.counterexample_rfbsNI_k0_fails`:
  Section 6.1 Theorem 6.1 $k = 0$ initialization mismatch and $\kappa$ expression.
- `Papers.arxiv_2303_17192.counterexample_grNI_k0_fails`:
  Section 6.2 Theorem 6.2 $k = 0$ failure under $y^{-1} = x^0$.
- `Papers.arxiv_2303_17192.counterexample_grNI_missing_scaling_M`:
  Section 6.2 Theorem 6.2 missing scaling factor $M = C_0 / \omega$ in
  `\eqref{eq:GR4NI_convergence1}`.
- `Papers.arxiv_2303_17192.counterexample_grPlusNI_negative_C0_hat`:
  Section 6.2 Theorem 6.2 negative $\hat{C}_0$ from omitted $\omega^2$ and index mismatch in
  `\eqref{eq:GR4NI_convergence2}`.
- `Papers.arxiv_2303_17192.counterexample_peag2_stepsize_formula`:
  Section 7.3 Theorem 7.3 stepsize formula $\eta = \sqrt{2 / (17 L)}$ omitting $L$ outside the
  root.
- `Papers.arxiv_2303_17192.counterexample_peag2_spurious_one_third`:
  Section 7.3 Theorem 7.3 extra $1/3$ factor in `\eqref{eq:PEAG4NI_convergence1}`.
- `Papers.arxiv_2303_17192.counterexample_aeg_k0_fails`:
  Section 8.1 Theorem 8.1 $k = 0$ failure from $w^{-1} = 0 \notin \Phi(z^0)$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section Section6Counterexamples

/-- Counterexample for Section 6.1, Theorem 6.1 (`\label{th:RFBS_convergence}`; see `README.md`,
`## Formalization Notes`):
under the initialization $x^{-1} = x^0$ on $\mathbb{R}$ with $F = 0$, $T(x) = \{100 x\}$, $L = 1$,
and $\eta = 1/5 < (\sqrt{2} - 1)/L$, the $k = 0$ backward inclusion $x^0 \in J_{\eta T}(x^{-1} -
\eta F(y^{-1}))$ fails whenever $0 \notin F(x^0) + T(x^0)$, violating the $k = 0$ term of
`\eqref{eq:RFBS4NI_convergence1}` and the $k = 0$ case of `\eqref{eq:RFBS4NI_convergence2}` at
$x^0 = 1$, while $\kappa_{\text{paper}} = 2L^2\eta^2/(1 - L^2\eta^2) <
2L^2\eta^2/(1 - 2L^2\eta^2)$. -/
theorem counterexample_rfbsNI_k0_fails :
    let F : ℝ → ℝ := 0
    let T := MonotoneOperator.ofFun (fun x : ℝ ↦ (100 : ℝ) * x)
    let L : ℝ := 1
    let η : ℝ := 1 / 5
    let x : ℕ → ℝ := fun k ↦ (1 / 21 : ℝ) ^ k
    let y : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 2 * x k - x (k - 1)
    let ξ : ℕ → ℝ := fun k ↦ 100 * x k
    let C₀ := (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2 * (1 - (1 + Real.sqrt 2) * L * η))
    let κPaper := 2 * L ^ 2 * η ^ 2 / (1 - L ^ 2 * η ^ 2)
    let κTrue := 2 * L ^ 2 * η ^ 2 / (1 - 2 * L ^ 2 * η ^ 2)
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsSetMonotone (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 < η ∧ L * η < Real.sqrt 2 - 1 ∧
    IsRFBS2Step F T η (x 0) (x 0) (y 0) (x 1) (ξ 1) ∧
    (∀ k, IsRFBS2Step F T η (x k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2))) ∧
    ¬ IsRFBS2Step F T η (x 0) (x 0) (x 0) (x 0) (ξ 0) ∧
    C₀ * ‖x 0 - 0‖ ^ 2 / ((0 : ℝ) + 1) < ‖F (x 0) + ξ 0‖ ^ 2 ∧
    κPaper < κTrue := by
  intro F T L η x y ξ C₀ κPaper κTrue
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_gt : 7 / 5 < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hT_max : MonotoneOperator.IsMaximalMonotone T := by
    have h := smulIdOp_isMaximalMonotone (H := ℝ) (c := 100) (by norm_num)
    simpa [T, smul_eq_mul] using h
  have hstep : ∀ k, IsRFBS2Step F T η (x k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2)) := by
    intro k
    refine ⟨rfl, ?_, ?_⟩
    · simp [y, smul_eq_mul]
    · simp only [x, ξ, F, Pi.zero_apply, zero_add, smul_eq_mul, η, pow_succ']
      ring
  have hC₀_lt : C₀ * ‖x 0 - 0‖ ^ 2 / ((0 : ℝ) + 1) < 10000 := by
    have hden_gt : 0 < 3 * η ^ 2 * (1 - (1 + Real.sqrt 2) * L * η) := by
      have : 0 < 1 - (1 + Real.sqrt 2) * L * η := by simp only [L, η]; linarith
      positivity
    have hC₀_bd : C₀ < 100 := by
      rw [show C₀ = (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2 * (1 - (1 + Real.sqrt 2) * L * η))
        from rfl, div_lt_iff₀ hden_gt]
      simp only [L, η]
      nlinarith
    have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 := by simp [x]
    rw [hx0_sq, mul_one, zero_add, div_one]
    linarith
  refine ⟨hT_max, ?_, fun u v ↦ by simp only [F, Pi.zero_apply, sub_zero, norm_zero]; positivity,
    ?_, by norm_num [η], by simp only [L, η]; linarith,
    ⟨rfl, by norm_num [y, x], by norm_num [x, ξ, F, η]⟩, hstep, ?_, ?_,
    by norm_num [κPaper, κTrue, L, η]⟩
  · intro u v s t hs ht
    rw [mem_compositeOp_iff] at hs ht
    rcases hs with ⟨ξ₁, hξ₁, rfl⟩
    rcases ht with ⟨ξ₂, hξ₂, rfl⟩
    have e1 : ξ₁ = 100 * u := MonotoneOperator.mem_ofFun_iff.mp hξ₁
    have e2 : ξ₂ = 100 * v := MonotoneOperator.mem_ofFun_iff.mp hξ₂
    subst e1; subst e2
    simp only [F, Pi.zero_apply, zero_add, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u - v)]
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · rintro ⟨_, _, hx0⟩
    norm_num [x, ξ, F, η] at hx0
  · have hres0 : ‖F (x 0) + ξ 0‖ ^ 2 = 10000 := by norm_num [x, ξ, F]
    rw [hres0]; exact hC₀_lt

/-- Counterexample for Section 6.2, Theorem 6.2 (`\label{th:GR4NI_convergence}`; see `README.md`,
`## Formalization Notes`):
with $y^{-1} = x^0 = 1$ on $\mathbb{R}$, $F = 0$, $T(x) = \{100 x\}$, $L = 1$, $\omega = 3/2$,
and $\eta = 1/2$, the $k = 0$ inclusion $0 \in F(x^0) + T(x^0)$ is false and
$\|F(x^0) + \xi^0\|^2 = 10000 > 25.2 = C_0 \|x^0 - x^\star\|^2$. -/
theorem counterexample_grNI_k0_fails :
    let F : ℝ → ℝ := 0
    let T := MonotoneOperator.ofFun (fun x : ℝ ↦ (100 : ℝ) * x)
    let L : ℝ := 1
    let ω : ℝ := 3 / 2
    let η : ℝ := 1 / 2
    let C₀ :=
      ((ω ^ 2 - 2 * L ^ 2 * η ^ 2) * ω ^ 2) / ((ω ^ 2 - 4 * L ^ 2 * η ^ 2) * η ^ 2 * (ω - 1))
    let xy : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (1 / 51, 1) (fun _ p ↦
      let yNext := ((ω - 1) / ω) * p.1 + (1 / ω) * p.2
      (yNext / 51, yNext)) k
    let x : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | m + 1 => (xy m).1
    let y : ℕ → ℝ := fun k ↦ (xy k).2
    let ξ : ℕ → ℝ := fun k ↦ 100 * x k
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsLipschitzOp L F ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    1 < ω ∧ ω ≤ (1 + Real.sqrt 5) / 2 ∧
    0 < η ∧ η < ω / (2 * L) ∧
    IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) (ξ 1) ∧
    (∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2))) ∧
    ¬ (∃ ξ₀ ∈ T (x 0), x 0 = x 0 - η * (F (x 0) + ξ₀)) ∧
    C₀ * ‖x 0 - 0‖ ^ 2 / ((0 : ℝ) + 1) < ‖F (x 0) + ξ 0‖ ^ 2 := by
  intro F T L ω η C₀ xy x y ξ
  have hs5 : 3 / 2 ≤ (1 + Real.sqrt 5) / 2 := by
    have : (2 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hT_max : MonotoneOperator.IsMaximalMonotone T := by
    simpa [T, smul_eq_mul] using smulIdOp_isMaximalMonotone (H := ℝ) (c := 100) (by norm_num)
  have hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T := by
    simpa [T, smul_eq_mul] using smulIdOp_isKCyclicallyMonotone (H := ℝ) (c := 100) (by norm_num)
  have hstep : ∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2)) := by
    intro k
    refine ⟨rfl, rfl, ?_⟩
    have hxy : x (k + 2) = y (k + 1) / 51 := rfl
    simp only [ξ, F, Pi.zero_apply, zero_add, smul_eq_mul]
    rw [hxy]
    norm_num [η]
    ring
  refine ⟨hT_max, hT_cyc,
    fun u v ↦ by simp only [F, Pi.zero_apply, sub_zero, norm_zero]; positivity,
    ?_, by norm_num [ω], hs5, by norm_num [η], by norm_num [ω, η, L], ?_, hstep, ?_, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · refine ⟨rfl, ?_, ?_⟩ <;> norm_num [x, y, ξ, xy, F, ω, η]
  · rintro ⟨ξ₀, hξ₀, heq⟩
    have : ξ₀ = 100 := by simpa [T, x] using hξ₀
    subst this; norm_num [x, F, η] at heq
  · norm_num [C₀, L, ω, η, x, ξ, F]

/-- Counterexample for Section 6.2, Theorem 6.2 (`\label{th:GR4NI_convergence}`, eq.
`\label{eq:GR4NI_convergence1}`; see `README.md`, `## Formalization Notes`):
the middle inequality in `\eqref{eq:GR4NI_convergence1}` dropped the scaling factor
$M = C_0 / \omega$: on `EuclideanSpace ℝ (Fin 2)` with $F = R_{\pi/2}$ ($L = 1$), $T = 0$,
$\omega = 3/2$, $\eta = 1/10$, and $x^0 = y^{-1} = (1, 0)$, the LHS $\|F(x^l)\|^2$ exceeds the
unscaled middle term at $l = 1$ ($1.01 > 421/60000$). -/
theorem counterexample_grNI_missing_scaling_M :
    let F := rotMat2 0 1
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 1
    let ω : ℝ := 3 / 2
    let η : ℝ := 1 / 10
    let φ := (ω ^ 2 - 4 * L ^ 2 * η ^ 2) / (2 * ω)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xy : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Nat.rec (x₀ - η • F x₀, x₀) (fun _ p ↦
        let yNext := ((ω - 1) / ω) • p.1 + (1 / ω) • p.2
        (yNext - η • F p.1, yNext)) k
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ match k with | 0 => x₀ | m + 1 => (xy m).1
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (xy k).2
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMonotoneOperator F ∧
    IsLipschitzOp L F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    1 < ω ∧ ω ≤ (1 + Real.sqrt 5) / 2 ∧
    0 < η ∧ η < ω / (2 * L) ∧
    IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) 0 ∧
    (∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) 0) ∧
    (ω - 1) * (ω * ‖x 1 - y 1‖ ^ 2 + φ * ‖x 1 - x 0‖ ^ 2) < ‖F (x 1) + 0‖ ^ 2 := by
  intro F T L ω η φ x₀ xy x y
  have hs5 : 3 / 2 ≤ (1 + Real.sqrt 5) / 2 := by
    have : (2 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hx1_eq : x 1 = WithLp.toLp 2 ![1, -1 / 10] := by
    ext i; fin_cases i <;>
      norm_num [x, xy, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hy1_eq : y 1 = WithLp.toLp 2 ![1, -1 / 30] := by
    have hy1' : y 1 = ((ω - 1) / ω) • x 1 + (1 / ω) • y 0 := rfl
    have hy0' : y 0 = x₀ := rfl
    rw [hy1', hx1_eq, hy0']
    ext i; fin_cases i <;> norm_num [x₀, ω]
  have hx1_y1 : ‖x 1 - y 1‖ ^ 2 = 1 / 225 := by
    rw [norm_sq_e2]; norm_num [hx1_eq, hy1_eq]
  have hx1_x0 : ‖x 1 - x 0‖ ^ 2 = 1 / 100 := by
    rw [norm_sq_e2]; norm_num [hx1_eq, x, x₀]
  have hFx1 : ‖F (x 1) + 0‖ ^ 2 = 101 / 100 := by
    rw [add_zero, rotMat2_norm_sq, zero_pow two_ne_zero, zero_add, one_pow, one_mul, norm_sq_e2,
      hx1_eq]
    norm_num
  have hstep0 : IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) 0 := by
    refine ⟨rfl, ?_, by simp only [add_zero]; rfl⟩
    ext i; fin_cases i <;> norm_num [y, xy, x, x₀, ω]
  have hstep : ∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) 0 :=
    fun k ↦ ⟨rfl, rfl, by simp only [add_zero]; rfl⟩
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone,
    rotMat2_monotone_nonneg le_rfl, rotMat2_lipschitz_nonneg zero_le_one (by norm_num),
    ?_, by norm_num [ω], hs5, by norm_num [η], by norm_num [ω, η, L], hstep0, hstep, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · rw [hx1_y1, hx1_x0, hFx1]
    norm_num [φ, ω, η, L]

/-- Counterexample for Section 6.2, Theorem 6.2 (`\label{th:GR4NI_convergence}`, eq.
`\label{eq:GR4NI_convergence2}`; see `README.md`, `## Formalization Notes`):
the GR+ constant $\hat{C}_0$ omitted the factor $\omega^2$ multiplying $\psi^2$ in the numerator.
For $F = R_{\pi/2}$ ($L = 1$), $T = 0$, $\omega = 5/2 \in (\frac{1+\sqrt{5}}{2}, 1 + \sqrt{3})$,
and $\eta = 1/10 < \psi/(2L) = 3/20$, the printed constant is negative ($\hat{C}_0 < 0$), and at
$l = 2$, $y^1 \neq x^1$ shows the printed norm $\|x^l - y^{l-1}\|^2$ differs from
$\|x^l - x^{l-1}\|^2$ (`101/10000 ≠ 37/10000`). -/
theorem counterexample_grPlusNI_negative_C0_hat :
    let F := rotMat2 0 1
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 1
    let ω : ℝ := 5 / 2
    let η : ℝ := 1 / 10
    let ψ := (2 * ω + 2 - ω ^ 2) / ω
    let C₀HatPaper := (ψ ^ 2 - 2 * L ^ 2 * η ^ 2 * (2 * ω ^ 2 - ψ ^ 2)) * ω /
      ((ω - 1) * (ψ ^ 2 - 4 * L ^ 2 * η ^ 2) * η ^ 2 * ψ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xy : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Nat.rec (x₀ - η • F x₀, x₀) (fun _ p ↦
        let yNext := ((ω - 1) / ω) • p.1 + (1 / ω) • p.2
        (yNext - η • F p.1, yNext)) k
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ match k with | 0 => x₀ | m + 1 => (xy m).1
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (xy k).2
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMonotoneOperator F ∧
    IsLipschitzOp L F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    (1 + Real.sqrt 5) / 2 < ω ∧ ω < 1 + Real.sqrt 3 ∧
    0 < η ∧ η < ψ / (2 * L) ∧
    IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) 0 ∧
    (∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) 0) ∧
    C₀HatPaper < 0 ∧
    C₀HatPaper * ‖x 0 - 0‖ ^ 2 / ((0 : ℝ) + 1) < ‖F (x 0) + 0‖ ^ 2 ∧
    y 1 ≠ x 1 ∧
    ‖x 2 - y 1‖ ^ 2 ≠ ‖x 2 - x 1‖ ^ 2 := by
  intro F T L ω η ψ C₀HatPaper x₀ xy x y
  have hs5 : Real.sqrt 5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3 : 3 / 2 < Real.sqrt 3 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 := by rw [sub_zero, norm_sq_e2]; norm_num [x, x₀]
  have hFx0_sq : ‖F (x 0) + 0‖ ^ 2 = 1 := by
    rw [add_zero, rotMat2_norm_sq, zero_pow two_ne_zero, zero_add, one_pow, one_mul, norm_sq_e2]
    norm_num [x, x₀]
  have hx1_eq : x 1 = WithLp.toLp 2 ![1, -1 / 10] := by
    ext i; fin_cases i <;>
      norm_num [x, xy, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hy1_eq : y 1 = WithLp.toLp 2 ![1, -3 / 50] := by
    have hy1' : y 1 = ((ω - 1) / ω) • x 1 + (1 / ω) • y 0 := rfl
    have hy0' : y 0 = x₀ := rfl
    rw [hy1', hx1_eq, hy0']
    ext i; fin_cases i <;> norm_num [x₀, ω]
  have hx2_eq : x 2 = WithLp.toLp 2 ![99 / 100, -4 / 25] := by
    have hx2' : x 2 = y 1 - η • F (x 1) := rfl
    ext i; fin_cases i <;>
      norm_num [hx2', hy1_eq, hx1_eq, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hstep0 : IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) 0 := by
    refine ⟨rfl, ?_, by simp only [add_zero]; rfl⟩
    ext i; fin_cases i <;> norm_num [y, xy, x, x₀, ω]
  have hstep : ∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) 0 :=
    fun k ↦ ⟨rfl, rfl, by simp only [add_zero]; rfl⟩
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone,
    rotMat2_monotone_nonneg le_rfl, rotMat2_lipschitz_nonneg zero_le_one (by norm_num), ?_,
    by simp only [ω]; linarith, by simp only [ω]; linarith, by norm_num [η],
    by norm_num [ψ, ω, η, L], hstep0, hstep, by norm_num [C₀HatPaper, ψ, ω, L, η], ?_, ?_, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · rw [hx0_sq, hFx0_sq]; norm_num [C₀HatPaper, ψ, ω, L, η]
  · intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    rw [hy1_eq, hx1_eq] at h1; norm_num at h1
  · rw [norm_sq_e2, norm_sq_e2, hx2_eq, hy1_eq, hx1_eq]; norm_num

end Section6Counterexamples

section Section7And8Counterexamples

/-- Counterexample for Section 7.3, Theorem 7.3 (`\label{th:cPEAG_convergence}`; see `README.md`,
`## Formalization Notes`):
with the printed stepsize $\eta = \sqrt{2/(17 L)}$ (omitting $L$ outside the square root) on
`EuclideanSpace ℝ (Fin 2)` with $F = 100 R_{\pi/2}$ ($L = 100$), $T = 0$, $\rho = 0$, and
$x^0 = (1, 0)$, the full PEAG2 sequence satisfies every hypothesis of Theorem 7.3, yet
`\eqref{eq:PEAG4NI_convergence1}` (and even its $1/3$-repaired RHS) is violated at $k = 1$
($102890000/289 \approx 356020.8 > 5850$). -/
theorem counterexample_peag2_stepsize_formula :
    let F := rotMat2 0 100
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 100
    let ρ : ℝ := 0
    let ηPaper := Real.sqrt (2 / (17 * L))
    let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ηHat : ℕ → ℝ := fun k ↦ (1 - τ k) * ηPaper
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let state : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Nat.rec (x₀, x₀) (fun m p ↦
        let y := p.1 + τ m • (x₀ - p.1) - ηHat m • F p.2
        let xNext := p.1 + τ m • (x₀ - p.1) - ηPaper • F y
        (xNext, y)) k
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).1
    let yPrev : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2
    let y : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ x k + τ k • (x₀ - x k) - ηHat k • F (yPrev k)
    IsCoHypomonotone ρ F ∧
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    2 * Real.sqrt 34 * L * ρ < 1 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    yPrev 0 = x 0 ∧ (∀ k, yPrev (k + 1) = y k) ∧
    (∀ k, IsPEAG2Step F T (τ k) ηPaper (ηHat k)
      (4 * ρ * (1 - τ k) / (1 + τ k)) (x 0) (yPrev k) (x k) (y k) (x (k + 1)) 0 0) ∧
    1 / ((1 : ℝ) + 1) ^ 2 *
      (4 / (ηPaper - 4 * ρ) ^ 2 * ‖x 0 - 0‖ ^ 2 +
        2 * (3 * ηPaper - 2 * ρ) / (3 * (ηPaper - 4 * ρ)) * ‖F (x 0) + 0‖ ^ 2) <
      ‖F (x 1) + 0‖ ^ 2 := by
  intro F T L ρ ηPaper τ ηHat x₀ state x yPrev y
  have hηsq : ηPaper ^ 2 = 1 / 850 := by
    simp only [ηPaper, L]
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have hη_pos : 0 < ηPaper := Real.sqrt_pos.mpr (by norm_num [L])
  have hx0_eq : x 0 = x₀ := rfl
  have hyPrev0 : yPrev 0 = x 0 := rfl
  have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 := by rw [hx0_eq, sub_zero, norm_sq_e2]; norm_num [x₀]
  have hFx0_sq : ‖F (x 0) + 0‖ ^ 2 = 10000 := by
    rw [hx0_eq, add_zero, rotMat2_norm_sq, norm_sq_e2]; norm_num [x₀]
  have hy0_eq : y 0 = x₀ - (1 / 2 * ηPaper) • F x₀ := by
    dsimp only [y]; rw [hyPrev0, hx0_eq]; simp only [τ, ηHat]; norm_num
  have hx1_eq : x 1 = x₀ - ηPaper • F (y 0) := by
    have h1 : x 1 = x 0 + τ 0 • (x₀ - x 0) - ηPaper • F (y 0) := rfl
    rw [h1, hx0_eq, sub_self, smul_zero, add_zero]
  have hx1_0 : (x 1).ofLp 0 = -83 / 17 := by
    have h1 : (x 1).ofLp 0 = 1 - 5000 * ηPaper ^ 2 := by
      simp only [hx1_eq, hy0_eq, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, PiLp.sub_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, add_zero,
        zero_mul, zero_sub]
      norm_num; ring
    rw [h1, hηsq]; norm_num
  have hx1_1 : (x 1).ofLp 1 = -(100 * ηPaper) := by
    simp only [hx1_eq, hy0_eq, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, PiLp.sub_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, add_zero,
      zero_mul]
    norm_num; ring
  have hFx1_sq : ‖F (x 1) + 0‖ ^ 2 = 102890000 / 289 := by
    rw [add_zero, rotMat2_norm_sq, zero_pow two_ne_zero, zero_add,
      show (100 : ℝ) ^ 2 = 10000 by norm_num, norm_sq_e2, hx1_0, hx1_1, neg_sq, mul_pow, hηsq]
    norm_num
  have hF_chm : IsCoHypomonotone ρ F := fun u v ↦ by
    dsimp only [ρ]
    rw [rotMat2_sub, rotMat2_inner, zero_mul]
    norm_num
  have hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T) := fun u v s t hs ht ↦ by
    rw [mem_compositeOp_iff] at hs ht
    rcases hs with ⟨ξ₁, hξ₁, rfl⟩
    rcases ht with ⟨ξ₂, hξ₂, rfl⟩
    have e1 : ξ₁ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ₁
    have e2 : ξ₂ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ₂
    rw [e1, e2, add_zero, add_zero, neg_mul]
    exact hF_chm u v
  have hstep : ∀ k, IsPEAG2Step F T (τ k) ηPaper (ηHat k)
      (4 * ρ * (1 - τ k) / (1 + τ k)) (x 0) (yPrev k) (x k) (y k) (x (k + 1)) 0 0 := by
    intro k
    refine ⟨rfl, ?_, ?_⟩
    · simp only [ρ, mul_zero, zero_mul, zero_div, sub_zero, add_zero, hx0_eq]; rfl
    · simp only [ρ, mul_zero, zero_mul, zero_div, add_zero, zero_smul, hx0_eq]; rfl
  refine ⟨hF_chm, hΦ_chm, rotMat2_lipschitz_nonneg (by norm_num [L]) (by norm_num [L]),
    by norm_num [ρ], ?_, rfl, fun _ ↦ rfl, hstep, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · rw [hx0_sq, hFx0_sq, hFx1_sq]
    have h1 : 1 / ((1 : ℝ) + 1) ^ 2 *
        (4 / (ηPaper - 4 * ρ) ^ 2 * 1 +
          2 * (3 * ηPaper - 2 * ρ) / (3 * (ηPaper - 4 * ρ)) * 10000) = 5850 := by
      simp only [ρ, sub_zero, mul_zero]
      rw [hηsq]
      have hne : ηPaper ≠ 0 := hη_pos.ne'
      field_simp [hne]
      norm_num
    rw [h1]; norm_num

/-- Counterexample for Section 7.3, Theorem 7.3 (`\label{th:cPEAG_convergence}`, eq.
`\label{eq:PEAG4NI_convergence1}`; see `README.md`, `## Formalization Notes`):
even with the correct stepsize $\eta = \sqrt{2} / (\sqrt{17} L)$, the spurious factor $1/3$
in `\eqref{eq:PEAG4NI_convergence1}` makes the bound fail at $k = 0$ on $\mathbb{R}$ with
$F = 0$, $T(x) = \{100 x\}$, $L = 1$, $\rho = 0$, and $x^0 = 1$ ($20034/3 = 6678 < 10000$). -/
theorem counterexample_peag2_spurious_one_third :
    let F : ℝ → ℝ := 0
    let T := MonotoneOperator.ofFun (fun x : ℝ ↦ (100 : ℝ) * x)
    let L : ℝ := 1
    let ρ : ℝ := 0
    let η := Real.sqrt 2 / (Real.sqrt 17 * L)
    let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ηHat : ℕ → ℝ := fun k ↦ (1 - τ k) * η
    let x : ℕ → ℝ := fun k ↦
      Nat.rec (1 : ℝ) (fun m xCur ↦ (xCur + τ m * (1 - xCur)) / (1 + 100 * η)) k
    let y : ℕ → ℝ := fun k ↦ x k + τ k * (1 - x k) - ηHat k * (100 * x k)
    let ξ : ℕ → ℝ := fun k ↦ 100 * x k
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    2 * Real.sqrt 34 * L * ρ < 1 ∧
    (0 : ℝ) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    ξ 0 ∈ T (x 0) ∧
    IsPEAG2Step F T (τ 0) η (ηHat 0) 0 (x 0) (x 0) (x 0) (y 0) (x 1) (ξ 0) (ξ 1) ∧
    (∀ k, IsPEAG2Step F T (τ (k + 1)) η (ηHat (k + 1)) 0
      (x 0) (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 1)) (ξ (k + 2))) ∧
    1 / ((0 : ℝ) + 1) ^ 2 *
      (4 / (3 * (η - 4 * ρ) ^ 2) * ‖x 0 - 0‖ ^ 2 +
        2 * (3 * η - 2 * ρ) / (9 * (η - 4 * ρ)) * ‖F (x 0) + ξ 0‖ ^ 2) <
      ‖F (x 0) + ξ 0‖ ^ 2 := by
  intro F T L ρ η τ ηHat x y ξ
  have hη_pos : 0 < η := by positivity
  have hden_ne : 1 + 100 * η ≠ 0 := by positivity
  have hηsq : η ^ 2 = 2 / 17 := by
    simp only [η, L, mul_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  have hΦ_mono : IsSetCoHypomonotone ρ (compositeOp F T) := by
    intro u v s t hs ht
    rw [mem_compositeOp_iff] at hs ht
    rcases hs with ⟨ξ₁, hξ₁, rfl⟩
    rcases ht with ⟨ξ₂, hξ₂, rfl⟩
    have e1 : ξ₁ = 100 * u := MonotoneOperator.mem_ofFun_iff.mp hξ₁
    have e2 : ξ₂ = 100 * v := MonotoneOperator.mem_ofFun_iff.mp hξ₂
    subst e1; subst e2
    simp only [F, Pi.zero_apply, zero_add, ρ, zero_mul, neg_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u - v)]
  have hx0 : x 0 = 1 := rfl
  have hstep_gen : ∀ k yp, IsPEAG2Step F T (τ k) η (ηHat k) 0
      (x 0) yp (x k) (y k) (x (k + 1)) (ξ k) (ξ (k + 1)) := by
    intro k yp
    refine ⟨rfl, ?_, ?_⟩
    · rw [hx0]
      simp only [y, F, Pi.zero_apply, zero_add, sub_zero, smul_eq_mul, ξ]
    · have hsucc : x (k + 1) = (x k + τ k * (1 - x k)) / (1 + 100 * η) := rfl
      rw [hx0]
      simp only [F, Pi.zero_apply, zero_add, smul_eq_mul, ξ]
      rw [hsucc]
      field_simp [hden_ne]; ring
  refine ⟨hΦ_mono, fun u v ↦ by simp only [F, Pi.zero_apply, sub_zero, norm_zero]; positivity,
    by norm_num [ρ], by rw [mem_zeroSet_compositeOp_iff]; simp [F, T], rfl, hstep_gen 0 (x 0),
    fun k ↦ hstep_gen (k + 1) (y k), ?_⟩
  have hFx0 : ‖F (x 0) + ξ 0‖ ^ 2 = 10000 := by simp [F, ξ, hx0]; norm_num
  have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 := by simp [hx0]
  rw [hx0_sq, hFx0]
  have hsimp : 1 / ((0 : ℝ) + 1) ^ 2 *
      (4 / (3 * (η - 4 * ρ) ^ 2) * 1 + 2 * (3 * η - 2 * ρ) / (9 * (η - 4 * ρ)) * 10000) =
      20034 / 3 := by
    simp only [ρ, sub_zero, mul_zero]
    rw [hηsq]
    have hne : η ≠ 0 := hη_pos.ne'
    field_simp [hne]
    norm_num
  rw [hsimp]; norm_num

/-- Counterexample for Section 8.1, Theorem 8.1 (`\label{th:AEG4NI_convergence}`, eq.
`\label{eq:AEG4NI_convergence}`; see `README.md`, `## Formalization Notes`):
under the initialization $z^0 = y^0$ and $w^{-1} = 0$, the potential bound at $k = 0$ invokes
$\rho$-co-hypomonotonicity on $(x^0, w^0)$ and $(x^{-1}, w^{-1})$, which fails unless $z^0 \in
\mathrm{zer}(F + T)$. On `EuclideanSpace ℝ (Fin 2)` with $F = R_{\pi/2}$ ($L = 1$, $\rho = 0$),
$T = 0$, $\gamma = 1$, $\eta = 1$, and $y^0 = z^0 = (1, 0)$, the full infinite sequence satisfies
every assumption of Theorem 8.1, yet at $k = 0$ we obtain $x^0 = (1, -1)$ and
$\|F(x^0) + \xi^0\| = \sqrt{2} > 1 = 2 \|y^0 - x^\star\| / (\gamma (0 + 2))$. -/
theorem counterexample_aeg_k0_fails :
    let F := rotMat2 0 1
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 1
    let ρ : ℝ := 0
    let γ : ℝ := 1
    let η : ℝ := 1
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
    let ηHat : ℕ → ℝ := fun k ↦ (t k - 1) / t k * η
    let θ : ℕ → ℝ := fun k ↦ (t k - 1) / t (k + 1)
    let ν : ℕ → ℝ := fun k ↦ t k / t (k + 1)
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let step : ℕ →
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun k s ↦
        let wPrev := s.1; let y := s.2.1; let z := s.2.2
        let x := y - η • F y + ηHat k • wPrev
        let w := F x
        let zNext := x - γ • w
        let yNext := zNext + θ k • (zNext - z) + ν k • (y - zNext)
        (w, yNext, zNext)
    let state : ℕ →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Nat.rec (0, y₀, y₀) step k
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ (state k).2.1 - η • F ((state k).2.1) + ηHat k • (state k).1
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2.1
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2.2
    let wPrev : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).1
    IsSetCoHypomonotone ρ (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    L * (2 * ρ + γ) ≤ 1 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    z 0 = y 0 ∧ wPrev 0 = 0 ∧
    (∀ k, IsAEGStep F T η (ηHat k) γ (θ k) (ν k)
      (wPrev k) (y k) (z k) (x k) 0 (z (k + 1)) (y (k + 1))) ∧
    2 * ‖y 0 - 0‖ / (γ * ((0 : ℝ) + 2)) < ‖F (x 0) + 0‖ := by
  intro F T L ρ γ η t ηHat θ ν y₀ step state x y z wPrev
  have hΦ_chm : IsSetCoHypomonotone ρ (compositeOp F T) := by
    intro u v s t hs ht
    rw [mem_compositeOp_iff] at hs ht
    rcases hs with ⟨ξ₁, hξ₁, rfl⟩
    rcases ht with ⟨ξ₂, hξ₂, rfl⟩
    have e1 : ξ₁ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ₁
    have e2 : ξ₂ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ₂
    rw [e1, e2, add_zero, add_zero, rotMat2_sub, rotMat2_inner]
    norm_num [ρ]
  have hstep : ∀ k, IsAEGStep F T η (ηHat k) γ (θ k) (ν k)
      (wPrev k) (y k) (z k) (x k) 0 (z (k + 1)) (y (k + 1)) := fun k ↦
    ⟨rfl, by simp only [add_zero]; rfl, by simp only [add_zero]; rfl, rfl⟩
  refine ⟨hΦ_chm, rotMat2_lipschitz_nonneg zero_le_one (by norm_num), by norm_num [L, ρ, γ], ?_,
    rfl, rfl, hstep, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · have hy0_sq : ‖y 0 - 0‖ ^ 2 = 1 := by rw [sub_zero, norm_sq_e2]; norm_num [y, state, y₀]
    have hy0_norm : ‖y 0 - 0‖ = 1 := by nlinarith [norm_nonneg (y 0 - 0)]
    have hx0_eq : x 0 = WithLp.toLp 2 ![1, -1] := by
      ext i; fin_cases i <;>
        norm_num [x, state, y₀, ηHat, t, η, F, rotMat2_apply_zero, rotMat2_apply_one]
    have hFx0_sq : ‖F (x 0) + 0‖ ^ 2 = 2 := by
      rw [add_zero, rotMat2_norm_sq, zero_pow two_ne_zero, zero_add, one_pow, one_mul, norm_sq_e2,
        hx0_eq]
      norm_num
    rw [hy0_norm]
    have h1 : 2 * (1 : ℝ) / (γ * ((0 : ℝ) + 2)) = 1 := by norm_num [γ]
    rw [h1]
    nlinarith [norm_nonneg (F (x 0) + 0)]

end Section7And8Counterexamples

end Papers.arxiv_2303_17192
