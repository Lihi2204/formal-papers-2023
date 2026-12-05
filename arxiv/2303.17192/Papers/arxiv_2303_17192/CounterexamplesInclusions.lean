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
public import Papers.arxiv_2303_17192.ForwardBackwardForward
public import Papers.arxiv_2303_17192.MonotoneInclusions
public import Papers.arxiv_2303_17192.NonlinearEquations
public import Papers.arxiv_2303_17192.PastExtragradientEquations

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples for Sections 3, 4, and 5 (`arXiv:2303.17192v1`)

Machine-checked counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)` documenting the formalization
notes (see `README.md`, `## Formalization Notes`) for Sections 3–5 of Quoc Tran-Dinh's survey
(`arXiv:2303.17192v1`):

## Main declarations

- `Papers.arxiv_2303_17192.counterexample_egNE_and_fbfsNI_discriminant`:
  Section 3 Theorem 3.1(a) and Section 5 Theorem 5.1(a) threshold
  $L\rho \le (3\sqrt{2} - 2)/12$ vs $1 - 24 L\rho (3L\rho + 1) > 0$.
- `Papers.arxiv_2303_17192.counterexample_pegNE_discriminant`:
  Section 3 Theorem 3.1(b) threshold $L\rho \le \beta^2 / 12$ vs $\beta^2 - 48 L\rho > 0$.
- `Papers.arxiv_2303_17192.counterexample_egNI_beta_gt_one_diverges`:
  Section 4 Theorem 4.1(a) divergence for $\beta = 3 > 1$.
- `Papers.arxiv_2303_17192.counterexample_th41_proof2_missing_eta_sq`:
  Sections 4–5 proof inequality omitting $\eta^2$ from $2 L^2 \eta^2$.
- `Papers.arxiv_2303_17192.counterexample_pegNI_last_iterate_nonmonotone`:
  Section 4 Theorem 4.1(b) non-monotonicity of `\eqref{eq:EG4NI_monotone_est2}` with $t = 1/8$.
- `Papers.arxiv_2303_17192.counterexample_pegNI_last_iterate_m0_bound`:
  Section 4 Theorem 4.1(b) $m_0$ denominator / $L^2$ omission in `\eqref{eq:EG4NI_monotone_est2}`.
- `Papers.arxiv_2303_17192.counterexample_fbfsNI_xNext_not_in_dom_T`:
  Section 5 Theorem 5.1 $x^{k+1} \notin \mathrm{dom}(T)$ witness for
  $T = N_{\mathbb{R}\times\{0\}}$.
- `Papers.arxiv_2303_17192.counterexample_fbfsNI_nonclosed_graph_diverges`:
  Section 5 Theorem 5.1 non-convergence when $\mathrm{gra}(F + T)$ is not closed.
- `Papers.arxiv_2303_17192.counterexample_pfbfsNI_discriminant_endpoint`:
  Section 5 Theorem 5.1(b) endpoint $L\rho = (2\sqrt{3} - 3)/24$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section Section3And5Discriminants

/-- Counterexample for Section 3, Theorem 3.1(a) and Section 5,
Theorem 5.1(a) (`\label{th:FBFS4NI_convergence}`; see `README.md`, `## Formalization Notes`):
on `EuclideanSpace ℝ (Fin 2)` with the linear $1$-Lipschitz $(11/61)$-co-hypomonotone operator
$F(x_0, x_1) = (-11/61 \cdot x_0 - 60/61 \cdot x_1,\, 60/61 \cdot x_0 - 11/61 \cdot x_1)$ and
$T = 0$, the paper's threshold $L\rho \le (3\sqrt{2} - 2)/12 \approx 0.1869$ holds strictly, yet
the discriminant $1 - 24 L\rho (3L\rho + 1)$ is negative and
$\beta\eta - 6\beta^2\rho - (3L\rho + 1) L\eta^2 < 0$ for every $\beta \in (0, 1]$ and
$\eta > 0$. -/
theorem counterexample_egNE_and_fbfsNI_discriminant :
    let F := rotMat2 (-(11 : ℝ) / 61) (60 / 61)
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 1
    let ρ : ℝ := 11 / 61
    IsLipschitzOp L F ∧
    IsCoHypomonotone ρ F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    IsStarCoHypomonotoneAt ρ (compositeOp F T) 0 ∧
    L * ρ ≤ (3 * Real.sqrt 2 - 2) / 12 ∧
    1 - 24 * (L * ρ) * (3 * (L * ρ) + 1) < 0 ∧
    ∀ β η : ℝ, 0 < β → β ≤ 1 → 0 < η →
      β * η - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 < 0 := by
  intro F T L ρ
  have hab : (-(11 : ℝ) / 61) ^ 2 + (60 / 61) ^ 2 = 1 := by norm_num
  refine ⟨rotMat2_lipschitz_one hab, rotMat2_cohypomonotone (by norm_num [ρ]) hab,
    ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · intro x u hu
    rw [mem_compositeOp_iff] at hu
    rcases hu with ⟨ξ, hξ, rfl⟩
    have hξ0 : ξ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ
    rw [hξ0, add_zero, sub_zero]
    have hc := rotMat2_cohypomonotone (ρ := ρ) (by norm_num [ρ]) hab x 0
    simpa [F, rotMat2_apply_zeroVec] using hc
  · have hsqrt : (254 : ℝ) ≤ 183 * Real.sqrt 2 := by
      have hsq : (254 : ℝ) ^ 2 ≤ 183 ^ 2 * 2 := by norm_num
      have h1 : (254 : ℝ) ≤ Real.sqrt (183 ^ 2 * 2) := Real.le_sqrt_of_sq_le hsq
      have h2 : Real.sqrt (183 ^ 2 * 2) = 183 * Real.sqrt 2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      linarith
    simp only [L, ρ]
    linarith
  · intro β η hβ _ _
    have hsq : 0 ≤ (188 * η - 61 * β) ^ 2 := sq_nonneg _
    have hpos : 0 < 21095 * β ^ 2 := by positivity
    simp only [L, ρ]
    nlinarith

/-- Counterexample for Section 3, Theorem 3.1(b) (`\label{th:EG4NE_convergence}`; see `README.md`,
`## Formalization Notes`):
on `EuclideanSpace ℝ (Fin 2)` with the linear $1$-Lipschitz $(25/313)$-co-hypomonotone operator
$F(x_0, x_1) = (-25/313 \cdot x_0 - 312/313 \cdot x_1,\, 312/313 \cdot x_0 - 25/313 \cdot x_1)$,
$\beta = 1$, and $\eta = 1/6$, the paper's solvability threshold $L\rho \le \beta^2 / 12$ and
stepsize condition `\eqref{eq:EG4NE_stepsize2}` hold strictly, yet
$\beta\eta - 3L\eta^2 - 4\rho < 0$, rendering $\kappa < 0$ and $\hat{C}_\rho < 0$ and violating
`\eqref{eq:EG4NE_convergence_est2a}` at $k = 0$. -/
theorem counterexample_pegNE_discriminant :
    let F := rotMat2 (-(25 : ℝ) / 313) (312 / 313)
    let L : ℝ := 1
    let ρ : ℝ := 25 / 313
    let β : ℝ := 1
    let η : ℝ := 1 / 6
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let κ := (2 * L ^ 2 * η ^ 2 + 3) * L / (2 * (β * η - 3 * L * η ^ 2 - 4 * ρ))
    let CρHat := (2 * L ^ 2 * η ^ 2 + 3) / ((β * η - 3 * L * η ^ 2 - 4 * ρ) * η)
    IsLipschitzOp L F ∧
    IsCoHypomonotone ρ F ∧
    F 0 = 0 ∧
    L * ρ ≤ β ^ 2 / 12 ∧
    (β - Real.sqrt (β ^ 2 - 12 * L * ρ)) / (6 * L) < η ∧
    η < (β + Real.sqrt (β ^ 2 - 12 * L * ρ)) / (6 * L) ∧
    β * η - 3 * L * η ^ 2 - 4 * ρ < 0 ∧
    κ < 0 ∧ CρHat < 0 ∧
    CρHat * ‖x₀ - 0‖ ^ 2 / ((0 : ℝ) + 1) <
      (∑ l ∈ Finset.range 1,
        (‖F (pegNESeq F η β x₀ l)‖ ^ 2 +
          κ * ‖pegNESeq F η β x₀ l - pegNEYPrevSeq F η β x₀ l‖ ^ 2)) / ((0 : ℝ) + 1) ∧
    CρHat * ‖x₀ - 0‖ ^ 2 / ((0 : ℝ) + 1) < ‖F (pegNESeq F η β x₀ 0)‖ ^ 2 := by
  intro F L ρ β η x₀ κ CρHat
  have hab : (-(25 : ℝ) / 313) ^ 2 + (312 / 313) ^ 2 = 1 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt ((1 : ℝ) ^ 2 - 12 * 1 * (25 / 313)) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hx0_norm : ‖x₀‖ ^ 2 = 1 := by rw [norm_sq_e2]; norm_num [x₀]
  have hFx0_norm : ‖F x₀‖ ^ 2 = 1 := by rw [rotMat2_norm_sq, hab, one_mul, hx0_norm]
  refine ⟨rotMat2_lipschitz_one hab, rotMat2_cohypomonotone (by norm_num [ρ]) hab,
    rotMat2_apply_zeroVec _ _, by norm_num [L, ρ, β], by simp only [L, ρ, β, η]; linarith,
    by simp only [L, ρ, β, η]; linarith, by norm_num [L, ρ, β, η],
    by norm_num [κ, L, ρ, β, η], by norm_num [CρHat, L, ρ, β, η], ?_, ?_⟩
  · simp only [Finset.range_one, Finset.sum_singleton, pegNESeq_zero, pegNEYPrevSeq_zero, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, hx0_norm, hFx0_norm]
    norm_num [CρHat, L, ρ, β, η]
  · simp only [pegNESeq_zero, sub_zero, hx0_norm, hFx0_norm]
    norm_num [CρHat, L, ρ, β, η]

end Section3And5Discriminants

section Section4Counterexamples

/-- Counterexample for Section 4, Theorem 4.1(a) (`\label{th:EG4NI_convergence}`; see `README.md`,
`## Formalization Notes`):
without $\beta \le 1$, the choice $\beta = 3$, $\eta = 1 \in (0, \beta/L)$ for the $1$-Lipschitz
monotone operator $F = R_{\pi/2}$ on `EuclideanSpace ℝ (Fin 2)` and $T = 0$ produces iterates with
$\|x^k\|^2 = (13/9)^k$, violating Fejér monotonicity, failing `\eqref{eq:EG4NI_convergence_02}` at
$k = 1$, and diverging without any limit. -/
theorem counterexample_egNI_beta_gt_one_diverges :
    let F := rotMat2 0 1
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 1
    let β : ℝ := 3
    let η : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x := egNESeq F η β x₀
    let y := egNEYSeq F η β x₀
    let C₀Paper := (3 + 2 * L ^ 2) / (η ^ 2 * (β - L * η))
    MonotoneOperator.IsMaximalMonotone T ∧ MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMonotoneOperator F ∧ IsLipschitzOp L F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 < β ∧ 0 < η ∧ η < β / L ∧
    (∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 0) ∧
    (∀ k, ‖x k‖ ^ 2 = (13 / 9 : ℝ) ^ k) ∧
    ‖x 0 - 0‖ < ‖x 1 - 0‖ ∧
    C₀Paper * ‖x 0 - 0‖ ^ 2 / ((1 : ℝ) + 1) <
      (∑ l ∈ Finset.Icc 1 (1 + 1), ‖F (x l) + 0‖ ^ 2) / ((1 : ℝ) + 1) ∧
    ¬ ∃ z : EuclideanSpace ℝ (Fin 2), Tendsto x atTop (𝓝 z) := by
  intro F T L β η x₀ x y C₀Paper
  have hx_norm : ∀ k, ‖x k‖ ^ 2 = (13 / 9 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [x, x₀, norm_sq_e2]
    | succ m ih =>
      have hstep : x (m + 1) = (2 / 3 : ℝ) • x m - F (x m) := by
        ext i; fin_cases i <;> simp [x, egNESeq_succ, egNEYSeq_def, F, η, β] <;> ring
      have hsq : ‖x (m + 1)‖ ^ 2 = (13 / 9 : ℝ) * ‖x m‖ ^ 2 := by
        rw [hstep, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left, real_inner_comm, rotMat2_inner 0 1,
          rotMat2_norm_sq 0 1]
        ring
      rw [hsq, ih, pow_succ']
  have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 := by simp [hx_norm 0]
  have hx1_sq : ‖x 1 - 0‖ ^ 2 = 13 / 9 := by simp [hx_norm 1]
  have hFx_sq : ∀ k, ‖F (x k) + 0‖ ^ 2 = (13 / 9 : ℝ) ^ k := fun k ↦ by
    rw [add_zero, rotMat2_norm_sq, zero_pow two_ne_zero, zero_add, one_pow, one_mul, hx_norm k]
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone,
    rotMat2_monotone_nonneg le_rfl, rotMat2_lipschitz_nonneg zero_le_one (by norm_num), ?_,
    by norm_num [β], by norm_num [η], by norm_num [β, η, L], ?_, hx_norm, ?_, ?_, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · intro k
    refine ⟨rfl, rfl, by simp [y, x, egNEYSeq_def, add_zero],
      by simp [x, y, egNESeq_succ, egNEYSeq_def, add_zero]⟩
  · nlinarith [norm_nonneg (x 0 - 0), norm_nonneg (x 1 - 0)]
  · have hsum : ∑ l ∈ Finset.Icc 1 (1 + 1), ‖F (x l) + 0‖ ^ 2 = 286 / 81 := by
      have hset : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
      rw [hset, Finset.sum_pair (by decide), hFx_sq 1, hFx_sq 2]
      norm_num
    rw [hsum, hx0_sq]
    norm_num [C₀Paper, L, β, η]
  · rintro ⟨z, hz⟩
    have hsq_lim : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 (‖z‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hz
    have hshift : Tendsto (fun k ↦ ‖x (k + 1)‖ ^ 2) atTop (𝓝 (‖z‖ ^ 2)) :=
      hsq_lim.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun k ↦ (13 / 9 : ℝ) * ‖x k‖ ^ 2) atTop (𝓝 ((13 / 9 : ℝ) * ‖z‖ ^ 2)) :=
      hsq_lim.const_mul (13 / 9)
    have heq : ‖z‖ ^ 2 = (13 / 9 : ℝ) * ‖z‖ ^ 2 :=
      tendsto_nhds_unique hshift (hmul.congr fun k ↦ by simp only [hx_norm, pow_succ'])
    have hz0 : ‖z‖ ^ 2 = 0 := by linarith
    have hge1 : ∀ k, (1 : ℝ) ≤ ‖x k‖ ^ 2 := fun k ↦ by rw [hx_norm]; exact one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ ‖z‖ ^ 2 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsq_lim (Eventually.of_forall hge1)
    linarith

/-- Counterexample for Sections 4–5, proof equations `\eqref{eq:EG4NI_th41_proof2}` and
`\eqref{eq:FBFS4NI_th41_proof2}` (see `README.md`, `## Formalization Notes`):
the proof inequality $\eta^2 \|F(x^{k+1}) + \xi^{k+1}\|^2 \le (3 + 2 L^2)
(\|x^{k+1} - y^k\|^2 + \|x^k - y^k\|^2)$ omits the factor $\eta^2$ from $2 L^2 \eta^2$
(and Section 5 additionally applies the EG2 relation $x^{k+1} - x^k = -\eta(F(y^k) + \xi^{k+1})$).
On $\mathbb{R}$ with $T = 0$ (maximally $3$-cyclically monotone, $\mathrm{dom}(J_{\eta T}) =
\mathbb{R}$), the $(1/10)$-Lipschitz piecewise operator $F$ satisfying $\mathrm{zer}(F + T) =
\{0\}$, star-monotonicity at all solutions, and $0$-star co-hypomonotonicity at $0$, together
with $\eta = 9$, $\beta = 1$ ($L\eta = 9/10 < 1$) and $x^0 = 10190$, yields full EG2 and FBFS2
sequences with $y^0 = 10090$, $x^1 = 10000$, $F(x^1) = 271/9$, and
$(3 + 2 L^2)(\|x^1 - y^0\|^2 + \|x^0 - y^0\|^2) = 54662 < 73441 = \eta^2 \|F(x^1) + 0\|^2$. -/
theorem counterexample_th41_proof2_missing_eta_sq :
    let F : ℝ → ℝ := fun u ↦
      if u ≤ 0 then u / 10
      else min ((271 / 90000) * u) (max (100 / 9) (271 / 9 - (u - 10000) / 10))
    let T := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let L : ℝ := 1 / 10
    let η : ℝ := 9
    let β : ℝ := 1
    let x₀ : ℝ := 10190
    let x := egNESeq F η β x₀
    let y := egNEYSeq F η β x₀
    MonotoneOperator.IsMaximalMonotone T ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsLipschitzOp L F ∧
    0 < η ∧ L * η < 1 ∧
    MonotoneOperator.zeroSet (compositeOp F T) = {0} ∧
    (∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z) ∧
    IsStarCoHypomonotoneAt 0 (compositeOp F T) 0 ∧
    (∀ v : ℝ, (MonotoneOperator.setResolvent T η v).Nonempty) ∧
    (∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 0) ∧
    (∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0) ∧
    (3 + 2 * L ^ 2) * (‖x 1 - y 0‖ ^ 2 + ‖x 0 - y 0‖ ^ 2) < η ^ 2 * ‖F (x 1) + 0‖ ^ 2 := by
  intro F T L η β x₀ x y
  have hF_pos (u : ℝ) (hu : 0 < u) : 0 < F u := by
    simp only [F, not_le.mpr hu, ite_false]
    exact lt_min (by positivity) (lt_max_of_lt_left (by norm_num))
  have hF_le (u : ℝ) (hu : 0 < u) : F u ≤ u / 10 := by
    simp only [F, not_le.mpr hu, ite_false]
    exact (min_le_left _ _).trans (by linarith)
  have hF_lip : IsLipschitzOp L F := by
    have hmax_lip (a b a' b' : ℝ) : |max a b - max a' b'| ≤ max |a - a'| |b - b'| := by
      have h1 (p q r s : ℝ) : max p q - max r s ≤ max |p - r| |q - s| := by
        rcases le_total p q with h | h <;> simp only [max_eq_left, max_eq_right, h] <;>
          linarith [le_max_left r s, le_max_right r s,
            abs_le.mp (le_max_left |p - r| |q - s|), abs_le.mp (le_max_right |p - r| |q - s|)]
      have h2 : max a' b' - max a b ≤ max |a - a'| |b - b'| := by
        rw [← abs_sub_comm a' a, ← abs_sub_comm b' b]
        exact h1 a' b' a b
      exact abs_le.mpr ⟨by linarith, h1 a b a' b'⟩
    have hmin_lip (a b a' b' : ℝ) : |min a b - min a' b'| ≤ max |a - a'| |b - b'| := by
      have h1 (p q r s : ℝ) : min p q - min r s ≤ max |p - r| |q - s| := by
        rcases le_total r s with h | h <;> simp only [min_eq_left, min_eq_right, h] <;>
          linarith [min_le_left p q, min_le_right p q,
            abs_le.mp (le_max_left |p - r| |q - s|), abs_le.mp (le_max_right |p - r| |q - s|)]
      have h2 : min a' b' - min a b ≤ max |a - a'| |b - b'| := by
        rw [← abs_sub_comm a' a, ← abs_sub_comm b' b]
        exact h1 a' b' a b
      exact abs_le.mpr ⟨by linarith, h1 a b a' b'⟩
    have hpos_lip (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : ‖F u - F v‖ ≤ L * ‖u - v‖ := by
      simp only [F, not_le.mpr hu, not_le.mpr hv, ite_false, Real.norm_eq_abs]
      have h1 : |271 / 90000 * u - 271 / 90000 * v| ≤ L * |u - v| := by
        rw [← mul_sub, abs_mul]; norm_num [L]
        exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      have h2 : |100 / 9 - 100 / 9| ≤ L * |u - v| := by norm_num [L]
      have h3 : |(271 / 9 - (u - 10000) / 10) - (271 / 9 - (v - 10000) / 10)| ≤ L * |u - v| := by
        rw [show (271 / 9 - (u - 10000) / 10) - (271 / 9 - (v - 10000) / 10) =
          -(1 / 10) * (u - v) by ring, abs_mul, abs_neg]; norm_num [L]
      exact (hmin_lip _ _ _ _).trans (max_le h1 ((hmax_lip _ _ _ _).trans (max_le h2 h3)))
    intro u v
    by_cases hu : u ≤ 0 <;> by_cases hv : v ≤ 0
    · simp only [F, hu, hv, ite_true, Real.norm_eq_abs]
      rw [show u / 10 - v / 10 = (1 / 10) * (u - v) by ring, abs_mul]; norm_num [L]
    · push Not at hv
      have hFu : F u = u / 10 := by simp only [F, hu, ite_true]
      have hvp := hF_pos v hv; have hvl := hF_le v hv
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith),
        abs_of_neg (by linarith), hFu]; norm_num [L]; linarith
    · push Not at hu
      rw [norm_sub_rev (F u), norm_sub_rev u]
      have hFv : F v = v / 10 := by simp only [F, hv, ite_true]
      have hup := hF_pos u hu; have hul := hF_le u hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith),
        abs_of_neg (by linarith), hFv]; norm_num [L]; linarith
    · push Not at hu hv; exact hpos_lip u v hu hv
  have hzer : MonotoneOperator.zeroSet (compositeOp F T) = {0} := by
    ext u; rw [mem_zeroSet_compositeOp_iff]
    simp only [T, MonotoneOperator.mem_ofFun_iff, Pi.zero_apply, mem_singleton_iff,
      neg_eq_zero]
    constructor
    · intro hFu
      by_cases hu : u ≤ 0
      · have h1 : u / 10 = 0 := by simpa [F, hu] using hFu
        linarith
      · exact absurd hFu (hF_pos u (lt_of_not_ge hu)).ne'
    · intro hu; subst hu; simp [F]
  have hstar_all : ∀ z ∈ MonotoneOperator.zeroSet (compositeOp F T), IsFunStarMonotoneAt F z := by
    intro z hz u
    rw [hzer, mem_singleton_iff] at hz; subst hz
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, sub_zero, RCLike.inner_apply, conj_trivial]
    by_cases hu : u ≤ 0
    · simp only [F, hu, ite_true]; nlinarith
    · exact mul_nonneg (lt_of_not_ge hu).le (hF_pos u (lt_of_not_ge hu)).le
  have hstar_chm : IsStarCoHypomonotoneAt 0 (compositeOp F T) 0 := by
    intro u w hw; rw [mem_compositeOp_iff] at hw
    rcases hw with ⟨ξ, hξ, rfl⟩
    have : ξ = 0 := MonotoneOperator.mem_ofFun_iff.mp hξ
    rw [this, add_zero, neg_zero, zero_mul, sub_zero]
    simpa [show F 0 = 0 by simp [F]] using hstar_all 0 (by rw [hzer]; rfl) u
  have hdom : ∀ v : ℝ, (MonotoneOperator.setResolvent T η v).Nonempty := fun v ↦
    ⟨v, MonotoneOperator.mem_setResolvent_iff.mpr ⟨0, rfl, by simp⟩⟩
  have heq_eg : ∀ k, IsEG2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 0 := fun k ↦
    ⟨rfl, rfl, by simp [y, x, egNEYSeq_def, add_zero],
      by simp [x, y, egNESeq_succ, egNEYSeq_def, add_zero]⟩
  have heq_fbfs : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) 0 := fun k ↦
    ⟨rfl, by simp [y, x, egNEYSeq_def, add_zero],
      by simp only [x, y, egNESeq_succ, egNEYSeq_def, β, one_smul, div_one]; ring⟩
  have hx0 : x 0 = 10190 := rfl
  have hFx0 : F (x 0) = 100 / 9 := by dsimp only [F]; rw [hx0]; norm_num
  have hy0 : y 0 = 10090 := by
    dsimp only [y]; rw [egNEYSeq_def]; change x 0 - (η / β) • F (x 0) = 10090
    rw [hFx0, hx0]; norm_num [η, β]
  have hFy0 : F (y 0) = 190 / 9 := by dsimp only [F]; rw [hy0]; norm_num
  have hx1 : x 1 = 10000 := by
    dsimp only [x]; rw [egNESeq_succ]; change x 0 - η • F (y 0) = 10000
    rw [hFy0, hx0]; norm_num [η, β]
  have hFx1 : F (x 1) = 271 / 9 := by dsimp only [F]; rw [hx1]; norm_num
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone, hF_lip,
    by norm_num [η], by norm_num [L, η], hzer, hstar_all, hstar_chm, hdom, heq_eg, heq_fbfs, ?_⟩
  rw [hFx1, hx1, hy0, hx0]; norm_num [L, η]

/-- Counterexample for Section 4, Theorem 4.1(b) (`\label{th:EG4NI_convergence}`, eq.
`\label{eq:EG4NI_monotone_est2}`; see `README.md`, `## Formalization Notes`):
with $t = 1/8$ from the paper's proof, the quantity
$\|F(x^k) + \xi^k\|^2 + \kappa \|F(x^k) - F(y^{k-1})\|^2$ with
$\kappa = (1 + 9L^2\eta^2)/(1 - 9L^2\eta^2)$ can strictly *increase* on $1$-Lipschitz monotone
operators when $\beta = 1$ and $3L\eta < 1$: for $F = R_{\pi/2}$ on `EuclideanSpace ℝ (Fin 2)`,
$T = 0$, $\eta = 33/100$ ($3L\eta = 99/100 < 1$), and $x^0 = (1, 0)$, the quantity increases at
both $k = 0 \to 1$ and $k = 1 \to 2$. -/
theorem counterexample_pegNI_last_iterate_nonmonotone :
    let F := rotMat2 0 1
    let T := MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    let L : ℝ := 1
    let η : ℝ := 33 / 100
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x := pegNESeq F η 1 x₀
    let yPrev := pegNEYPrevSeq F η 1 x₀
    let y := pegNEYSeq F η 1 x₀
    let κ := (1 + 9 * L ^ 2 * η ^ 2) / (1 - 9 * L ^ 2 * η ^ 2)
    let Φ : ℕ → ℝ := fun k ↦ ‖F (x k) + 0‖ ^ 2 + κ * ‖F (x k) - F (yPrev k)‖ ^ 2
    MonotoneOperator.IsMaximalMonotone T ∧ MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMonotoneOperator F ∧ IsLipschitzOp L F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 < η ∧ 3 * L * η < 1 ∧
    (∀ k, IsEG2Step F T η 1 (x k) (y k) (x (k + 1)) (F (yPrev k)) 0 0) ∧
    Φ 0 < Φ 1 ∧ Φ 1 < Φ 2 := by
  intro F T L η x₀ x yPrev y κ Φ
  have hx0_norm : ‖x 0‖ ^ 2 = 1 := by rw [norm_sq_e2]; norm_num [x, x₀]
  have hy0_eq : y 0 = WithLp.toLp 2 ![1, -33 / 100] := by
    ext i; fin_cases i <;>
      norm_num [y, pegNEYSeq_def, x, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hx1_eq : x 1 = WithLp.toLp 2 ![8911 / 10000, -33 / 100] := by
    ext i; fin_cases i <;>
      norm_num [x, pegNESeq_succ, pegNEYSeq_def, F, rotMat2_apply_zero,
        rotMat2_apply_one, η, x₀]
  have hy1_eq : y 1 = WithLp.toLp 2 ![7822 / 10000, -66 / 100] := by
    have hy1' : y 1 = x 1 - η • F (y 0) := by
      simp [y, pegNEYSeq_def, x, pegNEYPrevSeq_succ]
    ext i; fin_cases i <;>
      norm_num [hy1', hx1_eq, hy0_eq, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hx2_eq : x 2 = WithLp.toLp 2 ![6733 / 10000, -588126 / 1000000] := by
    have hx2' : x 2 = x 1 - η • F (y 1) := by
      simp [x, pegNESeq_succ, y]
    ext i; fin_cases i <;>
      norm_num [hx2', hx1_eq, hy1_eq, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hΦ0 : Φ 0 = 1 := by
    change ‖F (x 0) + 0‖ ^ 2 + κ * ‖F (x 0) - F (x 0)‖ ^ 2 = 1
    simp only [add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    dsimp only [F]
    rw [rotMat2_norm_sq, hx0_norm]; norm_num
  have hΦ1 : Φ 1 = 4145131 / 1990000 := by
    have hx1_sq : ‖F (x 1) + 0‖ ^ 2 = (8911 / 10000 : ℝ) ^ 2 + (-33 / 100) ^ 2 := by
      rw [add_zero, rotMat2_norm_sq, norm_sq_e2, hx1_eq]; norm_num
    have hdx1_sq : ‖F (x 1) - F (yPrev 1)‖ ^ 2 =
        (8911 / 10000 - 1 : ℝ) ^ 2 + (-33 / 100 - (-33 / 100)) ^ 2 := by
      dsimp only [yPrev]
      rw [rotMat2_sub, rotMat2_norm_sq, norm_sq_e2, pegNEYPrevSeq_succ]
      change (0 ^ 2 + 1 ^ 2) * ((x 1 - y 0).ofLp 0 ^ 2 + (x 1 - y 0).ofLp 1 ^ 2) = _
      rw [hx1_eq, hy0_eq]; norm_num
    simp only [Φ, hdx1_sq, hx1_sq]
    norm_num [κ, L, η]
  have hΦ2 : Φ 2 = 6201992969 / 2487500000 := by
    have hx2_sq : ‖F (x 2) + 0‖ ^ 2 =
        (6733 / 10000 : ℝ) ^ 2 + (-588126 / 1000000) ^ 2 := by
      rw [add_zero, rotMat2_norm_sq, norm_sq_e2, hx2_eq]; norm_num
    have hdx2_sq : ‖F (x 2) - F (yPrev 2)‖ ^ 2 =
        (6733 / 10000 - 7822 / 10000 : ℝ) ^ 2 + (-588126 / 1000000 - (-66 / 100)) ^ 2 := by
      dsimp only [yPrev]
      rw [rotMat2_sub, rotMat2_norm_sq, norm_sq_e2, pegNEYPrevSeq_succ]
      change (0 ^ 2 + 1 ^ 2) * ((x 2 - y 1).ofLp 0 ^ 2 + (x 2 - y 1).ofLp 1 ^ 2) = _
      rw [hx2_eq, hy1_eq]; norm_num
    simp only [Φ, hx2_sq, hdx2_sq]
    norm_num [κ, L, η]
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, zeroOp_isKCyclicallyMonotone,
    rotMat2_monotone_nonneg le_rfl, rotMat2_lipschitz_nonneg zero_le_one (by norm_num), ?_,
    by norm_num [η], by norm_num [L, η], ?_, by linarith, by linarith⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · intro k
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [y, x, yPrev, pegNEYSeq_def, add_zero]
    · simp [x, y, pegNESeq_succ, add_zero]

/-- Counterexample for Section 4, Theorem 4.1(b) (`\label{th:EG4NI_convergence}`, eq.
`\label{eq:EG4NI_monotone_est2}`; see `README.md`, `## Formalization Notes`):
the bound `\eqref{eq:EG4NI_monotone_est2}` puts $m_0$ in the denominator ($\hat{C}_0 / (m_0 k)$)
and omits $L^2$ from $m_0 = \max\{\kappa/\psi, 1\}$. On `EuclideanSpace ℝ (Fin 2)` with
$F = (1/100) R_{\pi/2}$ ($L = 1/100$), $T = \mathrm{id}$, $\eta = 10$ ($3L\eta = 3/10 < 1$),
$\beta = 1$, and $x^0 = (1, 0)$, the full past-extragradient sequence violates the printed bound at
$k = 1$. -/
theorem counterexample_pegNI_last_iterate_m0_bound :
    let F := rotMat2 0 (1 / 100)
    let T := MonotoneOperator.ofFun (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
    let L : ℝ := 1 / 100
    let η : ℝ := 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let state : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ Nat.rec (x₀, x₀) (fun _ p ↦
        let y := (1 / 11 : ℝ) • (p.1 - η • F p.2)
        let xNext := (1 / 11 : ℝ) • (p.1 - η • F y)
        (xNext, y)) k
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).1
    let yPrev : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 11 : ℝ) • (x k - η • F (yPrev k))
    let ζ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ y k
    let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ x k
    let C₀Hat := (3 + 2 * L ^ 2) / (η ^ 2 * (1 - 3 * L * η))
    let ψ := L * (3 + 2 * L ^ 2) / (2 * η * (1 - 3 * L * η))
    let κ := (1 + 9 * L ^ 2 * η ^ 2) / (1 - 9 * L ^ 2 * η ^ 2)
    let m₀ := max (κ / ψ) 1
    MonotoneOperator.IsMaximalMonotone T ∧ MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsMonotoneOperator F ∧ IsLipschitzOp L F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 < η ∧ 3 * L * η < 1 ∧
    yPrev 0 = x 0 ∧ (∀ k, yPrev (k + 1) = y k) ∧ ξ 0 ∈ T (x 0) ∧
    (∀ k, IsEG2Step F T η 1 (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1))) ∧
    C₀Hat * ‖x 0 - 0‖ ^ 2 / (m₀ * 1) < ‖F (x 1) + ξ 1‖ ^ 2 := by
  intro F T L η x₀ state x yPrev y ζ ξ C₀Hat ψ κ m₀
  have hx0_eq : x 0 = x₀ := rfl
  have hy0_eq : y 0 = WithLp.toLp 2 ![1 / 11, -1 / 110] := by
    ext i; fin_cases i <;>
      norm_num [y, x, yPrev, state, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hx1_eq : x 1 = WithLp.toLp 2 ![1099 / 12100, -1 / 1210] := by
    have h1 : x 1 = (1 / 11 : ℝ) • (x 0 - η • F (y 0)) := rfl
    ext i; fin_cases i <;>
      norm_num [h1, hx0_eq, hy0_eq, x₀, F, rotMat2_apply_zero, rotMat2_apply_one, η]
  have hx0_sq : ‖x 0 - 0‖ ^ 2 = 1 := by rw [hx0_eq, sub_zero, norm_sq_e2]; norm_num [x₀]
  have hFx1_sq : ‖F (x 1) + ξ 1‖ ^ 2 = 12080217901 / 1464100000000 := by
    rw [norm_sq_e2]; norm_num [ξ, F, rotMat2_apply_zero, rotMat2_apply_one, hx1_eq]
  have hm0_val : m₀ = 109000000 / 195013 := by
    dsimp only [m₀]
    rw [max_eq_left (by norm_num [κ, ψ, L, η])]
    norm_num [κ, ψ, L, η]
  have hT_max : MonotoneOperator.IsMaximalMonotone T := by
    simpa using smulIdOp_isMaximalMonotone (H := EuclideanSpace ℝ (Fin 2)) (c := 1) zero_le_one
  have hT_cyc : MonotoneOperator.IsKCyclicallyMonotone 3 T := by
    simpa using smulIdOp_isKCyclicallyMonotone (H := EuclideanSpace ℝ (Fin 2)) (c := 1) zero_le_one
  have hstep : ∀ k,
      IsEG2Step F T η 1 (x k) (y k) (x (k + 1)) (F (yPrev k)) (ζ k) (ξ (k + 1)) := by
    intro k
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [div_one, ζ]; change y k = x k - (10 : ℝ) • (F (yPrev k) + y k)
      have : y k = (1 / 11 : ℝ) • (x k - (10 : ℝ) • F (yPrev k)) := rfl
      rw [this]; module
    · simp only [ξ]; change x (k + 1) = x k - (10 : ℝ) • (F (y k) + x (k + 1))
      have : x (k + 1) = (1 / 11 : ℝ) • (x k - (10 : ℝ) • F (y k)) := rfl
      rw [this]; module
  refine ⟨hT_max, hT_cyc, rotMat2_monotone_nonneg le_rfl,
    rotMat2_lipschitz_nonneg (by norm_num [L]) (by norm_num [L]),
    ?_, by norm_num [η], by norm_num [L, η], rfl, fun _ ↦ rfl, rfl, hstep, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · rw [hx0_sq, hFx1_sq, hm0_val]
    norm_num [C₀Hat, L, η]

end Section4Counterexamples

section Section5Counterexamples

/-- Counterexample for Section 5, Theorem 5.1 (`\label{th:FBFS4NI_convergence}`; see `README.md`,
`## Formalization Notes`):
in FBFS2, $x^{k+1} = \beta y^k + (1-\beta) x^k - \eta(F(y^k) - u^k)$ need not lie in
$\mathrm{dom}(T)$, so $\xi^{k+1} \in T(x^{k+1})$ and $F(x^{k+1}) + \xi^{k+1}$ in
`\eqref{eq:FBFS4NI_convergence_02}`–`\eqref{eq:FBFS4NI_convergence_03}` need not exist: on
`EuclideanSpace ℝ (Fin 2)` with $F(u, v) = (u/2, u/2)$ ($1$-Lipschitz), $T = N_{\mathbb{R} \times
\{0\}}$ (maximally monotone), $\beta = 1$, $\eta = 1/2$, and $x^0 = (1, 0)$, one step yields
$x^1 = (13/16, 1/16) \notin \mathbb{R} \times \{0\} = \mathrm{dom}(T)$. -/
theorem counterexample_fbfsNI_xNext_not_in_dom_T :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x.ofLp 0 / 2, x.ofLp 0 / 2]
    let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ if x.ofLp 1 = 0 then {s | s.ofLp 0 = 0} else ∅
    let η : ℝ := 1 / 2
    let β : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
    let ζ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1 / 2]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 16, 1 / 16]
    MonotoneOperator.IsMaximalMonotone T ∧
    IsLipschitzOp 1 F ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    IsSetCoHypomonotone 0 (compositeOp F T) ∧
    IsFBFS2Step F T η β x₀ y₀ x₁ (F x₀) ζ₀ ∧
    T x₁ = ∅ := by
  intro F T η β x₀ y₀ ζ₀ x₁
  have hT_mono : MonotoneOperator.IsSetMonotone T := by
    intro x y u v hu hv
    by_cases hx : x.ofLp 1 = 0 <;> by_cases hy : y.ofLp 1 = 0
    · simp only [T, hx, hy, ite_true, Set.mem_ofPred_eq] at hu hv
      rw [inner_e2]; simp [hx, hy, hu, hv]
    · simp [T, hy] at hv
    · simp [T, hx] at hu
    · simp [T, hx] at hu
  have hT_max : MonotoneOperator.IsMaximalMonotone T := by
    refine ⟨hT_mono, fun x s hs ↦ ?_⟩
    have hx1 : x.ofLp 1 = 0 := by
      have ha : (WithLp.toLp 2 ![0, s.ofLp 1 + x.ofLp 1] : EuclideanSpace ℝ (Fin 2)) ∈
          T (WithLp.toLp 2 ![x.ofLp 0, 0]) := by simp [T]
      have h5 := hs ha
      rw [inner_e2] at h5
      simp only [PiLp.sub_apply] at h5
      change 0 ≤ (x.ofLp 0 - x.ofLp 0) * (s.ofLp 0 - 0) +
        (x.ofLp 1 - 0) * (s.ofLp 1 - (s.ofLp 1 + x.ofLp 1)) at h5
      nlinarith [sq_nonneg (x.ofLp 1)]
    have hs0 : s.ofLp 0 = 0 := by
      have hy0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T (WithLp.toLp 2 ![x.ofLp 0 + 1, 0]) := by
        simp [T]
      have hy1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T (WithLp.toLp 2 ![x.ofLp 0 - 1, 0]) := by
        simp [T]
      have h1 := hs hy0
      have h2 := hs hy1
      rw [inner_e2] at h1 h2
      simp only [PiLp.sub_apply, sub_zero] at h1 h2
      change 0 ≤ (x.ofLp 0 - (x.ofLp 0 + 1)) * s.ofLp 0 + (x.ofLp 1 - 0) * s.ofLp 1 at h1
      change 0 ≤ (x.ofLp 0 - (x.ofLp 0 - 1)) * s.ofLp 0 + (x.ofLp 1 - 0) * s.ofLp 1 at h2
      rw [hx1] at h1 h2
      linarith
    simp [T, hx1, hs0]
  have hF_lip : IsLipschitzOp 1 F := fun x y ↦ by
    have hsq : ‖F x - F y‖ ^ 2 ≤ 1 ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_sq_e2, norm_sq_e2]
      simp only [PiLp.sub_apply, F]
      norm_num
      nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have hΦ_chm : IsSetCoHypomonotone 0 (compositeOp F T) := by
    rw [isSetCoHypomonotone_zero_iff]
    intro x y u v hu hv
    rw [mem_compositeOp_iff] at hu hv
    rcases hu with ⟨ξ, hξ, rfl⟩
    rcases hv with ⟨ζ, hζ, rfl⟩
    by_cases hx : x.ofLp 1 = 0 <;> by_cases hy : y.ofLp 1 = 0
    · simp only [T, hx, hy, ite_true, Set.mem_ofPred_eq] at hξ hζ
      rw [inner_e2]
      simp only [PiLp.sub_apply, PiLp.add_apply, F, hx, hy, hξ, hζ, sub_self, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0)]
    · simp [T, hy] at hζ
    · simp [T, hx] at hξ
    · simp [T, hx] at hξ
  refine ⟨hT_max, hF_lip, ?_, hΦ_chm, ?_, ?_⟩
  · rw [mem_zeroSet_compositeOp_iff]; simp [F, T]
  · refine ⟨by simp [T, y₀, ζ₀], ?_, ?_⟩ <;>
      (ext i; fin_cases i <;> norm_num [x₀, y₀, ζ₀, x₁, F, η, β])
  · simp [T, x₁]

/-- Counterexample for Section 5, Theorem 5.1 (`\label{th:FBFS4NI_convergence}`; see `README.md`,
`## Formalization Notes`):
without closedness of $\mathrm{gra}(F + T)$, strong convergence $x^k \to x^\star$ fails even when
$\mathrm{zer}(F + T) = \{0\}$ is a singleton, $\mathrm{dom}(J_{\eta T}) = \mathbb{R}$, and $F + T$
is $0$-star co-hypomonotone at $0$: on $\mathbb{R}$ with $F = 0$, $T(x) = \{x\}$ ($x \le 1$) and
$T(x) = \{x - 1\}$ ($x > 1$), $\eta = 1/2$, $\beta = 1$, and $x^0 = 2$, the sequence
$x^k = 1 + (2/3)^k$ converges to $1 \notin \{0\} = \mathrm{zer}(F + T)$. -/
theorem counterexample_fbfsNI_nonclosed_graph_diverges :
    let F : ℝ → ℝ := 0
    let T : ℝ → Set ℝ := fun x ↦ if x ≤ 1 then {x} else {x - 1}
    let L : ℝ := 1
    let η : ℝ := 1 / 2
    let β : ℝ := 1
    let x : ℕ → ℝ := fun k ↦ 1 + (2 / 3 : ℝ) ^ k
    let y : ℕ → ℝ := fun k ↦ 1 + (2 / 3 : ℝ) ^ (k + 1)
    let ζ : ℕ → ℝ := fun k ↦ (2 / 3 : ℝ) ^ (k + 1)
    IsLipschitzOp L F ∧
    MonotoneOperator.zeroSet (compositeOp F T) = {0} ∧
    IsStarCoHypomonotoneAt 0 (compositeOp F T) 0 ∧
    (∀ u : ℝ, (MonotoneOperator.setResolvent T η u).Nonempty) ∧
    (∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k)) ∧
    Tendsto x atTop (𝓝 1) ∧
    (1 : ℝ) ∉ MonotoneOperator.zeroSet (compositeOp F T) := by
  intro F T L η β x y ζ
  have hzer : MonotoneOperator.zeroSet (compositeOp F T) = {0} := by
    ext u
    rw [mem_zeroSet_compositeOp_iff]
    simp only [F, Pi.zero_apply, neg_zero, T, mem_singleton_iff]
    by_cases hu : u ≤ 1
    · simp [hu, eq_comm]
    · simp only [hu, ite_false, mem_singleton_iff]
      constructor
      · intro h; linarith
      · intro h; subst h; norm_num at hu
  have hstar : IsStarCoHypomonotoneAt 0 (compositeOp F T) 0 := by
    intro u w hw
    rw [mem_compositeOp_iff] at hw
    rcases hw with ⟨ξ, hξ, rfl⟩
    simp only [F, Pi.zero_apply, zero_add, zero_mul, neg_zero, sub_zero,
      RCLike.inner_apply, conj_trivial]
    by_cases hu : u ≤ 1
    · have heq : ξ = u := by simpa [T, hu] using hξ
      subst heq; nlinarith
    · have heq : ξ = u - 1 := by simpa [T, hu] using hξ
      subst heq; push Not at hu; nlinarith
  have hdom : ∀ u : ℝ, (MonotoneOperator.setResolvent T η u).Nonempty := by
    intro u
    simp only [Set.nonempty_def, MonotoneOperator.mem_setResolvent_iff]
    by_cases hu : u ≤ 3 / 2
    · refine ⟨2 * u / 3, 2 * u / 3, ?_, ?_⟩
      · simp [T, show 2 * u / 3 ≤ 1 by linarith]
      · simp only [η, smul_eq_mul]; ring
    · refine ⟨(2 * u + 1) / 3, (2 * u + 1) / 3 - 1, ?_, ?_⟩
      · simp [T, show ¬ ((2 * u + 1) / 3 ≤ 1) by linarith]
      · simp only [η, smul_eq_mul]; ring
  have hstep : ∀ k, IsFBFS2Step F T η β (x k) (y k) (x (k + 1)) (F (x k)) (ζ k) := by
    intro k
    have hp : (0 : ℝ) < (2 / 3 : ℝ) ^ (k + 1) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp only [T, y, show ¬ (1 + (2 / 3 : ℝ) ^ (k + 1) ≤ 1) by linarith, ite_false,
        mem_singleton_iff, ζ]
      ring
    · simp only [x, y, ζ, F, Pi.zero_apply, zero_add, η, β, div_one, pow_succ', smul_eq_mul]
      ring
    · simp only [x, y, F, Pi.zero_apply, sub_zero, β, one_smul]
      ring
  have hlim : Tendsto x atTop (𝓝 1) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [x, add_zero] using tendsto_const_nhds.add hpow
  refine ⟨fun u v ↦ by simp only [F, Pi.zero_apply, sub_zero, norm_zero]; positivity,
    hzer, hstar, hdom, hstep, hlim, ?_⟩
  rw [hzer]; norm_num

/-- Counterexample for Section 5, Theorem 5.1(b) (`\label{th:FBFS4NI_convergence}`, eq.
`\label{eq:FBFS4NI_stepsize}`; see `README.md`, `## Formalization Notes`):
at the exact endpoint $L\rho = (2\sqrt{3} - 3)/24$ on `EuclideanSpace ℝ (Fin 2)` with $L = 1$, the
discriminant $1 - 48 L\rho (4L\rho + 1)$ vanishes, so the strict stepsize interval in
`\eqref{eq:FBFS4NI_stepsize}` is empty and $\beta\eta - 4\beta^2\rho - 3(4L\rho + 1)L\eta^2 \le 0$
for every $\eta \in \mathbb{R}$. -/
theorem counterexample_pfbfsNI_discriminant_endpoint :
    let L : ℝ := 1
    let ρ : ℝ := (2 * Real.sqrt 3 - 3) / 24
    let b : ℝ := Real.sqrt (1 - ρ ^ 2)
    let F := rotMat2 (-ρ) b
    let β : ℝ := 1
    0 ≤ ρ ∧
    IsLipschitzOp L F ∧
    IsCoHypomonotone ρ F ∧
    F 0 = 0 ∧
    L * ρ ≤ (2 * Real.sqrt 3 - 3) / 24 ∧
    1 - 48 * (L * ρ) * (4 * (L * ρ) + 1) = 0 ∧
    (∀ η : ℝ, ¬ ((β * (1 - Real.sqrt (1 - 48 * (L * ρ) * (4 * (L * ρ) + 1)))) /
          (6 * L * (4 * (L * ρ) + 1)) < η ∧
        η < (β * (1 + Real.sqrt (1 - 48 * (L * ρ) * (4 * (L * ρ) + 1)))) /
          (6 * L * (4 * (L * ρ) + 1)))) ∧
    (∀ η : ℝ, β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2 ≤ 0) := by
  intro L ρ b F β
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : 3 / 2 < Real.sqrt 3 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hs3_hi : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hρ_nn : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ_lt1 : ρ ^ 2 ≤ 1 := by
    have hρ_lt : ρ < 1 := by simp only [ρ]; linarith
    nlinarith
  have hab : (-ρ) ^ 2 + b ^ 2 = 1 := by rw [neg_sq, Real.sq_sqrt (by linarith)]; ring
  have hdisc : 1 - 48 * (L * ρ) * (4 * (L * ρ) + 1) = 0 := by
    simp only [L, ρ]; ring_nf; rw [hsq3]; norm_num
  refine ⟨hρ_nn, rotMat2_lipschitz_one hab, rotMat2_cohypomonotone rfl hab,
    rotMat2_apply_zeroVec _ _, by norm_num [L, ρ], hdisc, ?_, ?_⟩
  · intro η ⟨h1, h2⟩
    simp [hdisc] at h1 h2
    linarith
  · intro η
    have h4L : 0 < 4 * L * ρ + 1 := by positivity
    have hid : 48 * (L * ρ) * (4 * (L * ρ) + 1) = 1 := by linarith
    have hmul :
        -(12 * (4 * L * ρ + 1) * (β * η - 4 * β ^ 2 * ρ - 3 * (4 * L * ρ + 1) * L * η ^ 2)) =
          (6 * (4 * L * ρ + 1) * η - 1) ^ 2 +
            (48 * ρ * (4 * L * ρ + 1) - 1) := by
      simp only [L, β]; ring
    have hzero : 48 * ρ * (4 * L * ρ + 1) - 1 = 0 := by simp only [L] at hid; linarith
    rw [hzero, add_zero] at hmul
    nlinarith [sq_nonneg (6 * (4 * L * ρ + 1) * η - 1)]

end Section5Counterexamples

end Papers.arxiv_2303_17192
