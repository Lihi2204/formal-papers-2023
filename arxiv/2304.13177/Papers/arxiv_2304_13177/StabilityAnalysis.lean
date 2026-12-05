module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Yen Ngoc, Vo Anh Khoa, "An
   explicit Fourier-Klibanov method for an age-dependent tumor growth model of Gompertz type",
   arXiv:2304.13177, https://arxiv.org/abs/2304.13177. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13177.CharacteristicScheme
public import Papers.arxiv_2304_13177.FourierKlibanovBasis

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stability and Boundedness Analysis of the Explicit Characteristic Scheme

This module formalizes Section 3 of Ngoc and Khoa (`arXiv:2304.13177`):

1. **Nonlinear Bihari–Gronwall–Bellman–Ou-Iang primitive $\Phi(f)$**: we define
   $\Phi(f) = \ln\left(\frac{2f}{f+1}\right)$ on $(0, \infty)$ and its explicit inverse
   $\Phi^{-1}(y) = \frac{e^y}{2 - e^y} = (2e^{-y} - 1)^{-1}$ on $(-\infty, \ln 2)$, establish
   strict monotonicity and the discrete increment bound
   $\Phi(z_2) - \Phi(z_1) \le \frac{z_2 - z_1}{z_1 + z_1^2}$ for $0 < z_1 \le z_2$, and prove the
   discrete quadratic comparison inequality `discrete_bihari_quadratic_bound`.
2. **Uniform $2$-norm boundedness (`\label{thm:2}`, Theorem 1)**: under the initial/boundary
   bound $\max(\max_{j \le K} \|V_j^0\|_2, \max_{i \le M} \|V_0^i\|_2) \le C$ and the CFL-type
   time-step restriction $\Delta t \|S_N^{-1}\|_F \sum_{i \le M, j \le K} P_j^i \le
   \ln\left(\frac{C+1}{C + 1/2}\right)$, every discrete iterate remains in the ball
   $\|V_j^i\|_2 \le 2C$.
3. **Continuous dependence / $2$-norm stability (`discrete_stability_ge`, `discrete_stability_lt`,
   repaired Theorem 2)**: for any two discrete solutions $V_j^i, \tilde{V}_j^i$ satisfying the
   hypotheses of Theorem 1, the difference $W_j^i = V_j^i - \tilde{V}_j^i$ satisfies the sharp
   discrete Grönwall estimate
   $$\|W_j^i\|_2 \le \|W_0^{i-j}\|_2 \left(\frac{C+1}{C + 1/2}\right)^{1 + 4C} \quad (i \ge j),$$
   $$\|W_j^i\|_2 \le \|W_{j-i}^0\|_2 \left(\frac{C+1}{C + 1/2}\right)^{1 + 4C} \quad (i < j).$$
4. **Intended-domain non-vacuity (`intended_domain_scheme_witness`)**: explicit construction of a
   non-degenerate $N = 2$ Fourier–Klibanov characteristic scheme with nonzero linear and quadratic
   coefficients and nontrivial boundary data satisfying all hypotheses of Theorems 1 and 2.

## Main declarations

* `bihariPhi`, `bihariPhiInv`, `bihariPhiInv_eq_inv_form`, `bihariPhi_strictMonoOn`,
  `bihariPhiInv_bihariPhi`, `bihariPhi_bihariPhiInv`, `bihariPhi_sub_le`,
  `discrete_bihari_quadratic_bound`, `discrete_bihari_le_two_mul`: nonlinear comparison function
  $\Phi$ and discrete Gronwall–Bellman–Ou-Iang inequality.
* `uniform_discrete_bound`: Theorem 1, uniform $2$-norm bound
  $\|V_j^i\|_2 \le 2C$.
* `discrete_gronwall_sum_le`, `discrete_stability_ge`, `discrete_stability_lt`,
  `discrete_stability_unified`: sharp exponential stability estimates for
  $W_j^i = V_j^i - \tilde{V}_j^i$.
* `intended_domain_scheme_witness`: concrete non-degenerate $N = 2$ joint satisfiability witness.

## Source correspondence

* `prob.tex`, Section 3 (`\label{thm:2}`, lines 469–475, Theorem 2 on lines 506–512).

## Formalization Notes

* In `\label{thm:2}` (`prob.tex`, line 430), the second initial-data norm bound is printed as
  $\max_{i \ge 0} |V_i^0|_2 \le C$ (repeating the age-axis notation $V_j^0$) instead of the
  time-axis boundary bound $\max_{i \ge 0} |V_0^i|_2 \le C$ used in `\label{3.7}` (line 457).
* In Theorem 2 (`prob.tex`, line 510 and line 538), the discrete Grönwall / Salem–Raslan step
  replaces $\exp((1 + 4C)\ln(\frac{C+1}{C+1/2})) = (\frac{C+1}{C+1/2})^{1+4C}$ by its first-order
  linearization $1 + (1 + 4C)\ln(\frac{C+1}{C+1/2})$ and sums the two disjoint characteristic
  boundary norms $|W_0^{i-j}|_2 + |W_{j-i}^0|_2$; see `README.md#formalization-notes` and
  `Papers/arxiv_2304_13177/ErrataCounterexamples.lean`.
-/

@[expose] public section

open Real Finset Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2304_13177

/-! ### Nonlinear comparison primitive $\Phi(f)$ and discrete Bihari inequality -/

section BihariComparison

/-- Nonlinear Bihari comparison primitive $\Phi(f) = \ln\left(\frac{2f}{f+1}\right)$
(`prob.tex`, line 469). -/
noncomputable def bihariPhi (f : ℝ) : ℝ :=
  Real.log (2 * f / (f + 1))

/-- Explicit inverse $\Phi^{-1}(y) = \frac{e^y}{2 - e^y}$ on $(-\infty, \ln 2)$
(`prob.tex`, line 475). -/
noncomputable def bihariPhiInv (y : ℝ) : ℝ :=
  Real.exp y / (2 - Real.exp y)

lemma bihariPhi_def (f : ℝ) : bihariPhi f = Real.log (2 * f / (f + 1)) := rfl

lemma bihariPhiInv_def (y : ℝ) : bihariPhiInv y = Real.exp y / (2 - Real.exp y) := rfl

/-- Equivalent reciprocal form $\Phi^{-1}(y) = (2e^{-y} - 1)^{-1}$ (`prob.tex`, line 475). -/
theorem bihariPhiInv_eq_inv_form (y : ℝ) :
    bihariPhiInv y = (2 * Real.exp (-y) - 1)⁻¹ := by
  simp only [bihariPhiInv, Real.exp_neg]
  have hexp : Real.exp y ≠ 0 := Real.exp_ne_zero y
  field_simp [hexp]

/-- Strict monotonicity of $\Phi$ on $(0, \infty)$. -/
theorem bihariPhi_strictMonoOn : StrictMonoOn bihariPhi (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [bihariPhi]
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Left-inverse identity $\Phi^{-1}(\Phi(f)) = f$ for $f > 0$. -/
theorem bihariPhiInv_bihariPhi {f : ℝ} (hf : 0 < f) :
    bihariPhiInv (bihariPhi f) = f := by
  simp only [bihariPhiInv, bihariPhi]
  rw [Real.exp_log (by positivity)]
  have hf1 : f + 1 ≠ 0 := by linarith
  field_simp [hf1]
  ring

/-- Upper bound $\Phi(f) < \ln 2$ for all $f > 0$. -/
theorem bihariPhi_lt_log_two {f : ℝ} (hf : 0 < f) :
    bihariPhi f < Real.log 2 := by
  simp only [bihariPhi]
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Right-inverse identity $\Phi(\Phi^{-1}(y)) = y$ for $y < \ln 2$. -/
theorem bihariPhi_bihariPhiInv {y : ℝ} (hy : y < Real.log 2) :
    bihariPhi (bihariPhiInv y) = y := by
  have hexp_lt : Real.exp y < 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hy
  have hden : 0 < 2 - Real.exp y := by linarith
  simp only [bihariPhi, bihariPhiInv]
  have hsimp : 2 * (Real.exp y / (2 - Real.exp y)) / (Real.exp y / (2 - Real.exp y) + 1) =
      Real.exp y := by
    have hden_ne : 2 - Real.exp y ≠ 0 := hden.ne'
    field_simp [hden_ne]
    ring
  rw [hsimp, Real.log_exp]

/-- Threshold identity $\Phi(C) + \ln\left(\frac{C + 1}{C + 1/2}\right) = \Phi(2C)$ for $C > 0$. -/
theorem bihariPhi_two_mul_eq {C : ℝ} (hC : 0 < C) :
    bihariPhi C + Real.log ((C + 1) / (C + 1 / 2)) = bihariPhi (2 * C) := by
  simp only [bihariPhi]
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  have hC1 : C + 1 ≠ 0 := by linarith
  have hC2 : C + 1 / 2 ≠ 0 := by linarith
  have h2C1 : 2 * C + 1 ≠ 0 := by linarith
  field_simp [hC1, hC2, h2C1]

/-- Discrete increment inequality for $\Phi$: for $0 < z_1 \le z_2$,
$\Phi(z_2) - \Phi(z_1) \le \frac{z_2 - z_1}{z_1 + z_1^2}$. -/
theorem bihariPhi_sub_le {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ ≤ z₂) :
    bihariPhi z₂ - bihariPhi z₁ ≤ (z₂ - z₁) / (z₁ + z₁ ^ 2) := by
  have hz₂ : 0 < z₂ := lt_of_lt_of_le hz₁ hz
  simp only [bihariPhi]
  rw [← Real.log_div (by positivity) (by positivity)]
  have hratio : (2 * z₂ / (z₂ + 1)) / (2 * z₁ / (z₁ + 1)) =
      1 + (z₂ - z₁) / (z₁ * (z₂ + 1)) := by
    have hz1_ne : z₁ ≠ 0 := hz₁.ne'
    have h1 : z₁ + 1 ≠ 0 := by linarith
    have h2 : z₂ + 1 ≠ 0 := by linarith
    field_simp [hz1_ne, h1, h2]
    ring
  rw [hratio]
  have hpos_arg : 0 < 1 + (z₂ - z₁) / (z₁ * (z₂ + 1)) := by
    have : 0 ≤ (z₂ - z₁) / (z₁ * (z₂ + 1)) := div_nonneg (by linarith) (by positivity)
    linarith
  calc Real.log (1 + (z₂ - z₁) / (z₁ * (z₂ + 1)))
    _ ≤ (1 + (z₂ - z₁) / (z₁ * (z₂ + 1))) - 1 := Real.log_le_sub_one_of_pos hpos_arg
    _ = (z₂ - z₁) / (z₁ * (z₂ + 1)) := by ring
    _ ≤ (z₂ - z₁) / (z₁ * (z₁ + 1)) := by
        gcongr
    _ = (z₂ - z₁) / (z₁ + z₁ ^ 2) := by ring

/-- Discrete Gronwall–Bellman–Ou-Iang inequality (`\label{3.8}`, line 464):
if $C > 0$, $\alpha_r \ge 0$, and $0 \le y_r \le C + \sum_{s < r} \alpha_s (y_s + y_s^2)$ for all
$r \le k$, then $\Phi\left(C + \sum_{s < k} \alpha_s (y_s + y_s^2)\right) \le
\Phi(C) + \sum_{r < k} \alpha_r$. -/
theorem discrete_bihari_quadratic_bound {C : ℝ} (hC : 0 < C) {α y : ℕ → ℝ}
    (hα : ∀ r, 0 ≤ α r) (hy_nn : ∀ r, 0 ≤ y r)
    (hy : ∀ r, y r ≤ C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2)) :
    ∀ k : ℕ,
      bihariPhi (C + ∑ s ∈ Finset.range k, α s * (y s + y s ^ 2)) ≤
        bihariPhi C + ∑ r ∈ Finset.range k, α r
  | 0 => by simp
  | k + 1 => by
    let z : ℕ → ℝ := fun r ↦ C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2)
    have hz_pos : ∀ r, 0 < z r := by
      intro r
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2) :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (hα s) (by nlinarith [hy_nn s])
      dsimp [z]
      linarith
    have hz_step : z (k + 1) - z k = α k * (y k + y k ^ 2) := by
      simp [z, Finset.sum_range_succ]
    have hzk_le : z k ≤ z (k + 1) := by
      have : 0 ≤ α k * (y k + y k ^ 2) := mul_nonneg (hα k) (by nlinarith [hy_nn k])
      linarith
    have hyk_le : y k + y k ^ 2 ≤ z k + z k ^ 2 := by
      have hyk : y k ≤ z k := hy k
      nlinarith [hy_nn k, hz_pos k]
    have hphi_step : bihariPhi (z (k + 1)) - bihariPhi (z k) ≤ α k := by
      calc bihariPhi (z (k + 1)) - bihariPhi (z k)
        _ ≤ (z (k + 1) - z k) / (z k + z k ^ 2) := bihariPhi_sub_le (hz_pos k) hzk_le
        _ = (α k * (y k + y k ^ 2)) / (z k + z k ^ 2) := by rw [hz_step]
        _ ≤ (α k * (z k + z k ^ 2)) / (z k + z k ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyk_le (hα k))
              (by nlinarith [hz_pos k])
        _ = α k := by
            have hden : z k + z k ^ 2 ≠ 0 := by nlinarith [hz_pos k]
            exact mul_div_cancel_right₀ (α k) hden
    have ih := discrete_bihari_quadratic_bound hC hα hy_nn hy k
    dsimp [z] at hphi_step
    have hsum_α : ∑ r ∈ Finset.range (k + 1), α r = (∑ r ∈ Finset.range k, α r) + α k :=
      Finset.sum_range_succ α k
    linarith

/-- Corollary of `discrete_bihari_quadratic_bound` on a finite prefix `r ≤ m`: under
$\sum_{r < m} \alpha_r \le \ln\left(\frac{C+1}{C + 1/2}\right)$, we have $y_m \le 2C$. -/
theorem discrete_bihari_le_two_mul {C : ℝ} (hC : 0 < C) {α y : ℕ → ℝ} {m : ℕ}
    (hα : ∀ r < m, 0 ≤ α r) (hy_nn : ∀ r ≤ m, 0 ≤ y r)
    (hy : ∀ r ≤ m, y r ≤ C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2))
    (hsum : ∑ r ∈ Finset.range m, α r ≤ Real.log ((C + 1) / (C + 1 / 2))) :
    y m ≤ 2 * C := by
  let α' : ℕ → ℝ := fun r ↦ if r < m then α r else 0
  let y' : ℕ → ℝ := fun r ↦ if r ≤ m then y r else 0
  have hα'_nn : ∀ r, 0 ≤ α' r := by
    intro r
    dsimp [α']
    split_ifs with hr
    · exact hα r hr
    · exact le_rfl
  have hy'_nn : ∀ r, 0 ≤ y' r := by
    intro r
    dsimp [y']
    split_ifs with hr
    · exact hy_nn r hr
    · exact le_rfl
  have hy'_rec : ∀ r, y' r ≤ C + ∑ s ∈ Finset.range r, α' s * (y' s + y' s ^ 2) := by
    intro r
    dsimp [y']
    split_ifs with hr
    · refine (hy r hr).trans (add_le_add le_rfl ?_)
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsm : s < m := lt_of_lt_of_le (Finset.mem_range.mp hs) hr
      have hsm' : s ≤ m := le_of_lt hsm
      simp [α', hsm, hsm']
    · have hsum_nn : 0 ≤ ∑ s ∈ Finset.range r, α' s * (y' s + y' s ^ 2) :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (hα'_nn s) (by nlinarith [hy'_nn s])
      linarith
  have hsum_eq : ∑ r ∈ Finset.range m, α' r = ∑ r ∈ Finset.range m, α r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [α', Finset.mem_range.mp hr]
  let zm : ℝ := C + ∑ s ∈ Finset.range m, α' s * (y' s + y' s ^ 2)
  have hzm_pos : 0 < zm := by
    have : 0 ≤ ∑ s ∈ Finset.range m, α' s * (y' s + y' s ^ 2) :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hα'_nn s) (by nlinarith [hy'_nn s])
    dsimp [zm]
    linarith
  have hphi_le : bihariPhi zm ≤ bihariPhi (2 * C) := by
    calc bihariPhi zm
      _ ≤ bihariPhi C + ∑ r ∈ Finset.range m, α' r :=
          discrete_bihari_quadratic_bound hC hα'_nn hy'_nn hy'_rec m
      _ = bihariPhi C + ∑ r ∈ Finset.range m, α r := by rw [hsum_eq]
      _ ≤ bihariPhi C + Real.log ((C + 1) / (C + 1 / 2)) := by gcongr
      _ = bihariPhi (2 * C) := bihariPhi_two_mul_eq hC
  have hzm_le : zm ≤ 2 * C := by
    by_contra hgt
    push Not at hgt
    have hlt := bihariPhi_strictMonoOn (Set.mem_Ioi.mpr (by positivity) : (2 * C) ∈ Set.Ioi 0)
      hzm_pos hgt
    linarith
  have hym : y' m ≤ zm := hy'_rec m
  simpa [y'] using hym.trans hzm_le

end BihariComparison

/-! ### Theorem 1: Uniform $2$-norm boundedness -/

section UniformBoundedness

private lemma characteristic_sum_ge_le_grid {P : ℕ → ℕ → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {M K i j : ℕ} (hi : i ≤ M) (hj : j ≤ K) (hij : j ≤ i) :
    ∑ r ∈ Finset.range j, P (r + (i - j)) r ≤
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q := by
  have h1 : ∀ r ∈ Finset.range j, P (r + (i - j)) r ≤
      ∑ p ∈ Finset.range (M + 1), P p r := by
    intro r hr
    have hrj : r < j := Finset.mem_range.mp hr
    refine Finset.single_le_sum (fun p _ ↦ hP p r) ?_
    rw [Finset.mem_range]
    omega
  calc ∑ r ∈ Finset.range j, P (r + (i - j)) r
    _ ≤ ∑ r ∈ Finset.range j, ∑ p ∈ Finset.range (M + 1), P p r := Finset.sum_le_sum h1
    _ ≤ ∑ q ∈ Finset.range (K + 1), ∑ p ∈ Finset.range (M + 1), P p q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun q _ _ ↦ Finset.sum_nonneg fun p _ ↦ hP p q)
    _ = ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q := Finset.sum_comm

private lemma characteristic_sum_lt_le_grid {P : ℕ → ℕ → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {M K i j : ℕ} (hi : i ≤ M) (hj : j ≤ K) (hij : i < j) :
    ∑ r ∈ Finset.range i, P r (r + (j - i)) ≤
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q := by
  have h1 : ∀ r ∈ Finset.range i, P r (r + (j - i)) ≤
      ∑ q ∈ Finset.range (K + 1), P r q := by
    intro r hr
    have hri : r < i := Finset.mem_range.mp hr
    refine Finset.single_le_sum (fun q _ ↦ hP r q) ?_
    rw [Finset.mem_range]
    omega
  calc ∑ r ∈ Finset.range i, P r (r + (j - i))
    _ ≤ ∑ r ∈ Finset.range i, ∑ q ∈ Finset.range (K + 1), P r q := Finset.sum_le_sum h1
    _ ≤ ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun p _ _ ↦ Finset.sum_nonneg fun q _ ↦ hP p q)

/-- **Theorem 1 (`\label{thm:2}`, `prob.tex`, lines 426–446)**:
if $S_N$ is invertible, the boundary data satisfy $\|V_0^j\|_2 \le C$ and $\|V_i^0\|_2 \le C$,
$\|\mathbb{K}_j^i\|_F + \sum_{m=1}^N \|\mathbb{G}_{m,j}^i\|_F \le P_j^i$, and the time step
$\Delta t \ge 0$ satisfies $\Delta t \|S_N^{-1}\|_F \sum_{i \le M} \sum_{j \le K} P_j^i \le
\ln\left(\frac{C + 1}{C + 1/2}\right)$, then every discrete iterate satisfies
$\|V_j^i\|_2 \le 2C$. -/
theorem uniform_discrete_bound {N M K : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    {dt C : ℝ} (hdt : 0 ≤ dt) (hC : 0 < C)
    {KMat : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {GMat : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt KMat GMat V)
    (hinit_age : ∀ j ≤ K, ‖V 0 j‖ ≤ C)
    (hinit_time : ∀ i ≤ M, ‖V i 0‖ ≤ C)
    {P : ℕ → ℕ → ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_bound : ∀ i ≤ M, ∀ j ≤ K, ‖KMat i j‖ + ∑ m : Fin N, ‖GMat i j m‖ ≤ P i j)
    (hCFL : dt * ‖S⁻¹‖ * ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q ≤
      Real.log ((C + 1) / (C + 1 / 2))) :
    ∀ i ≤ M, ∀ j ≤ K, ‖V i j‖ ≤ 2 * C := by
  intro i hi j hj
  by_cases hij : j ≤ i
  · let d : ℕ := i - j
    let y : ℕ → ℝ := fun r ↦ ‖V (r + d) r‖
    let α : ℕ → ℝ := fun r ↦ dt * ‖S⁻¹‖ * P (r + d) r
    have hα_nn : ∀ r < j, 0 ≤ α r := fun r _ ↦
      mul_nonneg (mul_nonneg hdt (norm_nonneg _)) (hP_nn _ _)
    have hy_nn : ∀ r ≤ j, 0 ≤ y r := fun r _ ↦ norm_nonneg _
    have hy_rec : ∀ r ≤ j, y r ≤ C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2) := by
      intro r hrj
      have hchar := characteristic_explicit_ge hS hsol (i := r + d) (j := r) (by omega)
      have hdiff_eq : (r + d) - r = d := Nat.add_sub_cancel_left r d
      rw [hdiff_eq] at hchar
      calc y r
        _ = ‖V (r + d) r‖ := rfl
        _ = ‖V d 0 + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
              schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s)).ofLp)‖ := by
            rw [hchar]
        _ ≤ ‖V d 0‖ + ‖dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
              schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s)).ofLp)‖ :=
            norm_add_le _ _
        _ ≤ C + dt * (‖S⁻¹‖ * ‖∑ s ∈ Finset.range r,
              schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s)‖) := by
            refine add_le_add (hinit_time d (by omega)) ?_
            rw [norm_smul, Real.norm_of_nonneg hdt]
            gcongr
            exact norm_mulVec_le_frobenius S⁻¹ _
        _ ≤ C + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
              ‖schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s)‖) := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ C + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
              P (s + d) s * (y s + y s ^ 2)) := by
            gcongr with s hs
            have hsr : s < r := Finset.mem_range.mp hs
            exact norm_schemeNonlinOp_le (hP_bound (s + d) (by omega) s (by omega)) (V (s + d) s)
        _ = C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2) := by
            simp only [α, Finset.mul_sum, mul_assoc]
    have hsum_le : ∑ r ∈ Finset.range j, α r ≤ Real.log ((C + 1) / (C + 1 / 2)) := by
      calc ∑ r ∈ Finset.range j, α r
        _ = dt * ‖S⁻¹‖ * ∑ r ∈ Finset.range j, P (r + d) r := by
            simp only [α, Finset.mul_sum]
        _ ≤ dt * ‖S⁻¹‖ *
              ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q := by
            gcongr
            exact characteristic_sum_ge_le_grid hP_nn hi hj hij
        _ ≤ Real.log ((C + 1) / (C + 1 / 2)) := hCFL
    have hres := discrete_bihari_le_two_mul hC hα_nn hy_nn hy_rec hsum_le
    dsimp [y, d] at hres
    rwa [Nat.add_sub_of_le hij] at hres
  · push Not at hij
    let d : ℕ := j - i
    let y : ℕ → ℝ := fun r ↦ ‖V r (r + d)‖
    let α : ℕ → ℝ := fun r ↦ dt * ‖S⁻¹‖ * P r (r + d)
    have hα_nn : ∀ r < i, 0 ≤ α r := fun r _ ↦
      mul_nonneg (mul_nonneg hdt (norm_nonneg _)) (hP_nn _ _)
    have hy_nn : ∀ r ≤ i, 0 ≤ y r := fun r _ ↦ norm_nonneg _
    have hy_rec : ∀ r ≤ i, y r ≤ C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2) := by
      intro r hri
      have hchar := characteristic_explicit_lt hS hsol (i := r) (j := r + d) (by omega)
      have hdiff_eq : (r + d) - r = d := Nat.add_sub_cancel_left r d
      rw [hdiff_eq] at hchar
      calc y r
        _ = ‖V r (r + d)‖ := rfl
        _ = ‖V 0 d + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
              schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d))).ofLp)‖ := by
            rw [hchar]
        _ ≤ ‖V 0 d‖ + ‖dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
              schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d))).ofLp)‖ :=
            norm_add_le _ _
        _ ≤ C + dt * (‖S⁻¹‖ * ‖∑ s ∈ Finset.range r,
              schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d))‖) := by
            refine add_le_add (hinit_age d (by omega)) ?_
            rw [norm_smul, Real.norm_of_nonneg hdt]
            gcongr
            exact norm_mulVec_le_frobenius S⁻¹ _
        _ ≤ C + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
              ‖schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d))‖) := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ C + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
              P s (s + d) * (y s + y s ^ 2)) := by
            gcongr with s hs
            have hsr : s < r := Finset.mem_range.mp hs
            exact norm_schemeNonlinOp_le (hP_bound s (by omega) (s + d) (by omega)) (V s (s + d))
        _ = C + ∑ s ∈ Finset.range r, α s * (y s + y s ^ 2) := by
            simp only [α, Finset.mul_sum, mul_assoc]
    have hsum_le : ∑ r ∈ Finset.range i, α r ≤ Real.log ((C + 1) / (C + 1 / 2)) := by
      calc ∑ r ∈ Finset.range i, α r
        _ = dt * ‖S⁻¹‖ * ∑ r ∈ Finset.range i, P r (r + d) := by
            simp only [α, Finset.mul_sum]
        _ ≤ dt * ‖S⁻¹‖ *
              ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q := by
            gcongr
            exact characteristic_sum_lt_le_grid hP_nn hi hj hij
        _ ≤ Real.log ((C + 1) / (C + 1 / 2)) := hCFL
    have hres := discrete_bihari_le_two_mul hC hα_nn hy_nn hy_rec hsum_le
    dsimp [y, d] at hres
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hij)] at hres

end UniformBoundedness

/-! ### Theorem 2: Continuous dependence / $2$-norm stability estimate -/

section DiscreteStability

/-- Elementary discrete Grönwall inequality in summation form: if $0 \le w_0$, $\beta_r \ge 0$, and
$w_k \le w_0 + \sum_{r < k} \beta_r w_r$ for all $k \le m$, then
$w_m \le w_0 \exp\left(\sum_{r < m} \beta_r\right)$. -/
theorem discrete_gronwall_sum_le {β w : ℕ → ℝ} {m : ℕ}
    (hw₀ : 0 ≤ w 0) (hβ : ∀ r < m, 0 ≤ β r) (hw_nn : ∀ r ≤ m, 0 ≤ w r)
    (hw : ∀ r ≤ m, w r ≤ w 0 + ∑ s ∈ Finset.range r, β s * w s) :
    w m ≤ w 0 * Real.exp (∑ r ∈ Finset.range m, β r) := by
  let β' : ℕ → ℝ := fun r ↦ if r < m then β r else 0
  let w' : ℕ → ℝ := fun r ↦ if r ≤ m then w r else 0
  have hβ'_nn : ∀ r, 0 ≤ β' r := fun r ↦ by
    dsimp [β']
    split_ifs with hr
    · exact hβ r hr
    · exact le_rfl
  have hw'_nn : ∀ r, 0 ≤ w' r := fun r ↦ by
    dsimp [w']
    split_ifs with hr
    · exact hw_nn r hr
    · exact le_rfl
  have hw'_rec : ∀ r, w' r ≤ w 0 + ∑ s ∈ Finset.range r, β' s * w' s := by
    intro r
    dsimp [w']
    split_ifs with hr
    · refine (hw r hr).trans (add_le_add le_rfl ?_)
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsm : s < m := lt_of_lt_of_le (Finset.mem_range.mp hs) hr
      simp [β', hsm, le_of_lt hsm]
    · have : 0 ≤ ∑ s ∈ Finset.range r, β' s * w' s :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ'_nn s) (hw'_nn s)
      linarith
  have hB : ∀ k : ℕ, w 0 + ∑ s ∈ Finset.range k, β' s * w' s ≤
      w 0 * Real.exp (∑ r ∈ Finset.range k, β' r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hwk : w' k ≤ w 0 + ∑ s ∈ Finset.range k, β' s * w' s := hw'_rec k
      have hnonneg : 0 ≤ w 0 + ∑ s ∈ Finset.range k, β' s * w' s :=
        add_nonneg hw₀ (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ'_nn s) (hw'_nn s))
      have hstep : w 0 + ∑ s ∈ Finset.range (k + 1), β' s * w' s ≤
          (1 + β' k) * (w 0 + ∑ s ∈ Finset.range k, β' s * w' s) := by
        rw [Finset.sum_range_succ]
        have hβk : 0 ≤ β' k := hβ'_nn k
        nlinarith
      calc w 0 + ∑ s ∈ Finset.range (k + 1), β' s * w' s
        _ ≤ (1 + β' k) * (w 0 + ∑ s ∈ Finset.range k, β' s * w' s) := hstep
        _ ≤ Real.exp (β' k) * (w 0 * Real.exp (∑ r ∈ Finset.range k, β' r)) :=
            mul_le_mul (add_comm 1 (β' k) ▸ Real.add_one_le_exp (β' k)) ih hnonneg
              (Real.exp_nonneg _)
        _ = w 0 * Real.exp (∑ r ∈ Finset.range (k + 1), β' r) := by
            rw [Finset.sum_range_succ, Real.exp_add]
            ring
  have hsum_eq : ∑ r ∈ Finset.range m, β' r = ∑ r ∈ Finset.range m, β r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [β', Finset.mem_range.mp hr]
  have hwm : w' m ≤ w 0 * Real.exp (∑ r ∈ Finset.range m, β r) := by
    rw [← hsum_eq]
    exact (hw'_rec m).trans (hB m)
  simpa [w'] using hwm

private lemma exp_amplification_eq_rpow {C : ℝ} (hC : 0 < C) :
    Real.exp ((1 + 4 * C) * Real.log ((C + 1) / (C + 1 / 2))) =
      ((C + 1) / (C + 1 / 2)) ^ (1 + 4 * C) := by
  rw [mul_comm, Real.rpow_def_of_pos (by positivity)]

private lemma inv_mulVec_sub_sum {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (X₀ Y₀ : EuclideanSpace ℝ (Fin N)) (r : ℕ) (f g : ℕ → EuclideanSpace ℝ (Fin N)) :
    (X₀ + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r, f s).ofLp)) -
      (Y₀ + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r, g s).ofLp)) =
    (X₀ - Y₀) + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r, (f s - g s)).ofLp) := by
  ext m
  have hsum : (∑ x ∈ Finset.range r, ((f x).ofLp - (g x).ofLp)) =
      (∑ x ∈ Finset.range r, (f x).ofLp) - (∑ x ∈ Finset.range r, (g x).ofLp) := by
    ext k
    simp [Finset.sum_sub_distrib]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sub,
    WithLp.ofLp_sum]
  rw [hsum, Matrix.mulVec_sub, Pi.sub_apply]
  ring

/-- **Repaired Theorem 2 (`prob.tex`, Section 3, lines 506–512), case $i \ge j$**:
under the assumptions of Theorem 1, the difference $W_j^i = V_j^i - \tilde{V}_j^i$
between two discrete solutions satisfies
$$\|W_j^i\|_2 \le \|W_0^{i-j}\|_2 \left(\frac{C + 1}{C + 1 / 2}\right)^{1 + 4C}.$$ -/
theorem discrete_stability_ge {N M K : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    {dt C : ℝ} (hdt : 0 ≤ dt) (hC : 0 < C)
    {KMat : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {GMat : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V V' : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt KMat GMat V)
    (hsol' : IsCharacteristicSchemeSolution S dt KMat GMat V')
    (hinit_age : ∀ j ≤ K, ‖V 0 j‖ ≤ C)
    (hinit_time : ∀ i ≤ M, ‖V i 0‖ ≤ C)
    (hinit_age' : ∀ j ≤ K, ‖V' 0 j‖ ≤ C)
    (hinit_time' : ∀ i ≤ M, ‖V' i 0‖ ≤ C)
    {P : ℕ → ℕ → ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_bound : ∀ i ≤ M, ∀ j ≤ K, ‖KMat i j‖ + ∑ m : Fin N, ‖GMat i j m‖ ≤ P i j)
    (hCFL : dt * ‖S⁻¹‖ * ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q ≤
      Real.log ((C + 1) / (C + 1 / 2)))
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ K) (hij : j ≤ i) :
    ‖V i j - V' i j‖ ≤ ‖V (i - j) 0 - V' (i - j) 0‖ * ((C + 1) / (C + 1 / 2)) ^ (1 + 4 * C) := by
  have hbndV := uniform_discrete_bound hS hdt hC hsol hinit_age hinit_time hP_nn hP_bound hCFL
  have hbndV' := uniform_discrete_bound hS hdt hC hsol' hinit_age' hinit_time' hP_nn hP_bound hCFL
  let d : ℕ := i - j
  let w : ℕ → ℝ := fun r ↦ ‖V (r + d) r - V' (r + d) r‖
  let β : ℕ → ℝ := fun r ↦ dt * ‖S⁻¹‖ * (1 + 4 * C) * P (r + d) r
  have hβ_nn : ∀ r < j, 0 ≤ β r := fun r _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg hdt (norm_nonneg _)) (by linarith)) (hP_nn _ _)
  have hw_nn : ∀ r ≤ j, 0 ≤ w r := fun r _ ↦ norm_nonneg _
  have hw_rec : ∀ r ≤ j, w r ≤ w 0 + ∑ s ∈ Finset.range r, β s * w s := by
    intro r hrj
    have hchar1 := characteristic_explicit_ge hS hsol (i := r + d) (j := r) (by omega)
    have hchar2 := characteristic_explicit_ge hS hsol' (i := r + d) (j := r) (by omega)
    have hdiff_eq : (r + d) - r = d := Nat.add_sub_cancel_left r d
    rw [hdiff_eq] at hchar1 hchar2
    have hsub : V (r + d) r - V' (r + d) r =
        (V d 0 - V' d 0) + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
          (schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s) -
           schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V' (s + d) s))).ofLp) := by
      rw [hchar1, hchar2]
      exact inv_mulVec_sub_sum S dt (V d 0) (V' d 0) r
        (fun s ↦ schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s))
        (fun s ↦ schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V' (s + d) s))
    calc w r
      _ = ‖V (r + d) r - V' (r + d) r‖ := rfl
      _ = ‖(V d 0 - V' d 0) + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
            (schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s) -
             schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V' (s + d) s))).ofLp)‖ := by
          rw [hsub]
      _ ≤ ‖V d 0 - V' d 0‖ + ‖dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
            (schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s) -
             schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V' (s + d) s))).ofLp)‖ :=
          norm_add_le _ _
      _ ≤ w 0 + dt * (‖S⁻¹‖ * ‖∑ s ∈ Finset.range r,
            (schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s) -
             schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V' (s + d) s))‖) := by
          refine add_le_add (by simp [w]) ?_
          rw [norm_smul, Real.norm_of_nonneg hdt]
          gcongr
          exact norm_mulVec_le_frobenius S⁻¹ _
      _ ≤ w 0 + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
            ‖schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V (s + d) s) -
             schemeNonlinOp (KMat (s + d) s) (GMat (s + d) s) (V' (s + d) s)‖) := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ w 0 + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
            P (s + d) s * (1 + 4 * C) * w s) := by
          gcongr with s hs
          have hsr : s < r := Finset.mem_range.mp hs
          exact norm_schemeNonlinOp_sub_le
            (hP_bound (s + d) (by omega) s (by omega))
            (hbndV (s + d) (by omega) s (by omega))
            (hbndV' (s + d) (by omega) s (by omega))
      _ = w 0 + ∑ s ∈ Finset.range r, β s * w s := by
          simp only [β, Finset.mul_sum]
          refine add_left_cancel_iff.mpr (Finset.sum_congr rfl fun s _ ↦ by ring)
  have hsum_le : ∑ r ∈ Finset.range j, β r ≤
      (1 + 4 * C) * Real.log ((C + 1) / (C + 1 / 2)) := by
    calc ∑ r ∈ Finset.range j, β r
      _ = (1 + 4 * C) * (dt * ‖S⁻¹‖ * ∑ r ∈ Finset.range j, P (r + d) r) := by
          simp only [β, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ (1 + 4 * C) * (dt * ‖S⁻¹‖ *
            ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q) := by
          gcongr
          exact characteristic_sum_ge_le_grid hP_nn hi hj hij
      _ ≤ (1 + 4 * C) * Real.log ((C + 1) / (C + 1 / 2)) := by gcongr
  have hgron := discrete_gronwall_sum_le (hw_nn 0 (Nat.zero_le j)) hβ_nn hw_nn hw_rec
  have hexp_le : Real.exp (∑ r ∈ Finset.range j, β r) ≤ ((C + 1) / (C + 1 / 2)) ^ (1 + 4 * C) := by
    rw [← exp_amplification_eq_rpow hC]
    exact Real.exp_le_exp.mpr hsum_le
  have hfinal := hgron.trans (mul_le_mul_of_nonneg_left hexp_le (hw_nn 0 (Nat.zero_le j)))
  dsimp [w, d] at hfinal
  simpa [Nat.add_sub_of_le hij] using hfinal

/-- **Repaired Theorem 2 (`prob.tex`, Section 3, lines 506–512), case $i < j$**:
under the assumptions of Theorem 1, the difference $W_j^i = V_j^i - \tilde{V}_j^i$
between two discrete solutions satisfies
$$\|W_j^i\|_2 \le \|W_{j-i}^0\|_2 \left(\frac{C + 1}{C + 1 / 2}\right)^{1 + 4C}.$$ -/
theorem discrete_stability_lt {N M K : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    {dt C : ℝ} (hdt : 0 ≤ dt) (hC : 0 < C)
    {KMat : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {GMat : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V V' : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt KMat GMat V)
    (hsol' : IsCharacteristicSchemeSolution S dt KMat GMat V')
    (hinit_age : ∀ j ≤ K, ‖V 0 j‖ ≤ C)
    (hinit_time : ∀ i ≤ M, ‖V i 0‖ ≤ C)
    (hinit_age' : ∀ j ≤ K, ‖V' 0 j‖ ≤ C)
    (hinit_time' : ∀ i ≤ M, ‖V' i 0‖ ≤ C)
    {P : ℕ → ℕ → ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_bound : ∀ i ≤ M, ∀ j ≤ K, ‖KMat i j‖ + ∑ m : Fin N, ‖GMat i j m‖ ≤ P i j)
    (hCFL : dt * ‖S⁻¹‖ * ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q ≤
      Real.log ((C + 1) / (C + 1 / 2)))
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ K) (hij : i < j) :
    ‖V i j - V' i j‖ ≤ ‖V 0 (j - i) - V' 0 (j - i)‖ * ((C + 1) / (C + 1 / 2)) ^ (1 + 4 * C) := by
  have hbndV := uniform_discrete_bound hS hdt hC hsol hinit_age hinit_time hP_nn hP_bound hCFL
  have hbndV' := uniform_discrete_bound hS hdt hC hsol' hinit_age' hinit_time' hP_nn hP_bound hCFL
  let d : ℕ := j - i
  let w : ℕ → ℝ := fun r ↦ ‖V r (r + d) - V' r (r + d)‖
  let β : ℕ → ℝ := fun r ↦ dt * ‖S⁻¹‖ * (1 + 4 * C) * P r (r + d)
  have hβ_nn : ∀ r < i, 0 ≤ β r := fun r _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg hdt (norm_nonneg _)) (by linarith)) (hP_nn _ _)
  have hw_nn : ∀ r ≤ i, 0 ≤ w r := fun r _ ↦ norm_nonneg _
  have hw_rec : ∀ r ≤ i, w r ≤ w 0 + ∑ s ∈ Finset.range r, β s * w s := by
    intro r hri
    have hchar1 := characteristic_explicit_lt hS hsol (i := r) (j := r + d) (by omega)
    have hchar2 := characteristic_explicit_lt hS hsol' (i := r) (j := r + d) (by omega)
    have hdiff_eq : (r + d) - r = d := Nat.add_sub_cancel_left r d
    rw [hdiff_eq] at hchar1 hchar2
    have hsub : V r (r + d) - V' r (r + d) =
        (V 0 d - V' 0 d) + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
          (schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d)) -
           schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V' s (s + d)))).ofLp) := by
      rw [hchar1, hchar2]
      exact inv_mulVec_sub_sum S dt (V 0 d) (V' 0 d) r
        (fun s ↦ schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d)))
        (fun s ↦ schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V' s (s + d)))
    calc w r
      _ = ‖V r (r + d) - V' r (r + d)‖ := rfl
      _ = ‖(V 0 d - V' 0 d) + dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
            (schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d)) -
             schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V' s (s + d)))).ofLp)‖ := by
          rw [hsub]
      _ ≤ ‖V 0 d - V' 0 d‖ + ‖dt • WithLp.toLp 2 (S⁻¹.mulVec (∑ s ∈ Finset.range r,
            (schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d)) -
             schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V' s (s + d)))).ofLp)‖ :=
          norm_add_le _ _
      _ ≤ w 0 + dt * (‖S⁻¹‖ * ‖∑ s ∈ Finset.range r,
            (schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d)) -
             schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V' s (s + d)))‖) := by
          refine add_le_add (by simp [w]) ?_
          rw [norm_smul, Real.norm_of_nonneg hdt]
          gcongr
          exact norm_mulVec_le_frobenius S⁻¹ _
      _ ≤ w 0 + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
            ‖schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V s (s + d)) -
             schemeNonlinOp (KMat s (s + d)) (GMat s (s + d)) (V' s (s + d))‖) := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ w 0 + dt * (‖S⁻¹‖ * ∑ s ∈ Finset.range r,
            P s (s + d) * (1 + 4 * C) * w s) := by
          gcongr with s hs
          have hsr : s < r := Finset.mem_range.mp hs
          exact norm_schemeNonlinOp_sub_le
            (hP_bound s (by omega) (s + d) (by omega))
            (hbndV s (by omega) (s + d) (by omega))
            (hbndV' s (by omega) (s + d) (by omega))
      _ = w 0 + ∑ s ∈ Finset.range r, β s * w s := by
          simp only [β, Finset.mul_sum]
          refine add_left_cancel_iff.mpr (Finset.sum_congr rfl fun s _ ↦ by ring)
  have hsum_le : ∑ r ∈ Finset.range i, β r ≤
      (1 + 4 * C) * Real.log ((C + 1) / (C + 1 / 2)) := by
    calc ∑ r ∈ Finset.range i, β r
      _ = (1 + 4 * C) * (dt * ‖S⁻¹‖ * ∑ r ∈ Finset.range i, P r (r + d)) := by
          simp only [β, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ (1 + 4 * C) * (dt * ‖S⁻¹‖ *
            ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q) := by
          gcongr
          exact characteristic_sum_lt_le_grid hP_nn hi hj hij
      _ ≤ (1 + 4 * C) * Real.log ((C + 1) / (C + 1 / 2)) := by gcongr
  have hgron := discrete_gronwall_sum_le (hw_nn 0 (Nat.zero_le i)) hβ_nn hw_nn hw_rec
  have hexp_le : Real.exp (∑ r ∈ Finset.range i, β r) ≤ ((C + 1) / (C + 1 / 2)) ^ (1 + 4 * C) := by
    rw [← exp_amplification_eq_rpow hC]
    exact Real.exp_le_exp.mpr hsum_le
  have hfinal := hgron.trans (mul_le_mul_of_nonneg_left hexp_le (hw_nn 0 (Nat.zero_le i)))
  dsimp [w, d] at hfinal
  simpa [Nat.add_sub_of_le (Nat.le_of_lt hij)] using hfinal

/-- **Unified repaired Theorem 2 (`prob.tex`, lines 506–512)**:
combining the two characteristic regimes $i \ge j$ and $i < j$ with the repaired exponential
stability amplification factor $\left(\frac{C + 1}{C + 1 / 2}\right)^{1 + 4C}$. -/
theorem discrete_stability_unified {N M K : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    {dt C : ℝ} (hdt : 0 ≤ dt) (hC : 0 < C)
    {KMat : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {GMat : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ}
    {V V' : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hsol : IsCharacteristicSchemeSolution S dt KMat GMat V)
    (hsol' : IsCharacteristicSchemeSolution S dt KMat GMat V')
    (hinit_age : ∀ j ≤ K, ‖V 0 j‖ ≤ C)
    (hinit_time : ∀ i ≤ M, ‖V i 0‖ ≤ C)
    (hinit_age' : ∀ j ≤ K, ‖V' 0 j‖ ≤ C)
    (hinit_time' : ∀ i ≤ M, ‖V' i 0‖ ≤ C)
    {P : ℕ → ℕ → ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_bound : ∀ i ≤ M, ∀ j ≤ K, ‖KMat i j‖ + ∑ m : Fin N, ‖GMat i j m‖ ≤ P i j)
    (hCFL : dt * ‖S⁻¹‖ * ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (K + 1), P p q ≤
      Real.log ((C + 1) / (C + 1 / 2)))
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ K) :
    ‖V i j - V' i j‖ ≤
      (if j ≤ i then ‖V (i - j) 0 - V' (i - j) 0‖ else ‖V 0 (j - i) - V' 0 (j - i)‖) *
        ((C + 1) / (C + 1 / 2)) ^ (1 + 4 * C) := by
  split_ifs with hij
  · exact discrete_stability_ge hS hdt hC hsol hsol' hinit_age hinit_time hinit_age' hinit_time'
      hP_nn hP_bound hCFL hi hj hij
  · exact discrete_stability_lt hS hdt hC hsol hsol' hinit_age hinit_time hinit_age' hinit_time'
      hP_nn hP_bound hCFL hi hj (Nat.not_le.mp hij)

end DiscreteStability

/-! ### Intended-domain non-vacuity witness on a non-degenerate $N = 2$ system -/

section NonVacuityWitness

private noncomputable def witnessIterate {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (dt : ℝ)
    (KMat : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ)
    (GMat : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ)
    (vAge vTime : ℕ → EuclideanSpace ℝ (Fin N)) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin N)
  | 0, j => vAge j
  | i + 1, 0 => vTime (i + 1)
  | i + 1, j + 1 =>
      let prev := witnessIterate S dt KMat GMat vAge vTime i j
      prev + dt • WithLp.toLp 2 (S⁻¹.mulVec (schemeNonlinOp (KMat i j) (GMat i j) prev).ofLp)

private lemma witnessIterate_isSolution {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : IsUnit S)
    (dt : ℝ) (KMat : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ)
    (GMat : ℕ → ℕ → Fin N → Matrix (Fin N) (Fin N) ℝ)
    (vAge vTime : ℕ → EuclideanSpace ℝ (Fin N)) :
    IsCharacteristicSchemeSolution S dt KMat GMat
      (witnessIterate S dt KMat GMat vAge vTime) := by
  intro i j
  dsimp [witnessIterate]
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det (A := S)).mp hS
  ext m
  simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet]

/-- Concrete intended-domain non-vacuity check: on $N = 2$ with the genuine Fourier–Klibanov
stiffness matrix $S_2 = \mathrm{stiffnessMatrix}(1, 2)$, non-trivial linear and quadratic
operators ($\mathbb{K}_j^i = I_2$, $\mathbb{G}_{m,j}^i = I_2$), and non-zero boundary data
$\|V_0^j\|_2 = \|V_i^0\|_2 = 1$, there exists $\Delta t > 0$ satisfying every hypothesis of
`uniform_discrete_bound` and `discrete_stability_unified`. -/
theorem intended_domain_scheme_witness :
    ∃ (dt : ℝ) (KMat : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (GMat : ℕ → ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (V : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (P : ℕ → ℕ → ℝ),
      0 < dt ∧
      (∀ i j, KMat i j ≠ 0 ∧ GMat i j 0 ≠ 0) ∧
      (∀ j ≤ 2, V 0 j ≠ 0) ∧
      (∀ i ≤ 2, V i 0 ≠ 0) ∧
      V 1 1 ≠ 0 ∧
      IsCharacteristicSchemeSolution (stiffnessMatrix 1 2) dt KMat GMat V ∧
      (∀ j ≤ 2, ‖V 0 j‖ ≤ 1) ∧
      (∀ i ≤ 2, ‖V i 0‖ ≤ 1) ∧
      (∀ i j, 0 ≤ P i j) ∧
      (∀ i ≤ 2, ∀ j ≤ 2, ‖KMat i j‖ + ∑ m : Fin 2, ‖GMat i j m‖ ≤ P i j) ∧
      (dt * ‖(stiffnessMatrix 1 2)⁻¹‖ *
          ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, P p q ≤
        Real.log ((1 + 1) / (1 + 1 / 2))) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := stiffnessMatrix 1 2
  have hS : IsUnit S := isUnit_stiffnessMatrix (by norm_num : (0 : ℝ) < 1) 2
  let KMat : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let GMat : ℕ → ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [v₀, Fin.sum_univ_two]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  let P₀ : ℝ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ∑ _m : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖
  have hP₀_pos : 0 < P₀ := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := one_ne_zero
    have hnorm_pos : 0 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := norm_pos_iff.mpr h1
    dsimp [P₀]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  let L : ℝ := Real.log ((1 + 1) / (1 + 1 / 2))
  have hL_pos : 0 < L := Real.log_pos (by norm_num)
  let denom : ℝ := (‖S⁻¹‖ + 1) * (9 * P₀)
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ ‖S⁻¹‖ := norm_nonneg _
    positivity
  let dt : ℝ := L / denom
  have hdt_pos : 0 < dt := div_pos hL_pos hdenom_pos
  let V := witnessIterate S dt KMat GMat (fun _ ↦ v₀) (fun _ ↦ v₀)
  let P : ℕ → ℕ → ℝ := fun _ _ ↦ P₀
  refine ⟨dt, KMat, GMat, V, P, hdt_pos, ?_, ?_, ?_, ?_,
    witnessIterate_isSolution hS dt KMat GMat _ _, ?_, ?_,
    fun _ _ ↦ hP₀_pos.le, fun _ _ _ _ ↦ le_rfl, ?_⟩
  · intro _ _
    exact ⟨one_ne_zero, one_ne_zero⟩
  · intro j _
    exact hv₀_ne
  · intro i _
    cases i <;> exact hv₀_ne
  · intro h11
    have hsol := witnessIterate_isSolution hS dt KMat GMat (fun _ ↦ v₀) (fun _ ↦ v₀) 0 0
    change WithLp.toLp 2 (S.mulVec (V 1 1).ofLp) =
      WithLp.toLp 2 (S.mulVec v₀.ofLp) + dt • schemeNonlinOp (KMat 0 0) (GMat 0 0) v₀ at hsol
    rw [h11] at hsol
    have hcomp0 := congr_arg (fun Z : EuclideanSpace ℝ (Fin 2) ↦ Z.ofLp 0) hsol
    have hS00 : S 0 0 = 1 := stiffnessEntry_self (by norm_num : (0 : ℝ) < 1) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₀, KMat, GMat, schemeNonlinOp_apply,
      quadVec_apply, hS00] at hcomp0
    linarith
  · intro _ _
    exact hv₀_norm.le
  · intro i _
    cases i <;> exact hv₀_norm.le
  · have hsumP : ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, P p q = 9 * P₀ := by
      simp [P, Finset.sum_const, Finset.card_range]
      ring
    rw [hsumP]
    calc dt * ‖S⁻¹‖ * (9 * P₀)
      _ ≤ dt * (‖S⁻¹‖ + 1) * (9 * P₀) := by gcongr; linarith
      _ = (L / ((‖S⁻¹‖ + 1) * (9 * P₀))) * ((‖S⁻¹‖ + 1) * (9 * P₀)) := by dsimp [dt, denom]; ring
      _ = L := div_mul_cancel₀ L hdenom_pos.ne'

end NonVacuityWitness

end Papers.arxiv_2304_13177
