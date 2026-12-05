module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João R. Cardoso, "Computing the
   Mittag-Leffler Function of a Matrix Argument", arXiv:2310.01896,
   https://arxiv.org/abs/2310.01896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2310_01896.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Taylor Series Truncation Bounds and Paterson--Stockmeyer Evaluation

Formalizes Section 3 (`\label{sec-taylor}`) of Cardoso (`arXiv:2310.01896`):
a priori and termwise truncation error bounds for the matrix Mittag-Leffler Taylor series under
any subordinate matrix norm, the overflow-guarded degree selection procedure (Algorithm 3.1), and
baby-step/giant-step (Paterson--Stockmeyer) matrix polynomial evaluation.

## Main declarations

- `Papers.«arxiv-2310.01896».taylorProp1Bound`,
  `Papers.«arxiv-2310.01896».norm_taylorRemainder_le_of_ceil_bound`: Proposition 3.1
  (`\label{prop-taylor-1}`).
- `Papers.«arxiv-2310.01896».norm_pow_div_Gamma_le_of_mono`,
  `Papers.«arxiv-2310.01896».norm_taylorRemainder_le_of_term_bound`,
  `Papers.«arxiv-2310.01896».norm_taylorRemainder_le_of_term_bound_of_two_le`: Proposition 3.2
  (`\label{prop-taylor-2}`, with repaired geometric factor $(1 - \|A\|)^{-1}$).
- `Papers.«arxiv-2310.01896».norm_taylorRemainder_le_of_gamma_ge_pow`: Proposition 3.3
  (`\label{prop-taylor-3}`).
- `Papers.«arxiv-2310.01896».taylorMaxTerms`, `Papers.«arxiv-2310.01896».taylorNormBound`,
  `Papers.«arxiv-2310.01896».div_Gamma_lt_iff_lt_taylorNormBound`,
  `Papers.«arxiv-2310.01896».taylorDegreeSelect`,
  `Papers.«arxiv-2310.01896».taylorAlg31Select`,
  `Papers.«arxiv-2310.01896».taylorAlg31_error_bound`: equations `(3.4)`--`(3.5)` and
  Algorithm 3.1 (`\label{algorithm1}`).
- `Papers.«arxiv-2310.01896».patersonStockmeyerEval`,
  `Papers.«arxiv-2310.01896».patersonStockmeyerEval_eq_taylorPartialSum`: baby-step/giant-step
  evaluation of the truncated Taylor polynomial.

## Source correspondence

- `Cardoso_ML_function.tex` (`arXiv:2310.01896`, Section 3):
  - Proposition `\label{prop-taylor-1}`: `taylorProp1Bound`,
    `norm_taylorRemainder_le_of_ceil_bound`.
  - Proposition `\label{prop-taylor-2}`: `norm_pow_div_Gamma_le_of_mono`,
    `norm_taylorRemainder_le_of_term_bound`, `norm_taylorRemainder_le_of_term_bound_of_two_le`.
  - Proposition `\label{prop-taylor-3}`: `norm_taylorRemainder_le_of_gamma_ge_pow`.
  - Equations `\label{small-eta}` and `\label{bound-norm}`: `taylorMaxTerms`,
    `taylorNormBound`, `div_Gamma_lt_iff_lt_taylorNormBound`.
  - Algorithm `\label{algorithm1}`: `taylorDegreeSelect`, `taylorAlg31Select`,
    `taylorAlg31_error_bound`.
  - Section 3 Paterson--Stockmeyer discussion: `patersonStockmeyerEval`,
    `patersonStockmeyerEval_eq_taylorPartialSum`.

## Formalization notes

- In Proposition 3.2 (`\label{prop-taylor-2}`), the source writes the upper bound
  $\mu \|A\| / (1 - \|A\|)$, omitting the $k = m + 1$ term $\mu \|A\|^0 = \mu$ from the
  geometric sum $\sum_{j=0}^\infty \mu \|A\|^j = \mu / (1 - \|A\|)$ (for example, when
  $\alpha = \beta = 1$, $m = 0$, $A = (1/2)_{1 \times 1}$, and $\mu = 1/2$, we have
  $R_0(A) = e^{1/2} - 1 \approx 0.6487 > 0.5 = \mu \|A\| / (1 - \|A\|)$). Both
  `norm_taylorRemainder_le_of_term_bound` and `norm_taylorRemainder_le_of_term_bound_of_two_le`
  prove the sharp bound $\mu / (1 - \|A\|)$; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_01896

section GammaHelpers

/-- Convexity of `Real.Gamma` on `(0, ∞)` together with `Γ(1) = Γ(2) = 1` implies
`1 ≤ Γ(x)` for all `x ≥ 2`. -/
private lemma one_le_Gamma_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.Gamma x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · have hconv := Real.convexOn_Gamma
    have hx1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
    have hxx : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    let a : ℝ := (x - 2) / (x - 1)
    let b : ℝ := 1 / (x - 1)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
    have hb : 0 < b := div_pos zero_lt_one (by linarith)
    have hab : a + b = 1 := by
      dsimp [a, b]
      have hne : x - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hcomb : a • (1 : ℝ) + b • x = 2 := by
      dsimp [a, b]
      have hne : x - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hle := hconv.2 hx1 hxx ha hb.le hab
    rw [hcomb, Real.Gamma_two, Real.Gamma_one, smul_eq_mul, smul_eq_mul, mul_one] at hle
    have hmul : b * 1 ≤ b * Real.Gamma x := by linarith
    exact le_of_mul_le_mul_left hmul hb

/-- If `0 < x₁ < x₂ < x₃` and `Γ(x₁) ≤ Γ(x₂)`, convexity of `Real.Gamma` on `(0, ∞)` implies
`Γ(x₂) ≤ Γ(x₃)`. -/
private lemma Gamma_le_of_convex {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hG : Real.Gamma x₁ ≤ Real.Gamma x₂) : Real.Gamma x₂ ≤ Real.Gamma x₃ := by
  have hconv := Real.convexOn_Gamma
  have hx₃ : 0 < x₃ := by linarith
  have hne : x₃ - x₁ ≠ 0 := by linarith
  let a : ℝ := (x₃ - x₂) / (x₃ - x₁)
  let b : ℝ := (x₂ - x₁) / (x₃ - x₁)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hne]
    ring
  have hcomb : a • x₁ + b • x₃ = x₂ := by
    dsimp [a, b]
    field_simp [hne]
    ring
  have hle := hconv.2 hx₁ hx₃ ha hb.le hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
  have haG : a * Real.Gamma x₁ ≤ a * Real.Gamma x₂ := mul_le_mul_of_nonneg_left hG ha
  have h1a : (1 - a) * Real.Gamma x₂ ≤ b * Real.Gamma x₃ := by linarith
  have hb1 : 1 - a = b := by linarith
  have hmul : b * Real.Gamma x₂ ≤ b * Real.Gamma x₃ := by rwa [hb1] at h1a
  exact le_of_mul_le_mul_left hmul hb

end GammaHelpers

section Proposition31

/-- Threshold index from Proposition 3.1 (`\label{prop-taylor-1}`):
$\max\{\lceil (2 - \beta)/\alpha + 1 \rceil,
\lceil \ln(\varepsilon(1 - \|A\|)) / \ln(\|A\|) \rceil + 1\}$. -/
@[expose] noncomputable def taylorProp1Bound (α β ε normA : ℝ) : ℤ :=
  max ⌈(2 - β) / α + 1⌉ (⌈Real.log (ε * (1 - normA)) / Real.log normA⌉ + 1)

/-- Definitional unfolding of `taylorProp1Bound`. -/
lemma taylorProp1Bound_def (α β ε normA : ℝ) :
    taylorProp1Bound α β ε normA =
      max ⌈(2 - β) / α + 1⌉ (⌈Real.log (ε * (1 - normA)) / Real.log normA⌉ + 1) :=
  rfl

/-- **Proposition 3.1** (`\label{prop-taylor-1}`): for $\alpha > 0$, $\beta > 0$, $\varepsilon > 0$,
and $\|A\| < 1$ in any subordinate matrix norm, if
$m \ge \max\{\lceil (2 - \beta)/\alpha + 1 \rceil,
\lceil \ln(\varepsilon(1 - \|A\|)) / \ln(\|A\|) \rceil + 1\}$,
then $\|E_{\alpha,\beta}(A) - S_m(A)\| \le \varepsilon$. -/
theorem norm_taylorRemainder_le_of_ceil_bound {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [hN : IsSubordinateMatrixNorm normFn]
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    {A : Matrix n n ℂ} (hA : normFn A < 1) {m : ℕ}
    (hm : taylorProp1Bound α β ε (normFn A) ≤ (m : ℤ)) :
    normFn (taylorRemainder α β m A) ≤ ε := by
  have hceil1 : ⌈(2 - β) / α + 1⌉ ≤ (m : ℤ) := (le_max_left _ _).trans hm
  have hceil2 : ⌈Real.log (ε * (1 - normFn A)) / Real.log (normFn A)⌉ + 1 ≤ (m : ℤ) :=
    (le_max_right _ _).trans hm
  have hm1 : (2 - β) / α + 1 ≤ (m : ℝ) := Int.ceil_le.mp hceil1
  have htwo : 2 ≤ α * (m + 1 : ℕ) + β := by
    have hmul := (div_le_iff₀ hα).mp (show (2 - β) / α ≤ (m : ℝ) - 1 by linarith)
    push_cast
    linarith
  have hGamma_ge : ∀ j : ℕ, 1 ≤ Real.Gamma (α * (j + m + 1 : ℕ) + β) := by
    intro j
    refine one_le_Gamma_of_two_le ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hidx : ((j + m + 1 : ℕ) : ℝ) = (j : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hidx]
    nlinarith
  rcases eq_or_lt_of_le (hN.nonneg A) with hzero | hpos
  · have hA0 : A = 0 := (hN.zero_iff A).mp hzero.symm
    calc normFn (taylorRemainder α β m A)
        ≤ ∑' j : ℕ, normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
          norm_taylorRemainder_le_tsum normFn hα hβ m A
      _ = ∑' _ : ℕ, (0 : ℝ) := by
          refine tsum_congr fun j ↦ ?_
          rw [hA0, zero_pow (by omega), (hN.zero_iff 0).mpr rfl, zero_div]
      _ = 0 := tsum_zero
      _ ≤ ε := hε.le
  · have hlog_neg : Real.log (normFn A) < 0 := Real.log_neg hpos hA
    have hm2_int : ⌈Real.log (ε * (1 - normFn A)) / Real.log (normFn A)⌉ ≤ (m : ℤ) - 1 := by
      omega
    have hm2 : Real.log (ε * (1 - normFn A)) / Real.log (normFn A) ≤ (m : ℝ) - 1 := by
      have hcast : (((m : ℤ) - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
      exact hcast ▸ Int.ceil_le.mp hm2_int
    have hmul_log : ((m : ℝ) - 1) * Real.log (normFn A) ≤ Real.log (ε * (1 - normFn A)) :=
      (div_le_iff_of_neg hlog_neg).mp hm2
    have hpow_le : normFn A ^ (m + 1) ≤ ε * (1 - normFn A) := by
      rw [← Real.rpow_natCast (normFn A) (m + 1), Real.rpow_def_of_pos hpos]
      have harg_le :
          Real.log (normFn A) * ((m + 1 : ℕ) : ℝ) ≤ Real.log (ε * (1 - normFn A)) := by
        have hstep : Real.log (normFn A) * ((m + 1 : ℕ) : ℝ) ≤
            ((m : ℝ) - 1) * Real.log (normFn A) := by
          push_cast
          nlinarith
        exact hstep.trans hmul_log
      exact (Real.exp_le_exp.mpr harg_le).trans_eq (Real.exp_log (mul_pos hε (by linarith)))
    have hgeom : Summable fun j : ℕ ↦ normFn A ^ (m + 1) * normFn A ^ j :=
      (summable_geometric_of_lt_one hpos.le hA).mul_left _
    calc normFn (taylorRemainder α β m A)
        ≤ ∑' j : ℕ, normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
          norm_taylorRemainder_le_tsum normFn hα hβ m A
      _ ≤ ∑' j : ℕ, normFn A ^ (m + 1) * normFn A ^ j := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ hgeom
          · have hG1 := hGamma_ge j
            have hGpos : 0 < Real.Gamma (α * (j + m + 1 : ℕ) + β) := by linarith
            calc normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β)
                ≤ normFn A ^ (j + m + 1) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
                  div_le_div_of_nonneg_right (hN.pow_le A _) hGpos.le
              _ ≤ normFn A ^ (j + m + 1) / 1 :=
                  div_le_div_of_nonneg_left (pow_nonneg hpos.le _) zero_lt_one hG1
              _ = normFn A ^ (m + 1) * normFn A ^ j := by
                  rw [div_one, show j + m + 1 = (m + 1) + j by omega, pow_add]
          · refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hN.nonneg _)
              (Real.Gamma_pos_of_pos (by positivity)).le) (fun j ↦ ?_) hgeom
            have hG1 := hGamma_ge j
            have hGpos : 0 < Real.Gamma (α * (j + m + 1 : ℕ) + β) := by linarith
            calc normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β)
                ≤ normFn A ^ (j + m + 1) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
                  div_le_div_of_nonneg_right (hN.pow_le A _) hGpos.le
              _ ≤ normFn A ^ (j + m + 1) / 1 :=
                  div_le_div_of_nonneg_left (pow_nonneg hpos.le _) zero_lt_one hG1
              _ = normFn A ^ (m + 1) * normFn A ^ j := by
                  rw [div_one, show j + m + 1 = (m + 1) + j by omega, pow_add]
      _ = normFn A ^ (m + 1) * (1 - normFn A)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hpos.le hA]
      _ ≤ (ε * (1 - normFn A)) * (1 - normFn A)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr (by linarith))
      _ = ε := mul_inv_cancel_right₀ (by linarith) ε

end Proposition31

section Proposition32

/-- Inductive term bound in the proof of Proposition 3.2 (`\label{prop-taylor-2}`):
if $\|A^{m+1}\| / \Gamma(\alpha(m+1)+\beta) \le \mu$ and $\Gamma(\alpha(m+1)+\beta) \le
\Gamma(\alpha(m+k)+\beta)$ for all $k \ge 1$, then
$\|A^{m+k}\| / \Gamma(\alpha(m+k)+\beta) \le \|A\|^{k-1} \mu$ for all $k \ge 1$. -/
theorem norm_pow_div_Gamma_le_of_mono {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [hN : IsSubordinateMatrixNorm normFn]
    {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) (A : Matrix n n ℂ)
    (hbound : normFn (A ^ (m + 1)) / Real.Gamma (α * (m + 1 : ℕ) + β) ≤ μ)
    (hmono : ∀ k ≥ 1, Real.Gamma (α * (m + 1 : ℕ) + β) ≤ Real.Gamma (α * (m + k : ℕ) + β))
    {k : ℕ} (hk : 1 ≤ k) :
    normFn (A ^ (m + k)) / Real.Gamma (α * (m + k : ℕ) + β) ≤ normFn A ^ (k - 1) * μ := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using hbound
  | succ k hk ih =>
    have hG_step :
        Real.Gamma (α * (m + k : ℕ) + β) ≤ Real.Gamma (α * (m + (k + 1) : ℕ) + β) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · exact hmono 2 (by omega)
      · refine Gamma_le_of_convex (by positivity) ?_ ?_ (hmono k hk)
        · have : ((m + 1 : ℕ) : ℝ) < ((m + k : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + 1 < m + k)
          nlinarith
        · have : ((m + k : ℕ) : ℝ) < ((m + (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + k < m + (k + 1))
          nlinarith
    have hGk_pos : 0 < Real.Gamma (α * (m + k : ℕ) + β) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hGk1_pos : 0 < Real.Gamma (α * (m + (k + 1) : ℕ) + β) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpow_step : normFn (A ^ (m + (k + 1))) ≤ normFn (A ^ (m + k)) * normFn A := by
      rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ]
      exact hN.mul_le _ _
    have hk_sub : k + 1 - 1 = (k - 1) + 1 := by omega
    calc normFn (A ^ (m + (k + 1))) / Real.Gamma (α * (m + (k + 1) : ℕ) + β)
        ≤ (normFn (A ^ (m + k)) * normFn A) / Real.Gamma (α * (m + (k + 1) : ℕ) + β) :=
          div_le_div_of_nonneg_right hpow_step hGk1_pos.le
      _ ≤ (normFn (A ^ (m + k)) * normFn A) / Real.Gamma (α * (m + k : ℕ) + β) :=
          div_le_div_of_nonneg_left (mul_nonneg (hN.nonneg _) (hN.nonneg _)) hGk_pos hG_step
      _ = (normFn (A ^ (m + k)) / Real.Gamma (α * (m + k : ℕ) + β)) * normFn A := by
          rw [div_mul_eq_mul_div]
      _ ≤ (normFn A ^ (k - 1) * μ) * normFn A :=
          mul_le_mul_of_nonneg_right ih (hN.nonneg A)
      _ = normFn A ^ (k + 1 - 1) * μ := by
          rw [hk_sub, pow_succ]
          ring

/-- **Proposition 3.2** (`\label{prop-taylor-2}`, sharp repaired bound): for $\alpha > 0$,
$\beta > 0$, $\|A\| < 1$, if $\|A^{m+1}\| / \Gamma(\alpha(m+1)+\beta) \le \mu$ and
$\Gamma(\alpha(m+1)+\beta) \le \Gamma(\alpha(m+k)+\beta)$ for all $k \ge 1$, then
$\|E_{\alpha,\beta}(A) - S_m(A)\| \le \mu / (1 - \|A\|)$. -/
theorem norm_taylorRemainder_le_of_term_bound {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [hN : IsSubordinateMatrixNorm normFn]
    {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) {A : Matrix n n ℂ} (hA : normFn A < 1)
    (m : ℕ)
    (hbound : normFn (A ^ (m + 1)) / Real.Gamma (α * (m + 1 : ℕ) + β) ≤ μ)
    (hmono : ∀ k ≥ 1, Real.Gamma (α * (m + 1 : ℕ) + β) ≤ Real.Gamma (α * (m + k : ℕ) + β)) :
    normFn (taylorRemainder α β m A) ≤ μ / (1 - normFn A) := by
  have hgeom : Summable fun j : ℕ ↦ normFn A ^ j * μ :=
    (summable_geometric_of_lt_one (hN.nonneg A) hA).mul_right μ
  have hterm : ∀ j : ℕ,
      normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) ≤
        normFn A ^ j * μ := by
    intro j
    have hstep := norm_pow_div_Gamma_le_of_mono normFn hα hβ m A hbound hmono
      (k := j + 1) (by omega)
    have hidx : j + m + 1 = m + (j + 1) := by omega
    simpa [hidx] using hstep
  calc normFn (taylorRemainder α β m A)
      ≤ ∑' j : ℕ, normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
        norm_taylorRemainder_le_tsum normFn hα hβ m A
    _ ≤ ∑' j : ℕ, normFn A ^ j * μ := by
        refine Summable.tsum_le_tsum hterm ?_ hgeom
        exact Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hN.nonneg _)
          (Real.Gamma_pos_of_pos (by positivity)).le) hterm hgeom
    _ = (1 - normFn A)⁻¹ * μ := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (hN.nonneg A) hA]
    _ = μ / (1 - normFn A) := by
        rw [div_eq_mul_inv, mul_comm]

/-- Corollary of Proposition 3.2 (`\label{prop-taylor-2}`) when $\alpha(m+1)+\beta \ge 2$,
in which case $\Gamma(\alpha(m+k)+\beta)$ is automatically nondecreasing for $k \ge 1$. -/
theorem norm_taylorRemainder_le_of_term_bound_of_two_le {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [hN : IsSubordinateMatrixNorm normFn]
    {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) {A : Matrix n n ℂ} (hA : normFn A < 1)
    (m : ℕ) (htwo : 2 ≤ α * (m + 1 : ℕ) + β)
    (hbound : normFn (A ^ (m + 1)) / Real.Gamma (α * (m + 1 : ℕ) + β) ≤ μ) :
    normFn (taylorRemainder α β m A) ≤ μ / (1 - normFn A) := by
  refine norm_taylorRemainder_le_of_term_bound normFn hα hβ hA m hbound fun k hk ↦ ?_
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact le_rfl
  · refine Gamma_le_of_convex (x₁ := 1) zero_lt_one ?_ ?_ ?_
    · linarith
    · have : ((m + 1 : ℕ) : ℝ) < ((m + k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 < m + k)
      nlinarith
    · rw [Real.Gamma_one]
      exact one_le_Gamma_of_two_le htwo

end Proposition32

section Proposition33

/-- **Proposition 3.3** (`\label{prop-taylor-3}`): for $\alpha > 0$, $\beta > 0$,
$m \in \mathbb{N}$, and $a > 0$ such that $\Gamma(\alpha k + \beta) \ge a^k$ for all $k \ge m$,
if $b := \|A\| / a < 1$, then $\|E_{\alpha,\beta}(A) - S_m(A)\| \le b^{m+1} / (1 - b)$. -/
theorem norm_taylorRemainder_le_of_gamma_ge_pow {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [hN : IsSubordinateMatrixNorm normFn]
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (m : ℕ)
    (hgamma : ∀ k ≥ m, a ^ k ≤ Real.Gamma (α * (k : ℕ) + β))
    {A : Matrix n n ℂ} (hb : normFn A / a < 1) :
    normFn (taylorRemainder α β m A) ≤ (normFn A / a) ^ (m + 1) / (1 - normFn A / a) := by
  let b : ℝ := normFn A / a
  have hb0 : 0 ≤ b := div_nonneg (hN.nonneg A) ha.le
  have hgeom : Summable fun j : ℕ ↦ b ^ (m + 1) * b ^ j :=
    (summable_geometric_of_lt_one hb0 hb).mul_left _
  have hterm : ∀ j : ℕ,
      normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) ≤
        b ^ (m + 1) * b ^ j := by
    intro j
    have hGk := hgamma (j + m + 1) (by omega)
    have hak : 0 < a ^ (j + m + 1) := pow_pos ha _
    calc normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β)
        ≤ normFn A ^ (j + m + 1) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
          div_le_div_of_nonneg_right (hN.pow_le A _) (hak.trans_le hGk).le
      _ ≤ normFn A ^ (j + m + 1) / a ^ (j + m + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg (hN.nonneg A) _) hak hGk
      _ = b ^ (j + m + 1) := by
          dsimp [b]
          rw [div_pow]
      _ = b ^ (m + 1) * b ^ j := by
          rw [show j + m + 1 = (m + 1) + j by omega, pow_add]
  calc normFn (taylorRemainder α β m A)
      ≤ ∑' j : ℕ, normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) :=
        norm_taylorRemainder_le_tsum normFn hα hβ m A
    _ ≤ ∑' j : ℕ, b ^ (m + 1) * b ^ j :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hN.nonneg _)
            (Real.Gamma_pos_of_pos (by positivity)).le) hterm hgeom) hgeom
    _ = b ^ (m + 1) * (1 - b)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hb0 hb]
    _ = b ^ (m + 1) / (1 - b) := div_eq_mul_inv _ _

end Proposition33

section Algorithm31AndPatersonStockmeyer

/-- Maximum Gamma-safe Taylor truncation index $m_{\max} = \lfloor (171.624 - \beta)/\alpha \rfloor$
for IEEE-754 double precision arithmetic (Section 3, p. 8). -/
@[expose] noncomputable def taylorMaxTerms (α β : ℝ) : ℤ :=
  ⌊(171.624 - β) / α⌋

/-- Definitional unfolding of `taylorMaxTerms`. -/
lemma taylorMaxTerms_def (α β : ℝ) :
    taylorMaxTerms α β = ⌊(171.624 - β) / α⌋ :=
  rfl

/-- Overflow-safe norm bound $(\varepsilon \Gamma(\alpha m_{\max} + \beta))^{1 / m_{\max}}$
from equation `(3.5)` (`\label{bound-norm}`). -/
@[expose] noncomputable def taylorNormBound (α β ε : ℝ) (mMax : ℕ) : ℝ :=
  (ε * Real.Gamma (α * (mMax : ℕ) + β)) ^ ((1 : ℝ) / (mMax : ℝ))

/-- Definitional unfolding of `taylorNormBound`. -/
lemma taylorNormBound_def (α β ε : ℝ) (mMax : ℕ) :
    taylorNormBound α β ε mMax =
      (ε * Real.Gamma (α * (mMax : ℕ) + β)) ^ ((1 : ℝ) / (mMax : ℝ)) :=
  rfl

/-- Equivalence between equations `(3.4)` (`\label{small-eta}`) and `(3.5)` (`\label{bound-norm}`):
$\|A\|^{m_{\max}} / \Gamma(\alpha m_{\max} + \beta) < \varepsilon \iff
\|A\| < (\varepsilon \Gamma(\alpha m_{\max} + \beta))^{1 / m_{\max}}$. -/
theorem div_Gamma_lt_iff_lt_taylorNormBound {α β ε normA : ℝ}
    (hnorm : 0 ≤ normA) (hε : 0 < ε) {mMax : ℕ} (hm : 0 < mMax)
    (harg : 0 < α * (mMax : ℕ) + β) :
    normA ^ mMax / Real.Gamma (α * (mMax : ℕ) + β) < ε ↔
      normA < taylorNormBound α β ε mMax := by
  have hG : 0 < Real.Gamma (α * (mMax : ℕ) + β) := Real.Gamma_pos_of_pos harg
  have hEG : 0 < ε * Real.Gamma (α * (mMax : ℕ) + β) := mul_pos hε hG
  have hm_real : (0 : ℝ) < (mMax : ℝ) := Nat.cast_pos.mpr hm
  rw [taylorNormBound_def, div_lt_iff₀ hG]
  rcases eq_or_lt_of_le hnorm with rfl | hpos
  · simp [hm.ne', Real.rpow_pos_of_pos hEG, hEG]
  · constructor
    · intro hlt
      have hrpow : normA ^ (mMax : ℝ) < ε * Real.Gamma (α * (mMax : ℕ) + β) := by
        rwa [Real.rpow_natCast]
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hpos.le _) hrpow
        (one_div_pos.mpr hm_real)
      rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel hm_real.ne', Real.rpow_one] at h1
    · intro hlt
      have h1 := Real.rpow_lt_rpow hpos.le hlt hm_real
      rw [← Real.rpow_mul hEG.le, one_div_mul_cancel hm_real.ne', Real.rpow_one,
        Real.rpow_natCast] at h1
      exact h1

/-- Degree selection $k_2 = \lceil \ln(\varepsilon(1 - 1/2)) / \ln(1/2) - 1 \rceil$ from Step 8 of
Algorithm 3.1 (`\label{algorithm1}`). -/
@[expose] noncomputable def taylorDegreeSelect (ε : ℝ) : ℕ :=
  Int.toNat ⌈Real.log (ε * (1 - (1 / 2 : ℝ))) / Real.log (1 / 2 : ℝ) - 1⌉

/-- Definitional unfolding of `taylorDegreeSelect`. -/
lemma taylorDegreeSelect_def (ε : ℝ) :
    taylorDegreeSelect ε =
      Int.toNat ⌈Real.log (ε * (1 - (1 / 2 : ℝ))) / Real.log (1 / 2 : ℝ) - 1⌉ :=
  rfl

/-- Decision and degree selection procedure of **Algorithm 3.1** (`\label{algorithm1}`):
returns `some k₂` when $m_{\max} > 0$, $\|A\| \le \text{norm\_max}$, and there exists
$1 \le k_1 \le \min(m_{\max}, k_2)$ with $\Gamma(\alpha k_1 + \beta) > (2\|A\|)^{k_1}$, and
`none` otherwise. -/
@[expose] noncomputable def taylorAlg31Select (α β ε normA : ℝ) : Option ℕ := by
  classical
  exact
    let mMaxZ := taylorMaxTerms α β
    let mMax := Int.toNat mMaxZ
    let k₂ := taylorDegreeSelect ε
    if 0 < mMaxZ ∧ normA ≤ taylorNormBound α β ε mMax ∧
        ∃ k₁ ∈ Finset.Icc 1 mMax,
          (2 * normA) ^ k₁ < Real.Gamma (α * (k₁ : ℕ) + β) ∧ k₁ ≤ k₂ then
      some k₂
    else
      none

/-- Characterization of `taylorAlg31Select α β ε normA = some k₂`. -/
theorem taylorAlg31Select_eq_some_iff (α β ε normA : ℝ) (k₂ : ℕ) :
    taylorAlg31Select α β ε normA = some k₂ ↔
      k₂ = taylorDegreeSelect ε ∧
      0 < taylorMaxTerms α β ∧
      normA ≤ taylorNormBound α β ε (Int.toNat (taylorMaxTerms α β)) ∧
      ∃ k₁ ∈ Finset.Icc 1 (Int.toNat (taylorMaxTerms α β)),
        (2 * normA) ^ k₁ < Real.Gamma (α * (k₁ : ℕ) + β) ∧ k₁ ≤ k₂ := by
  dsimp only [taylorAlg31Select]
  split_ifs with hcond
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨rfl, hcond⟩
    · rintro ⟨rfl, _⟩
      rfl
  · simp only [false_iff, not_and]
    intro hk₂ hpos hnorm hex
    subst hk₂
    exact hcond ⟨hpos, hnorm, hex⟩

/-- Error certification for **Algorithm 3.1** (`\label{algorithm1}`): whenever Algorithm 3.1
accepts with degree $k_2$ and $\Gamma(\alpha k + \beta) \ge (2\|A\|)^k$ holds for all $k \ge k_2$,
the truncation error satisfies $\|E_{\alpha,\beta}(A) - S_{k_2}(A)\| \le \varepsilon$. -/
theorem taylorAlg31_error_bound {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [hN : IsSubordinateMatrixNorm normFn]
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    {A : Matrix n n ℂ} {k₂ : ℕ}
    (hsel : taylorAlg31Select α β ε (normFn A) = some k₂)
    (hgamma : ∀ k ≥ k₂, (2 * normFn A) ^ k ≤ Real.Gamma (α * (k : ℕ) + β)) :
    normFn (taylorRemainder α β k₂ A) ≤ ε := by
  rcases (taylorAlg31Select_eq_some_iff α β ε (normFn A) k₂).mp hsel with ⟨hk₂, _, _, _⟩
  rcases eq_or_lt_of_le (hN.nonneg A) with hzero | hpos
  · have hA0 : A = 0 := (hN.zero_iff A).mp hzero.symm
    calc normFn (taylorRemainder α β k₂ A)
        ≤ ∑' j : ℕ, normFn (A ^ (j + k₂ + 1)) / Real.Gamma (α * (j + k₂ + 1 : ℕ) + β) :=
          norm_taylorRemainder_le_tsum normFn hα hβ k₂ A
      _ = ∑' _ : ℕ, (0 : ℝ) := by
          refine tsum_congr fun j ↦ ?_
          rw [hA0, zero_pow (by omega), (hN.zero_iff 0).mpr rfl, zero_div]
      _ = 0 := tsum_zero
      _ ≤ ε := hε.le
  · have ha : 0 < 2 * normFn A := mul_pos two_pos hpos
    have hb_eq : normFn A / (2 * normFn A) = (1 / 2 : ℝ) := by
      field_simp [hpos.ne']
    have hb_lt : normFn A / (2 * normFn A) < 1 := by
      rw [hb_eq]
      norm_num
    have hlog_half : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hceil_le :
        ⌈Real.log (ε * (1 - (1 / 2 : ℝ))) / Real.log (1 / 2 : ℝ) - 1⌉ ≤ (k₂ : ℤ) := by
      rw [hk₂, taylorDegreeSelect_def]
      exact Int.self_le_toNat _
    have hreal_le :
        Real.log (ε * (1 - (1 / 2 : ℝ))) / Real.log (1 / 2 : ℝ) - 1 ≤ (k₂ : ℝ) :=
      Int.ceil_le.mp hceil_le
    have hdiv_le :
        Real.log (ε * (1 - (1 / 2 : ℝ))) / Real.log (1 / 2 : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hmul_log :
        Real.log (1 / 2 : ℝ) * ((k₂ + 1 : ℕ) : ℝ) ≤ Real.log (ε * (1 - (1 / 2 : ℝ))) := by
      have h := (div_le_iff_of_neg hlog_half).mp hdiv_le
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ (k₂ + 1) ≤ ε * (1 - (1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) (k₂ + 1), Real.rpow_def_of_pos (by norm_num)]
      exact (Real.exp_le_exp.mpr hmul_log).trans_eq (Real.exp_log (mul_pos hε (by norm_num)))
    calc normFn (taylorRemainder α β k₂ A)
        ≤ (normFn A / (2 * normFn A)) ^ (k₂ + 1) / (1 - normFn A / (2 * normFn A)) :=
          norm_taylorRemainder_le_of_gamma_ge_pow normFn hα hβ ha k₂ hgamma hb_lt
      _ = (1 / 2 : ℝ) ^ (k₂ + 1) / (1 - (1 / 2 : ℝ)) := by
          rw [hb_eq]
      _ ≤ (ε * (1 - (1 / 2 : ℝ))) / (1 - (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hpow_le (by norm_num)
      _ = ε := mul_div_cancel_right₀ ε (by norm_num)

/-- Baby-step / giant-step (Paterson--Stockmeyer) evaluation of the degree-$d$ Mittag-Leffler
Taylor polynomial $S_d(A) = \sum_{k=0}^d \Gamma(\alpha k + \beta)^{-1} A^k$ with step size
$s > 0$, grouping indices as $k = q s + r$ with baby steps $A^r$ ($0 \le r < s$) and giant
steps $(A^s)^q$ ($0 \le q \le \lfloor d / s \rfloor$). -/
@[expose] noncomputable def patersonStockmeyerEval {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) (d s : ℕ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  let baby : ℕ → Matrix n n ℂ := fun r ↦ A ^ r
  let giant : Matrix n n ℂ := A ^ s
  ∑ q ∈ Finset.range (d / s + 1),
    (∑ r ∈ Finset.range s,
      if q * s + r ≤ d then
        (Complex.Gamma ((α : ℂ) * ((q * s + r : ℕ) : ℂ) + (β : ℂ)))⁻¹ • baby r
      else 0) * giant ^ q

/-- Definitional unfolding of `patersonStockmeyerEval`. -/
lemma patersonStockmeyerEval_def {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) (d s : ℕ) (A : Matrix n n ℂ) :
    patersonStockmeyerEval α β d s A =
      let baby : ℕ → Matrix n n ℂ := fun r ↦ A ^ r
      let giant : Matrix n n ℂ := A ^ s
      ∑ q ∈ Finset.range (d / s + 1),
        (∑ r ∈ Finset.range s,
          if q * s + r ≤ d then
            (Complex.Gamma ((α : ℂ) * ((q * s + r : ℕ) : ℂ) + (β : ℂ)))⁻¹ • baby r
          else 0) * giant ^ q :=
  rfl

/-- Exact algebraic equivalence between baby-step/giant-step evaluation `patersonStockmeyerEval`
(for any step size $s > 0$) and the truncated Taylor polynomial `taylorPartialSum α β d A`. -/
theorem patersonStockmeyerEval_eq_taylorPartialSum {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) (d : ℕ) {s : ℕ} (hs : 0 < s) (A : Matrix n n ℂ) :
    patersonStockmeyerEval α β d s A = taylorPartialSum α β d A := by
  rw [patersonStockmeyerEval_def, taylorPartialSum_def]
  dsimp only
  let f : ℕ → Matrix n n ℂ := fun k ↦
    (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k
  have hterm : ∀ q r : ℕ,
      (if q * s + r ≤ d then
        (Complex.Gamma ((α : ℂ) * ((q * s + r : ℕ) : ℂ) + (β : ℂ)))⁻¹ • A ^ r
      else 0) * (A ^ s) ^ q =
      if q * s + r ≤ d then f (q * s + r) else 0 := by
    intro q r
    split_ifs with hle
    · rw [Matrix.smul_mul, ← pow_mul, ← pow_add, show r + s * q = q * s + r by ring]
    · simp
  calc ∑ q ∈ Finset.range (d / s + 1),
        (∑ r ∈ Finset.range s,
          if q * s + r ≤ d then
            (Complex.Gamma ((α : ℂ) * ((q * s + r : ℕ) : ℂ) + (β : ℂ)))⁻¹ • A ^ r
          else 0) * (A ^ s) ^ q
      = ∑ q ∈ Finset.range (d / s + 1), ∑ r ∈ Finset.range s,
          if q * s + r ≤ d then f (q * s + r) else 0 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ hterm q r
    _ = ∑ p ∈ Finset.range (d / s + 1) ×ˢ Finset.range s,
          if p.1 * s + p.2 ≤ d then f (p.1 * s + p.2) else 0 := by
        rw [Finset.sum_product]
    _ = ∑ p ∈ (Finset.range (d / s + 1) ×ˢ Finset.range s).filter
          (fun p ↦ p.1 * s + p.2 ≤ d), f (p.1 * s + p.2) := by
        rw [Finset.sum_filter]
    _ = ∑ k ∈ Finset.range (d + 1), f k := by
        refine Finset.sum_nbij (fun p ↦ p.1 * s + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at hp₁ hp₂
          have hq : p₁.1 = p₂.1 := by
            have h1 := Nat.mul_add_div hs p₁.1 p₁.2
            have h2 := Nat.mul_add_div hs p₂.1 p₂.2
            rw [Nat.div_eq_of_lt hp₁.1.2, add_zero] at h1
            rw [Nat.div_eq_of_lt hp₂.1.2, add_zero] at h2
            rw [← h1, ← h2, mul_comm s p₁.1, mul_comm s p₂.1, heq]
          have hr : p₁.2 = p₂.2 := by
            rw [hq] at heq
            exact Nat.add_left_cancel heq
          exact Prod.ext hq hr
        · intro k hk
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine ⟨(k / s, k % s), ?_, Nat.div_add_mod' k s⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨Nat.lt_succ_of_le (Nat.div_le_div_right hkd), Nat.mod_lt k hs⟩,
            by simpa [Nat.div_add_mod'] using hkd⟩

end Algorithm31AndPatersonStockmeyer

end Papers.arxiv_2310_01896
