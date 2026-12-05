module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Duhamel–Grönwall Semigroup Perturbation and Neumann Inverse Bounds

Duhamel–Grönwall exponential stability persistence under bounded perturbations, Lipschitz bounds
for the operator exponential, and Neumann-series inversion bounds for perturbations of the
identity in a complete normed ring.

## Main declarations

- `Papers.«arxiv-2303.17308».norm_exp_add_le_of_exp_decay`: Duhamel–Grönwall stability persistence
  $\|\exp(t(A_0 + B))\| \le K_0 \mathrm{e}^{-(\alpha_0 - K_0\|B\|)t}$.
- `Papers.«arxiv-2303.17308».norm_exp_sub_exp_le`: Lipschitz bound
  $\|\exp(A) - \exp(B)\| \le \|A - B\| \exp(\max(\|A\|, \|B\|))$.
- `Papers.«arxiv-2303.17308».neumannInv`, `Papers.«arxiv-2303.17308».one_add_mul_neumannInv`,
  `Papers.«arxiv-2303.17308».neumannInv_mul_one_add`,
  `Papers.«arxiv-2303.17308».norm_neumannInv_sub_one_le`: convergent Neumann-series inverse
  $(1 + A)^{-1}$ for $\|A\| < 1$ with remainder estimate $\|(1 + A)^{-1} - 1\| \le 2\|A\|$ when
  $\|A\| \le 1/2$.

## Source correspondence

Supports the uniform exponential-decay stability and propagator approximation bounds in Sections 4
and 5 of `main.tex` (`arXiv:2303.17308v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

/-! ### Duhamel–Grönwall semigroup perturbation and exponential Lipschitz bounds -/

section DuhamelGronwall

private lemma duhamel_exp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A₀ B : E →L[ℝ] E) (t : ℝ) (x : E) :
    NormedSpace.exp (t • (A₀ + B)) x = NormedSpace.exp (t • A₀) x +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A₀) (B (NormedSpace.exp (s • (A₀ + B)) x)) := by
  let A := A₀ + B
  let φ : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • A₀) (NormedSpace.exp (s • A) x)
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (NormedSpace.exp ((t - s) • A₀) (B (NormedSpace.exp (s • A) x))) s := fun s ↦ by
    let F : ℝ → (E →L[ℝ] E) := fun r ↦ NormedSpace.exp ((t - r) • A₀)
    let g : ℝ → E := fun r ↦ NormedSpace.exp (r • A) x
    have hts : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
      (hasDerivAt_id s).const_sub t
    have hF_raw : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A₀))
        (NormedSpace.exp ((t - s) • A₀) * A₀) (t - s) :=
      hasDerivAt_exp_smul_const A₀ (t - s)
    have hF : HasDerivAt F ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A₀) * A₀)) s :=
      hF_raw.scomp s hts
    have hg : HasDerivAt g (A (g s)) s := by
      simpa [g, ContinuousLinearMap.mul_def] using
        (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s x)
    refine (hF.clm_apply hg).congr_deriv ?_
    change ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A₀) * A₀)) (g s) +
      NormedSpace.exp ((t - s) • A₀) ((A₀ + B) (g s)) =
      NormedSpace.exp ((t - s) • A₀) (B (g s))
    rw [neg_smul, one_smul, neg_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, add_apply, map_add]
    abel
  have hcont_int : Continuous (fun s : ℝ ↦
      NormedSpace.exp ((t - s) • A₀) (B (NormedSpace.exp (s • A) x))) := by
    have hF_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A₀)) := by
      refine continuous_iff_continuousAt.mpr fun s ↦ ?_
      have hts : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
        (hasDerivAt_id s).const_sub t
      exact ((hasDerivAt_exp_smul_const A₀ (t - s)).scomp s hts).continuousAt
    have hg_cont : Continuous (fun s : ℝ ↦ B (NormedSpace.exp (s • A) x)) :=
      B.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
        ((ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_exp_smul_const A s)).continuousAt)
    exact hF_cont.clm_apply hg_cont
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont_int.intervalIntegrable 0 t)
  simp only [φ, sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
    sub_zero] at hint
  exact eq_add_of_sub_eq' hint.symm

/-- **Duhamel–Grönwall stability under linear perturbations**: if $\|\exp(t A_0)\| \le
K_0 \mathrm{e}^{-\alpha_0 t}$ for all $t \ge 0$, then for any bounded linear perturbation $B$,
$\|\exp(t(A_0 + B))\| \le K_0 \mathrm{e}^{-(\alpha_0 - K_0 \|B\|) t}$ for all $t \ge 0$. -/
theorem norm_exp_add_le_of_exp_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A₀ B : E →L[ℝ] E} {K₀ α₀ : ℝ} (hK₀ : 0 < K₀)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A₀)‖ ≤ K₀ * Real.exp (-α₀ * t))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (A₀ + B))‖ ≤ K₀ * Real.exp (-(α₀ - K₀ * (‖B‖)) * t) := by
  let A := A₀ + B
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  by_cases hB0 : ‖B‖ = 0
  · have hB_eq : B = 0 := norm_eq_zero.mp hB0
    simpa [A, hB_eq] using (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg x))
  · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
    have hKB_pos : 0 < K₀ * ‖B‖ := mul_pos hK₀ hB_pos
    let u : ℝ → ℝ := fun r ↦ Real.exp (α₀ * r) * ‖NormedSpace.exp (r • A) x‖
    have hu_cont : Continuous u := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
      refine continuous_norm.comp (continuous_iff_continuousAt.mpr fun r ↦ ?_)
      exact ((ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_exp_smul_const A r)).continuousAt
    have hu_ineq : ∀ r : ℝ, 0 ≤ r →
        u r ≤ K₀ * ‖x‖ + (K₀ * ‖B‖) * ∫ s in (0 : ℝ)..r, u s := fun r hr ↦ by
      have hnorm0 : ‖NormedSpace.exp (r • A₀) x‖ ≤ K₀ * Real.exp (-α₀ * r) * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ x).trans
          (mul_le_mul_of_nonneg_right (hdecay r hr) (norm_nonneg x))
      have hint_cont : Continuous (fun s : ℝ ↦
          K₀ * ‖B‖ * Real.exp (-α₀ * (r - s)) * ‖NormedSpace.exp (s • A) x‖) := by
        refine (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).mul ?_
        exact continuous_norm.comp (continuous_iff_continuousAt.mpr fun s ↦
          ((ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_exp_smul_const A s)).continuousAt)
      have hint_le : ‖∫ s in (0 : ℝ)..r,
            NormedSpace.exp ((r - s) • A₀) (B (NormedSpace.exp (s • A) x))‖ ≤
          ∫ s in (0 : ℝ)..r, K₀ * ‖B‖ * Real.exp (-α₀ * (r - s)) *
            ‖NormedSpace.exp (s • A) x‖ := by
        rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
        refine MeasureTheory.norm_integral_le_of_norm_le hint_cont.integrableOn_Ioc ?_
        refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        have hrs : 0 ≤ r - s := sub_nonneg.mpr hs.2
        calc ‖NormedSpace.exp ((r - s) • A₀) (B (NormedSpace.exp (s • A) x))‖
            ≤ ‖NormedSpace.exp ((r - s) • A₀)‖ * ‖B (NormedSpace.exp (s • A) x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K₀ * Real.exp (-α₀ * (r - s))) * (‖B‖ * ‖NormedSpace.exp (s • A) x‖) :=
              mul_le_mul (hdecay (r - s) hrs) (B.le_opNorm _) (norm_nonneg _) (by positivity)
          _ = K₀ * ‖B‖ * Real.exp (-α₀ * (r - s)) * ‖NormedSpace.exp (s • A) x‖ := by ring
      have hnorm_sum : ‖NormedSpace.exp (r • A) x‖ ≤ K₀ * Real.exp (-α₀ * r) * ‖x‖ +
          ∫ s in (0 : ℝ)..r, K₀ * ‖B‖ * Real.exp (-α₀ * (r - s)) *
            ‖NormedSpace.exp (s • A) x‖ := by
        calc ‖NormedSpace.exp (r • A) x‖
            = ‖NormedSpace.exp (r • A₀) x + ∫ s in (0 : ℝ)..r,
                NormedSpace.exp ((r - s) • A₀) (B (NormedSpace.exp (s • A) x))‖ := by
              rw [duhamel_exp_add A₀ B r x]
          _ ≤ ‖NormedSpace.exp (r • A₀) x‖ + ‖∫ s in (0 : ℝ)..r,
                NormedSpace.exp ((r - s) • A₀) (B (NormedSpace.exp (s • A) x))‖ :=
              norm_add_le _ _
          _ ≤ _ := add_le_add hnorm0 hint_le
      have hmul_exp := mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos (α₀ * r)).le
      have hterm1 : Real.exp (α₀ * r) * (K₀ * Real.exp (-α₀ * r) * ‖x‖) = K₀ * ‖x‖ := by
        calc Real.exp (α₀ * r) * (K₀ * Real.exp (-α₀ * r) * ‖x‖)
            = K₀ * ‖x‖ * (Real.exp (α₀ * r) * Real.exp (-α₀ * r)) := by ring
          _ = K₀ * ‖x‖ * Real.exp (α₀ * r + -α₀ * r) := by rw [Real.exp_add]
          _ = K₀ * ‖x‖ := by simp
      have hterm2 : Real.exp (α₀ * r) * ∫ s in (0 : ℝ)..r,
            K₀ * ‖B‖ * Real.exp (-α₀ * (r - s)) * ‖NormedSpace.exp (s • A) x‖ =
          (K₀ * ‖B‖) * ∫ s in (0 : ℝ)..r, u s := by
        rw [← intervalIntegral.integral_const_mul (K₀ * ‖B‖) u]
        rw [← intervalIntegral.integral_const_mul (Real.exp (α₀ * r))]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [u]
        calc Real.exp (α₀ * r) *
              (K₀ * (‖B‖) * Real.exp (-α₀ * (r - s)) * ‖NormedSpace.exp (s • A) x‖)
            = K₀ * (‖B‖) * (Real.exp (α₀ * r) * Real.exp (-α₀ * (r - s))) *
                ‖NormedSpace.exp (s • A) x‖ := by ring
          _ = K₀ * (‖B‖) * Real.exp (α₀ * r + -α₀ * (r - s)) *
                ‖NormedSpace.exp (s • A) x‖ := by rw [Real.exp_add]
          _ = (K₀ * ‖B‖) * (Real.exp (α₀ * s) * ‖NormedSpace.exp (s • A) x‖) := by
              have heq : α₀ * r + -α₀ * (r - s) = α₀ * s := by ring
              rw [heq]; ring
      calc u r = Real.exp (α₀ * r) * ‖NormedSpace.exp (r • A) x‖ := rfl
        _ ≤ Real.exp (α₀ * r) * (K₀ * Real.exp (-α₀ * r) * ‖x‖ +
              ∫ s in (0 : ℝ)..r, K₀ * ‖B‖ * Real.exp (-α₀ * (r - s)) *
                ‖NormedSpace.exp (s • A) x‖) := hmul_exp
        _ = K₀ * ‖x‖ + (K₀ * ‖B‖) * ∫ s in (0 : ℝ)..r, u s := by
              rw [mul_add, hterm1, hterm2]
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn hKB_pos.le
      (fun r hr ↦ hu_ineq r hr.1) t ⟨ht, le_rfl⟩
    simp only [sub_zero] at hgron
    have hm := mul_le_mul_of_nonneg_left hgron (Real.exp_pos (-α₀ * t)).le
    have hleft : Real.exp (-α₀ * t) * u t = ‖NormedSpace.exp (t • A) x‖ := by
      dsimp only [u]
      rw [← mul_assoc, ← Real.exp_add, show -α₀ * t + α₀ * t = 0 by ring, Real.exp_zero, one_mul]
    have hright : Real.exp (-α₀ * t) * (K₀ * ‖x‖ * Real.exp (K₀ * (‖B‖) * t)) =
        K₀ * Real.exp (-(α₀ - K₀ * (‖B‖)) * t) * ‖x‖ := by
      calc Real.exp (-α₀ * t) * (K₀ * ‖x‖ * Real.exp (K₀ * (‖B‖) * t))
          = K₀ * (Real.exp (-α₀ * t) * Real.exp (K₀ * (‖B‖) * t)) * ‖x‖ := by ring
        _ = K₀ * Real.exp (-α₀ * t + K₀ * (‖B‖) * t) * ‖x‖ := by rw [Real.exp_add]
        _ = K₀ * Real.exp (-(α₀ - K₀ * (‖B‖)) * t) * ‖x‖ := by
            have heq : -α₀ * t + K₀ * (‖B‖) * t = -(α₀ - K₀ * (‖B‖)) * t := by ring
            rw [heq]
    linarith

private lemma norm_exp_real_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hsumA := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hsumR : HasSum (fun k : ℕ ↦ ‖A‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖A‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
  rw [← hsumA.tsum_eq, ← hsumR.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A)).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A)
    hsumR.summable
  cases k with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, div_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' A (Nat.succ_pos k)) (by positivity)

/-- Lipschitz bound for the operator exponential on a real Banach space:
$\|\exp(A) - \exp(B)\| \le \|A - B\| \exp(\max(\|A\|, \|B\|))$. -/
theorem norm_exp_sub_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A B : E →L[ℝ] E) :
    ‖NormedSpace.exp A - NormedSpace.exp B‖ ≤ ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hduh : NormedSpace.exp A x - NormedSpace.exp B x =
      ∫ s in (0 : ℝ)..1,
        NormedSpace.exp ((1 - s) • B) ((A - B) (NormedSpace.exp (s • A) x)) := by
    have h := duhamel_exp_add B (A - B) 1 x
    have hBA : B + (A - B) = A := add_sub_cancel B A
    rw [hBA, one_smul, one_smul] at h
    exact sub_eq_of_eq_add' h
  have hint : ‖∫ s in (0 : ℝ)..1,
        NormedSpace.exp ((1 - s) • B) ((A - B) (NormedSpace.exp (s • A) x))‖ ≤
      (‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) * ‖x‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
      fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    let M := max ‖A‖ ‖B‖
    have h1 : ‖NormedSpace.exp ((1 - s) • B)‖ ≤ Real.exp ((1 - s) * M) := by
      refine (norm_exp_real_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_of_nonneg hs1]
      exact mul_le_mul_of_nonneg_left (le_max_right ‖A‖ ‖B‖) hs1
    have h2 : ‖NormedSpace.exp (s • A) x‖ ≤ Real.exp (s * M) * ‖x‖ := by
      refine (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right ?_
        (norm_nonneg x))
      refine (norm_exp_real_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left (le_max_left ‖A‖ ‖B‖) hs0
    have hexp : Real.exp ((1 - s) * M) * Real.exp (s * M) = Real.exp M := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ‖NormedSpace.exp ((1 - s) • B) ((A - B) (NormedSpace.exp (s • A) x))‖
        ≤ ‖NormedSpace.exp ((1 - s) • B)‖ * ‖(A - B) (NormedSpace.exp (s • A) x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖NormedSpace.exp ((1 - s) • B)‖ * (‖A - B‖ * ‖NormedSpace.exp (s • A) x‖) :=
          mul_le_mul_of_nonneg_left ((A - B).le_opNorm _) (norm_nonneg _)
      _ ≤ Real.exp ((1 - s) * M) * (‖A - B‖ * (Real.exp (s * M) * ‖x‖)) := by gcongr
      _ = ‖A - B‖ * (Real.exp ((1 - s) * M) * Real.exp (s * M)) * ‖x‖ := by ring
      _ = ‖A - B‖ * Real.exp M * ‖x‖ := by rw [hexp]
  rw [sub_apply, hduh]
  simpa using hint

end DuhamelGronwall

/-! ### Neumann-series inversion in a complete normed ring -/

section NeumannSeries

/-- Neumann series $1 + \sum_{k=1}^\infty (-a)^k$ inverting $1 + a$ when $\|a\| < 1$. -/
def neumannInv {𝔸 : Type*} [NormedRing 𝔸] (a : 𝔸) : 𝔸 :=
  1 + ∑' k : ℕ, (-a) ^ (k + 1)

theorem neumannInv_def {𝔸 : Type*} [NormedRing 𝔸] (a : 𝔸) :
    neumannInv a = 1 + ∑' k : ℕ, (-a) ^ (k + 1) := by rfl

private lemma summable_neg_pow_succ {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]
    {a : 𝔸} (ha : ‖a‖ < 1) :
    Summable (fun k : ℕ ↦ (-a) ^ (k + 1)) := by
  have hnorm : Summable (fun k : ℕ ↦ ‖(-a) ^ (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left ‖a‖)
    calc ‖(-a) ^ (k + 1)‖ ≤ ‖-a‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ = ‖a‖ * ‖a‖ ^ k := by rw [norm_neg, pow_succ']
  exact hnorm.of_norm

/-- Right-inverse identity $(1 + a) \cdot \mathrm{neumannInv}(a) = 1$ for $\|a\| < 1$. -/
theorem one_add_mul_neumannInv {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]
    {a : 𝔸} (ha : ‖a‖ < 1) :
    (1 + a) * neumannInv a = 1 := by
  have hsum : Summable (fun k : ℕ ↦ (-a) ^ (k + 1)) := summable_neg_pow_succ ha
  have hmul : a * ∑' k : ℕ, (-a) ^ (k + 1) = -∑' k : ℕ, (-a) ^ (k + 2) := by
    have hneg : (-a) * ∑' k : ℕ, (-a) ^ (k + 1) = ∑' k : ℕ, (-a) * (-a) ^ (k + 1) :=
      (hsum.hasSum.mul_left (-a)).tsum_eq.symm
    have hsum_eq : ∑' k : ℕ, (-a) * (-a) ^ (k + 1) = ∑' k : ℕ, (-a) ^ (k + 2) :=
      tsum_congr fun k ↦ by rw [← pow_succ']
    calc a * ∑' k : ℕ, (-a) ^ (k + 1)
        = -((-a) * ∑' k : ℕ, (-a) ^ (k + 1)) := by rw [neg_mul, neg_neg]
      _ = -(∑' k : ℕ, (-a) * (-a) ^ (k + 1)) := by rw [hneg]
      _ = -∑' k : ℕ, (-a) ^ (k + 2) := by rw [hsum_eq]
  have htail := hsum.tsum_eq_zero_add
  rw [neumannInv_def, add_mul, one_mul, mul_add, mul_one, hmul]
  rw [htail, pow_one]
  change 1 + (-a + ∑' k : ℕ, (-a) ^ (k + 2)) + (a + -∑' k : ℕ, (-a) ^ (k + 2)) = 1
  abel

/-- Left-inverse identity $\mathrm{neumannInv}(a) \cdot (1 + a) = 1$ for $\|a\| < 1$. -/
theorem neumannInv_mul_one_add {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]
    {a : 𝔸} (ha : ‖a‖ < 1) :
    neumannInv a * (1 + a) = 1 := by
  have hsum : Summable (fun k : ℕ ↦ (-a) ^ (k + 1)) := summable_neg_pow_succ ha
  have hmul : (∑' k : ℕ, (-a) ^ (k + 1)) * a = -∑' k : ℕ, (-a) ^ (k + 2) := by
    have hneg : (∑' k : ℕ, (-a) ^ (k + 1)) * (-a) = ∑' k : ℕ, (-a) ^ (k + 1) * (-a) :=
      (hsum.hasSum.mul_right (-a)).tsum_eq.symm
    have hsum_eq : ∑' k : ℕ, (-a) ^ (k + 1) * (-a) = ∑' k : ℕ, (-a) ^ (k + 2) :=
      tsum_congr fun k ↦ by rw [← pow_succ]
    calc (∑' k : ℕ, (-a) ^ (k + 1)) * a
        = -((∑' k : ℕ, (-a) ^ (k + 1)) * (-a)) := by rw [mul_neg, neg_neg]
      _ = -(∑' k : ℕ, (-a) ^ (k + 1) * (-a)) := by rw [hneg]
      _ = -∑' k : ℕ, (-a) ^ (k + 2) := by rw [hsum_eq]
  have htail := hsum.tsum_eq_zero_add
  rw [neumannInv_def, mul_add, mul_one, add_mul, one_mul, hmul]
  rw [htail, pow_one]
  change 1 + (-a + ∑' k : ℕ, (-a) ^ (k + 2)) + (a + -∑' k : ℕ, (-a) ^ (k + 2)) = 1
  abel

/-- Remainder estimate $\|\mathrm{neumannInv}(a) - 1\| \le 2 \|a\|$ whenever $\|a\| \le 1/2$. -/
theorem norm_neumannInv_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸]
    {a : 𝔸} (ha : ‖a‖ ≤ 1 / 2) :
    ‖neumannInv a - 1‖ ≤ 2 * ‖a‖ := by
  have ha_lt : ‖a‖ < 1 := lt_of_le_of_lt ha (by norm_num)
  have hsum := summable_neg_pow_succ ha_lt
  have hnorm : Summable (fun k : ℕ ↦ ‖(-a) ^ (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_two).mul_left ‖a‖)
    calc ‖(-a) ^ (k + 1)‖ ≤ ‖-a‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ = ‖a‖ * ‖a‖ ^ k := by rw [norm_neg, pow_succ']
      _ ≤ ‖a‖ * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha k) (norm_nonneg a)
  rw [neumannInv_def, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  have hmaj : Summable (fun k : ℕ ↦ ‖a‖ * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_two).mul_left ‖a‖
  have hle : ∑' k : ℕ, ‖(-a) ^ (k + 1)‖ ≤ ∑' k : ℕ, ‖a‖ * (1 / 2 : ℝ) ^ k := by
    refine hnorm.tsum_le_tsum (fun k ↦ ?_) hmaj
    calc ‖(-a) ^ (k + 1)‖ ≤ ‖-a‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ = ‖a‖ * ‖a‖ ^ k := by rw [norm_neg, pow_succ']
      _ ≤ ‖a‖ * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha k) (norm_nonneg a)
  refine hle.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_two]
  ring

end NeumannSeries

end Papers.arxiv_2303_17308
