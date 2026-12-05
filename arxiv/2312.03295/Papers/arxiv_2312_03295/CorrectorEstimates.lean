module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2312_03295.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2312_03295.Compatibility
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Corrector Derivative Representation and Uniform `Lᵖ` Estimates

Formalizes the totalization-guarded reciprocal exponent `invExp`, existence of smooth cut-off
functions `IsCutoff`, algebraic and differential closure of the corrector coefficient class
`IsCorrectorCoeff`, the inductive derivative representation of `correctorPhi0`, the core
exponential-layer integral bound, and Lemma `\ref{b:corrector_estimate}` (uniform `Lᵖ(D)` bounds
for `1 ≤ p ≤ ∞`) for `arXiv:2312.03295` under standard Lean axioms.

## Main declarations

* `invExp`: totalization-guarded reciprocal exponent `1 / p` (`0` when `p = ⊤`).
* `exists_isCutoff`: existence of a smooth boundary-layer cut-off function `δ`.
* `IsCorrectorCoeff.mono`, `IsCorrectorCoeff.mul_smooth`, `IsCorrectorCoeff.const_mul`,
  `IsCorrectorCoeff.exists_eqOn_mul_sin_zpow`, `IsCorrectorCoeff.contDiffOn_Ioo`,
  `IsCorrectorCoeff.exists_eqOn_deriv_Ioo`: algebraic and differential closure of `a_{0,q}(τ)`.
* `iteratedPartialEtaTau_correctorPhi0_eq`, `iteratedPartialEtaTau_correctorPhi0_eq_zero`,
  `continuousOn_iteratedPartialEtaTau_correctorPhi0`: inductive derivative expansion on `(π, 2π)`,
  vanishing on `(0, π)`, and continuity on `coordDomainLower R`.
* `volume_restrict_coordDomain_eq`, `aestronglyMeasurable_of_coordDomain`,
  `eLpNorm_coordDomain_eq_lower`: decomposition of `coordDomain R` into upper and lower halves.
* `lintegral_exp_layer_le`, `exp_layer_integral_le`: exponential-layer integral bound
  `∫_{(0, R) × (π, 2π)} (-sin τ)^p exp(c A sin τ · η / ε) dη dτ ≤ (π / (c A)) ε`.
* `corrector_estimate`, `corrector_estimate_sSup`, `corrector_estimate_of_compat`: uniform
  `Lᵖ(D)` bounds (`1 ≤ p ≤ ∞`) for weighted derivatives of `φ⁰`.

## Source correspondence

Corresponds to Lemma `\ref{b:corrector_estimate}` (`Elliptical_Domain.tex:91-98`,
`Appendix.tex:120-171`) of `arXiv:2312.03295`.

-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

/-! ### Totalization-Guarded Reciprocal Exponent -/

/-- Reciprocal exponent `p⁻¹` in `ℝ`, defined to be `0` when `p = ⊤`. -/
noncomputable def invExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else p.toReal⁻¹

@[simp]
lemma invExp_top : invExp ⊤ = 0 := by
  simp [invExp]

@[simp]
lemma invExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) : invExp p = p.toReal⁻¹ := by
  simp [invExp, hp]

lemma invExp_one : invExp 1 = 1 := by
  simp [invExp]

lemma invExp_two : invExp 2 = (2 : ℝ)⁻¹ := by
  simp [invExp]

/-! ### Smooth Cut-off Existence -/

/-- Existence of a smooth cut-off function `δ` equal to `1` on `[0, R/2]` and `0` on
`[3R/4, R]` for any `R > 0`. -/
theorem exists_isCutoff {R : ℝ} (hR : 0 < R) : ∃ δ : ℝ → ℝ, IsCutoff R δ := by
  obtain ⟨μ, hμ_cd, _, _, hμ_zero, hμ_one, _⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff (a := R / 2) (b := 3 * R / 4) (v := 1)
      (by linarith) zero_le_one
  exact ⟨μ, hμ_cd.of_le (by simp), fun η hη ↦ hμ_one η hη.2, fun η hη ↦ hμ_zero η hη.1⟩

/-! ### Closure Properties of `IsCorrectorCoeff` and Inductive Derivative Formula -/

/-- Monotonicity of `IsCorrectorCoeff` in the weight index `q`. -/
lemma IsCorrectorCoeff.mono {v0 : ℝ → ℝ} {q₁ q₂ : ℤ} {a : ℝ → ℝ}
    (ha : IsCorrectorCoeff v0 q₁ a) (hq : q₁ ≤ q₂) :
    IsCorrectorCoeff v0 q₂ a := by
  induction ha with
  | zero => exact .zero q₂
  | term hc j r hjr => exact .term hc j r (hjr.trans hq)
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

/-- Multiplying a corrector coefficient by a smooth function preserves `IsCorrectorCoeff`. -/
lemma IsCorrectorCoeff.mul_smooth {v0 c : ℝ → ℝ} {q : ℤ} {a : ℝ → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (ha : IsCorrectorCoeff v0 q a) :
    IsCorrectorCoeff v0 q (fun τ ↦ c τ * a τ) := by
  induction ha with
  | zero =>
    have hfun : (fun τ ↦ c τ * (0 : ℝ → ℝ) τ) = 0 := by ext τ; simp
    rw [hfun]
    exact .zero q
  | @term c' hc' j r hjr =>
    have hfun : (fun τ ↦ c τ * (c' τ * (Real.sin τ) ^ (-j) * iteratedDeriv r v0 τ)) =
        fun τ ↦ (c τ * c' τ) * (Real.sin τ) ^ (-j) * iteratedDeriv r v0 τ := by
      ext τ; ring
    rw [hfun]
    exact .term (hc.mul hc') j r hjr
  | add _ _ ih₁ ih₂ =>
    simpa only [mul_add] using IsCorrectorCoeff.add ih₁ ih₂

/-- Multiplying a corrector coefficient by a constant preserves `IsCorrectorCoeff`. -/
lemma IsCorrectorCoeff.const_mul {v0 : ℝ → ℝ} {q : ℤ} {a : ℝ → ℝ}
    (c : ℝ) (ha : IsCorrectorCoeff v0 q a) :
    IsCorrectorCoeff v0 q (fun τ ↦ c * a τ) :=
  ha.mul_smooth contDiff_const

/-- Multiplying a corrector coefficient by `(sin τ)^(-k)` increases its weight index by `k`
wherever `sin τ ≠ 0`. -/
lemma IsCorrectorCoeff.exists_eqOn_mul_sin_zpow {v0 : ℝ → ℝ} {q : ℤ} {a : ℝ → ℝ}
    (ha : IsCorrectorCoeff v0 q a) (k : ℤ) :
    ∃ a' : ℝ → ℝ, IsCorrectorCoeff v0 (q + k) a' ∧
      ∀ τ, Real.sin τ ≠ 0 → a' τ = (Real.sin τ) ^ (-k) * a τ := by
  induction ha with
  | zero =>
    exact ⟨0, .zero (q + k), fun _ _ ↦ by simp⟩
  | @term c hc j r hjr =>
    refine ⟨fun τ ↦ c τ * (Real.sin τ) ^ (-(j + k)) * iteratedDeriv r v0 τ,
      .term hc (j + k) r (by omega), fun τ hsin ↦ ?_⟩
    dsimp only
    rw [neg_add, zpow_add₀ hsin]
    ring
  | add _ _ ih₁ ih₂ =>
    obtain ⟨a₁', ha₁', heq₁⟩ := ih₁
    obtain ⟨a₂', ha₂', heq₂⟩ := ih₂
    refine ⟨fun τ ↦ a₁' τ + a₂' τ, .add ha₁' ha₂', fun τ hsin ↦ ?_⟩
    dsimp only
    rw [heq₁ τ hsin, heq₂ τ hsin, mul_add]

private lemma sin_neg_of_mem_Ioo_pi_two_pi {τ : ℝ} (hτ : τ ∈ Ioo Real.pi (2 * Real.pi)) :
    Real.sin τ < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (x := τ - Real.pi)
    (by linarith [hτ.1]) (by linarith [hτ.2])
  rw [Real.sin_sub_pi] at h
  linarith

private lemma contDiffOn_iteratedDeriv_Ioo {v0 : ℝ → ℝ}
    (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi))) (r : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv r v0) (Ioo Real.pi (2 * Real.pi)) := by
  induction r with
  | zero => simpa using hv0
  | succ r ih =>
    rw [iteratedDeriv_succ]
    intro τ hτ
    have hat : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv r v0) τ :=
      ih.contDiffAt (isOpen_Ioo.mem_nhds hτ)
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (iteratedDeriv r v0)) τ :=
      hat.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ (iteratedDeriv r v0) x 1) τ :=
      ev.contDiff.contDiffAt.comp τ hfd
    have hfun : (fun x ↦ fderiv ℝ (iteratedDeriv r v0) x 1) = deriv (iteratedDeriv r v0) := by
      ext x; exact fderiv_apply_one_eq_deriv
    rw [hfun] at hcomp
    exact hcomp.contDiffWithinAt

private lemma contDiffAt_sin_zpow {τ : ℝ} (hne : Real.sin τ ≠ 0) (k : ℤ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ (Real.sin t) ^ k) τ := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      (Real.contDiff_sin.pow n).contDiffAt
  | negSucc n =>
    have hpow_ne : (Real.sin τ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hne
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ ((Real.sin t) ^ (n + 1))⁻¹) τ :=
      ((Real.contDiff_sin.pow (n + 1)).contDiffAt (x := τ)).inv hpow_ne
    convert h1 using 1
    ext t
    exact zpow_negSucc (Real.sin t) n

/-- Every corrector coefficient is smooth on `(π, 2π)` whenever `v0` is smooth on `(π, 2π)`. -/
lemma IsCorrectorCoeff.contDiffOn_Ioo {v0 : ℝ → ℝ} {q : ℤ} {a : ℝ → ℝ}
    (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)))
    (ha : IsCorrectorCoeff v0 q a) :
    ContDiffOn ℝ (⊤ : ℕ∞) a (Ioo Real.pi (2 * Real.pi)) := by
  induction ha with
  | zero => exact contDiffOn_const
  | term hc j r _ =>
    have hsin : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ ↦ (Real.sin τ) ^ (-j))
        (Ioo Real.pi (2 * Real.pi)) := fun τ hτ ↦
      (contDiffAt_sin_zpow (sin_neg_of_mem_Ioo_pi_two_pi hτ).ne (-j)).contDiffWithinAt
    exact (hc.contDiffOn.mul hsin).mul (contDiffOn_iteratedDeriv_Ioo hv0 r)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

/-- Differentiating a corrector coefficient of weight `q` on `(π, 2π)` yields a corrector
coefficient of weight `q + 1` agreeing with `deriv a` on `(π, 2π)`. -/
lemma IsCorrectorCoeff.exists_eqOn_deriv_Ioo {v0 : ℝ → ℝ} {q : ℤ} {a : ℝ → ℝ}
    (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)))
    (ha : IsCorrectorCoeff v0 q a) :
    ∃ a' : ℝ → ℝ, IsCorrectorCoeff v0 (q + 1) a' ∧
      EqOn (deriv a) a' (Ioo Real.pi (2 * Real.pi)) := by
  induction ha with
  | zero =>
    exact ⟨0, .zero (q + 1), fun τ _ ↦ by simp⟩
  | @term c hc j r hjr =>
    let t₁ : ℝ → ℝ := fun τ ↦ deriv c τ * (Real.sin τ) ^ (-j) * iteratedDeriv r v0 τ
    let t₂ : ℝ → ℝ := fun τ ↦
      (c τ * ((-j : ℝ) * Real.cos τ)) * (Real.sin τ) ^ (-(j + 1)) * iteratedDeriv r v0 τ
    let t₃ : ℝ → ℝ := fun τ ↦ c τ * (Real.sin τ) ^ (-j) * iteratedDeriv (r + 1) v0 τ
    have ht₁ : IsCorrectorCoeff v0 (q + 1) t₁ :=
      .term (contDiff_infty_iff_deriv.mp hc).2 j r (by omega)
    have ht₂ : IsCorrectorCoeff v0 (q + 1) t₂ :=
      .term (hc.mul (contDiff_const.mul Real.contDiff_cos)) (j + 1) r (by omega)
    have ht₃ : IsCorrectorCoeff v0 (q + 1) t₃ :=
      .term hc j (r + 1) (by omega)
    refine ⟨fun τ ↦ (t₁ τ + t₂ τ) + t₃ τ, .add (.add ht₁ ht₂) ht₃, fun τ hτ ↦ ?_⟩
    have hne : Real.sin τ ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi hτ).ne
    have hdc : HasDerivAt c (deriv c τ) τ := (hc.differentiable (by simp) τ).hasDerivAt
    have hdsin : HasDerivAt (fun t ↦ (Real.sin t) ^ (-j))
        ((-j : ℝ) * (Real.sin τ) ^ (-j - 1) * Real.cos τ) τ := by
      have h1 := (hasDerivAt_zpow (-j) (Real.sin τ) (Or.inl hne)).comp τ (Real.hasDerivAt_sin τ)
      convert h1 using 1
      · rfl
      · rw [Int.cast_neg]
    have hdv : HasDerivAt (iteratedDeriv r v0) (iteratedDeriv (r + 1) v0 τ) τ := by
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv r v0) τ :=
        (contDiffOn_iteratedDeriv_Ioo hv0 r).contDiffAt (isOpen_Ioo.mem_nhds hτ)
      rw [iteratedDeriv_succ]
      exact (hcd.differentiableAt (by simp)).hasDerivAt
    have hprod_d : deriv (fun t ↦ c t * (Real.sin t) ^ (-j) * iteratedDeriv r v0 t) τ =
        (deriv c τ * (Real.sin τ) ^ (-j) +
          c τ * ((-j : ℝ) * (Real.sin τ) ^ (-j - 1) * Real.cos τ)) * iteratedDeriv r v0 τ +
        (c τ * (Real.sin τ) ^ (-j)) * iteratedDeriv (r + 1) v0 τ :=
      ((hdc.mul hdsin).mul hdv).deriv
    have heq_exp : -j - 1 = -(j + 1) := by ring
    change deriv (fun t ↦ c t * (Real.sin t) ^ (-j) * iteratedDeriv r v0 t) τ = _
    rw [hprod_d, heq_exp]
    dsimp only [t₁, t₂, t₃]
    ring
  | @add a₁ a₂ ha₁ ha₂ ih₁ ih₂ =>
    obtain ⟨a₁', ha₁', heq₁⟩ := ih₁
    obtain ⟨a₂', ha₂', heq₂⟩ := ih₂
    refine ⟨fun τ ↦ a₁' τ + a₂' τ, .add ha₁' ha₂', fun τ hτ ↦ ?_⟩
    have hd₁ : DifferentiableAt ℝ a₁ τ :=
      (ha₁.contDiffOn_Ioo hv0).contDiffAt (isOpen_Ioo.mem_nhds hτ) |>.differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ a₂ τ :=
      (ha₂.contDiffOn_Ioo hv0).contDiffAt (isOpen_Ioo.mem_nhds hτ) |>.differentiableAt (by simp)
    change deriv (a₁ + a₂) τ = a₁' τ + a₂' τ
    rw [deriv_add hd₁ hd₂, heq₁ hτ, heq₂ hτ]

/-- On the upper half-angle strip `τ ∈ (0, π)`, all mixed partial derivatives of `correctorPhi0`
vanish identically. -/
lemma iteratedPartialEtaTau_correctorPhi0_eq_zero (A : ℝ) (v0 : ℝ → ℝ) (ε : ℝ) (s m : ℕ)
    {q : ℝ × ℝ} (hq : q.2 ∈ Ioo 0 Real.pi) :
    iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m q = 0 := by
  rw [iteratedPartialEtaTau_apply]
  have hinner : (fun η : ℝ ↦ iteratedDeriv m (fun τ ↦ correctorPhi0 A v0 ε (η, τ)) q.2) = 0 := by
    ext η
    have hev : (fun τ ↦ correctorPhi0 A v0 ε (η, τ)) =ᶠ[𝓝 q.2] (0 : ℝ → ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with τ hτ
      simp only [correctorPhi0_apply, Pi.zero_apply, mem_Icc, ite_eq_right_iff]
      intro hmem
      linarith [hτ.2, hmem.1]
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_zero, Pi.zero_apply]
  rw [hinner, iteratedDeriv_const_zero]

private lemma iteratedDeriv_tau_correctorPhi0_eq (A : ℝ) {v0 : ℝ → ℝ}
    (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi))) (m : ℕ) :
    ∃ coeffs : Fin (m + 1) → (ℝ → ℝ),
      (∀ k, IsCorrectorCoeff v0 (m : ℤ) (coeffs k)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ η : ℝ, ∀ τ ∈ Ioo Real.pi (2 * Real.pi),
        iteratedDeriv m (fun τ' ↦ correctorPhi0 A v0 ε (η, τ')) τ =
          (∑ k : Fin (m + 1), coeffs k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) *
            Real.exp (A * Real.sin τ * (η / ε)) := by
  induction m with
  | zero =>
    refine ⟨fun _ τ ↦ (1 : ℝ) * (Real.sin τ) ^ (-(0 : ℤ)) * iteratedDeriv 0 v0 τ,
      fun _ ↦ .term contDiff_const 0 0 (by omega), fun _ η τ hτ ↦ ?_⟩
    have hmem : τ ∈ Icc Real.pi (2 * Real.pi) := ⟨hτ.1.le, hτ.2.le⟩
    rw [iteratedDeriv_zero, correctorPhi0_apply, Fin.sum_univ_one]
    simp only [hmem, ite_true, Fin.val_zero, neg_zero, zpow_zero, one_mul, pow_zero, mul_one,
      iteratedDeriv_zero]
    congr 2
    ring
  | succ m ih =>
    obtain ⟨a, ha_mem, ha_eq⟩ := ih
    have hderiv : ∀ k : Fin (m + 1), ∃ a' : ℝ → ℝ,
        IsCorrectorCoeff v0 ((m + 1 : ℕ) : ℤ) a' ∧
          EqOn (deriv (a k)) a' (Ioo Real.pi (2 * Real.pi)) := fun k ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (ha_mem k).exists_eqOn_deriv_Ioo hv0
    have hsin : ∀ k : Fin (m + 1), ∃ b : ℝ → ℝ,
        IsCorrectorCoeff v0 ((m + 1 : ℕ) : ℤ) b ∧
          ∀ τ, Real.sin τ ≠ 0 → b τ = (Real.sin τ) ^ (-(1 : ℤ)) * a k τ := fun k ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using (ha_mem k).exists_eqOn_mul_sin_zpow 1
    choose a' ha'_mem ha'_eq using hderiv
    choose b hb_mem hb_eq using hsin
    let c₁ : Fin (m + 1) → (ℝ → ℝ) := fun k τ ↦ a' k τ + ((k : ℝ) * Real.cos τ) * b k τ
    let c₂ : Fin (m + 1) → (ℝ → ℝ) := fun k τ ↦ (-A * Real.cos τ) * b k τ
    have hc₁_mem : ∀ k, IsCorrectorCoeff v0 ((m + 1 : ℕ) : ℤ) (c₁ k) := fun k ↦
      .add (ha'_mem k) ((hb_mem k).mul_smooth (contDiff_const.mul Real.contDiff_cos))
    have hc₂_mem : ∀ k, IsCorrectorCoeff v0 ((m + 1 : ℕ) : ℤ) (c₂ k) := fun k ↦
      (hb_mem k).mul_smooth (contDiff_const.mul Real.contDiff_cos)
    let coeffs : Fin (m + 2) → (ℝ → ℝ) := fun j τ ↦
      (if h : (j : ℕ) < m + 1 then c₁ ⟨j, h⟩ τ else 0) +
        (if h : 0 < (j : ℕ) then c₂ ⟨(j : ℕ) - 1, by omega⟩ τ else 0)
    have hcoeffs_mem : ∀ j, IsCorrectorCoeff v0 ((m + 1 : ℕ) : ℤ) (coeffs j) := fun j ↦ by
      refine .add ?_ ?_
      · by_cases h : (j : ℕ) < m + 1
        · simpa [h] using hc₁_mem ⟨j, h⟩
        · have h0 : (fun τ ↦ if h : (j : ℕ) < m + 1 then c₁ ⟨j, h⟩ τ else 0) = 0 := by
            ext τ; simp [h]
          rw [h0]; exact .zero _
      · by_cases h : 0 < (j : ℕ)
        · simpa [h] using hc₂_mem ⟨(j : ℕ) - 1, by omega⟩
        · have h0 : (fun τ ↦ if h : 0 < (j : ℕ) then c₂ ⟨(j : ℕ) - 1, by omega⟩ τ else 0) = 0 := by
            ext τ; simp [h]
          rw [h0]; exact .zero _
    refine ⟨coeffs, hcoeffs_mem, fun {ε} hε η τ hτ ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun τ' ↦ correctorPhi0 A v0 ε (η, τ')) =ᶠ[𝓝 τ]
        fun τ' ↦ (∑ k : Fin (m + 1), a k τ' * ((-Real.sin τ') * (η / ε)) ^ (k : ℕ)) *
          Real.exp (A * Real.sin τ' * (η / ε)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with τ' hτ'
      exact ha_eq hε η τ' hτ'
    rw [hev.deriv_eq]
    have hne : Real.sin τ ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi hτ).ne
    have hterm_deriv : ∀ k : Fin (m + 1),
        HasDerivAt (fun τ' ↦ a k τ' * ((-Real.sin τ') * (η / ε)) ^ (k : ℕ))
          (c₁ k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) τ := fun k ↦ by
      have hda : HasDerivAt (a k) (a' k τ) τ := by
        have hd : DifferentiableAt ℝ (a k) τ :=
          ((ha_mem k).contDiffOn_Ioo hv0).contDiffAt (isOpen_Ioo.mem_nhds hτ)
            |>.differentiableAt (by simp)
        rw [← ha'_eq k hτ]
        exact hd.hasDerivAt
      have hdu : HasDerivAt (fun τ' ↦ (-Real.sin τ') * (η / ε)) ((-Real.cos τ) * (η / ε)) τ :=
        (Real.hasDerivAt_sin τ).neg.mul_const (η / ε)
      have hdpow : HasDerivAt (fun τ' ↦ ((-Real.sin τ') * (η / ε)) ^ (k : ℕ))
          ((k : ℝ) * ((-Real.sin τ) * (η / ε)) ^ ((k : ℕ) - 1) * ((-Real.cos τ) * (η / ε))) τ :=
        hdu.pow (k : ℕ)
      convert hda.mul hdpow using 1
      dsimp only [c₁]
      rw [hb_eq k τ hne, zpow_neg_one]
      cases hk : (k : ℕ) with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hne]
        ring
    have hsum_deriv : HasDerivAt
        (fun τ' ↦ ∑ k : Fin (m + 1), a k τ' * ((-Real.sin τ') * (η / ε)) ^ (k : ℕ))
        (∑ k : Fin (m + 1), c₁ k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) τ :=
      HasDerivAt.fun_sum fun k _ ↦ hterm_deriv k
    have hexp_deriv : HasDerivAt (fun τ' ↦ Real.exp (A * Real.sin τ' * (η / ε)))
        (Real.exp (A * Real.sin τ * (η / ε)) * (A * Real.cos τ * (η / ε))) τ :=
      (((Real.hasDerivAt_sin τ).const_mul A).mul_const (η / ε)).exp
    have hprod_deriv : deriv (fun τ' ↦
        (∑ k : Fin (m + 1), a k τ' * ((-Real.sin τ') * (η / ε)) ^ (k : ℕ)) *
          Real.exp (A * Real.sin τ' * (η / ε))) τ =
        (∑ k : Fin (m + 1), c₁ k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) *
            Real.exp (A * Real.sin τ * (η / ε)) +
          (∑ k : Fin (m + 1), a k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) *
            (Real.exp (A * Real.sin τ * (η / ε)) * (A * Real.cos τ * (η / ε))) :=
      (hsum_deriv.mul hexp_deriv).deriv
    rw [hprod_deriv]
    have hsplit : ∑ j : Fin (m + 2), coeffs j τ * ((-Real.sin τ) * (η / ε)) ^ (j : ℕ) =
        (∑ k : Fin (m + 1), c₁ k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) +
          ∑ k : Fin (m + 1), c₂ k τ * ((-Real.sin τ) * (η / ε)) ^ ((k : ℕ) + 1) := by
      simp_rw [coeffs, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.eta, Fin.val_last, lt_self_iff_false,
          dite_false, zero_mul, add_zero]
      · rw [Fin.sum_univ_succ]
        simp
    rw [hsplit, add_mul]
    congr 1
    have hsec : ∑ k : Fin (m + 1), c₂ k τ * ((-Real.sin τ) * (η / ε)) ^ ((k : ℕ) + 1) =
        (∑ k : Fin (m + 1), a k τ * ((-Real.sin τ) * (η / ε)) ^ (k : ℕ)) *
          (A * Real.cos τ * (η / ε)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c₂]
      rw [hb_eq k τ hne, zpow_neg_one, pow_succ]
      field_simp [hne]
    rw [hsec]
    ring

/-- Inductive derivative representation of `∂_η^s ∂_τ^m φ⁰` on `τ ∈ (π, 2π)`
(`Appendix.tex:136`). -/
theorem iteratedPartialEtaTau_correctorPhi0_eq (A : ℝ) {v0 : ℝ → ℝ}
    (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi))) (s m : ℕ) :
    ∃ coeffs : Fin (m + 1) → (ℝ → ℝ),
      (∀ k, IsCorrectorCoeff v0 (-(s : ℤ) + m) (coeffs k)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {q : ℝ × ℝ}, q.2 ∈ Ioo Real.pi (2 * Real.pi) →
        iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m q =
          ε ^ (-(s : ℤ)) *
            (∑ k : Fin (m + 1), coeffs k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)) *
            Real.exp (A * Real.sin q.2 * (q.1 / ε)) := by
  induction s with
  | zero =>
    obtain ⟨coeffs, hmem, heq⟩ := iteratedDeriv_tau_correctorPhi0_eq A hv0 m
    refine ⟨coeffs, by simpa using hmem, fun {ε} hε {q} hq ↦ ?_⟩
    rw [iteratedPartialEtaTau_apply]
    simpa [iteratedDeriv_zero] using heq hε q.1 q.2 hq
  | succ s ih =>
    obtain ⟨a, ha_mem, ha_eq⟩ := ih
    have hmul_sin : ∀ k : Fin (m + 1), ∃ b : ℝ → ℝ,
        IsCorrectorCoeff v0 (-((s + 1 : ℕ) : ℤ) + m) b ∧
          ∀ τ, Real.sin τ ≠ 0 → b τ = Real.sin τ * a k τ := fun k ↦ by
      obtain ⟨b, hb, heq⟩ := (ha_mem k).exists_eqOn_mul_sin_zpow (-1)
      refine ⟨b, hb.mono (by omega), fun τ hsin ↦ ?_⟩
      simpa using heq τ hsin
    choose b hb_mem hb_eq using hmul_sin
    let c₁ : Fin (m + 1) → (ℝ → ℝ) := fun k τ ↦ A * b k τ
    let c₂ : Fin (m + 1) → (ℝ → ℝ) := fun k τ ↦ -((k : ℝ) * b k τ)
    have hc₁_mem : ∀ k, IsCorrectorCoeff v0 (-((s + 1 : ℕ) : ℤ) + m) (c₁ k) := fun k ↦
      (hb_mem k).const_mul A
    have hc₂_mem : ∀ k, IsCorrectorCoeff v0 (-((s + 1 : ℕ) : ℤ) + m) (c₂ k) := fun k ↦ by
      have hfun : c₂ k = fun τ ↦ (-(k : ℝ)) * b k τ := by ext τ; simp [c₂]
      rw [hfun]
      exact (hb_mem k).const_mul (-(k : ℝ))
    let coeffs : Fin (m + 1) → (ℝ → ℝ) := fun j τ ↦
      c₁ j τ + if h : (j : ℕ) + 1 < m + 1 then c₂ ⟨(j : ℕ) + 1, h⟩ τ else 0
    have hcoeffs_mem : ∀ j, IsCorrectorCoeff v0 (-((s + 1 : ℕ) : ℤ) + m) (coeffs j) := fun j ↦ by
      refine .add (hc₁_mem j) ?_
      by_cases h : (j : ℕ) + 1 < m + 1
      · simpa [h] using hc₂_mem ⟨(j : ℕ) + 1, h⟩
      · have h0 : (fun τ ↦ if h : (j : ℕ) + 1 < m + 1 then
            c₂ ⟨(j : ℕ) + 1, h⟩ τ else 0) = 0 := by
          ext τ; simp [h]
        rw [h0]; exact .zero _
    refine ⟨coeffs, hcoeffs_mem, fun {ε} hε {q} hq ↦ ?_⟩
    have hstep : iteratedPartialEtaTau (correctorPhi0 A v0 ε) (s + 1) m q =
        deriv (fun η ↦ iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m (η, q.2)) q.1 := by
      rw [iteratedPartialEtaTau_apply, iteratedDeriv_succ]
      rfl
    have hfun : (fun η ↦ iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m (η, q.2)) =
        fun η ↦ ε ^ (-(s : ℤ)) *
          (∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (η / ε)) ^ (k : ℕ)) *
          Real.exp (A * Real.sin q.2 * (η / ε)) :=
      funext fun η ↦ ha_eq hε (q := (η, q.2)) hq
    rw [hstep, hfun]
    have hne : Real.sin q.2 ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi hq).ne
    have hdu : HasDerivAt (fun η ↦ (-Real.sin q.2) * (η / ε)) ((-Real.sin q.2) / ε) q.1 := by
      have h1 : HasDerivAt (fun η ↦ (-Real.sin q.2 / ε) * η) ((-Real.sin q.2) / ε) q.1 := by
        simpa using (hasDerivAt_id q.1).const_mul (-Real.sin q.2 / ε)
      convert h1 using 1
      ext η; ring
    have hsum_deriv : HasDerivAt
        (fun η ↦ ∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (η / ε)) ^ (k : ℕ))
        (∑ k : Fin (m + 1), a k q.2 * ((k : ℝ) * ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) - 1) *
          ((-Real.sin q.2) / ε))) q.1 :=
      HasDerivAt.fun_sum fun k _ ↦ (hdu.pow (k : ℕ)).const_mul (a k q.2)
    have hexp_deriv : HasDerivAt (fun η ↦ Real.exp (A * Real.sin q.2 * (η / ε)))
        (Real.exp (A * Real.sin q.2 * (q.1 / ε)) * (A * Real.sin q.2 / ε)) q.1 := by
      have h1 : HasDerivAt (fun η ↦ (A * Real.sin q.2 / ε) * η) (A * Real.sin q.2 / ε) q.1 := by
        simpa using (hasDerivAt_id q.1).const_mul (A * Real.sin q.2 / ε)
      have h2 : HasDerivAt (fun η ↦ A * Real.sin q.2 * (η / ε)) (A * Real.sin q.2 / ε) q.1 := by
        convert h1 using 1
        ext η; ring
      exact h2.exp
    have hprod_deriv : deriv (fun η ↦
        (ε ^ (-(s : ℤ)) * ∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (η / ε)) ^ (k : ℕ)) *
          Real.exp (A * Real.sin q.2 * (η / ε))) q.1 =
        (ε ^ (-(s : ℤ)) * ∑ k : Fin (m + 1), a k q.2 *
            ((k : ℝ) * ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) - 1) * ((-Real.sin q.2) / ε))) *
            Real.exp (A * Real.sin q.2 * (q.1 / ε)) +
          (ε ^ (-(s : ℤ)) * ∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)) *
            (Real.exp (A * Real.sin q.2 * (q.1 / ε)) * (A * Real.sin q.2 / ε)) :=
      ((hsum_deriv.const_mul (ε ^ (-(s : ℤ)))).mul hexp_deriv).deriv
    rw [hprod_deriv]
    have heps : ε ^ (-((s + 1 : ℕ) : ℤ)) = ε ^ (-(s : ℤ)) * ε⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hε.ne', zpow_neg_one]
    have hshift :
        ∑ j : Fin (m + 1),
          (if h : (j : ℕ) + 1 < m + 1 then c₂ ⟨(j : ℕ) + 1, h⟩ q.2 else 0) *
            ((-Real.sin q.2) * (q.1 / ε)) ^ (j : ℕ) =
        ∑ k : Fin (m + 1),
          if (k : ℕ) = 0 then 0 else
            c₂ k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) - 1) := by
      cases m with
      | zero => simp
      | succ m' =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false, zero_mul,
          add_zero]
        symm
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ite_true, zero_add, Fin.val_succ, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) + 1 < m' + 1 + 1 := Nat.succ_lt_succ j.is_lt
        simp only [hj, dite_true]
        rfl
    have hsum_eq :
        ∑ j : Fin (m + 1), coeffs j q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (j : ℕ) =
          (∑ k : Fin (m + 1), c₁ k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)) +
            ∑ k : Fin (m + 1),
              if (k : ℕ) = 0 then 0 else
                c₂ k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) - 1) := by
      simp_rw [coeffs, add_mul, Finset.sum_add_distrib]
      congr 1
    rw [heps, hsum_eq]
    set S₁ := ∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)
    set S₂ := ∑ k : Fin (m + 1), if (k : ℕ) = 0 then 0 else
      c₂ k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) - 1)
    have hpart1 :
        ∑ k : Fin (m + 1), c₁ k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ) =
          S₁ * (A * Real.sin q.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c₁]; rw [hb_eq k q.2 hne]; ring
    have hpart2 : S₂ * ε⁻¹ = ∑ k : Fin (m + 1), a k q.2 * ((k : ℝ) *
          ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) - 1) * ((-Real.sin q.2) / ε)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : (k : ℕ) = 0
      · simp [hk]
      · simp only [hk, ite_false]; dsimp only [c₂]; rw [hb_eq k q.2 hne]; ring
    rw [hpart1, show ε ^ (-(s : ℤ)) * ε⁻¹ * (S₁ * (A * Real.sin q.2) + S₂) =
        ε ^ (-(s : ℤ)) * (S₁ * (A * Real.sin q.2 / ε)) + ε ^ (-(s : ℤ)) * (S₂ * ε⁻¹) by ring,
      hpart2]
    ring

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun q ↦ ∑ i ∈ s, f i q) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun q ↦ ∑ i ∈ insert a s, f i q) = fun q ↦ f a q + ∑ i ∈ s, f i q := by
      ext q; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m` on `coordDomainLower R`. -/
lemma continuousOn_iteratedPartialEtaTau_correctorPhi0 {A : ℝ} {v0 : ℝ → ℝ}
    (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)))
    {R ε : ℝ} (hε : 0 < ε) (s m : ℕ) :
    ContinuousOn (iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m) (coordDomainLower R) := by
  obtain ⟨coeffs, hmem, heq⟩ := iteratedPartialEtaTau_correctorPhi0_eq A hv0 s m
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦
      ε ^ (-(s : ℤ)) *
        (∑ k : Fin (m + 1), coeffs k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)) *
        Real.exp (A * Real.sin q.2 * (q.1 / ε))) (coordDomainLower R) := by
    refine (continuousOn_const.mul ?_).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul
          (continuous_fst.div_const ε))).continuousOn
    refine continuousOn_sum_finset Finset.univ fun k _ ↦ ?_
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ coeffs k q.2) (coordDomainLower R) :=
      ((hmem k).contDiffOn_Ioo hv0).continuousOn.comp continuousOn_snd (fun q hq ↦ hq.2)
    exact hc.mul ((((Real.continuous_sin.comp continuous_snd).neg.mul
      (continuous_fst.div_const ε)).pow (k : ℕ)).continuousOn)
  exact hcont.congr fun q hq ↦ heq hε hq.2

/-! ### Domain Decomposition, Exponential-Layer Integral Bound, and `corrector_estimate` -/

/-- Decomposition of `volume.restrict (coordDomain R)` into upper and lower angular halves. -/
lemma volume_restrict_coordDomain_eq (R : ℝ) :
    volume.restrict (coordDomain R) =
      volume.restrict (Ioo 0 R ×ˢ Ioo 0 Real.pi) + volume.restrict (coordDomainLower R) := by
  have hdisj : Disjoint (Ioo 0 R ×ˢ Ioo 0 Real.pi) (coordDomainLower R) := by
    rw [coordDomainLower_def, Set.disjoint_iff]
    rintro ⟨η, τ⟩ ⟨h1, h2⟩
    linarith [h1.2.2, h2.2.1]
  have hmeas_low : MeasurableSet (coordDomainLower R) := by
    rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  rw [← Measure.restrict_union hdisj hmeas_low]
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  have hnull : volume (Ioo 0 R ×ˢ ({Real.pi} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine ⟨measure_mono_null (fun q hq ↦ ?_) hnull, measure_mono_null (fun q hq ↦ ?_) hnull⟩
  · rcases hq with ⟨hq1, hq2⟩
    rw [coordDomain_def] at hq1
    refine ⟨hq1.1, ?_⟩
    rw [mem_singleton_iff]
    rcases lt_trichotomy q.2 Real.pi with hlt | heq | hgt
    · exact False.elim (hq2 (Or.inl ⟨hq1.1, hq1.2.1, hlt⟩))
    · exact heq
    · exact False.elim (hq2 (Or.inr ⟨hq1.1, hgt, hq1.2.2⟩))
  · rcases hq with ⟨hq1, hq2⟩
    exfalso
    apply hq2
    rw [coordDomain_def]
    rcases hq1 with h1 | h2
    · exact ⟨h1.1, h1.2.1, h1.2.2.trans (by linarith [Real.pi_pos])⟩
    · rw [coordDomainLower_def] at h2
      exact ⟨h2.1, Real.pi_pos.trans h2.2.1, h2.2.2⟩

/-- Any function vanishing on `(0, R) × (0, π)` and continuous on `coordDomainLower R` is
`AEStronglyMeasurable` on `coordDomain R`. -/
lemma aestronglyMeasurable_of_coordDomain {R : ℝ} {g : ℝ × ℝ → ℝ}
    (hzero : ∀ q ∈ Ioo 0 R ×ˢ Ioo 0 Real.pi, g q = 0)
    (hcont : ContinuousOn g (coordDomainLower R)) :
    AEStronglyMeasurable g (volume.restrict (coordDomain R)) := by
  rw [volume_restrict_coordDomain_eq]
  have h1 : AEStronglyMeasurable g (volume.restrict (Ioo 0 R ×ˢ Ioo 0 Real.pi)) := by
    refine aestronglyMeasurable_zero.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact (hzero q hq).symm
  have hmeas_low : MeasurableSet (coordDomainLower R) := by
    rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  exact h1.add_measure (hcont.aestronglyMeasurable hmeas_low)

/-- If `g` vanishes on `(0, R) × (0, π)` and is continuous on `coordDomainLower R`, its
`Lᵖ(coordDomain R)` seminorm equals its `Lᵖ(coordDomainLower R)` seminorm. -/
lemma eLpNorm_coordDomain_eq_lower {R : ℝ} {p : ℝ≥0∞} {g : ℝ × ℝ → ℝ}
    (hzero : ∀ q ∈ Ioo 0 R ×ˢ Ioo 0 Real.pi, g q = 0)
    (hcont : ContinuousOn g (coordDomainLower R)) :
    eLpNorm g p (volume.restrict (coordDomain R)) =
      eLpNorm g p (volume.restrict (coordDomainLower R)) := by
  have hsub : coordDomainLower R ⊆ coordDomain R := fun q hq ↦ by
    rw [coordDomainLower_def] at hq
    rw [coordDomain_def]
    exact ⟨hq.1, Real.pi_pos.trans hq.2.1, hq.2.2⟩
  have hmeas_low_set : MeasurableSet (coordDomainLower R) := by
    rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hmeas_dom : AEStronglyMeasurable g (volume.restrict (coordDomain R)) :=
    aestronglyMeasurable_of_coordDomain hzero hcont
  have hmeas_low : AEStronglyMeasurable g (volume.restrict (coordDomainLower R)) :=
    hcont.aestronglyMeasurable hmeas_low_set
  by_cases hp0 : p = 0
  · rw [hp0, eLpNorm_exponent_zero hmeas_dom, eLpNorm_exponent_zero hmeas_low]
  by_cases hptop : p = ⊤
  · subst hptop
    refine le_antisymm ?_ (eLpNorm_mono_measure g (Measure.restrict_mono hsub le_rfl))
    rw [eLpNorm_exponent_top hmeas_dom, eLpNorm_exponent_top hmeas_low,
      eLpNormEssSup, eLpNormEssSup]
    refine essSup_le_of_ae_le _ ?_
    rw [volume_restrict_coordDomain_eq]
    change ∀ᵐ q ∂(volume.restrict (Ioo 0 R ×ˢ Ioo 0 Real.pi) +
        volume.restrict (coordDomainLower R)),
      ‖g q‖ₑ ≤ essSup (fun x ↦ ‖g x‖ₑ) (volume.restrict (coordDomainLower R))
    rw [ae_add_measure_iff]
    refine ⟨?_, ae_le_essSup⟩
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    simp [hzero q hq]
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_dom,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_low]
    congr 1
    rw [volume_restrict_coordDomain_eq, lintegral_add_measure]
    have hzero_int : ∫⁻ q in Ioo 0 R ×ˢ Ioo 0 Real.pi, ‖g q‖ₑ ^ p.toReal = 0 := by
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      have hm : AEMeasurable (fun q ↦ ‖g q‖ₑ ^ p.toReal)
          (volume.restrict (Ioo 0 R ×ˢ Ioo 0 Real.pi)) :=
        (hmeas_dom.mono_measure (by
          rw [volume_restrict_coordDomain_eq]; exact Measure.le_add_right le_rfl)).eNorm.pow_const _
      rw [lintegral_eq_zero_iff' hm]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      simp [hzero q hq, hp_pos]
    rw [hzero_int, zero_add]

private lemma pow_mul_exp_neg_le {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (d : ℕ) :
    u ^ d * Real.exp (-(α * u)) ≤ (Nat.factorial d : ℝ) / α ^ d := by
  have h1 : (α * u) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (α * u) :=
    Real.pow_div_factorial_le_exp (α * u) (mul_nonneg hα.le hu) d
  have hfac : (0 : ℝ) < Nat.factorial d := by positivity
  have hexp : 0 < Real.exp (α * u) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp (pow_pos hα d)]
  have h2 : α ^ d * u ^ d ≤ Real.exp (α * u) * (Nat.factorial d : ℝ) := by
    rw [← mul_pow]
    exact (div_le_iff₀ hfac).mp h1
  linarith

/-- Core exponential-layer lintegral bound (`Appendix.tex:165`): for `c, A, R, ε > 0` and
`p ≥ 1`, the integral of `(-sin τ)^p exp(c A sin τ · (η / ε))` over `(0, R) × (π, 2π)` is
at most `(π / (c A)) ε`. -/
theorem lintegral_exp_layer_le {c A R p ε : ℝ} (hc : 0 < c) (hA : 0 < A) (hR : 0 < R)
    (hp : 1 ≤ p) (hε : 0 < ε) :
    ∫⁻ q in coordDomainLower R,
        ENNReal.ofReal ((-Real.sin q.2) ^ p * Real.exp (c * A * Real.sin q.2 * (q.1 / ε))) ≤
      ENNReal.ofReal ((Real.pi / (c * A)) * ε) := by
  rw [coordDomainLower_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal ((-Real.sin q.2) ^ p * Real.exp (c * A * Real.sin q.2 * (q.1 / ε)))) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact ((Real.continuous_sin.comp continuous_snd).neg.rpow_const
      (fun _ ↦ Or.inr (by linarith))).mul
      (Real.continuous_exp.comp
        (((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul
          (continuous_fst.div_const ε)))) |>.measurable
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  have hinner : ∀ τ ∈ Ioo Real.pi (2 * Real.pi),
      ∫⁻ η in Ioo 0 R,
          ENNReal.ofReal ((-Real.sin τ) ^ p * Real.exp (c * A * Real.sin τ * (η / ε))) ≤
        ENNReal.ofReal (ε / (c * A)) := fun τ hτ ↦ by
    have hs_pos : 0 < -Real.sin τ := by linarith [sin_neg_of_mem_Ioo_pi_two_pi hτ]
    have hs_le1 : -Real.sin τ ≤ 1 := by linarith [Real.neg_one_le_sin τ]
    set lam := c * A * (-Real.sin τ) / ε
    have hlam : 0 < lam := by positivity
    have hpow_nn : 0 ≤ (-Real.sin τ) ^ p := Real.rpow_nonneg hs_pos.le p
    have hrewrite : (fun η ↦ ENNReal.ofReal
          ((-Real.sin τ) ^ p * Real.exp (c * A * Real.sin τ * (η / ε)))) =
        fun η ↦ ENNReal.ofReal ((-Real.sin τ) ^ p) * ENNReal.ofReal (Real.exp (-lam * η)) := by
      ext η
      rw [ENNReal.ofReal_mul hpow_nn]
      congr 3
      dsimp only [lam]
      ring
    rw [hrewrite, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint_eq : ∫⁻ η in Ioo 0 R, ENNReal.ofReal (Real.exp (-lam * η)) =
        ENNReal.ofReal (∫ η in (0 : ℝ)..R, Real.exp (-lam * η)) := by
      rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      symm
      have hexp_cont : Continuous (fun η : ℝ ↦ Real.exp (-lam * η)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact ofReal_integral_eq_lintegral_ofReal
        (hexp_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hftc : ∫ η in (0 : ℝ)..R, Real.exp (-lam * η) = (1 - Real.exp (-lam * R)) / lam := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun t ↦ -Real.exp (-lam * t) / lam) (Real.exp (-lam * x)) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t ↦ -lam * t) (-lam) x := by
          simpa using (hasDerivAt_id x).const_mul (-lam)
        convert h1.exp.neg.div_const lam using 1
        field_simp [hlam.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 R)]
      simp only [mul_zero, Real.exp_zero]
      ring
    have hle_lam : ∫ η in (0 : ℝ)..R, Real.exp (-lam * η) ≤ 1 / lam := by
      rw [hftc]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * R)]) hlam.le
    rw [hint_eq, ← ENNReal.ofReal_mul hpow_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (-Real.sin τ) ^ p * ∫ η in (0 : ℝ)..R, Real.exp (-lam * η)
          ≤ (-Real.sin τ) ^ p * (1 / lam) := mul_le_mul_of_nonneg_left hle_lam hpow_nn
      _ = (ε / (c * A)) * (-Real.sin τ) ^ (p - 1) := by
        have hpow : (-Real.sin τ) ^ p = (-Real.sin τ) ^ (p - 1) * (-Real.sin τ) := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hs_pos, Real.rpow_one]
        have hsin_ne : Real.sin τ ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi hτ).ne
        rw [hpow]
        dsimp only [lam]
        field_simp [hc.ne', hA.ne', hsin_ne, hε.ne']
      _ ≤ (ε / (c * A)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_one hs_pos.le hs_le1 (by linarith)
      _ = ε / (c * A) := mul_one _
  calc
    ∫⁻ τ in Ioo Real.pi (2 * Real.pi),
        ∫⁻ η in Ioo 0 R,
          ENNReal.ofReal ((-Real.sin τ) ^ p * Real.exp (c * A * Real.sin τ * (η / ε)))
        ≤ ∫⁻ _τ in Ioo Real.pi (2 * Real.pi), ENNReal.ofReal (ε / (c * A)) :=
      setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hinner)
    _ = ENNReal.ofReal (ε / (c * A)) * volume (Ioo Real.pi (2 * Real.pi)) := by
      rw [setLIntegral_const]
    _ = ENNReal.ofReal (ε / (c * A)) * ENNReal.ofReal Real.pi := by
      rw [Real.volume_Ioo]
      congr 2
      ring
    _ = ENNReal.ofReal ((Real.pi / (c * A)) * ε) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Bochner integral form of the exponential-layer bound (`Appendix.tex:165`). -/
theorem exp_layer_integral_le {c A R p ε : ℝ} (hc : 0 < c) (hA : 0 < A) (hR : 0 < R)
    (hp : 1 ≤ p) (hε : 0 < ε) :
    ∫ q in coordDomainLower R,
        (-Real.sin q.2) ^ p * Real.exp (c * A * Real.sin q.2 * (q.1 / ε)) ≤
      (Real.pi / (c * A)) * ε := by
  have hmeas_low : MeasurableSet (coordDomainLower R) := by
    rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hnn : ∀ᵐ q ∂volume.restrict (coordDomainLower R),
      0 ≤ (-Real.sin q.2) ^ p * Real.exp (c * A * Real.sin q.2 * (q.1 / ε)) := by
    filter_upwards [ae_restrict_mem hmeas_low] with q hq
    have hs : 0 ≤ -Real.sin q.2 := by linarith [sin_neg_of_mem_Ioo_pi_two_pi hq.2]
    exact mul_nonneg (Real.rpow_nonneg hs p) (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn]
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (lintegral_exp_layer_le hc hA hR hp hε)
  · refine ContinuousOn.aestronglyMeasurable ?_ hmeas_low
    exact (((Real.continuous_sin.comp continuous_snd).neg.rpow_const
      (fun _ ↦ Or.inr (by linarith))).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul
          (continuous_fst.div_const ε)))).continuousOn

/-- Uniform `Lᵖ(D)` corrector estimate for all `1 ≤ p ≤ ∞` and `l, n, s, m ∈ ℕ`
(Lemma `\ref{b:corrector_estimate}`, `Elliptical_Domain.tex:91-98`, `Appendix.tex:120-171`). -/
theorem corrector_estimate {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    {v0 : ℝ → ℝ} (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)))
    (l n s m : ℕ) :
    ∃ κ > 0, ∃ coeffs : Fin (m + 1) → (ℝ → ℝ),
      (∀ k, IsCorrectorCoeff v0 (-(s : ℤ) + m + l + n + 1) (coeffs k)) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {M : ℝ}, 0 ≤ M →
        (∀ k, ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |coeffs k τ| ≤ M) →
        eLpNorm (fun q : ℝ × ℝ ↦ (Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
            iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m q)
          p (volume.restrict (coordDomain R)) ≤
          ENNReal.ofReal (κ * M * ε ^ (invExp p - (s : ℝ))) := by
  obtain ⟨a, ha_mem, ha_eq⟩ := iteratedPartialEtaTau_correctorPhi0_eq A hv0 s m
  have hshift : ∀ k : Fin (m + 1), ∃ b : ℝ → ℝ,
      IsCorrectorCoeff v0 (-(s : ℤ) + m + l + n + 1) b ∧
        ∀ τ, Real.sin τ ≠ 0 → b τ = (Real.sin τ) ^ (-((l + n + 1 : ℕ) : ℤ)) * a k τ := fun k ↦ by
    obtain ⟨b, hb, heq⟩ := (ha_mem k).exists_eqOn_mul_sin_zpow ((l + n + 1 : ℕ) : ℤ)
    exact ⟨b, hb.mono (by omega), heq⟩
  choose b hb_mem hb_eq using hshift
  let coeffs : Fin (m + 1) → (ℝ → ℝ) := fun k τ ↦ ((-1 : ℝ) ^ (n + 1)) * b k τ
  have hcoeffs_mem : ∀ k, IsCorrectorCoeff v0 (-(s : ℤ) + m + l + n + 1) (coeffs k) := fun k ↦
    (hb_mem k).const_mul ((-1 : ℝ) ^ (n + 1))
  let B : ℝ := ∑ k : Fin (m + 1), (Nat.factorial ((k : ℕ) + n) : ℝ) / (A / 2) ^ ((k : ℕ) + n)
  have hB_pos : 0 < B := Finset.sum_pos (fun k _ ↦ by positivity) Finset.univ_nonempty
  let κ : ℝ := B * max 1 (2 * Real.pi / A)
  have hκ_pos : 0 < κ := mul_pos hB_pos (lt_max_of_lt_left zero_lt_one)
  refine ⟨κ, hκ_pos, coeffs, hcoeffs_mem, fun {ε} hε {p} hp {M} hM hbdd ↦ ?_⟩
  let F : ℝ × ℝ → ℝ := fun q ↦ (Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
    iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m q
  have hF_zero : ∀ q ∈ Ioo 0 R ×ˢ Ioo 0 Real.pi, F q = 0 := fun q hq ↦ by
    simp [F, iteratedPartialEtaTau_correctorPhi0_eq_zero A v0 ε s m hq.2]
  have hF_eq : ∀ q ∈ coordDomainLower R,
      F q = ε ^ (-(s : ℤ)) *
        (∑ k : Fin (m + 1), coeffs k q.2 *
          ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) + n)) *
        (-Real.sin q.2) * Real.exp (A * Real.sin q.2 * (q.1 / ε)) := fun q hq ↦ by
    have hne : Real.sin q.2 ≠ 0 := (sin_neg_of_mem_Ioo_pi_two_pi hq.2).ne
    dsimp only [F]
    rw [ha_eq hε hq.2]
    have hsum :
        (Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
          (∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)) =
        (∑ k : Fin (m + 1), coeffs k q.2 *
          ((-Real.sin q.2) * (q.1 / ε)) ^ ((k : ℕ) + n)) * (-Real.sin q.2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [coeffs]; rw [hb_eq k q.2 hne]
      have hz : (Real.sin q.2) ^ (-((l + n + 1 : ℕ) : ℤ)) *
          ((Real.sin q.2) ^ n * Real.sin q.2) = (Real.sin q.2) ^ (-(l : ℤ)) := by
        rw [show (Real.sin q.2) ^ n * Real.sin q.2 = (Real.sin q.2) ^ ((n + 1 : ℕ) : ℤ) by
          rw [zpow_natCast, pow_succ], ← zpow_add₀ hne]
        congr 1; omega
      have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n * (-1 : ℝ) = 1 := by
        have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [pow_succ]; linarith
      have hpm : (-Real.sin q.2 * (q.1 / ε)) ^ n =
          (-1 : ℝ) ^ n * (Real.sin q.2) ^ n * (q.1 / ε) ^ n := by
        rw [mul_pow, show (-Real.sin q.2) ^ n = (-1 : ℝ) ^ n * (Real.sin q.2) ^ n by
          rw [← mul_pow]; ring_nf]
      rw [pow_add ((-Real.sin q.2) * (q.1 / ε)) (k : ℕ) n, hpm, ← hz]
      linear_combination
        -(Real.sin q.2 ^ (-((l + n + 1 : ℕ) : ℤ)) * a k q.2 *
          ((-Real.sin q.2 * (q.1 / ε)) ^ (k : ℕ) * (Real.sin q.2 ^ n * (q.1 / ε) ^ n)) *
          Real.sin q.2) * hsign
    rw [show (Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
        (ε ^ (-(s : ℤ)) *
          (∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ)) *
          Real.exp (A * Real.sin q.2 * (q.1 / ε))) =
        ε ^ (-(s : ℤ)) * ((Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
          (∑ k : Fin (m + 1), a k q.2 * ((-Real.sin q.2) * (q.1 / ε)) ^ (k : ℕ))) *
          Real.exp (A * Real.sin q.2 * (q.1 / ε)) by ring, hsum]
    ring
  have hF_cont : ContinuousOn F (coordDomainLower R) := by
    have hsin : ContinuousOn (fun q : ℝ × ℝ ↦ (Real.sin q.2) ^ (-(l : ℤ))) (coordDomainLower R) :=
      fun q hq ↦ ((contDiffAt_sin_zpow (sin_neg_of_mem_Ioo_pi_two_pi hq.2).ne
        (-(l : ℤ))).continuousAt.comp continuousAt_snd).continuousWithinAt
    exact (hsin.mul (((continuous_fst.div_const ε).pow n).continuousOn)).mul
      (continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε s m)
  have hpt : ∀ q ∈ coordDomainLower R,
      |F q| ≤ B * M * ε ^ (-(s : ℤ)) *
        ((-Real.sin q.2) * Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε))) := fun q hq ↦ by
    have hs_pos : 0 < -Real.sin q.2 := by linarith [sin_neg_of_mem_Ioo_pi_two_pi hq.2]
    set u := (-Real.sin q.2) * (q.1 / ε)
    have hu_nn : 0 ≤ u := mul_nonneg hs_pos.le (div_nonneg hq.1.1.le hε.le)
    have hexp_split : Real.exp (A * Real.sin q.2 * (q.1 / ε)) =
        Real.exp (-((A / 2) * u)) * Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
    rw [hF_eq q hq, hexp_split]
    have hsum_le : |∑ k : Fin (m + 1), coeffs k q.2 * u ^ ((k : ℕ) + n)| *
        Real.exp (-((A / 2) * u)) ≤ B * M := by
      calc |∑ k : Fin (m + 1), coeffs k q.2 * u ^ ((k : ℕ) + n)| * Real.exp (-((A / 2) * u))
          ≤ (∑ k : Fin (m + 1), |coeffs k q.2 * u ^ ((k : ℕ) + n)|) *
              Real.exp (-((A / 2) * u)) :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
        _ = ∑ k : Fin (m + 1),
              |coeffs k q.2| * (u ^ ((k : ℕ) + n) * Real.exp (-((A / 2) * u))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hu_nn _)]; ring
        _ ≤ ∑ k : Fin (m + 1),
              M * ((Nat.factorial ((k : ℕ) + n) : ℝ) / (A / 2) ^ ((k : ℕ) + n)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul (hbdd k q.2 hq.2)
              (pow_mul_exp_neg_le (half_pos hA) hu_nn ((k : ℕ) + n))
              (mul_nonneg (pow_nonneg hu_nn _) (Real.exp_pos _).le) hM
        _ = B * M := by rw [← Finset.mul_sum, mul_comm]
    have hε_pos : 0 < ε ^ (-(s : ℤ)) := zpow_pos hε _
    have hexp_pos : 0 < Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε)) := Real.exp_pos _
    have habs_eq :
        |ε ^ (-(s : ℤ)) * (∑ k : Fin (m + 1), coeffs k q.2 * u ^ ((k : ℕ) + n)) * (-Real.sin q.2) *
          (Real.exp (-((A / 2) * u)) * Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε)))| =
        ε ^ (-(s : ℤ)) *
          (|∑ k : Fin (m + 1), coeffs k q.2 * u ^ ((k : ℕ) + n)| * Real.exp (-((A / 2) * u))) *
          ((-Real.sin q.2) * Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε))) := by
      simp only [abs_mul, abs_of_pos hε_pos, abs_of_pos hs_pos, abs_of_pos (Real.exp_pos _)]
      ring
    rw [habs_eq]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le hε_pos.le) (mul_nonneg hs_pos.le hexp_pos.le)
    linarith
  change eLpNorm F p (volume.restrict (coordDomain R)) ≤ _
  rw [eLpNorm_coordDomain_eq_lower hF_zero hF_cont]
  have hmeas_low_set : MeasurableSet (coordDomainLower R) := by
    rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hF_meas : AEStronglyMeasurable F (volume.restrict (coordDomainLower R)) :=
    hF_cont.aestronglyMeasurable hmeas_low_set
  have hε_zpow : ε ^ (-(s : ℤ)) = ε ^ (-(s : ℝ)) := by rw [← Real.rpow_intCast]; simp
  by_cases hptop : p = ⊤
  · subst hptop
    rw [eLpNorm_exponent_top hF_meas, eLpNormEssSup, invExp_top, zero_sub]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem hmeas_low_set] with q hq
    have hs_le1 : -Real.sin q.2 ≤ 1 := by linarith [Real.neg_one_le_sin q.2]
    have hexp_le1 : Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (half_pos hA).le (sin_neg_of_mem_Ioo_pi_two_pi hq.2).le)
        (div_nonneg hq.1.1.le hε.le))
    have hprod_le1 : (-Real.sin q.2) * Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε)) ≤ 1 :=
      (mul_le_mul hs_le1 hexp_le1 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |F q| ≤ B * M * ε ^ (-(s : ℤ)) *
          ((-Real.sin q.2) * Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε))) := hpt q hq
      _ ≤ B * M * ε ^ (-(s : ℤ)) * 1 := mul_le_mul_of_nonneg_left hprod_le1
          (mul_nonneg (mul_nonneg hB_pos.le hM) (zpow_pos hε _).le)
      _ = B * M * ε ^ (-(s : ℝ)) := by rw [mul_one, hε_zpow]
      _ ≤ κ * M * ε ^ (-(s : ℝ)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB_pos.le (le_max_left 1 _)) hM)
          (Real.rpow_nonneg hε.le _)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    set r : ℝ := p.toReal
    have hr1 : 1 ≤ r := by
      simpa [r] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hF_meas, invExp_of_ne_top hptop]
    set C₀ : ℝ := B * M * ε ^ (-(s : ℤ))
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg hB_pos.le hM) (zpow_pos hε _).le
    have hlint : ∫⁻ q in coordDomainLower R, ‖F q‖ₑ ^ r ≤
        ENNReal.ofReal (C₀ ^ r) * ENNReal.ofReal ((2 * Real.pi / A) * ε) := by
      have hmono : ∫⁻ q in coordDomainLower R, ‖F q‖ₑ ^ r ≤
          ENNReal.ofReal (C₀ ^ r) * ∫⁻ q in coordDomainLower R,
            ENNReal.ofReal ((-Real.sin q.2) ^ r *
              Real.exp ((r / 2) * A * Real.sin q.2 * (q.1 / ε))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' hmeas_low_set ?_
        filter_upwards with q hq
        have hs_pos : 0 < -Real.sin q.2 := by linarith [sin_neg_of_mem_Ioo_pi_two_pi hq.2]
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₀_nn r)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |F q| ^ r ≤ (C₀ * ((-Real.sin q.2) *
              Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε)))) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) (hpt q hq) hr_pos.le
          _ = C₀ ^ r * ((-Real.sin q.2) ^ r *
              (Real.exp ((A / 2) * Real.sin q.2 * (q.1 / ε))) ^ r) := by
            rw [Real.mul_rpow hC₀_nn (mul_nonneg hs_pos.le (Real.exp_pos _).le),
              Real.mul_rpow hs_pos.le (Real.exp_pos _).le]
          _ = C₀ ^ r * ((-Real.sin q.2) ^ r *
              Real.exp ((r / 2) * A * Real.sin q.2 * (q.1 / ε))) := by
            rw [← Real.exp_mul]; congr 3; ring
      refine hmono.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      refine (lintegral_exp_layer_le (half_pos hr_pos) hA hR hr1 hε).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hdiv : Real.pi / (r / 2 * A) ≤ 2 * Real.pi / A := by
        have h2 := div_le_div_of_nonneg_left Real.pi_pos.le (half_pos hA)
          (by nlinarith : A / 2 ≤ r / 2 * A)
        have h3 : Real.pi / (A / 2) = 2 * Real.pi / A := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hdiv hε.le
    calc (∫⁻ q in coordDomainLower R, ‖F q‖ₑ ^ r) ^ (1 / r)
        ≤ (ENNReal.ofReal (C₀ ^ r) * ENNReal.ofReal ((2 * Real.pi / A) * ε)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal (C₀ ^ r) ^ (1 / r) *
            ENNReal.ofReal ((2 * Real.pi / A) * ε) ^ (1 / r) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (C₀ * ((2 * Real.pi / A) * ε) ^ r⁻¹) := by
          rw [one_div, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC₀_nn r) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul hC₀_nn, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one,
            ← ENNReal.ofReal_mul hC₀_nn]
      _ ≤ ENNReal.ofReal (κ * M * ε ^ (r⁻¹ - (s : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow_le : (2 * Real.pi / A) ^ r⁻¹ ≤ max 1 (2 * Real.pi / A) := by
            by_cases h1 : 2 * Real.pi / A ≤ 1
            · exact (Real.rpow_le_one (by positivity) h1 (by positivity)).trans (le_max_left 1 _)
            · push Not at h1
              have hle := Real.rpow_le_rpow_of_exponent_le h1.le (inv_le_one_of_one_le₀ hr1)
              rw [Real.rpow_one] at hle; exact hle.trans (le_max_right 1 _)
          have hε_comb : ε ^ (-(s : ℤ)) * ε ^ r⁻¹ = ε ^ (r⁻¹ - (s : ℝ)) := by
            rw [hε_zpow, ← Real.rpow_add hε]; congr 1; ring
          calc C₀ * ((2 * Real.pi / A) * ε) ^ r⁻¹
              = B * M * (ε ^ (-(s : ℤ)) * ε ^ r⁻¹) * (2 * Real.pi / A) ^ r⁻¹ := by
                rw [Real.mul_rpow (by positivity) hε.le]; dsimp only [C₀]; ring
            _ = B * M * ε ^ (r⁻¹ - (s : ℝ)) * (2 * Real.pi / A) ^ r⁻¹ := by rw [hε_comb]
            _ ≤ B * M * ε ^ (r⁻¹ - (s : ℝ)) * max 1 (2 * Real.pi / A) :=
                mul_le_mul_of_nonneg_left hpow_le
                  (mul_nonneg (mul_nonneg hB_pos.le hM) (Real.rpow_nonneg hε.le _))
            _ = κ * M * ε ^ (r⁻¹ - (s : ℝ)) := by dsimp only [κ]; ring

/-- Supremum form of `corrector_estimate`, matching `\sup_τ |a_{0,h}(τ)|` verbatim
(`Appendix.tex:123`). -/
theorem corrector_estimate_sSup {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    {v0 : ℝ → ℝ} (hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)))
    (l n s m : ℕ) :
    ∃ κ > 0, ∃ coeffs : Fin (m + 1) → (ℝ → ℝ),
      (∀ k, IsCorrectorCoeff v0 (-(s : ℤ) + m + l + n + 1) (coeffs k)) ∧
      ((∀ k, BddAbove ((fun τ ↦ |coeffs k τ|) '' Ioo Real.pi (2 * Real.pi))) →
        ∀ {ε : ℝ}, 0 < ε → ∀ {p : ℝ≥0∞}, 1 ≤ p →
          eLpNorm (fun q : ℝ × ℝ ↦ (Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
              iteratedPartialEtaTau (correctorPhi0 A v0 ε) s m q)
            p (volume.restrict (coordDomain R)) ≤
            ENNReal.ofReal
              (κ * (⨆ k : Fin (m + 1),
                  sSup ((fun τ ↦ |coeffs k τ|) '' Ioo Real.pi (2 * Real.pi))) *
                ε ^ (invExp p - (s : ℝ)))) := by
  obtain ⟨κ, hκ, coeffs, hmem, hest⟩ := corrector_estimate hA hR hv0 l n s m
  refine ⟨κ, hκ, coeffs, hmem, fun hbdd {ε} hε {p} hp ↦ ?_⟩
  let gsup : Fin (m + 1) → ℝ := fun k ↦ sSup ((fun τ ↦ |coeffs k τ|) '' Ioo Real.pi (2 * Real.pi))
  set M := ⨆ k : Fin (m + 1), gsup k
  have hM_ge : ∀ k, ∀ τ ∈ Ioo Real.pi (2 * Real.pi), |coeffs k τ| ≤ M := fun k τ hτ ↦ by
    have h1 : |coeffs k τ| ≤ gsup k := le_csSup (hbdd k) ⟨τ, hτ, rfl⟩
    exact h1.trans (le_ciSup (f := gsup) (Set.finite_range gsup).bddAbove k)
  have hM_nn : 0 ≤ M := by
    have hτ₀ : 3 * Real.pi / 2 ∈ Ioo Real.pi (2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (abs_nonneg _).trans (hM_ge 0 (3 * Real.pi / 2) hτ₀)
  exact hest hε hp hM_nn hM_ge

/-- Combined corrector estimate under the compatibility condition `SatisfiesCompatibility A M f`. -/
theorem corrector_estimate_of_compat {A B R : ℝ} (hA : 0 < A) (hR : 0 < R)
    {M : ℕ} {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility A M f) (l n s m : ℕ)
    (hord : -(s : ℤ) + m + l + n + 1 ≤ 1 ∨ (-(s : ℤ) + m + l + n + 1) - 2 ≤ (M : ℤ)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      eLpNorm (fun q : ℝ × ℝ ↦ (Real.sin q.2) ^ (-(l : ℤ)) * (q.1 / ε) ^ n *
          iteratedPartialEtaTau (correctorPhi0 A (boundaryTrace A B f) ε) s m q)
        p (volume.restrict (coordDomain R)) ≤
        ENNReal.ofReal (κ * ε ^ (invExp p - (s : ℝ))) := by
  have hv0 : ContDiffOn ℝ (⊤ : ℕ∞) (boundaryTrace A B f) (Ioo Real.pi (2 * Real.pi)) :=
    (contDiff_boundaryTrace_ext hf).contDiffOn.congr fun τ hτ ↦
      boundaryTrace_eq_boundaryTraceCS hA f ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨κ₀, hκ₀, coeffs, hmem, hest⟩ := corrector_estimate hA hR hv0 l n s m
  have hq : -(s : ℤ) + m + l + n + 1 ≤ 1 ∨
      (2 ≤ -(s : ℤ) + m + l + n + 1 ∧ (-(s : ℤ) + m + l + n + 1) - 2 ≤ (M : ℤ) ∧
        SatisfiesCompatibility A M f) := by
    by_cases h1 : -(s : ℤ) + m + l + n + 1 ≤ 1
    · exact Or.inl h1
    · rcases hord with h1' | h2
      · exact Or.inl h1'
      · exact Or.inr ⟨by omega, h2, hcomp⟩
  have hbdd_each : ∀ k : Fin (m + 1), ∃ C ≥ 0, ∀ τ ∈ Ioo Real.pi (2 * Real.pi),
      |coeffs k τ| ≤ C := fun k ↦
    isCorrectorCoeff_bddOn_Ioo hA hf hq (hmem k)
  choose C hC_nn hC using hbdd_each
  let M₀ : ℝ := (∑ k : Fin (m + 1), C k) + 1
  have hM₀_pos : 0 < M₀ := by
    have hsum_nn : 0 ≤ ∑ k : Fin (m + 1), C k := Finset.sum_nonneg fun k _ ↦ hC_nn k
    linarith
  refine ⟨κ₀ * M₀, mul_pos hκ₀ hM₀_pos, fun {ε} hε {p} hp ↦ ?_⟩
  refine hest hε hp hM₀_pos.le fun k τ hτ ↦ ?_
  have hle : C k ≤ ∑ j : Fin (m + 1), C j :=
    Finset.single_le_sum (fun j _ ↦ hC_nn j) (Finset.mem_univ k)
  linarith [hC k τ hτ]

end Papers.arxiv_2312_03295
