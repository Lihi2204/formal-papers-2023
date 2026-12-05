/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_2302_07545.KurdykaLojasiewicz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Abstract Descent Scheme and Global KL Convergence

Formalizes Section 3 of Bonettini, Ochs, Prato, and Rebegoldi, *An abstract convergence framework
with application to inertial inexact forward--backward methods*, Comput. Optim. Appl. **84**
(2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean axioms.

## Source correspondence (`Section_abstract.tex`, `arXiv:2302.07545v1`, lines 1–229)
- `16–19, 24–27`: `zeroExtendNeg`, `summable_zeroExtendNeg_shift`, `tendsto_zeroExtendNeg_atTop`.
- `6–38` (, –): `SufficientDecreaseCond`,
  `MeritSandwichCond`, `meritSandwichCond_of_sufficientDecreaseCond`,
  `meritSandwichCond_const_of_sufficientDecreaseCond`, `RelativeErrorCond`,
  `SubseqContinuityCond`, `StepDistanceCond`, `ParameterSeqCond`, `parameterSeqCond_const`,
  `IsAbstractDescentScheme`.
- `60–100`: `pairLimitSet`, `pairLimitSet_nonempty_and_isCompact`,
  `exists_common_merit_limit`, `tendsto_infDist_pairLimitSet`, `eq_merit_limit_on_pairLimitSet`,
  `abstract_limitSet_properties`.
- `101–214`: `abstract_summable_d`,
  `abstract_summable_step_and_tendsto`, `abstract_tendsto_stationary_of_tendsto_rho`,
  `abstract_scheme_convergence`, `exists_nontrivial_abstract_scheme_convergence`.
-/
@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal

/-! ### Zero-Extension on Negative Indices -/
/-- Extends `d : ℕ → ℝ` to `ℤ` by `0` on negative indices and `d j.toNat` on `0 ≤ j`. -/
def zeroExtendNeg (d : ℕ → ℝ) (j : ℤ) : ℝ := if 0 ≤ j then d j.toNat else 0
theorem zeroExtendNeg_def (d : ℕ → ℝ) (j : ℤ) :
    zeroExtendNeg d j = if 0 ≤ j then d j.toNat else 0 := rfl
@[simp, grind =] theorem zeroExtendNeg_natCast (d : ℕ → ℝ) (k : ℕ) : zeroExtendNeg d k = d k := by
  simp [zeroExtendNeg]
theorem zeroExtendNeg_of_nonneg {d : ℕ → ℝ} {j : ℤ} (hj : 0 ≤ j) :
    zeroExtendNeg d j = d j.toNat := by simp [zeroExtendNeg, hj]
@[simp, grind =] theorem zeroExtendNeg_of_neg {d : ℕ → ℝ} {j : ℤ} (hj : j < 0) :
    zeroExtendNeg d j = 0 := by simp [zeroExtendNeg, not_le.2 hj]
theorem zeroExtendNeg_nonneg {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) (j : ℤ) : 0 ≤ zeroExtendNeg d j := by
  by_cases hj : 0 ≤ j <;> simp [zeroExtendNeg, hj, hd]

/-- Any integer shift `k ↦ zeroExtendNeg d ((k : ℤ) + k')` of a summable sequence is summable. -/
theorem summable_zeroExtendNeg_shift {d : ℕ → ℝ} (hd : Summable d) (k' : ℤ) :
    Summable (fun k : ℕ ↦ zeroExtendNeg d ((k : ℤ) + k')) := by
  by_cases hk' : 0 ≤ k'
  · simp_rw [((fun _ ↦ by omega : ∀ k : ℕ, ((k : ℤ) + k') = ((k + k'.toNat : ℕ) : ℤ))),
      zeroExtendNeg_natCast]; exact (summable_nat_add_iff k'.toNat).2 hd
  · refine (summable_nat_add_iff (-k').toNat).1 ?_
    simp_rw [((fun _ ↦ by omega : ∀ k : ℕ, (((k + (-k').toNat : ℕ) : ℤ) + k') = (k : ℤ))),
      zeroExtendNeg_natCast]; exact hd

/-- If `d k → 0` as `k → ∞`, then `zeroExtendNeg d ((k : ℤ) - i) → 0` for every lag `i : ℤ`. -/
theorem tendsto_zeroExtendNeg_atTop {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (i : ℤ) :
    Tendsto (fun k : ℕ ↦ zeroExtendNeg d ((k : ℤ) - i)) atTop (𝓝 0) := by
  by_cases hi : 0 ≤ i
  · refine (tendsto_add_atTop_iff_nat i.toNat).1 ?_
    simp_rw [((fun _ ↦ by omega : ∀ k : ℕ, (((k + i.toNat : ℕ) : ℤ) - i) = (k : ℤ))),
      zeroExtendNeg_natCast]; exact hd
  · simp_rw [((fun _ ↦ by omega : ∀ k : ℕ, ((k : ℤ) - i) = ((k + (-i).toNat : ℕ) : ℤ))),
      zeroExtendNeg_natCast]; exact (tendsto_add_atTop_iff_nat (-i).toNat).2 hd

/-! ### Abstract Descent Scheme Conditions -/
/-- **Sufficient decrease**: `0 < a_k` and `Φ(x_{k+1}, s_{k+1}) + a_k d_k^2 ≤ Φ(x_k, s_k)`. -/
def SufficientDecreaseCond {E₁ E₃ : Type*} (Φ : WithLp 2 (E₁ × E₃) → EReal)
    (x : ℕ → E₁) (s : ℕ → E₃) (d a : ℕ → ℝ) : Prop :=
  (∀ k, 0 < a k) ∧ ∀ k, Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) +
    ((a k * d k ^ 2 : ℝ) : EReal) ≤ Φ (WithLp.toLp 2 (x k, s k))
theorem sufficientDecreaseCond_def {E₁ E₃ : Type*} (Φ : WithLp 2 (E₁ × E₃) → EReal)
    (x : ℕ → E₁) (s : ℕ → E₃) (d a : ℕ → ℝ) : SufficientDecreaseCond Φ x s d a =
      ((∀ k, 0 < a k) ∧ ∀ k, Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) +
        ((a k * d k ^ 2 : ℝ) : EReal) ≤ Φ (WithLp.toLp 2 (x k, s k))) := rfl
@[simp, grind =] theorem sufficientDecreaseCond_iff {E₁ E₃ : Type*}
    {Φ : WithLp 2 (E₁ × E₃) → EReal} {x : ℕ → E₁} {s : ℕ → E₃} {d a : ℕ → ℝ} :
    SufficientDecreaseCond Φ x s d a ↔ (∀ k, 0 < a k) ∧ ∀ k,
      Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) +
        ((a k * d k ^ 2 : ℝ) : EReal) ≤ Φ (WithLp.toLp 2 (x k, s k)) := Iff.rfl

/-- **Merit sandwich**: `0 ≤ r_k`, `r_k → 0`, `Φ(x_{k+1}, s_{k+1}) ≤ F(u_k, ρ_k) ≤ Φ + r_k`. -/
def MeritSandwichCond {E₁ E₂ E₃ : Type*} (F : WithLp 2 (E₁ × E₂) → EReal)
    (Φ : WithLp 2 (E₁ × E₃) → EReal) (x u : ℕ → E₁) (ρ : ℕ → E₂) (s : ℕ → E₃) (r : ℕ → ℝ) :
    Prop := (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k, Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) ≤ F (WithLp.toLp 2 (u k, ρ k)) ∧
        F (WithLp.toLp 2 (u k, ρ k)) ≤ Φ (WithLp.toLp 2 (x k, s k)) + (r k : EReal)
theorem meritSandwichCond_def {E₁ E₂ E₃ : Type*} (F : WithLp 2 (E₁ × E₂) → EReal)
    (Φ : WithLp 2 (E₁ × E₃) → EReal) (x u : ℕ → E₁) (ρ : ℕ → E₂) (s : ℕ → E₃) (r : ℕ → ℝ) :
    MeritSandwichCond F Φ x u ρ s r = ((∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k, Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) ≤ F (WithLp.toLp 2 (u k, ρ k)) ∧
        F (WithLp.toLp 2 (u k, ρ k)) ≤ Φ (WithLp.toLp 2 (x k, s k)) + (r k : EReal)) := rfl
@[simp, grind =] theorem meritSandwichCond_iff {E₁ E₂ E₃ : Type*}
    {F : WithLp 2 (E₁ × E₂) → EReal} {Φ : WithLp 2 (E₁ × E₃) → EReal}
    {x u : ℕ → E₁} {ρ : ℕ → E₂} {s : ℕ → E₃} {r : ℕ → ℝ} :
    MeritSandwichCond F Φ x u ρ s r ↔ (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k, Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) ≤ F (WithLp.toLp 2 (u k, ρ k)) ∧
        F (WithLp.toLp 2 (u k, ρ k)) ≤ Φ (WithLp.toLp 2 (x k, s k)) + (r k : EReal) := Iff.rfl
/-- **Same-merit reduction (shifted parameter)**: `Φ = F`, `u_k = x_{k+1}`, `ρ_k = s_{k+1}`. -/
theorem meritSandwichCond_of_sufficientDecreaseCond {E₁ E₂ : Type*}
    {F : WithLp 2 (E₁ × E₂) → EReal} {x : ℕ → E₁} {s : ℕ → E₂} {d a : ℕ → ℝ}
    (h : SufficientDecreaseCond F x s d a) :
    MeritSandwichCond F F x (fun k ↦ x (k + 1)) (fun k ↦ s (k + 1)) s (fun _ ↦ 0) :=
  ⟨fun _ ↦ le_rfl, tendsto_const_nhds, fun k ↦ ⟨le_rfl, by
    rw [EReal.coe_zero, add_zero]; exact (le_add_of_nonneg_right
      (EReal.coe_nonneg.2 (mul_nonneg (h.1 k).le (sq_nonneg (d k))))).trans (h.2 k)⟩⟩
/-- **Same-merit reduction (constant parameter)**: `Φ = F`, `u_k = x_{k+1}`, `ρ_k = s_k = s₀`. -/
theorem meritSandwichCond_const_of_sufficientDecreaseCond {E₁ E₂ : Type*}
    {F : WithLp 2 (E₁ × E₂) → EReal} {x : ℕ → E₁} {s₀ : E₂} {d a : ℕ → ℝ}
    (h : SufficientDecreaseCond F x (fun _ ↦ s₀) d a) :
    MeritSandwichCond F F x (fun k ↦ x (k + 1)) (fun _ ↦ s₀) (fun _ ↦ s₀) (fun _ ↦ 0) :=
  meritSandwichCond_of_sufficientDecreaseCond h

/-- **Parameter-sequence condition**: positivity, `¬ Summable bSeq`, bounded `1/(b_k a_k)`. -/
def ParameterSeqCond (a bSeq : ℕ → ℝ) : Prop :=
  (∀ k, 0 < a k) ∧ (∀ k, 0 < bSeq k) ∧ ¬ Summable bSeq ∧
    BddAbove (Set.range (fun k ↦ 1 / (bSeq k * a k))) ∧ 0 < sInf (Set.range a)
theorem parameterSeqCond_def (a bSeq : ℕ → ℝ) : ParameterSeqCond a bSeq =
    ((∀ k, 0 < a k) ∧ (∀ k, 0 < bSeq k) ∧ ¬ Summable bSeq ∧
      BddAbove (Set.range (fun k ↦ 1 / (bSeq k * a k))) ∧ 0 < sInf (Set.range a)) := rfl
@[simp, grind =] theorem parameterSeqCond_iff {a bSeq : ℕ → ℝ} : ParameterSeqCond a bSeq ↔
    (∀ k, 0 < a k) ∧ (∀ k, 0 < bSeq k) ∧ ¬ Summable bSeq ∧
      BddAbove (Set.range (fun k ↦ 1 / (bSeq k * a k))) ∧ 0 < sInf (Set.range a) := Iff.rfl
/-- Constant positive sequences `a k = a₀` and `bSeq k = b₀` satisfy `ParameterSeqCond`. -/
theorem parameterSeqCond_const {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    ParameterSeqCond (fun _ ↦ a₀) (fun _ ↦ b₀) := ⟨fun _ ↦ ha₀, fun _ ↦ hb₀,
  fun hs ↦ hb₀.ne' (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds).symm,
  ⟨1 / (b₀ * a₀), by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, by simp [Set.range_const, ha₀]⟩

/-- **Step-distance condition**: `‖x_{k+1} - x_k‖ ≤ p * d_{k + k'}` for some `p > 0`, `k' : ℤ`. -/
def StepDistanceCond {E₁ : Type*} [NormedAddCommGroup E₁] (x : ℕ → E₁) (d : ℕ → ℝ) : Prop :=
  ∃ p > (0 : ℝ), ∃ k' : ℤ, ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ p * zeroExtendNeg d ((k : ℤ) + k')
theorem stepDistanceCond_def {E₁ : Type*} [NormedAddCommGroup E₁] (x : ℕ → E₁) (d : ℕ → ℝ) :
    StepDistanceCond x d = (∃ p > (0 : ℝ),
      ∃ k' : ℤ, ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ p * zeroExtendNeg d ((k : ℤ) + k')) := rfl
@[simp, grind =] theorem stepDistanceCond_iff {E₁ : Type*} [NormedAddCommGroup E₁]
    {x : ℕ → E₁} {d : ℕ → ℝ} : StepDistanceCond x d ↔ ∃ p > (0 : ℝ),
      ∃ k' : ℤ, ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ p * zeroExtendNeg d ((k : ℤ) + k') := Iff.rfl

section SubseqContinuity
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
/-- **Subsequence continuity**: along `(x_{k_j}, ρ_{k_j}) → (x^*, ρ^*)`, `‖u - x‖ → 0` and
`F(u_{k_j}, ρ_{k_j}) → F(x^*, ρ^*)`. -/
def SubseqContinuityCond (F : WithLp 2 (E₁ × E₂) → EReal) (x u : ℕ → E₁) (ρ : ℕ → E₂) : Prop :=
  ∀ (φ_sub : ℕ → ℕ) (x_star : E₁) (ρ_star : E₂), StrictMono φ_sub →
    Tendsto (fun j ↦ WithLp.toLp 2 (x (φ_sub j), ρ (φ_sub j))) atTop
      (𝓝 (WithLp.toLp 2 (x_star, ρ_star))) →
    Tendsto (fun j ↦ ‖u (φ_sub j) - x (φ_sub j)‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ F (WithLp.toLp 2 (u (φ_sub j), ρ (φ_sub j)))) atTop
        (𝓝 (F (WithLp.toLp 2 (x_star, ρ_star))))
theorem subseqContinuityCond_def (F : WithLp 2 (E₁ × E₂) → EReal) (x u : ℕ → E₁) (ρ : ℕ → E₂) :
    SubseqContinuityCond F x u ρ = (∀ (φ_sub : ℕ → ℕ) (x_star : E₁) (ρ_star : E₂),
      StrictMono φ_sub → Tendsto (fun j ↦ WithLp.toLp 2 (x (φ_sub j), ρ (φ_sub j))) atTop
        (𝓝 (WithLp.toLp 2 (x_star, ρ_star))) →
      Tendsto (fun j ↦ ‖u (φ_sub j) - x (φ_sub j)‖) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ F (WithLp.toLp 2 (u (φ_sub j), ρ (φ_sub j)))) atTop
          (𝓝 (F (WithLp.toLp 2 (x_star, ρ_star))))) := rfl
@[simp, grind =] theorem subseqContinuityCond_iff {F : WithLp 2 (E₁ × E₂) → EReal}
    {x u : ℕ → E₁} {ρ : ℕ → E₂} : SubseqContinuityCond F x u ρ ↔
      ∀ (φ_sub : ℕ → ℕ) (x_star : E₁) (ρ_star : E₂), StrictMono φ_sub →
        Tendsto (fun j ↦ WithLp.toLp 2 (x (φ_sub j), ρ (φ_sub j))) atTop
          (𝓝 (WithLp.toLp 2 (x_star, ρ_star))) →
        Tendsto (fun j ↦ ‖u (φ_sub j) - x (φ_sub j)‖) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ F (WithLp.toLp 2 (u (φ_sub j), ρ (φ_sub j)))) atTop
            (𝓝 (F (WithLp.toLp 2 (x_star, ρ_star)))) := Iff.rfl
end SubseqContinuity

section RelativeError
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
/-- **Relative error**: convex lag weights `θ` on `I ⊆ ℤ` and summable `ζ ≥ 0` bounding
`lazySlope F (u_k, ρ_k)`. -/
def RelativeErrorCond (F : WithLp 2 (E₁ × E₂) → EReal) (u : ℕ → E₁) (ρ : ℕ → E₂)
    (d bSeq : ℕ → ℝ) : Prop :=
  ∃ b > (0 : ℝ), ∃ ζ : ℕ → ℝ, (∀ k, 0 ≤ ζ k) ∧ Summable ζ ∧ ∃ I : Finset ℤ, I.Nonempty ∧
    ∃ θ : ℤ → ℝ, (∀ i ∈ I, 0 ≤ θ i) ∧ (∑ i ∈ I, θ i = 1) ∧ (∀ k, 0 < bSeq k) ∧ ∀ k : ℕ,
      ENNReal.ofReal (bSeq (k + 1)) * lazySlope F (WithLp.toLp 2 (u k, ρ k)) ≤
        ENNReal.ofReal (b * ∑ i ∈ I, θ i * zeroExtendNeg d ((k : ℤ) + 1 - i) + ζ (k + 1))
theorem relativeErrorCond_def (F : WithLp 2 (E₁ × E₂) → EReal) (u : ℕ → E₁) (ρ : ℕ → E₂)
    (d bSeq : ℕ → ℝ) : RelativeErrorCond F u ρ d bSeq =
      (∃ b > (0 : ℝ), ∃ ζ : ℕ → ℝ, (∀ k, 0 ≤ ζ k) ∧ Summable ζ ∧ ∃ I : Finset ℤ, I.Nonempty ∧
        ∃ θ : ℤ → ℝ, (∀ i ∈ I, 0 ≤ θ i) ∧ (∑ i ∈ I, θ i = 1) ∧ (∀ k, 0 < bSeq k) ∧ ∀ k : ℕ,
          ENNReal.ofReal (bSeq (k + 1)) * lazySlope F (WithLp.toLp 2 (u k, ρ k)) ≤
            ENNReal.ofReal (b * ∑ i ∈ I, θ i * zeroExtendNeg d ((k : ℤ) + 1 - i) + ζ (k + 1))) :=
  rfl
@[simp, grind =] theorem relativeErrorCond_iff {F : WithLp 2 (E₁ × E₂) → EReal}
    {u : ℕ → E₁} {ρ : ℕ → E₂} {d bSeq : ℕ → ℝ} : RelativeErrorCond F u ρ d bSeq ↔
      ∃ b > (0 : ℝ), ∃ ζ : ℕ → ℝ, (∀ k, 0 ≤ ζ k) ∧ Summable ζ ∧ ∃ I : Finset ℤ, I.Nonempty ∧
        ∃ θ : ℤ → ℝ, (∀ i ∈ I, 0 ≤ θ i) ∧ (∑ i ∈ I, θ i = 1) ∧ (∀ k, 0 < bSeq k) ∧ ∀ k : ℕ,
          ENNReal.ofReal (bSeq (k + 1)) * lazySlope F (WithLp.toLp 2 (u k, ρ k)) ≤
            ENNReal.ofReal (b * ∑ i ∈ I, θ i * zeroExtendNeg d ((k : ℤ) + 1 - i) + ζ (k + 1)) :=
  Iff.rfl
end RelativeError
/-- **Abstract descent scheme**: regularity of `F, Φ`, lower boundedness of `Φ`, `0 ≤ d`, and
joint decrease, sandwich, relative-error, parameter, continuity, and step-distance conditions. -/
structure IsAbstractDescentScheme {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    (F : WithLp 2 (E₁ × E₂) → EReal) (Φ : WithLp 2 (E₁ × E₃) → EReal)
    (x u : ℕ → E₁) (ρ : ℕ → E₂) (s : ℕ → E₃) (d : ℕ → ℝ) : Prop where
  proper_F : IsProperPotential F
  lsc_F : LowerSemicontinuous F
  proper_Φ : IsProperPotential Φ
  lsc_Φ : LowerSemicontinuous Φ
  bddBelow_Φ : ∃ M : ℝ, ∀ z, (M : EReal) ≤ Φ z
  nonneg_d : ∀ k, 0 ≤ d k
  exists_seq : ∃ a bSeq r : ℕ → ℝ, SufficientDecreaseCond Φ x s d a ∧
    MeritSandwichCond F Φ x u ρ s r ∧ RelativeErrorCond F u ρ d bSeq ∧ ParameterSeqCond a bSeq
  subseq_cont : SubseqContinuityCond F x u ρ
  step_dist : StepDistanceCond x d

/-! ### Limit-Point Set and Merit Stabilization -/
section MetricLimitSet
/-- Local alias preserving the `TauCeti.omegaLimitSet` name for
`PaperLib.Optimization.omegaLimitSet` after its PaperLib namespace relocation. -/
abbrev TauCeti.omegaLimitSet {X : Type*} [TopologicalSpace X] (z : ℕ → X) : Set X :=
  PaperLib.Optimization.omegaLimitSet z
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
/-- The ω-limit set of `k ↦ (x_k, ρ_k)` in `WithLp 2 (E₁ × E₂)`. -/
def pairLimitSet (x : ℕ → E₁) (ρ : ℕ → E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  TauCeti.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x k, ρ k))
theorem pairLimitSet_def (x : ℕ → E₁) (ρ : ℕ → E₂) :
    pairLimitSet x ρ = TauCeti.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x k, ρ k)) := rfl
theorem mem_pairLimitSet_iff_exists_subseq {x : ℕ → E₁} {ρ : ℕ → E₂}
    {z : WithLp 2 (E₁ × E₂)} : z ∈ pairLimitSet x ρ ↔ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun j ↦ WithLp.toLp 2 (x (σ j), ρ (σ j))) atTop (𝓝 z) :=
  PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq
private lemma properSpace_withLp_prod [ProperSpace E₁] [ProperSpace E₂] :
    ProperSpace (WithLp 2 (E₁ × E₂)) := by
  refine ⟨fun z r ↦ (isCompact_prodWithLp (isCompact_closedBall z.fst r)
    (isCompact_closedBall z.snd r)).of_isClosed_subset Metric.isClosed_closedBall fun w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, WithLp.prod_dist_eq_of_L2] at hw
  exact ⟨Metric.mem_closedBall.2 (((Real.sqrt_sq dist_nonneg).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))).trans hw),
    Metric.mem_closedBall.2 (((Real.sqrt_sq dist_nonneg).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))).trans hw)⟩
/-- If `(x_k, ρ_k)` is bounded on proper spaces, `pairLimitSet x ρ` is nonempty and compact. -/
theorem pairLimitSet_nonempty_and_isCompact [ProperSpace E₁] [ProperSpace E₂]
    {x : ℕ → E₁} {ρ : ℕ → E₂}
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k)))) :
    (pairLimitSet x ρ).Nonempty ∧ IsCompact (pairLimitSet x ρ) := by
  have : ProperSpace (WithLp 2 (E₁ × E₂)) := properSpace_withLp_prod
  exact ⟨PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd,
    PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hbdd⟩
/-- On `pairLimitSet x ρ`, `F` equals any finite limit `F_star` of `F(u_k, ρ_k)`. -/
theorem eq_merit_limit_on_pairLimitSet {F : WithLp 2 (E₁ × E₂) → EReal}
    {x u : ℕ → E₁} {ρ : ℕ → E₂} {F_star : ℝ} (hsub : SubseqContinuityCond F x u ρ)
    (hlim_F : Tendsto (fun k ↦ F (WithLp.toLp 2 (u k, ρ k))) atTop (𝓝 (F_star : EReal))) :
    ∀ z ∈ pairLimitSet x ρ, F z = (F_star : EReal) := fun z hz ↦
  let ⟨σ, hσ, hconv⟩ := mem_pairLimitSet_iff_exists_subseq.1 hz
  tendsto_nhds_unique (hsub σ z.fst z.snd hσ hconv).2 (hlim_F.comp hσ.tendsto_atTop)
end MetricLimitSet

private lemma apply_u_ne_top_of_relativeError {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : WithLp 2 (E₁ × E₂) → EReal} {u : ℕ → E₁} {ρ : ℕ → E₂} {d bSeq : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hrel : RelativeErrorCond F u ρ d bSeq) (k : ℕ) :
    F (WithLp.toLp 2 (u k, ρ k)) ≠ ⊤ := by
  rcases hrel with ⟨b, hb, ζ, hζ_nn, _, I, _, θ, hθ_nn, _, hbSeq, hslope⟩
  obtain ⟨⟨ξ, hξ⟩, -⟩ := nonempty_and_mul_toReal_lazySlope_le (hbSeq (k + 1)) (add_nonneg
    (mul_nonneg hb.le (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hθ_nn i hi) (zeroExtendNeg_nonneg hd _))) (hζ_nn (k + 1))) (hslope k)
  exact mem_effectiveDomain_of_mem_limitingSubdiff hξ

private lemma sum_zeroExtendNeg_shift_le {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) (K₀ N : ℕ) (i : ℤ) :
    ∑ m ∈ Finset.range N, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i) ≤
      (∑ m ∈ Finset.range i.toNat, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i)) +
        (∑ m ∈ Finset.range N, d (K₀ + m)) + ∑ p ∈ Finset.range (-i).toNat, d (K₀ + N + p) := by
  by_cases hi : 0 ≤ i
  · rw [((by omega : (-i).toNat = 0)), Finset.range_zero, Finset.sum_empty, add_zero]
    let f : ℕ → ℝ := fun m ↦ zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
      (Finset.range_mono (Nat.le_add_left N i.toNat))
      fun m _ _ ↦ zeroExtendNeg_nonneg hd (((K₀ + m : ℕ) : ℤ) - i)
    rw [Finset.sum_range_add] at hle
    have htail : ∀ p : ℕ, f (i.toNat + p) = d (K₀ + p) := fun p ↦ by
      dsimp only [f]
      rw [((by omega : (((K₀ + (i.toNat + p) : ℕ) : ℤ) - i) = ((K₀ + p : ℕ) : ℤ))),
        zeroExtendNeg_natCast]
    simp_rw [htail] at hle; exact hle
  · rw [((by omega : i.toNat = 0)), Finset.range_zero, Finset.sum_empty, zero_add]
    simp_rw [(fun m : ℕ ↦ by
      rw [((by omega : (((K₀ + m : ℕ) : ℤ) - i) = ((K₀ + ((-i).toNat + m) : ℕ) : ℤ))),
        zeroExtendNeg_natCast] :
      ∀ m : ℕ, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i) = d (K₀ + ((-i).toNat + m)))]
    have hid1 := (Finset.sum_range_add (fun m ↦ d (K₀ + m)) (-i).toNat N).symm
    rw [Nat.add_comm (-i).toNat N, Finset.sum_range_add (fun m ↦ d (K₀ + m)) N (-i).toNat] at hid1
    simp_rw [← Nat.add_assoc] at hid1 ⊢
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (-i).toNat) ↦ hd (K₀ + m)]

section SchemeConvergence
variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
  {F : WithLp 2 (E₁ × E₂) → EReal} {Φ : WithLp 2 (E₁ × E₃) → EReal}
  {x u : ℕ → E₁} {ρ : ℕ → E₂} {s : ℕ → E₃} {d : ℕ → ℝ}
private lemma scheme_merit_core (hscheme : IsAbstractDescentScheme F Φ x u ρ s d) :
    ∃ F_star : ℝ, Tendsto (fun k ↦ Φ (WithLp.toLp 2 (x k, s k))) atTop (𝓝 (F_star : EReal)) ∧
      Tendsto (fun k ↦ F (WithLp.toLp 2 (u k, ρ k))) atTop (𝓝 (F_star : EReal)) ∧
      Tendsto d atTop (𝓝 0) ∧
      (∀ k ≥ 1, ((Φ (WithLp.toLp 2 (x k, s k))).toReal : EReal) = Φ (WithLp.toLp 2 (x k, s k))) ∧
      (∀ k ≥ 1, F_star ≤ (Φ (WithLp.toLp 2 (x k, s k))).toReal) := by
  obtain ⟨a, bSeq, r, hdesc, hms, hrel, hparam⟩ := hscheme.exists_seq
  obtain ⟨M, hM⟩ := hscheme.bddBelow_Φ
  have hF_top := apply_u_ne_top_of_relativeError hscheme.nonneg_d hrel
  have hφ_top : ∀ k, Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) ≠ ⊤ := fun k htop ↦
    hF_top k (top_le_iff.1 (htop ▸ (hms.2.2 k).1))
  let e : ℕ → ℝ := fun k ↦ (Φ (WithLp.toLp 2 (x (k + 1), s (k + 1)))).toReal
  have he_coe : ∀ k, (e k : EReal) = Φ (WithLp.toLp 2 (x (k + 1), s (k + 1))) :=
    fun k ↦ EReal.coe_toReal (hφ_top k) (hscheme.proper_Φ.ne_bot _)
  have he_step : ∀ k, e (k + 1) + a (k + 1) * d (k + 1) ^ 2 ≤ e k := fun k ↦
    EReal.coe_le_coe_iff.1 (by simpa only [he_coe, EReal.coe_add] using hdesc.2 (k + 1))
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_step k, mul_nonneg (hdesc.1 (k + 1)).le (sq_nonneg (d (k + 1)))]
  have he_bdd : BddBelow (Set.range e) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact EReal.coe_le_coe_iff.1 ((hM _).trans_eq (he_coe k).symm)⟩
  let F_star : ℝ := ⨅ k, e k
  have he_lim : Tendsto e atTop (𝓝 F_star) := tendsto_atTop_ciInf he_anti he_bdd
  have hφ_succ : Tendsto (fun k ↦ Φ (WithLp.toLp 2 (x (k + 1), s (k + 1)))) atTop
      (𝓝 (F_star : EReal)) := by
    simp_rw [← he_coe]; exact (continuous_coe_real_ereal.tendsto F_star).comp he_lim
  have hF_succ : Tendsto (fun k ↦ F (WithLp.toLp 2 (u (k + 1), ρ (k + 1)))) atTop
      (𝓝 (F_star : EReal)) := by
    let fSeq : ℕ → ℝ := fun k ↦ (F (WithLp.toLp 2 (u (k + 1), ρ (k + 1)))).toReal
    have hf_coe : ∀ k, (fSeq k : EReal) = F (WithLp.toLp 2 (u (k + 1), ρ (k + 1))) :=
      fun k ↦ EReal.coe_toReal (hF_top (k + 1)) (hscheme.proper_F.ne_bot _)
    have hf_lo : ∀ k, e (k + 1) ≤ fSeq k := fun k ↦
      EReal.coe_le_coe_iff.1 (by simpa only [he_coe, hf_coe] using (hms.2.2 (k + 1)).1)
    have hf_hi : ∀ k, fSeq k ≤ e k + r (k + 1) := fun k ↦ EReal.coe_le_coe_iff.1
      (by simpa only [hf_coe, he_coe, EReal.coe_add] using (hms.2.2 (k + 1)).2)
    have hf_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_add_atTop_iff_nat 1).2 he_lim)
      (by simpa using he_lim.add ((tendsto_add_atTop_iff_nat 1).2 hms.2.1)) hf_lo hf_hi
    simp_rw [← hf_coe]; exact (continuous_coe_real_ereal.tendsto F_star).comp hf_lim
  let δ : ℝ := sInf (Set.range a)
  have hsq_le : ∀ k, d (k + 1) ^ 2 ≤ (e k - e (k + 1)) / δ := fun k ↦ by
    have hδ_le : δ ≤ a (k + 1) :=
      csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (hparam.1 j).le⟩ ⟨k + 1, rfl⟩
    rw [le_div_iff₀' hparam.2.2.2.2]
    linarith [he_step k, mul_le_mul_of_nonneg_right hδ_le (sq_nonneg (d (k + 1)))]
  have h0 := he_lim.sub ((tendsto_add_atTop_iff_nat 1).2 he_lim); rw [sub_self] at h0
  have hsq_lim := squeeze_zero (fun k ↦ sq_nonneg (d (k + 1))) hsq_le
    (by simpa using h0.div_const δ)
  have hd_succ : Tendsto (fun k ↦ d (k + 1)) atTop (𝓝 0) :=
    ((by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim :
      Tendsto (fun k ↦ Real.sqrt (d (k + 1) ^ 2)) atTop (𝓝 0))).congr
      fun k ↦ Real.sqrt_sq (hscheme.nonneg_d (k + 1))
  exact ⟨F_star, (tendsto_add_atTop_iff_nat 1).1 hφ_succ, (tendsto_add_atTop_iff_nat 1).1 hF_succ,
    (tendsto_add_atTop_iff_nat 1).1 hd_succ,
    fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact he_coe m,
    fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact ciInf_le he_bdd m⟩
/-- Both merit sequences `Φ(x_k, s_k)` and `F(u_k, ρ_k)` converge to a common `F_star : ℝ`. -/
theorem exists_common_merit_limit (hscheme : IsAbstractDescentScheme F Φ x u ρ s d) :
    ∃ F_star : ℝ, Tendsto (fun k ↦ Φ (WithLp.toLp 2 (x k, s k))) atTop (𝓝 (F_star : EReal)) ∧
      Tendsto (fun k ↦ F (WithLp.toLp 2 (u k, ρ k))) atTop (𝓝 (F_star : EReal)) :=
  let ⟨F_star, hΦ, hF, _⟩ := scheme_merit_core hscheme; ⟨F_star, hΦ, hF⟩

section ProperScheme
variable [ProperSpace E₁] [ProperSpace E₂]
/-- Distances from both `(x_k, ρ_k)` and `(u_k, ρ_k)` to `pairLimitSet x ρ` tend to `0`. -/
theorem tendsto_infDist_pairLimitSet (hscheme : IsAbstractDescentScheme F Φ x u ρ s d)
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k)))) :
    Tendsto (fun k ↦ Metric.infDist (WithLp.toLp 2 (x k, ρ k)) (pairLimitSet x ρ)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.infDist (WithLp.toLp 2 (u k, ρ k)) (pairLimitSet x ρ))
        atTop (𝓝 0) := by
  have : ProperSpace (WithLp 2 (E₁ × E₂)) := properSpace_withLp_prod
  let z : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (x k, ρ k)
  let w : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (u k, ρ k)
  refine ⟨PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ Metric.infDist (w k) (pairLimitSet x ρ) := by
    rw [Filter.frequently_atTop]; intro n; obtain ⟨k, hkn, hk⟩ := hnot n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk; exact ⟨k, hkn, hk⟩
  obtain ⟨σ, hσ_mono, hσ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨z_star, _, τ, hτ, hlim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (mem_range_self (σ n))
  have hz_mem : z_star ∈ pairLimitSet x ρ :=
    mem_pairLimitSet_iff_exists_subseq.2 ⟨σ ∘ τ, hσ_mono.comp hτ, hlim⟩
  obtain ⟨hu_gap, -⟩ := hscheme.subseq_cont (σ ∘ τ) z_star.fst z_star.snd (hσ_mono.comp hτ) hlim
  have hdist_wz : ∀ k, dist (w k) (z k) = ‖u k - x k‖ := fun k ↦ by
    rw [WithLp.prod_dist_eq_of_L2]
    change Real.sqrt (dist (u k) (x k) ^ 2 + dist (ρ k) (ρ k) ^ 2) = ‖u k - x k‖
    rw [dist_self, zero_pow two_ne_zero, add_zero, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hz_dist : Tendsto (fun j ↦ dist (z (σ (τ j))) z_star) atTop (𝓝 0) := by
    simpa [dist_self] using hlim.dist (tendsto_const_nhds (x := z_star))
  have hw_lim : Tendsto (fun j ↦ dist (w (σ (τ j))) z_star) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ by simpa [hdist_wz] using dist_triangle (w (σ (τ j))) (z (σ (τ j))) z_star)
      (by simpa using hu_gap.add hz_dist)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hw_lim ε hε
  linarith [Metric.infDist_le_dist_of_mem (x := w (σ (τ J))) hz_mem, hσ_dist (τ J),
    (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hJ J le_rfl :
      dist (w (σ (τ J))) z_star < ε)]
/-- **Combined limit-set properties**: nonemptiness, compactness, vanishing distances, shared real
merit limit, and constancy of `F` on `pairLimitSet x ρ`. -/
theorem abstract_limitSet_properties (hscheme : IsAbstractDescentScheme F Φ x u ρ s d)
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k)))) :
    ((pairLimitSet x ρ).Nonempty ∧ IsCompact (pairLimitSet x ρ)) ∧
      (Tendsto (fun k ↦ Metric.infDist (WithLp.toLp 2 (x k, ρ k)) (pairLimitSet x ρ))
          atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (WithLp.toLp 2 (u k, ρ k)) (pairLimitSet x ρ))
          atTop (𝓝 0)) ∧
      ∃ F_star : ℝ, Tendsto (fun k ↦ Φ (WithLp.toLp 2 (x k, s k))) atTop (𝓝 (F_star : EReal)) ∧
        Tendsto (fun k ↦ F (WithLp.toLp 2 (u k, ρ k))) atTop (𝓝 (F_star : EReal)) ∧
        ∀ z ∈ pairLimitSet x ρ, F z = (F_star : EReal) :=
  let ⟨F_star, hΦ, hF⟩ := exists_common_merit_limit hscheme
  ⟨pairLimitSet_nonempty_and_isCompact hbdd, tendsto_infDist_pairLimitSet hscheme hbdd,
    F_star, hΦ, hF, eq_merit_limit_on_pairLimitSet hscheme.subseq_cont hF⟩

/-! ### Global KL Summability, Finite Length, and Stationarity -/
/-- **Summability of `d`**: under `IsAbstractDescentScheme`, bounded `(x_k, ρ_k)`, and KL `F`. -/
theorem abstract_summable_d (hscheme : IsAbstractDescentScheme F Φ x u ρ s d)
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k))))
    (hkl : IsKLFunction F) : Summable d := by
  obtain ⟨F_star, hΦ_lim, hF_lim, hd_zero, hP_coe, hP_ge⟩ := scheme_merit_core hscheme
  obtain ⟨hΩ_ne, hΩ_comp⟩ := pairLimitSet_nonempty_and_isCompact hbdd
  have hΩ_const := eq_merit_limit_on_pairLimitSet hscheme.subseq_cont hF_lim
  have hdist_u := (tendsto_infDist_pairLimitSet hscheme hbdd).2
  obtain ⟨a, bSeq, r, hdesc, hms, hrel, hparam⟩ := hscheme.exists_seq
  obtain ⟨μ, hμ, υ, hυ, φ, hφ, _, hukl⟩ := uniformized_kl_property_ereal hΩ_comp hΩ_ne hΩ_const
    fun z hz ↦ hkl z (by rw [mem_effectiveDomain_iff, hΩ_const z hz]; exact EReal.coe_ne_top _)
  have hF_top := apply_u_ne_top_of_relativeError hscheme.nonneg_d hrel
  let P : ℕ → ℝ := fun k ↦ (Φ (WithLp.toLp 2 (x k, s k))).toReal
  have hP_step : ∀ k ≥ 1, P (k + 1) + a k * d k ^ 2 ≤ P k := fun k hk ↦ by
    have h1 := hdesc.2 k
    rwa [← hP_coe (k + 1) (by omega), ← hP_coe k hk, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  have hP_lim : Tendsto P atTop (𝓝 F_star) :=
    (EReal.tendsto_toReal (EReal.coe_ne_top F_star) (EReal.coe_ne_bot F_star)).comp hΦ_lim
  obtain ⟨k₀, hk₀_all⟩ := eventually_atTop.1 (((by simpa using hP_lim.add hms.2.1 :
      Tendsto (fun k ↦ P k + r k) atTop (𝓝 F_star)).eventually
        (gt_mem_nhds (lt_add_of_pos_right F_star hυ))).and
    ((hdist_u.eventually (gt_mem_nhds hμ)).and (eventually_ge_atTop 1)))
  have hk₀_ge1 : 1 ≤ k₀ := (hk₀_all k₀ le_rfl).2.2
  rcases hrel with ⟨b, hb, ζ, hζ_nn, hζ_sum, I, _, θ, hθ_nn, hθ_sum, hbSeq, hslope⟩
  let c : ℝ := sSup (Set.range (fun k ↦ 1 / (bSeq k * a k)))
  have hc_le : ∀ k, 1 / (bSeq k * a k) ≤ c := fun k ↦ le_csSup hparam.2.2.2.1 ⟨k, rfl⟩
  have hc_pos : 0 < c := (div_pos one_pos (mul_pos (hbSeq 0) (hparam.1 0))).trans_le (hc_le 0)
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ I, θ i * zeroExtendNeg d ((m : ℤ) - i) + ζ m / b
  have hS_nn : ∀ m, 0 ≤ S m := fun m ↦ add_nonneg (Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hθ_nn i hi) (zeroExtendNeg_nonneg hscheme.nonneg_d _))
    (div_nonneg (hζ_nn m) hb.le)
  let φ_step : ℕ → ℝ := fun m ↦ b * c * (φ (P m - F_star) - φ (P (m + 1) - F_star))
  have hP_mem : ∀ m ≥ k₀, P m - F_star ∈ Ico 0 υ := fun m hm ↦
    ⟨sub_nonneg.2 (hP_ge m (hk₀_ge1.trans hm)), by linarith [(hk₀_all m hm).1, hms.1 m]⟩
  have hφ_nn : ∀ n ≥ k₀, 0 ≤ φ_step (n + 1) := fun n hn ↦
    mul_nonneg (mul_pos hb hc_pos).le (sub_nonneg.2 (hφ.strictMonoOn.monotoneOn
      (hP_mem (n + 2) (by omega)) (hP_mem (n + 1) (by omega))
      (by linarith [hP_step (n + 1) (by omega),
        mul_nonneg (hdesc.1 (n + 1)).le (sq_nonneg (d (n + 1)))])))
  have hkey : ∀ n ≥ k₀, 2 * d (n + 1) ≤ φ_step (n + 1) + S (n + 1) := fun n hn ↦ by
    rcases eq_or_lt_of_le (hscheme.nonneg_d (n + 1)) with hd0 | hd_pos
    · rw [← hd0, mul_zero]; linarith [hφ_nn n hn, hS_nn (n + 1)]
    · have hstep_pos := mul_pos (hdesc.1 (n + 1)) (sq_pos_of_pos hd_pos)
      have hPn1_gt : F_star < P (n + 1) := by
        linarith [hP_ge (n + 2) (by omega), hP_step (n + 1) (by omega)]
      let zn : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (u n, ρ n)
      have hFz_coe := EReal.coe_toReal (hF_top n) (hscheme.proper_F.ne_bot zn)
      have hFz_lo : P (n + 1) ≤ (F zn).toReal := by
        have h1 := (hms.2.2 n).1
        rwa [← hP_coe (n + 1) (by omega), ← hFz_coe, EReal.coe_le_coe_iff] at h1
      have hFz_lt : (F zn).toReal < F_star + υ := by
        have h2 := (hms.2.2 n).2
        rw [← hFz_coe, ← hP_coe n (hk₀_ge1.trans hn), ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
        exact h2.trans_lt (hk₀_all n hn).1
      have hkl_zn := hukl zn (hk₀_all n hn).2.1
        (by rw [← hFz_coe, EReal.coe_lt_coe_iff]; linarith)
        (by rw [← hFz_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff]; exact hFz_lt)
      have hbS_eq : b * ∑ i ∈ I, θ i * zeroExtendNeg d ((n : ℤ) + 1 - i) + ζ (n + 1) =
          b * S (n + 1) := by
        dsimp only [S]; rw [mul_add, mul_div_cancel₀ _ hb.ne']
        simp_rw [((fun _ ↦ by omega : ∀ i, ((n : ℤ) + 1 - i) = (((n + 1 : ℕ) : ℤ) - i)))]
      obtain ⟨hne_zn, hbs_le⟩ := nonempty_and_mul_toReal_lazySlope_le (hbSeq (n + 1))
        (mul_nonneg hb.le (hS_nn (n + 1))) (hbS_eq ▸ hslope n)
      have hdφ_fn_pos : 0 < deriv φ ((F zn).toReal - F_star) :=
        hφ.deriv_pos ⟨by linarith, by linarith⟩
      rw [← ENNReal.ofReal_toReal (lazySlope_ne_top_iff.2 hne_zn),
        ← ENNReal.ofReal_mul hdφ_fn_pos.le, ← ENNReal.ofReal_one] at hkl_zn
      have hkl_real := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hdφ_fn_pos.le ENNReal.toReal_nonneg)).1 hkl_zn
      have hdφ_mono := hφ.antitoneOn_deriv
        ⟨by linarith, by linarith [(hP_mem (n + 1) (by omega)).2]⟩
        ⟨by linarith, by linarith⟩ (by linarith : P (n + 1) - F_star ≤ (F zn).toReal - F_star)
      have hbSeq_le : bSeq (n + 1) ≤ deriv φ (P (n + 1) - F_star) * (b * S (n + 1)) := by
        nlinarith [hbSeq (n + 1), ENNReal.toReal_nonneg (a := lazySlope F zn),
          mul_nonneg hb.le (hS_nn (n + 1))]
      have hconc : deriv φ (P (n + 1) - F_star) * (a (n + 1) * d (n + 1) ^ 2) ≤
          φ (P (n + 1) - F_star) - φ (P (n + 2) - F_star) :=
        (mul_le_mul_of_nonneg_left (by linarith [hP_step (n + 1) (by omega)])
          (hφ.deriv_pos ⟨sub_pos.2 hPn1_gt, (hP_mem (n + 1) (by omega)).2⟩).le).trans
          (hφ.mul_sub_le_sub (hP_mem (n + 2) (by omega)).1
            (by linarith [hP_step (n + 1) (by omega)]) (hP_mem (n + 1) (by omega)).2
            (sub_pos.2 hPn1_gt))
      have h1 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (mul_pos (hbSeq (n + 1)) (hdesc.1 (n + 1)))).1 (hc_le (n + 1)))
        (sq_nonneg (d (n + 1)))
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbSeq_le hc_pos.le) hstep_pos.le
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hconc (mul_pos hb hc_pos).le) (hS_nn (n + 1))
      have hd_sq_le : d (n + 1) ^ 2 ≤ φ_step (n + 1) * S (n + 1) := by dsimp [φ_step]; linarith
      nlinarith [sq_nonneg (φ_step (n + 1) - S (n + 1)), hφ_nn n hn, hS_nn (n + 1)]
  let K₀ : ℕ := k₀ + 1
  have htel_eq : ∀ M, ∑ m ∈ Finset.range M, φ_step (K₀ + m) =
      b * c * (φ (P K₀ - F_star) - φ (P (K₀ + M) - F_star)) := fun M ↦ by
    induction M with
    | zero => simp [φ_step]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; dsimp [φ_step]
      rw [((by omega : K₀ + m + 1 = K₀ + (m + 1)))]; ring
  have hζ_shift : Summable (fun m ↦ ζ (K₀ + m)) := by
    simpa only [Nat.add_comm K₀] using (summable_nat_add_iff K₀).2 hζ_sum
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hd_zero 1 one_pos
  have hd_le1 : ∀ k ≥ N₁, d k ≤ 1 := fun k hk ↦ by
    have hlt := hN₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hscheme.nonneg_d k)] at hlt; exact hlt.le
  let C_head : ℝ :=
    ∑ i ∈ I, θ i * ∑ m ∈ Finset.range i.toNat, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i)
  let C_tail : ℝ := ∑ i ∈ I, θ i * ((-i).toNat : ℝ)
  let C_total : ℝ := C_head + C_tail + b * c * φ (P K₀ - F_star) + (∑' m, ζ (K₀ + m)) / b
  have hsum_ge : ∀ N ≥ N₁, ∑ m ∈ Finset.range N, d (K₀ + m) ≤ C_total := fun N hN ↦ by
    have h2 : 2 * ∑ m ∈ Finset.range N, d (K₀ + m) ≤
        (∑ m ∈ Finset.range N, φ_step (K₀ + m)) + ∑ m ∈ Finset.range N, S (K₀ + m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [((by omega : K₀ + m = (k₀ + m) + 1))]; exact hkey (k₀ + m) (Nat.le_add_right k₀ m)
    have htel : ∑ m ∈ Finset.range N, φ_step (K₀ + m) ≤ b * c * φ (P K₀ - F_star) := by
      rw [htel_eq N]; nlinarith [mul_pos hb hc_pos, hφ.nonneg (hP_mem (K₀ + N) (by omega))]
    dsimp only [S] at h2; rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_div] at h2
    have hζ_le : (∑ m ∈ Finset.range N, ζ (K₀ + m)) / b ≤ (∑' m, ζ (K₀ + m)) / b :=
      div_le_div_of_nonneg_right
        (hζ_shift.sum_le_tsum (Finset.range N) fun m _ ↦ hζ_nn (K₀ + m)) hb.le
    have hterm : ∀ i ∈ I, ∑ m ∈ Finset.range N, θ i * zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i) ≤
        θ i * (∑ m ∈ Finset.range i.toNat, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i)) +
          θ i * (∑ m ∈ Finset.range N, d (K₀ + m)) + θ i * ((-i).toNat : ℝ) := fun i hi ↦ by
      rw [← Finset.mul_sum]; have h1 := sum_zeroExtendNeg_shift_le hscheme.nonneg_d K₀ N i
      have htail1 : ∑ p ∈ Finset.range (-i).toNat, d (K₀ + N + p) ≤ ((-i).toNat : ℝ) :=
        (Finset.sum_le_sum fun p _ ↦ hd_le1 (K₀ + N + p) (by omega)).trans (by simp)
      linarith [mul_le_mul_of_nonneg_left (by linarith :
        ∑ m ∈ Finset.range N, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i) ≤
          (∑ m ∈ Finset.range i.toNat, zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i)) +
            (∑ m ∈ Finset.range N, d (K₀ + m)) + ((-i).toNat : ℝ)) (hθ_nn i hi)]
    have hlag : ∑ i ∈ I, ∑ m ∈ Finset.range N, θ i * zeroExtendNeg d (((K₀ + m : ℕ) : ℤ) - i) ≤
        C_head + (∑ m ∈ Finset.range N, d (K₀ + m)) + C_tail :=
      (Finset.sum_le_sum hterm).trans_eq (by dsimp only [C_head, C_tail]; simp only [
        Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul])
    linarith
  have hsum_all : ∀ N : ℕ, ∑ m ∈ Finset.range N, d (K₀ + m) ≤ C_total := fun N ↦
    if hN : N₁ ≤ N then hsum_ge N hN
    else (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_not_ge hN))
      fun m _ _ ↦ hscheme.nonneg_d (K₀ + m)).trans (hsum_ge N₁ le_rfl)
  have hsum_shift := summable_of_sum_range_le (fun m ↦ hscheme.nonneg_d (K₀ + m)) hsum_all
  exact (summable_nat_add_iff K₀).1 (by simpa only [Nat.add_comm _ K₀] using hsum_shift)
/-- **Finite trajectory length and iterate convergence**: summable step norms and `x → x_star`. -/
theorem abstract_summable_step_and_tendsto (hscheme : IsAbstractDescentScheme F Φ x u ρ s d)
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k))))
    (hkl : IsKLFunction F) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ ∃ x_star : E₁, Tendsto x atTop (𝓝 x_star) := by
  obtain ⟨p, _, k', hstep⟩ := hscheme.step_dist
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep
    ((summable_zeroExtendNeg_shift (abstract_summable_d hscheme hbdd hkl) k').mul_left p)
  exact ⟨hnorm_sum, cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (hnorm_sum.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]))⟩
/-- **Convergence to a stationary point**: if `ρ → ρ_star`, `(x_k, ρ_k)` converges to a stationary
point `(x_star, ρ_star)` of `F`. -/
theorem abstract_tendsto_stationary_of_tendsto_rho {ρ_star : E₂}
    (hscheme : IsAbstractDescentScheme F Φ x u ρ s d)
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k))))
    (hkl : IsKLFunction F) (hρ : Tendsto ρ atTop (𝓝 ρ_star)) : ∃ x_star : E₁,
      Tendsto (fun k ↦ WithLp.toLp 2 (x k, ρ k)) atTop (𝓝 (WithLp.toLp 2 (x_star, ρ_star))) ∧
        IsStationaryPoint F (WithLp.toLp 2 (x_star, ρ_star)) := by
  have hd_sum := abstract_summable_d hscheme hbdd hkl
  obtain ⟨_, x_star, hx⟩ := abstract_summable_step_and_tendsto hscheme hbdd hkl
  let z_star : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x_star, ρ_star)
  let toLpCont := (WithLp.homeomorphProd 2 E₁ E₂).symm.continuous.tendsto (x_star, ρ_star)
  have hz : Tendsto (fun k ↦ WithLp.toLp 2 (x k, ρ k)) atTop (𝓝 z_star) :=
    toLpCont.comp (hx.prodMk_nhds hρ)
  obtain ⟨hu_gap, hF_u⟩ := hscheme.subseq_cont id x_star ρ_star strictMono_id hz
  have hu : Tendsto u atTop (𝓝 x_star) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hu_gap).add hx
  have hw : Tendsto (fun k ↦ WithLp.toLp 2 (u k, ρ k)) atTop (𝓝 z_star) :=
    toLpCont.comp (hu.prodMk_nhds hρ)
  obtain ⟨_, _, F_star, _, _, hΩ_const⟩ := abstract_limitSet_properties hscheme hbdd
  have hz_top : F z_star ≠ ⊤ :=
    (hΩ_const z_star (PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hz)).trans_ne
      (EReal.coe_ne_top F_star)
  obtain ⟨_, bSeq, _, _, _, hrel, hparam⟩ := hscheme.exists_seq
  rcases hrel with ⟨b, hb, ζ, hζ_nn, hζ_sum, I, _, θ, hθ_nn, _, hbSeq, hslope⟩
  let rhs : ℕ → ℝ := fun k ↦ b * ∑ i ∈ I, θ i * zeroExtendNeg d ((k : ℤ) + 1 - i) + ζ (k + 1)
  have hrhs_nn : ∀ k, 0 ≤ rhs k := fun k ↦ add_nonneg (mul_nonneg hb.le (Finset.sum_nonneg
    fun i hi ↦ mul_nonneg (hθ_nn i hi) (zeroExtendNeg_nonneg hscheme.nonneg_d _))) (hζ_nn (k + 1))
  have hrhs_sum : Summable rhs := by
    refine Summable.add (Summable.mul_left b (summable_sum fun i _ ↦ Summable.mul_left (θ i) ?_))
      ((summable_nat_add_iff 1).2 hζ_sum)
    simp_rw [((fun _ ↦ by omega : ∀ k : ℕ, ((k : ℤ) + 1 - i) = ((k : ℤ) + (1 - i))))]
    exact summable_zeroExtendNeg_shift hd_sum (1 - i)
  let sl : ℕ → ℝ≥0∞ := fun k ↦ lazySlope F (WithLp.toLp 2 (u k, ρ k))
  have hsl_fin : ∀ k, sl k ≠ ⊤ ∧ bSeq (k + 1) * (sl k).toReal ≤ rhs k := fun k ↦
    let ⟨hne, hle⟩ := nonempty_and_mul_toReal_lazySlope_le (hbSeq (k + 1)) (hrhs_nn k) (hslope k)
    ⟨lazySlope_ne_top_iff.2 hne, hle⟩
  have hbs_sum : Summable (fun k ↦ bSeq (k + 1) * (sl k).toReal) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hbSeq (k + 1)).le ENNReal.toReal_nonneg)
      (fun k ↦ (hsl_fin k).2) hrhs_sum
  have hliminf : Filter.liminf sl atTop = 0 := by
    by_contra hne0; let L : ℝ≥0∞ := Filter.liminf sl atTop
    let ε : ℝ := if L = ⊤ then 1 else L.toReal / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      split_ifs with htop <;> [exact one_pos; exact half_pos (ENNReal.toReal_pos hne0 htop)]
    have hlt_L : ENNReal.ofReal ε < L := by
      dsimp [ε]; split_ifs with htop
      · exact htop ▸ ENNReal.ofReal_lt_top
      · exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hne0 htop)).2
          (half_lt_self (ENNReal.toReal_pos hne0 htop))).trans_eq (ENNReal.ofReal_toReal htop)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf hlt_L)
    refine hparam.2.2.1 ((summable_nat_add_iff (K + 1)).1
      (Summable.of_nonneg_of_le (fun k ↦ (hbSeq (k + (K + 1))).le) (fun k ↦ ?_)
        (((summable_nat_add_iff K).2 hbs_sum).mul_left ε⁻¹)))
    have hsl_gt := (hK (k + K) (Nat.le_add_left K k)).le
    rw [← ENNReal.ofReal_toReal (hsl_fin (k + K)).1] at hsl_gt
    have hmul := mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hsl_gt) (hbSeq (k + K + 1)).le
    have hcancel : ε⁻¹ * (bSeq (k + K + 1) * ε) = bSeq (k + (K + 1)) := by
      rw [Nat.add_assoc]; field_simp [hε_pos.ne']
    exact hcancel.symm.trans_le (mul_le_mul_of_nonneg_left hmul (inv_pos.2 hε_pos).le)
  exact ⟨x_star, hz,
    isStationaryPoint_of_tendsto_lazySlope hscheme.proper_F hz_top hw hF_u hliminf⟩
/-- **Main abstract convergence theorem**: summable `d`, finite trajectory length, iterate
convergence, and stationarity of `(x_star, ρ_star)` whenever `ρ → ρ_star`. -/
theorem abstract_scheme_convergence (hscheme : IsAbstractDescentScheme F Φ x u ρ s d)
    (hbdd : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k))))
    (hkl : IsKLFunction F) : Summable d ∧ Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (∃ x_star : E₁, Tendsto x atTop (𝓝 x_star)) ∧
      ∀ ρ_star : E₂, Tendsto ρ atTop (𝓝 ρ_star) → ∃ x_star : E₁,
        Tendsto (fun k ↦ WithLp.toLp 2 (x k, ρ k)) atTop (𝓝 (WithLp.toLp 2 (x_star, ρ_star))) ∧
          IsStationaryPoint F (WithLp.toLp 2 (x_star, ρ_star)) :=
  ⟨abstract_summable_d hscheme hbdd hkl, (abstract_summable_step_and_tendsto hscheme hbdd hkl).1,
    (abstract_summable_step_and_tendsto hscheme hbdd hkl).2,
    fun _ hρ ↦ abstract_tendsto_stationary_of_tendsto_rho hscheme hbdd hkl hρ⟩
end ProperScheme
end SchemeConvergence

/-! ### Non-Vacuity Witness -/
/-- **Intended-domain non-vacuity witness**: geometric iterates `x k = (1 / 2) ^ k` (`x 0 = 1`)
minimizing `x ↦ (1 / 2) * x ^ 2` satisfy `abstract_scheme_convergence` and tend to `(0, 0)`. -/
theorem exists_nontrivial_abstract_scheme_convergence :
    ∃ (F : WithLp 2 (ℝ × ℝ) → EReal) (x u d : ℕ → ℝ), x 0 = 1 ∧ (∀ k, x k = (1 / 2 : ℝ) ^ k) ∧
      IsAbstractDescentScheme F F x u (fun _ ↦ 0) (fun _ ↦ 0) d ∧
      Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, (0 : ℝ)))) ∧ IsKLFunction F ∧
      Summable d ∧
      Tendsto (fun k ↦ WithLp.toLp 2 (x k, (0 : ℝ))) atTop (𝓝 (WithLp.toLp 2 (0, 0))) ∧
      IsStationaryPoint F (WithLp.toLp 2 (0, 0)) := by
  let fstL : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ : _ →L[ℝ] _)
  let g : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * fstL z ^ 2
  let F : WithLp 2 (ℝ × ℝ) → EReal := fun z ↦ (g z : EReal)
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k; let d : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hg_cd : ContDiff ℝ 1 g := contDiff_const.mul (fstL.contDiff.pow 2)
  have hsub_F : ∀ z, limitingSubdiff F z = {fstL z • fstL} := fun z ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (fstL z) (fstL z) := by
      convert (hasDerivAt_pow 2 (fstL z)).const_mul (1 / 2 : ℝ) using 1; ring
    have hg_fd : HasFDerivAt g (fstL z • fstL) z := h1.comp_hasFDerivAt z fstL.hasFDerivAt
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt hg_cd.contDiffAt, hg_fd.fderiv]
  have hgrad_norm : ∀ z : WithLp 2 (ℝ × ℝ), ‖fstL z • fstL‖ = |z.fst| := fun z ↦ by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg z.fst) fun v ↦ ?_) ?_
    · change |z.fst * v.fst| ≤ |z.fst| * ‖v‖
      rw [abs_mul, WithLp.prod_norm_eq_of_L2, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_sq (abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))) (abs_nonneg _)
    · simpa [WithLp.prod_norm_eq_of_L2, Real.norm_eq_abs, fstL] using
        (fstL z • fstL).le_opNorm (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
  have hkl : IsKLFunction F := fun z _ ↦ by
    rw [hasKLPropertyAt_iff_hasLocalSubdiffKLAt]; by_cases hz : z.fst = 0
    · have hgz : g z = 0 := by change (1 / 2 : ℝ) * z.fst ^ 2 = 0; rw [hz]; ring
      refine (hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.2 ⟨⟨by norm_num, by norm_num⟩,
        EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1, one_pos,
        Real.sqrt (1 / 2), by positivity, fun y _ _ _ _ ξ hξ ↦ ?_⟩ :
          HasSubdiffLojasiewiczAt F z (1 / 2)).hasLocalSubdiffKLAt
      rw [hsub_F y, Set.mem_singleton_iff] at hξ; subst hξ
      have hfy : ((F y).toReal - (F z).toReal) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) * |y.fst| := by
        simp only [F, hgz, EReal.coe_zero, EReal.toReal_zero, EReal.toReal_coe, sub_zero,
          ← Real.sqrt_eq_rpow]
        change Real.sqrt ((1 / 2 : ℝ) * y.fst ^ 2) = Real.sqrt (1 / 2) * |y.fst|
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_sq_eq_abs]
      rw [hfy, ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), hgrad_norm]
      linarith [abs_nonneg y.fst]
    · refine hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff (EReal.coe_ne_bot _)
        (EReal.coe_ne_top _) fun h0 ↦ ?_
      rw [hsub_F z, Set.mem_singleton_iff] at h0
      exact hz (abs_eq_zero.1 ((hgrad_norm z).symm.trans (by rw [← h0, norm_zero])))
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd_lim : Tendsto d atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 hx_lim
  have hz_lim : Tendsto (fun k ↦ WithLp.toLp 2 (x k, (0 : ℝ))) atTop (𝓝 (WithLp.toLp 2 (0, 0))) :=
    ((WithLp.homeomorphProd 2 ℝ ℝ).symm.continuous.tendsto (0, 0)).comp
      (hx_lim.prodMk_nhds tendsto_const_nhds)
  have hbdd := Metric.isBounded_range_of_tendsto _ hz_lim
  have hlsc := (continuous_coe_real_ereal.comp hg_cd.continuous).lowerSemicontinuous
  have hprop : IsProperPotential F :=
    isProperPotential_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hdesc : SufficientDecreaseCond F x (fun _ ↦ 0) d (fun _ ↦ 1) := ⟨fun _ ↦ one_pos,
    fun k ↦ EReal.coe_le_coe_iff.2 (by
      change (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 + 1 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2
      rw [(by ring : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2)]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)])⟩
  have hsub_xd : ∀ k, ‖d k - x k‖ = d k := fun k ↦ by
    dsimp only [x, d]; rw [(by ring : (1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k =
      -((1 / 2 : ℝ) ^ (k + 1))), norm_neg, Real.norm_of_nonneg (by positivity)]
  have hscheme : IsAbstractDescentScheme F F x d (fun _ ↦ 0) (fun _ ↦ 0) d :=
    { proper_F := hprop, lsc_F := hlsc, proper_Φ := hprop, lsc_Φ := hlsc
      bddBelow_Φ := ⟨0, fun _ ↦ EReal.coe_le_coe_iff.2 (by positivity)⟩
      nonneg_d := fun _ ↦ by dsimp only [d]; positivity
      exists_seq := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, hdesc,
        meritSandwichCond_const_of_sufficientDecreaseCond hdesc,
        ⟨1, one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, {1}, Finset.singleton_nonempty 1,
          fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun _ ↦ one_pos, fun k ↦ by
            rw [ENNReal.ofReal_one, one_mul, Finset.sum_singleton, one_mul, add_sub_cancel_right,
              zeroExtendNeg_natCast, one_mul, add_zero]
            let zk := WithLp.toLp 2 (d k, (0 : ℝ))
            have hmem : fstL zk • fstL ∈ limitingSubdiff F zk := by rw [hsub_F]; rfl
            refine (lazySlope_le_ofReal_of_mem hmem).trans_eq ?_; rw [hgrad_norm zk]
            change ENNReal.ofReal |d k| = _; rw [abs_of_nonneg (by dsimp only [d]; positivity)]⟩,
        parameterSeqCond_const one_pos one_pos⟩
      subseq_cont := fun φ_sub x_star ρ_star hφ_mono hconv ↦ by
        have hgap : Tendsto (fun j ↦ ‖d (φ_sub j) - x (φ_sub j)‖) atTop (𝓝 0) := by
          simp_rw [hsub_xd]; exact hd_lim.comp hφ_mono.tendsto_atTop
        have hx_sub : Tendsto (fun j ↦ x (φ_sub j)) atTop (𝓝 x_star) :=
          (fstL.continuous.tendsto (WithLp.toLp 2 (x_star, ρ_star))).comp hconv
        have hu_sub : Tendsto (fun j ↦ d (φ_sub j)) atTop (𝓝 x_star) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hgap).add hx_sub
        exact ⟨hgap, ((continuous_coe_real_ereal.comp
          (continuous_const.mul (continuous_pow 2))).tendsto x_star).comp hu_sub⟩
      step_dist := ⟨1, one_pos, 0, fun k ↦ by
        rw [add_zero, zeroExtendNeg_natCast, one_mul, hsub_xd k]⟩ }
  obtain ⟨hd_sum, -, -, hstat_fn⟩ := abstract_scheme_convergence hscheme hbdd hkl
  obtain ⟨x_star, hz_star, hstat⟩ := hstat_fn 0 tendsto_const_nhds
  rw [tendsto_nhds_unique hz_star hz_lim] at hstat
  exact ⟨F, x, d, d, rfl, fun _ ↦ rfl, hscheme, hbdd, hkl, hd_sum, hz_lim, hstat⟩
end Papers.arxiv_2302_07545
