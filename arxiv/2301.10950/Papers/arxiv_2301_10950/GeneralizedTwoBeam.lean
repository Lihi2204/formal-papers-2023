module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ish Kumar Jain, Rohith Reddy Vennam, Raghav
   Subbaraman, Dinesh Bharadia, "mmFlexible: Flexible Directional Frequency Multiplexing for
   Multi-user mmWave Networks", arXiv:2301.10950 (v1), https://arxiv.org/abs/2301.10950v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_10950.TwoBeamClosedForm
public import Papers.arxiv_2301_10950.GeneralizedMultibeam
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Generalized Two-Beam Specialization and Concrete Multi-Beam Examples

This module formalizes Corollary 1 (`cor:2beam`, generalized two-beam specialization with arbitrary
beam angles $\theta_1, \theta_2$ and bandwidth split $\alpha, 1 - \alpha$), its reduction to the
symmetric equal-bandwidth two-beam formula of Theorem 1 (including unconditional $L^2$ optimality
at half-integer ties and concrete counterexamples documenting half-integer tie-breaking and
modulo-$2\pi$ phase equality), and concrete intended-domain multi-beam sanity checks from
Appendix A.2 of `arXiv:2301.10950v1`.

## Main declarations

* `Papers.arxiv_2301_10950.genTwoBeamWrapInt`,
  `Papers.arxiv_2301_10950.genTwoBeamPhase`,
  `Papers.arxiv_2301_10950.genTwoBeamDelay`: generalized two-beam wrapping integer $k_2$,
  closed-form phase $\Phi_n$, and closed-form delay $\tau_n$ for arbitrary directions
  $\theta_1, \theta_2$ and bandwidth fractions $\alpha, 1 - \alpha$.
* `Papers.arxiv_2301_10950.generalizedPhase_two_eq`,
  `Papers.arxiv_2301_10950.generalizedDelay_two_eq`: exact specialization of Theorem 2
  (`generalizedPhase`, `generalizedDelay`) to $D = 2$ beams.
* `Papers.arxiv_2301_10950.genTwoBeamPhase_symmetric`,
  `Papers.arxiv_2301_10950.exp_genTwoBeamPhase_symmetric_eq`,
  `Papers.arxiv_2301_10950.genTwoBeamDelay_symmetric`,
  `Papers.arxiv_2301_10950.genTwoBeam_symmetric_generalizedL2Error_eq_twoBeamL2Error`,
  `Papers.arxiv_2301_10950.genTwoBeam_symmetric_L2_optimal`: reduction of Corollary 1 to
  Theorem 1 at $\alpha = 1/2$, $\theta_1 = -\theta_0$, $\theta_2 = \theta_0$, and proof that both
  achieve the identical global minimum continuous $L^2$ error unconditionally (including
  half-integer ties).
* `Papers.arxiv_2301_10950.not_exists_odd_round_compat_with_mod`,
  `Papers.arxiv_2301_10950.genTwoBeam_symmetric_counterexample_half_int`,
  `Papers.arxiv_2301_10950.genTwoBeamPhase_symmetric_real_ne_twoBeamRawPhase`: compiling
  counterexamples documenting the half-integer tie-breaking and real vs. modulo-$2\pi$ phase
  equality discrepancies in `9_appendix.tex:454-478`.
* `Papers.arxiv_2301_10950.twoBeam_30deg_400MHz_example`,
  `Papers.arxiv_2301_10950.threeBeam_nonuniform_400MHz_example`: concrete intended-domain
  examples witnessing joint non-vacuity of the two-beam and generalized $D$-beam theorems.

## Source correspondence

* `cor:2beam` (`9_appendix.tex:416-480`): `genTwoBeamWrapInt`, `genTwoBeamPhase`,
  `genTwoBeamDelay`, `generalizedPhase_two_eq`, `generalizedDelay_two_eq`,
  `genTwoBeamPhase_symmetric`, `exp_genTwoBeamPhase_symmetric_eq`, `genTwoBeamDelay_symmetric`,
  `genTwoBeam_symmetric_generalizedL2Error_eq_twoBeamL2Error`, `genTwoBeam_symmetric_L2_optimal`.

## Formalization Notes

In `arXiv:2301.10950v1` (`9_appendix.tex:454-478`, Eqs. (44)–(45)), the symmetric specialization of
Corollary 1 writes $k_2 = -\mathrm{round}(n\sin\theta_0)$ and
$-\mathrm{round}(n\sin\theta_0)\pi = \mathrm{round}(n\sin\theta_0)\pi$. No rounding convention
$r : \mathbb{R} \to \mathbb{Z}$ can simultaneously satisfy the modulo identity of Eq. (34)
(`eq:tau_derive`, `9_appendix.tex:364-365`) and odd symmetry $r(-x) = -r(x)$
(`not_exists_odd_round_compat_with_mod`); at $n = 1$, $\theta_0 = \pi / 6$, both the delay and
complex phase-weight equalities fail (`genTwoBeam_symmetric_counterexample_half_int`), and for
$\mathrm{round}(n\sin\theta_0) \neq 0$ the phase equality holds modulo $2\pi$ rather than in
$\mathbb{R}$ (`genTwoBeamPhase_symmetric_real_ne_twoBeamRawPhase`). Both formulas still achieve the
identical global minimum continuous $L^2$ error unconditionally
(`genTwoBeam_symmetric_generalizedL2Error_eq_twoBeamL2Error`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_10950

open scoped BigOperators

/-! ### Corollary 1 (`cor:2beam`): Generalized Two-Beam Specialization & Symmetric Reduction -/

/-- Phase-wrapping integer
$k_2 = \mathrm{round}\left(\frac{n\sin(\theta_1) - n\sin(\theta_2)}{2}\right)$
for the generalized two-beam case with directions $\theta_1, \theta_2$. -/
noncomputable def genTwoBeamWrapInt (θ₁ θ₂ : ℝ) (n : ℕ) : ℤ :=
  round (((n : ℝ) * Real.sin θ₁ - (n : ℝ) * Real.sin θ₂) / 2)

theorem genTwoBeamWrapInt_def (θ₁ θ₂ : ℝ) (n : ℕ) :
    genTwoBeamWrapInt θ₁ θ₂ n =
      round (((n : ℝ) * Real.sin θ₁ - (n : ℝ) * Real.sin θ₂) / 2) :=
  rfl

/-- Closed-form phase $\Phi_n = \alpha\phi_1 + (1 - \alpha)(\phi_2 + 2 k_2 \pi)$ for the
generalized two-beam case with directions $\theta_1, \theta_2$ and bandwidth fractions
$\alpha, 1 - \alpha$. -/
noncomputable def genTwoBeamPhase (α θ₁ θ₂ : ℝ) (n : ℕ) : ℝ :=
  let ϕ₁ := (n : ℝ) * Real.pi * Real.sin θ₁
  let ϕ₂ := (n : ℝ) * Real.pi * Real.sin θ₂
  let k₂ := genTwoBeamWrapInt θ₁ θ₂ n
  α * ϕ₁ + (1 - α) * (ϕ₂ + 2 * (k₂ : ℝ) * Real.pi)

/-- Closed-form delay $\tau_n = \frac{3}{\pi B}[(-\phi_1 + \phi_2 + 2\pi k_2)\alpha(1 - \alpha)]$
for the generalized two-beam case with directions $\theta_1, \theta_2$ and bandwidth fractions
$\alpha, 1 - \alpha$. -/
noncomputable def genTwoBeamDelay (B α θ₁ θ₂ : ℝ) (n : ℕ) : ℝ :=
  let ϕ₁ := (n : ℝ) * Real.pi * Real.sin θ₁
  let ϕ₂ := (n : ℝ) * Real.pi * Real.sin θ₂
  let k₂ := genTwoBeamWrapInt θ₁ θ₂ n
  (3 / (Real.pi * B)) * ((-ϕ₁ + ϕ₂ + 2 * Real.pi * (k₂ : ℝ)) * α * (1 - α))

/-- Specializing `generalizedPhase` to $D = 2$ beams with bandwidth fractions $\alpha_1 = \alpha$,
$\alpha_2 = 1 - \alpha$ and angles $\theta_1, \theta_2$ yields `genTwoBeamPhase α θ₁ θ₂ n`. -/
theorem generalizedPhase_two_eq (α θ₁ θ₂ : ℝ) (n : ℕ) :
    generalizedPhase 2 (fun d ↦ if d = 0 then α else 1 - α)
      (fun d ↦ if d = 0 then θ₁ else θ₂) n =
      genTwoBeamPhase α θ₁ θ₂ n := by
  rw [generalizedPhase_def]
  unfold genTwoBeamPhase
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [wrappedBeamPhase_def, beamWrapInt_zero, beamWrapInt_succ, genTwoBeamWrapInt]

/-- Specializing `generalizedDelay` to $D = 2$ beams with bandwidth fractions $\alpha_1 = \alpha$,
$\alpha_2 = 1 - \alpha$ and angles $\theta_1, \theta_2$ yields `genTwoBeamDelay B α θ₁ θ₂ n`. -/
theorem generalizedDelay_two_eq (B α θ₁ θ₂ : ℝ) (n : ℕ) :
    generalizedDelay 2 B (fun d ↦ if d = 0 then α else 1 - α)
      (fun d ↦ if d = 0 then θ₁ else θ₂) n =
      genTwoBeamDelay B α θ₁ θ₂ n := by
  rw [generalizedDelay_def]
  unfold genTwoBeamDelay
  dsimp only
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wrappedBeamPhase_def,
    beamWrapInt_zero, beamWrapInt_succ, genTwoBeamWrapInt, ↓reduceIte, Nat.one_ne_zero,
    Int.cast_zero, zero_add]
  ring

private theorem round_neg_of_not_half_int {x : ℝ}
    (hx : ∀ m : ℤ, x + 1 / 2 ≠ (m : ℝ)) :
    round (-x) = -round x := by
  rw [round_eq_iff, Set.mem_Ico]
  have hmem := (round_eq_iff (x := x) (n := round x)).mp rfl
  have hne : x ≠ (round x : ℝ) - 1 / 2 := by
    intro heq
    exact hx (round x) (by linarith)
  have hgt : (round x : ℝ) - 1 / 2 < x := lt_of_le_of_ne hmem.1 hne.symm
  push_cast
  constructor <;> linarith [hmem.2]

/-- Reduction of the generalized two-beam phase to the symmetric equal-bandwidth case
$\alpha = 1/2$, $\theta_1 = -\theta_0$, $\theta_2 = \theta_0$:
$\Phi_n = \mathrm{round}(-n\sin\theta_0)\pi$. -/
theorem genTwoBeamPhase_symmetric (θ₀ : ℝ) (n : ℕ) :
    genTwoBeamPhase (1 / 2) (-θ₀) θ₀ n =
      (round (-(n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi := by
  unfold genTwoBeamPhase genTwoBeamWrapInt
  dsimp only
  rw [Real.sin_neg]
  have harg :
      ((n : ℝ) * -Real.sin θ₀ - (n : ℝ) * Real.sin θ₀) / 2 = -(n : ℝ) * Real.sin θ₀ := by
    ring
  rw [harg]
  ring

/-- Equality of the complex phase weights $e^{j\Phi_n}$ of the generalized two-beam formula and the
symmetric two-beam formula when $\alpha = 1/2$, $\theta_1 = -\theta_0$, $\theta_2 = \theta_0$, and
$n\sin(\theta_0) \notin \mathbb{Z} + 1/2$. -/
theorem exp_genTwoBeamPhase_symmetric_eq (θ₀ : ℝ) (n : ℕ)
    (hnhalf : ∀ m : ℤ, (n : ℝ) * Real.sin θ₀ + 1 / 2 ≠ (m : ℝ)) :
    Complex.exp (Complex.I * (genTwoBeamPhase (1 / 2) (-θ₀) θ₀ n : ℂ)) =
      Complex.exp (Complex.I * (twoBeamRawPhase θ₀ n : ℂ)) := by
  rw [genTwoBeamPhase_symmetric]
  have hneg : -(n : ℝ) * Real.sin θ₀ = -((n : ℝ) * Real.sin θ₀) := by ring
  rw [hneg, round_neg_of_not_half_int hnhalf, Int.cast_neg, twoBeamRawPhase_def]
  set k : ℤ := round ((n : ℝ) * Real.sin θ₀)
  have hsplit :
      Complex.I * ((-(k : ℝ) * Real.pi : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) +
          ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reduction of the generalized two-beam delay to the unshifted symmetric two-beam delay
$\tau'_n = \frac{3}{2B}(n\sin\theta_0 - \mathrm{round}(n\sin\theta_0))$ when $\alpha = 1/2$,
$\theta_1 = -\theta_0$, $\theta_2 = \theta_0$, and $n\sin(\theta_0) \notin \mathbb{Z} + 1/2$. -/
theorem genTwoBeamDelay_symmetric {B : ℝ} (hB : B ≠ 0) (θ₀ : ℝ) (n : ℕ)
    (hnhalf : ∀ m : ℤ, (n : ℝ) * Real.sin θ₀ + 1 / 2 ≠ (m : ℝ)) :
    genTwoBeamDelay B (1 / 2) (-θ₀) θ₀ n = twoBeamUnshiftedDelay B θ₀ n := by
  rw [twoBeamUnshiftedDelay_def]
  unfold genTwoBeamDelay genTwoBeamWrapInt
  dsimp only
  rw [Real.sin_neg]
  have harg :
      ((n : ℝ) * -Real.sin θ₀ - (n : ℝ) * Real.sin θ₀) / 2 = -((n : ℝ) * Real.sin θ₀) := by
    ring
  rw [harg, round_neg_of_not_half_int hnhalf, Int.cast_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hB]
  ring

/-- Unconditional $L^2([-B/2, B/2])$ optimality of the symmetric specialization of Corollary 1
(including half-integer ties $n\sin\theta_0 \in \mathbb{Z} + 1/2$): with lower-band wrap integer
$k = -k_2$, the symmetric Corollary 1 parameters achieve the exact same global minimum two-beam
$L^2$ error as Theorem 1. -/
theorem genTwoBeam_symmetric_L2_optimal {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    let k₂ := genTwoBeamWrapInt (-θ₀) θ₀ n
    twoBeamL2Error B θ₀ (-k₂) n (-(genTwoBeamPhase (1 / 2) (-θ₀) θ₀ n))
        (genTwoBeamDelay B (1 / 2) (-θ₀) θ₀ n) =
      twoBeamL2Error B θ₀ (round ((n : ℝ) * Real.sin θ₀)) n
        (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n) := by
  intro k₂
  rw [twoBeamL2Error_eq hB θ₀ (-k₂), twoBeamL2Error_eq hB θ₀ (round ((n : ℝ) * Real.sin θ₀))]
  have hk2_eq : k₂ = round (-((n : ℝ) * Real.sin θ₀)) := by
    dsimp [k₂, genTwoBeamWrapInt]
    rw [Real.sin_neg]
    congr 1
    ring
  have hΦ1 : -(genTwoBeamPhase (1 / 2) (-θ₀) θ₀ n) - ((-k₂ : ℤ) : ℝ) * Real.pi = 0 := by
    rw [genTwoBeamPhase_symmetric, hk2_eq]
    push_cast
    have hneg : -(n : ℝ) * Real.sin θ₀ = -((n : ℝ) * Real.sin θ₀) := by ring
    rw [hneg]
    ring
  have hτ1 :
      genTwoBeamDelay B (1 / 2) (-θ₀) θ₀ n -
        (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)) = 0 := by
    unfold genTwoBeamDelay
    dsimp only
    rw [Real.sin_neg]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hB' : B ≠ 0 := hB.ne'
    push_cast
    field_simp [hpi, hB']
    ring
  have hΦ2 : twoBeamRawPhase θ₀ n - (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi = 0 := by
    rw [twoBeamRawPhase_def, sub_self]
  have hτ2 :
      twoBeamUnshiftedDelay B θ₀ n -
        (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)) = 0 := by
    rw [twoBeamUnshiftedDelay_def, sub_self]
  rw [hΦ1, hτ1, hΦ2, hτ2]
  have habs_eq : |(n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)| =
      |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| := by
    have hle1 : |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| ≤
        |(n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)| :=
      round_le ((n : ℝ) * Real.sin θ₀) (-k₂)
    have hle2 : |(n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)| ≤
        |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| := by
      have hrl := round_le (-((n : ℝ) * Real.sin θ₀)) (-round ((n : ℝ) * Real.sin θ₀))
      rw [← hk2_eq] at hrl
      have h1 : |-((n : ℝ) * Real.sin θ₀) - (k₂ : ℝ)| =
          |(n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)| := by
        rw [← abs_neg]
        push_cast
        congr 1
        ring
      have h2 : |-((n : ℝ) * Real.sin θ₀) - ((-round ((n : ℝ) * Real.sin θ₀) : ℤ) : ℝ)| =
          |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| := by
        rw [← abs_neg]
        push_cast
        congr 1
        ring
      linarith
    exact le_antisymm hle2 hle1
  have hsq_eq :
      ((n : ℝ) * Real.pi * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ) * Real.pi) ^ 2 =
        ((n : ℝ) * Real.pi * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi) ^ 2 := by
    have ha : (n : ℝ) * Real.pi * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)) := by ring
    have hb : (n : ℝ) * Real.pi * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)) := by ring
    rw [ha, hb, mul_pow, mul_pow, ← sq_abs ((n : ℝ) * Real.sin θ₀ - ((-k₂ : ℤ) : ℝ)),
      ← sq_abs ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)), habs_eq]
  rw [hsq_eq]

/-- Direct unconditional $L^2([-B/2, B/2])$ comparison between Corollary 1 and Theorem 1 (without
negating `genTwoBeamPhase`): for all $\theta_0 \in \mathbb{R}$ and $n \in \mathbb{N}$ (including
half-integer ties), the generalized $D = 2$ symmetric objective `generalizedL2Error` evaluated at
`(genTwoBeamPhase, genTwoBeamDelay)` equals the global minimum `twoBeamL2Error` of Theorem 1. -/
theorem genTwoBeam_symmetric_generalizedL2Error_eq_twoBeamL2Error
    {B : ℝ} (hB : 0 < B) (θ₀ : ℝ) (n : ℕ) :
    generalizedL2Error 2 B (fun _ ↦ 1 / 2) (fun d ↦ if d = 0 then -θ₀ else θ₀) n
        (genTwoBeamPhase (1 / 2) (-θ₀) θ₀ n) (genTwoBeamDelay B (1 / 2) (-θ₀) θ₀ n) =
      twoBeamL2Error B θ₀ (round ((n : ℝ) * Real.sin θ₀)) n
        (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n) := by
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let θ : ℕ → ℝ := fun d ↦ if d = 0 then -θ₀ else θ₀
  have hα_nonneg : ∀ d < 2, 0 ≤ α d := fun _ _ ↦ by norm_num [α]
  have hα_sum : cumBandwidth α 2 = 1 := by
    rw [cumBandwidth_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, α]
    norm_num
  rw [generalizedL2Error_eq_sum_subbands hB hα_nonneg hα_sum θ n,
    twoBeamL2Error_eq hB θ₀ (round ((n : ℝ) * Real.sin θ₀)) n
      (twoBeamRawPhase θ₀ n) (twoBeamUnshiftedDelay B θ₀ n)]
  have hΦ2 : twoBeamRawPhase θ₀ n - (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi = 0 := by
    rw [twoBeamRawPhase_def, sub_self]
  have hτ2 :
      twoBeamUnshiftedDelay B θ₀ n -
        (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)) = 0 := by
    rw [twoBeamUnshiftedDelay_def, sub_self]
  rw [hΦ2, hτ2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hbe0 : beamBandEdge B α 0 = -B / 2 := beamBandEdge_zero B α
  have hbe1 : beamBandEdge B α 1 = 0 := by
    rw [beamBandEdge_def, cumBandwidth_def, Finset.sum_range_one]
    dsimp [α]
    ring
  have hbe2 : beamBandEdge B α 2 = B / 2 := beamBandEdge_of_sum_one B hα_sum
  rw [hbe0, hbe1, hbe2]
  set k₂ : ℤ := genTwoBeamWrapInt (-θ₀) θ₀ n
  have hk2_eq : k₂ = round (-((n : ℝ) * Real.sin θ₀)) := by
    dsimp [k₂, genTwoBeamWrapInt]
    rw [Real.sin_neg]
    congr 1
    ring
  have hwp0 : wrappedBeamPhase θ n 0 = -((n : ℝ) * Real.pi * Real.sin θ₀) := by
    rw [wrappedBeamPhase_zero]
    simp [θ, Real.sin_neg]
  have hwp1 : wrappedBeamPhase θ n 1 =
      (n : ℝ) * Real.pi * Real.sin θ₀ + 2 * (k₂ : ℝ) * Real.pi := by
    rw [wrappedBeamPhase_def, beamWrapInt_succ, beamWrapInt_zero, zero_add]
    simp only [θ, ↓reduceIte, Nat.one_ne_zero]
    rfl
  have hΦ1 : genTwoBeamPhase (1 / 2) (-θ₀) θ₀ n = (k₂ : ℝ) * Real.pi := by
    rw [genTwoBeamPhase_symmetric, hk2_eq]
    have hneg : -(n : ℝ) * Real.sin θ₀ = -((n : ℝ) * Real.sin θ₀) := by ring
    rw [hneg]
  have hτ1 : genTwoBeamDelay B (1 / 2) (-θ₀) θ₀ n =
      (3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)) := by
    unfold genTwoBeamDelay
    dsimp only
    rw [Real.sin_neg]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hB' : B ≠ 0 := hB.ne'
    field_simp [hpi, hB']
    ring
  rw [hwp0, hwp1, hΦ1, hτ1]
  have hB' : B ≠ 0 := hB.ne'
  have hlhs :
      (((k₂ : ℝ) * Real.pi - -((n : ℝ) * Real.pi * Real.sin θ₀)) ^ 2 * (0 - -B / 2) +
          ((k₂ : ℝ) * Real.pi - -((n : ℝ) * Real.pi * Real.sin θ₀)) *
            (2 * Real.pi * ((3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)))) *
            (0 ^ 2 - (-B / 2) ^ 2) +
          (2 * Real.pi * ((3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)))) ^ 2 *
            (0 ^ 3 - (-B / 2) ^ 3) / 3) +
        (((k₂ : ℝ) * Real.pi - ((n : ℝ) * Real.pi * Real.sin θ₀ + 2 * (k₂ : ℝ) * Real.pi)) ^ 2 *
            (B / 2 - 0) +
          ((k₂ : ℝ) * Real.pi - ((n : ℝ) * Real.pi * Real.sin θ₀ + 2 * (k₂ : ℝ) * Real.pi)) *
            (2 * Real.pi * ((3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)))) *
            ((B / 2) ^ 2 - 0 ^ 2) +
          (2 * Real.pi * ((3 / (2 * B)) * ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)))) ^ 2 *
            ((B / 2) ^ 3 - 0 ^ 3) / 3) =
        (B / 4) * (Real.pi * ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ))) ^ 2 := by
    field_simp [hB']
    ring
  have hrhs :
      B * 0 ^ 2 + Real.pi ^ 2 * B ^ 3 / 3 * 0 ^ 2 +
          B / 4 * ((n : ℝ) * Real.pi * Real.sin θ₀ -
            (round ((n : ℝ) * Real.sin θ₀) : ℝ) * Real.pi) ^ 2 =
        (B / 4) * (Real.pi * ((n : ℝ) * Real.sin θ₀ -
          (round ((n : ℝ) * Real.sin θ₀) : ℝ))) ^ 2 := by
    ring
  rw [hlhs, hrhs]
  congr 1
  rw [mul_pow, mul_pow]
  congr 1
  rw [← sq_abs ((n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)),
    ← sq_abs ((n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ))]
  congr 1
  have hle1 : |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| ≤
      |(n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)| := by
    have h := round_le ((n : ℝ) * Real.sin θ₀) (-k₂)
    simpa [Int.cast_neg, sub_neg_eq_add] using h
  have hle2 : |(n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)| ≤
      |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| := by
    have hrl := round_le (-((n : ℝ) * Real.sin θ₀)) (-round ((n : ℝ) * Real.sin θ₀))
    rw [← hk2_eq] at hrl
    have h1 : |-((n : ℝ) * Real.sin θ₀) - (k₂ : ℝ)| = |(n : ℝ) * Real.sin θ₀ + (k₂ : ℝ)| := by
      rw [← abs_neg]
      congr 1
      ring
    have h2 : |-((n : ℝ) * Real.sin θ₀) - ((-round ((n : ℝ) * Real.sin θ₀) : ℤ) : ℝ)| =
        |(n : ℝ) * Real.sin θ₀ - (round ((n : ℝ) * Real.sin θ₀) : ℝ)| := by
      rw [← abs_neg]
      push_cast
      congr 1
      ring
    linarith
  exact le_antisymm hle2 hle1

/-! ### Source Discrepancy Counterexamples (`arXiv:2301.10950v1`, `9_appendix.tex:454-478`) -/

/-- Tie-breaking impossibility for any rounding map `r : ℝ → ℤ`: no map `r` can simultaneously
satisfy the modulo simplification of Eq. (34) (`eq:tau_derive`, `9_appendix.tex:364-365`,
equivalently `x - r x + 1/2 = (x + 1/2) mod 1` in `[0, 1)`) and odd symmetry `r (-x) = -r x`
assumed in `9_appendix.tex:454` (`k₂ = -round(n sin θ₀)`). -/
theorem not_exists_odd_round_compat_with_mod :
    ¬ ∃ r : ℝ → ℤ,
      (∀ x : ℝ, x - (r x : ℝ) + 1 / 2 = toIcoMod zero_lt_one 0 (x + 1 / 2)) ∧
      (∀ x : ℝ, r (-x) = -r x) := by
  rintro ⟨r, hmod, hodd⟩
  have hpos := hmod (1 / 2)
  have hneg := hmod (-(1 / 2))
  have hm1 : toIcoMod zero_lt_one 0 ((1 / 2 : ℝ) + 1 / 2) = 0 := by
    have h1 : (1 / 2 : ℝ) + 1 / 2 = (1 : ℤ) • (1 : ℝ) + 0 := by norm_num
    rw [h1, toIcoMod_zsmul_add, toIcoMod_apply_left]
  have hm0 : toIcoMod zero_lt_one 0 (-(1 / 2 : ℝ) + 1 / 2) = 0 := by
    have h0 : -(1 / 2 : ℝ) + 1 / 2 = 0 := by ring
    rw [h0, toIcoMod_apply_left]
  rw [hm1] at hpos
  rw [hm0] at hneg
  have hr1 : (r (1 / 2) : ℝ) = 1 := by linarith
  have hrneg : (r (-(1 / 2)) : ℝ) = 0 := by linarith
  have hr1_int : r (1 / 2) = 1 := by exact_mod_cast hr1
  have hrneg_int : r (-(1 / 2)) = 0 := by exact_mod_cast hrneg
  have hcontra := hodd (1 / 2)
  omega

/-- Concrete half-integer counterexample ($n = 1$, $\theta_0 = \pi / 6$, so $n\sin\theta_0 = 1/2$)
to the unguarded symmetric Corollary 1 equalities in `arXiv:2301.10950v1` (`9_appendix.tex:454-478`,
Eqs. (44)–(45)): for every $B > 0$, `genTwoBeamDelay ≠ twoBeamUnshiftedDelay`
($+3/(4B) \neq -3/(4B)$) and their complex phase weights have opposite signs ($1 \neq -1$). -/
theorem genTwoBeam_symmetric_counterexample_half_int {B : ℝ} (hB : 0 < B) :
    genTwoBeamDelay B (1 / 2) (-(Real.pi / 6)) (Real.pi / 6) 1 ≠
        twoBeamUnshiftedDelay B (Real.pi / 6) 1 ∧
      Complex.exp (Complex.I * (genTwoBeamPhase (1 / 2) (-(Real.pi / 6)) (Real.pi / 6) 1 : ℂ)) ≠
        Complex.exp (Complex.I * (twoBeamRawPhase (Real.pi / 6) 1 : ℂ)) := by
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hr_pos : round ((1 : ℝ) * Real.sin (Real.pi / 6)) = 1 := by
    rw [hsin]
    simp [one_div]
  have hr_neg : round (-((1 : ℝ) * Real.sin (Real.pi / 6))) = 0 := by
    rw [hsin, round_eq_iff, Set.mem_Ico]
    norm_num
  have hdel1 : genTwoBeamDelay B (1 / 2) (-(Real.pi / 6)) (Real.pi / 6) 1 = 3 / (4 * B) := by
    unfold genTwoBeamDelay genTwoBeamWrapInt
    dsimp only
    rw [Real.sin_neg]
    have harg : ((1 : ℕ) * -Real.sin (Real.pi / 6) - (1 : ℕ) * Real.sin (Real.pi / 6)) / 2 =
        -((1 : ℝ) * Real.sin (Real.pi / 6)) := by
      push_cast
      ring
    rw [harg, hr_neg, hsin]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hB' : B ≠ 0 := hB.ne'
    field_simp [hpi, hB']
    ring
  have hdel2 : twoBeamUnshiftedDelay B (Real.pi / 6) 1 = -(3 / (4 * B)) := by
    rw [twoBeamUnshiftedDelay_def, Nat.cast_one, hr_pos, hsin]
    ring
  have hph1 : genTwoBeamPhase (1 / 2) (-(Real.pi / 6)) (Real.pi / 6) 1 = 0 := by
    rw [genTwoBeamPhase_symmetric]
    have harg : -((1 : ℕ) : ℝ) * Real.sin (Real.pi / 6) =
        -((1 : ℝ) * Real.sin (Real.pi / 6)) := by
      push_cast
      ring
    rw [harg, hr_neg]
    simp
  have hph2 : twoBeamRawPhase (Real.pi / 6) 1 = Real.pi := by
    rw [twoBeamRawPhase_def, Nat.cast_one, hr_pos]
    norm_num
  constructor
  · rw [hdel1, hdel2]
    have hpos : (0 : ℝ) < 3 / (4 * B) := by positivity
    linarith
  · rw [hph1, hph2, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    norm_num

/-- Concrete non-half-integer counterexample ($n = 1$, $\theta_0 = \pi / 2$, so
$n\sin\theta_0 = 1$) to the literal real-number equality
$-\mathrm{round}(n\sin\theta_0)\pi = \mathrm{round}(n\sin\theta_0)\pi$ written in Eq. (44)
(`9_appendix.tex:460-461`): `genTwoBeamPhase = -π ≠ π = twoBeamRawPhase` in $\mathbb{R}$, even
though they represent the same complex weight $e^{j\Phi_n} = -1$ modulo $2\pi$. -/
theorem genTwoBeamPhase_symmetric_real_ne_twoBeamRawPhase :
    genTwoBeamPhase (1 / 2) (-(Real.pi / 2)) (Real.pi / 2) 1 ≠
      twoBeamRawPhase (Real.pi / 2) 1 := by
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hr_pos : round ((1 : ℝ) * Real.sin (Real.pi / 2)) = 1 := by
    rw [hsin]
    norm_num
  have hr_neg : round (-((1 : ℝ) * Real.sin (Real.pi / 2))) = -1 := by
    rw [hsin]
    norm_num
  rw [genTwoBeamPhase_symmetric, twoBeamRawPhase_def]
  have harg : -((1 : ℕ) : ℝ) * Real.sin (Real.pi / 2) =
      -((1 : ℝ) * Real.sin (Real.pi / 2)) := by
    push_cast
    ring
  rw [harg, hr_neg, Nat.cast_one, hr_pos]
  norm_num
  linarith [Real.pi_pos]

/-! ### Concrete Intended-Domain Non-Vacuity Examples -/

/-- Concrete intended-domain sanity check for a symmetric two-beam configuration at
$\theta_0 = \pi / 6$ ($\sin\theta_0 = 1/2$) and $B = 0.4\text{ GHz}$ ($400\text{ MHz}$):
antenna $0$ receives delay $1.875\text{ ns}$ and phase $0$, while antenna $1$ wraps to delay
$0\text{ ns}$ and phase $\pi$. -/
theorem twoBeam_30deg_400MHz_example :
    let hB : (0 : ℝ) < 4 / 10 := by norm_num
    twoBeamDelay hB (Real.pi / 6) 0 = 1875 / 1000 ∧
      twoBeamDelay hB (Real.pi / 6) 1 = 0 ∧
      twoBeamPhase (Real.pi / 6) 0 = 0 ∧
      twoBeamPhase (Real.pi / 6) 1 = Real.pi := by
  intro hB
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoBeamDelay_eq_unshifted_add hB, twoBeamUnshiftedDelay_def]
    norm_num
  · rw [twoBeamDelay_eq_unshifted_add hB, twoBeamUnshiftedDelay_def, hsin]
    have hr : round (1 / 2 : ℝ) = 1 := by simp [one_div]
    norm_num [hr]
  · rw [twoBeamPhase_def, twoBeamRawPhase_def]
    simp [toIcoMod_apply_left]
  · rw [twoBeamPhase_def, twoBeamRawPhase_def, hsin]
    have hr : round (1 / 2 : ℝ) = 1 := by simp [one_div]
    rw [Nat.cast_one, one_mul, hr, Int.cast_one, one_mul, toIcoMod_eq_iff]
    refine ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, 0, by simp⟩

/-- Concrete intended-domain joint non-vacuity check for the generalized $D = 3$ non-uniform
multi-beam theorem with bandwidth fractions $\alpha = (1/4, 1/2, 1/4)$, angles
$\theta = (-\pi/6, 0, \pi/6)$, and system bandwidth $B = 0.4\text{ GHz}$, witnessing that all
hypotheses of `abs_generalizedDelay_le` and `generalizedL2Error_min` hold simultaneously with a
non-trivial delay bound $|\tau_n| \le 3.75\text{ ns}$. -/
theorem threeBeam_nonuniform_400MHz_example (n : ℕ) (Φ τ : ℝ) :
    let α : ℕ → ℝ := fun d ↦ if d = 0 then 1 / 4 else if d = 1 then 1 / 2 else 1 / 4
    let θ : ℕ → ℝ := fun d ↦ if d = 0 then -(Real.pi / 6) else if d = 1 then 0 else Real.pi / 6
    let B : ℝ := 4 / 10
    cumBandwidth α 3 = 1 ∧
      |generalizedDelay 3 B α θ n| ≤ 375 / 100 ∧
      generalizedL2Error 3 B α θ n (generalizedPhase 3 α θ n) (generalizedDelay 3 B α θ n) ≤
        generalizedL2Error 3 B α θ n Φ τ := by
  intro α θ B
  have hα_nonneg : ∀ d < 3, 0 ≤ α d := by
    intro d hd
    dsimp only [α]
    split_ifs <;> norm_num
  have hα_sum : cumBandwidth α 3 = 1 := by
    rw [cumBandwidth_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, α]
    norm_num
  have hB : 0 < B := by dsimp only [B]; norm_num
  have hD : (0 : ℕ) < 3 := by norm_num
  have hbound := abs_generalizedDelay_le hD hB hα_nonneg hα_sum θ n
  have hnum : 3 * ((3 - 1 : ℕ) : ℝ) / (4 * B) = 375 / 100 := by
    dsimp only [B]
    norm_num
  exact ⟨hα_sum, hnum ▸ hbound, generalizedL2Error_min hB hα_nonneg hα_sum θ n Φ τ⟩

end Papers.arxiv_2301_10950
