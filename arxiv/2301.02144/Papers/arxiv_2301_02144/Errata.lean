module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v1), https://arxiv.org/abs/2301.02144v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_02144.Correlation
public import Papers.arxiv_2301_02144.GeneralizedBoolean
public import Papers.arxiv_2301_02144.Partition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies and Sharp Repairs for `arXiv:2301.02144v1`

This module documents and formalizes two statement discrepancies in Section III (`\label{th1}`,
Equations (11) and (12) `\label{eq:13}`) of Nishant Kumar, Sudhan Majhi, and Ashish K. Upadhyay,
*"A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets"*, `arXiv:2301.02144v1`,
together with explicit counterexamples on genuine carriers satisfying all standing hypotheses of the
paper and sharp repaired statements.

## Main declarations

* `Papers.arxiv_2301_02144.phaseRoot_four_zero`, `phaseRoot_four_one`, `phaseRoot_four_two`,
  `phaseRoot_four_three`: evaluation of the $q = 4$ phase character $\omega^z = \exp(2\pi i z / 4)$
  on $\mathbb{Z}_4$ as $\{1, i, -1, -i\}$.
* `Papers.arxiv_2301_02144.baseLGP0`, `isLGPBooleanFunction_baseLGP0`, `basePathQ4GBF`,
  `isRestrictedPathGBF_basePathQ4GBF`: non-vacuous $q = 4, m = 2, k = 0, s = 0$ inputs satisfying
  all standing hypotheses of Theorem 1 (`IsRestrictedPathGBF` and `IsLGPBooleanFunction`).
* `Papers.arxiv_2301_02144.unscaledQ4_phase_sum_eq`, `unscaled_q4_phase_sum_ne_zero`,
  `unscaledQ4GBF`, `unscaledQ4ZCZSet`, `periodicCrossCorr_unscaledQ4GBF_one_eq`,
  `periodicCrossCorr_unscaledQ4GBF_one_ne_zero`, `not_isZCZSequenceSet_of_mem_unscaledQ4GBF`,
  `not_isZCZSequenceSet_unscaledQ4`: counterexample proving that the literal unscaled Equation (12)
  at $q = 4, m = 2, k = 0, s = 0$ has periodic auto-correlation $2i \ne 0$ at shift $u = 1$ and
  therefore fails to be a $(2, 4, 16)$-ZCZ sequence set.
* `Papers.arxiv_2301_02144.halfScale_two_eq_id`, `scaled_eq_unscaled_at_q_eq_two`,
  `phaseRoot_halfScale_mul_star`, `halfScale_lgp_phase_cancel`, `repairedQ4GBF`,
  `repairedQ4ZCZSet`, `isZCZSequenceSet_repairedQ4ZCZSet`: the $\frac{q}{2}$-scaled repair agrees
  with Equation (12) at $q = 2$ and restores Lemma 3 cancellation and the $(2, 4, 16)$-ZCZ property
  for $q = 4$.
* `Papers.arxiv_2301_02144.coupledTopBitGBF`, `coupledTopBitGBF_phase_cancel_eq_two`,
  `coupledTopBitGBF_phase_cancel_ne_zero`, `not_isLGPBooleanFunction_coupledTopBitGBF`:
  counterexample proving that letting the unbound upper limit $t$ in Equation (11) reach $k + 1$
  breaks Equation (10) phase cancellation.
* `Papers.arxiv_2301_02144.example1H`, `lgpBooleanFunction_zero_add_single_zero`,
  `example1H_not_eq_lgpBooleanFunction_of_e_zero_eq_zero`, `isLGPBooleanFunction_example1H`,
  `example1H_phase_cancel`: verification that Example 1's $h = x_4 x_5 + x_4 x_6 + x_4 x_7 + x_4$
  requires the $\beta = 0$ linear term and satisfies Lemma 3 under $1 \le \mu < \nu \le k$,
  $0 \le \beta \le k + 1$.

## Source correspondence

* Section II-B (`line 190`): standing assumption that $q \ge 2$ is an even integer and
  $\omega = \exp(2\pi\sqrt{-1}/q)$.
* Section II-D, Lemma 3 (`\label{l3}`, Equations (9)–(10) `\label{eq:18}`, `lines 259–270`):
  Boolean function $h$ on $k + 2$ variables with quadratic sum $1 \le \mu < \nu \le k$ and linear
  sum $0 \le \alpha \le k + 1$, and half-period phase cancellation.
* Section III, Theorem 1 (`\label{th1}`, Equations (11) and (12) `\label{eq:13}`, `lines 275–289`)
  and Equation (8) (`\label{eq:15}`, `lines 251–252`): proposed multiple ZCZ construction and
  cross-block phase cancellation step.
* Section IV, Example 1 (`\label{ex1}`, `line 429`): $m = 4, q = 2, s = 1, k = 2$ example using
  $h = x_4 x_5 + x_4 x_6 + x_4 x_7 + x_4$.

## Formalization Notes

See `README.md#formalization-notes` for full collegial documentation of both verified Case-1
discrepancies and their sharp repairs.
-/

public section

namespace Papers.arxiv_2301_02144

open scoped BigOperators
open PaperLib
open InformationTheory.GolayComplementary (phaseRoot pAryDigits ebfComplexSeq)

/-! ### Fourth Roots of Unity via `phaseRoot 4` -/

/-- At modulus $q = 4$, the phase character $\omega^0$ equals $1$. -/
theorem phaseRoot_four_zero : phaseRoot 4 0 = 1 :=
  phaseRoot_zero 4

/-- At modulus $q = 4$, the phase character $\omega^1 = \exp(2\pi i / 4)$ equals $i$. -/
theorem phaseRoot_four_one : phaseRoot 4 1 = Complex.I := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  rw [InformationTheory.GolayComplementary.phaseRoot_apply, h1]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

/-- At modulus $q = 4$, the phase character $\omega^2 = \exp(2\pi i \cdot 2 / 4)$ equals $-1$. -/
theorem phaseRoot_four_two : phaseRoot 4 2 = -1 := by
  have h2 : (2 : ZMod 4) = halfScale 4 1 := by
    rw [halfScale_one]
    rfl
  rw [h2, phaseRoot_halfScale (by decide) (by decide) 1, ZMod.val_one, pow_one]

/-- At modulus $q = 4$, the phase character $\omega^3 = \exp(2\pi i \cdot 3 / 4)$ equals $-i$. -/
theorem phaseRoot_four_three : phaseRoot 4 3 = -Complex.I := by
  have h3 : (3 : ZMod 4) = -(1 : ZMod 4) := rfl
  rw [h3, ← InformationTheory.GolayComplementary.star_phaseRoot, phaseRoot_four_one,
    Complex.star_def, Complex.conj_I]

private def phase4Re (z : ZMod 4) : ℤ :=
  match z.val with
  | 0 => 1
  | 2 => -1
  | _ => 0

private def phase4Im (z : ZMod 4) : ℤ :=
  match z.val with
  | 1 => 1
  | 3 => -1
  | _ => 0

private lemma phaseRoot_four_eq_re_add_im (z : ZMod 4) :
    phaseRoot 4 z = (phase4Re z : ℂ) + (phase4Im z : ℂ) * Complex.I := by
  fin_cases z
  · change phaseRoot 4 0 = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
    rw [phaseRoot_four_zero]
    ring
  · change phaseRoot 4 1 = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I
    rw [phaseRoot_four_one]
    ring
  · change phaseRoot 4 2 = ((-1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I
    rw [phaseRoot_four_two]
    ring
  · change phaseRoot 4 3 = ((0 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I
    rw [phaseRoot_four_three]
    ring

/-! ### Periodic Cross-Correlation Evaluation for Non-Negative Shifts -/

private lemma periodicCrossCorr_natCast {L : ℕ} (hL : 0 < L) (a₁ a₂ : Fin L → ℂ) (u : ℕ) :
    periodicCrossCorr a₁ a₂ (u : ℤ) =
      ∑ i : Fin L, a₁ i * star (a₂ ⟨(i.val + u) % L, Nat.mod_lt _ hL⟩) := by
  rw [periodicCrossCorr_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let j₀ : Fin L := ⟨(i.val + u) % L, Nat.mod_lt _ hL⟩
  have hcond : ∀ j : Fin L, (((j.val : ℤ) - (i.val : ℤ) - (u : ℤ)) % (L : ℤ) = 0) ↔ j = j₀ := by
    intro j
    rw [Fin.ext_iff]
    dsimp [j₀]
    have hj := j.isLt
    have hrem : ((i.val + u) % L : ℕ) < L := Nat.mod_lt _ hL
    have hdiv_nat : L * ((i.val + u) / L) + (i.val + u) % L = i.val + u :=
      Nat.div_add_mod (i.val + u) L
    have hdiv :
        (L : ℤ) * (((i.val + u) / L : ℕ) : ℤ) + (((i.val + u) % L : ℕ) : ℤ) =
          (i.val : ℤ) + (u : ℤ) := by
      exact_mod_cast hdiv_nat
    constructor
    · intro hmod
      have hdvd : (L : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ) - (u : ℤ)) :=
        Int.dvd_iff_emod_eq_zero.mpr hmod
      rcases hdvd with ⟨q, hq⟩
      have hdiff : (j.val : ℤ) - (((i.val + u) % L : ℕ) : ℤ) =
          (L : ℤ) * (q + (((i.val + u) / L : ℕ) : ℤ)) := by
        linarith
      have hq0 : q + (((i.val + u) / L : ℕ) : ℤ) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (L : ℤ) * (q + (((i.val + u) / L : ℕ) : ℤ)) ≤ (L : ℤ) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have hge : (L : ℤ) * 1 ≤ (L : ℤ) * (q + (((i.val + u) / L : ℕ) : ℤ)) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      rw [hq0, mul_zero] at hdiff
      omega
    · intro hj_eq
      rw [hj_eq]
      have hsub :
          ((((i.val + u) % L : ℕ) : ℤ) - (i.val : ℤ) - (u : ℤ)) =
            (L : ℤ) * (-(((i.val + u) / L : ℕ) : ℤ)) := by
        linarith
      rw [hsub, Int.mul_emod_right]
  simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, j₀]

private lemma periodicCrossCorr_ebfComplexSeq_four_natCast {m : ℕ} (f g : GBF m 4) (u : ℕ) :
    periodicCrossCorr (ebfComplexSeq 2 4 m (2 ^ m) f) (ebfComplexSeq 2 4 m (2 ^ m) g) (u : ℤ) =
      ((∑ i : Fin (2 ^ m),
          phase4Re (f (pAryDigits 2 m i.val) -
            g (pAryDigits 2 m ((i.val + u) % 2 ^ m))) : ℤ) : ℂ) +
        ((∑ i : Fin (2 ^ m),
            phase4Im (f (pAryDigits 2 m i.val) -
              g (pAryDigits 2 m ((i.val + u) % 2 ^ m))) : ℤ) : ℂ) *
          Complex.I := by
  rw [periodicCrossCorr_natCast (Nat.two_pow_pos m)]
  simp only [InformationTheory.GolayComplementary.ebfComplexSeq_apply,
    InformationTheory.GolayComplementary.ebfZModSeq_apply,
    InformationTheory.GolayComplementary.phaseRoot_mul_star]
  simp only [phaseRoot_four_eq_re_add_im]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum, Int.cast_sum]

/-! ### Discrepancy 1: Unscaled vs $\frac{q}{2}$-Scaled $h$ for Even $q > 2$ -/

/-- The canonical $k = 0$ Liu–Guan–Parampalli Boolean function $h : \mathbb{Z}_2^2 \to \mathbb{Z}_2$
given by $h(y_0, y_1) = y_1 y_0$. -/
def baseLGP0 : GBF 2 2 :=
  fun y ↦ y 1 * y 0

theorem baseLGP0_def : baseLGP0 = fun y ↦ y 1 * y 0 := by
  rfl

@[simp, grind =]
theorem baseLGP0_apply (y : Fin 2 → ZMod 2) : baseLGP0 y = y 1 * y 0 := by
  rfl

/-- The Boolean function `baseLGP0` satisfies `IsLGPBooleanFunction` with $k = 0$ and leading
coefficient $c_1 = 1$. -/
theorem isLGPBooleanFunction_baseLGP0 : IsLGPBooleanFunction baseLGP0 := by
  rw [isLGPBooleanFunction_iff]
  refine ⟨fun _ ↦ 1, fun i _ ↦ Fin.elim0 i, 0, 0, rfl, ?_⟩
  ext y
  simp [lgpBooleanFunction_apply]

/-- Evaluation of `hBitAt baseLGP0` at index $0$ equals $0$. -/
theorem hBitAt_baseLGP0_zero : hBitAt baseLGP0 0 = 0 := by
  decide

/-- Evaluation of `hBitAt baseLGP0` at index $1$ equals $0$. -/
theorem hBitAt_baseLGP0_one : hBitAt baseLGP0 1 = 0 := by
  decide

/-- Evaluation of `hBitAt baseLGP0` at index $2$ equals $0$. -/
theorem hBitAt_baseLGP0_two : hBitAt baseLGP0 2 = 0 := by
  decide

/-- Evaluation of `hBitAt baseLGP0` at index $3$ equals $1$. -/
theorem hBitAt_baseLGP0_three : hBitAt baseLGP0 3 = 1 := by
  decide

/-- For $q = 4$ and $h = \mathrm{baseLGP0}$, the unscaled cross-block phase sum
$\omega^{h_0} \overline{\omega^{h_1}} + \omega^{h_2} \overline{\omega^{h_3}}$ evaluates to
$1 - i$. -/
theorem unscaledQ4_phase_sum_eq :
    phaseRoot 4 ((hBitAt baseLGP0 0).val : ZMod 4) *
        star (phaseRoot 4 ((hBitAt baseLGP0 1).val : ZMod 4)) +
      phaseRoot 4 ((hBitAt baseLGP0 2).val : ZMod 4) *
        star (phaseRoot 4 ((hBitAt baseLGP0 3).val : ZMod 4)) =
      1 - Complex.I := by
  rw [hBitAt_baseLGP0_zero, hBitAt_baseLGP0_one, hBitAt_baseLGP0_two, hBitAt_baseLGP0_three,
    ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
    InformationTheory.GolayComplementary.phaseRoot_mul_star,
    InformationTheory.GolayComplementary.phaseRoot_mul_star,
    sub_zero, zero_sub]
  change phaseRoot 4 0 + phaseRoot 4 3 = 1 - Complex.I
  rw [phaseRoot_four_zero, phaseRoot_four_three, sub_eq_add_neg]

/-- For $q = 4$ and $h = \mathrm{baseLGP0}$, the unscaled cross-block phase sum
$\omega^{h_0} \overline{\omega^{h_1}} + \omega^{h_2} \overline{\omega^{h_3}}$ is nonzero. -/
theorem unscaled_q4_phase_sum_ne_zero :
    phaseRoot 4 ((hBitAt baseLGP0 0).val : ZMod 4) *
        star (phaseRoot 4 ((hBitAt baseLGP0 1).val : ZMod 4)) +
      phaseRoot 4 ((hBitAt baseLGP0 2).val : ZMod 4) *
        star (phaseRoot 4 ((hBitAt baseLGP0 3).val : ZMod 4)) ≠
      0 := by
  rw [unscaledQ4_phase_sum_eq]
  intro h
  have him := congrArg Complex.im h
  simp at him

/-- The quadratic path GBF $f(x_0, x_1) = 2 x_0 x_1$ over $\mathbb{Z}_4$ on $m = 2$ variables. -/
def basePathQ4GBF : GBF 2 4 :=
  fun x ↦ 2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4)

theorem basePathQ4GBF_def :
    basePathQ4GBF = fun x ↦ 2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) := by
  rfl

@[simp, grind =]
theorem basePathQ4GBF_apply (x : Fin 2 → ZMod 2) :
    basePathQ4GBF x = 2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) := by
  rfl

/-- Non-vacuity witness confirming that `basePathQ4GBF` satisfies `IsRestrictedPathGBF` on the
canonical $m = 2, k = 0, s = 0$ partition over $\mathbb{Z}_4$ (all standing hypotheses of Theorem 1
hold for the $q = 4$ counterexample). -/
theorem isRestrictedPathGBF_basePathQ4GBF :
    IsRestrictedPathGBF (canonicalPathVariablePartition 2 0 0 (by decide) (by decide))
      basePathQ4GBF := by
  rw [isRestrictedPathGBF_def]
  refine ⟨fun _ _ ↦ 0, fun _ i ↦ Fin.elim0 i, fun _ ↦ 0, fun x ↦ ?_⟩
  dsimp only
  rw [basePathQ4GBF_apply, pathQuadraticTerm_def, Fin.sum_univ_one]
  simp only [zero_mul, Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    canonicalPathVariablePartition_π, Equiv.refl_apply, canonicalPathVariablePartition_iVar]
  have hmul : ∀ a b : ZMod 2, (a * b).val = a.val * b.val := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> rfl
  change 2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) = halfScale 4 (x 0 * x 1)
  rw [halfScale_def, hmul, Nat.cast_mul, Nat.cast_mul]
  change 2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) =
    2 * (((x 0).val : ZMod 4) * ((x 1).val : ZMod 4))
  ring

/-- The unscaled $q = 4, m = 2, k = 0, s = 0$ GBF $z_{\mathrm{unscaled}} : \mathbb{Z}_2^4 \to
\mathbb{Z}_4$ at $t_1 = 0, t_2 = 0$, placing the binary function $h(x_2, x_3) = x_3 x_2$ outside
the $\frac{q}{2} = 2$ scaling factor:
$$z_{\mathrm{unscaled}}(x_0, x_1, x_2, x_3) = 2 x_0 x_1 + h(x_2, x_3) + 2 x_2 x_0 \pmod 4.$$ -/
def unscaledQ4GBF : GBF 4 4 :=
  fun x ↦
    2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) +
      ((baseLGP0 (fun α ↦ x ⟨α.val + 2, by omega⟩)).val : ZMod 4) +
      2 * ((x 2).val : ZMod 4) * ((x 0).val : ZMod 4)

theorem unscaledQ4GBF_def :
    unscaledQ4GBF =
      fun x ↦
        2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) +
          ((baseLGP0 (fun α ↦ x ⟨α.val + 2, by omega⟩)).val : ZMod 4) +
          2 * ((x 2).val : ZMod 4) * ((x 0).val : ZMod 4) := by
  rfl

@[simp, grind =]
theorem unscaledQ4GBF_apply (x : Fin 4 → ZMod 2) :
    unscaledQ4GBF x =
      2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) +
        ((baseLGP0 (fun α ↦ x ⟨α.val + 2, by omega⟩)).val : ZMod 4) +
        2 * ((x 2).val : ZMod 4) * ((x 0).val : ZMod 4) := by
  rfl

/-- The two-element sequence set in $\mathbb{C}^{16}$ generated by the unscaled $q = 4, m = 2,
k = 0, s = 0$ construction for $t_2 \in \{0, 1\}$. -/
noncomputable def unscaledQ4ZCZSet : Fin 2 → Fin 16 → ℂ :=
  fun i ↦
    ebfComplexSeq 2 4 4 16 (fun x ↦ unscaledQ4GBF x + 2 * (i.val : ZMod 4) * ((x 1).val : ZMod 4))

theorem unscaledQ4ZCZSet_def :
    unscaledQ4ZCZSet =
      fun i ↦
        ebfComplexSeq 2 4 4 16
          (fun x ↦ unscaledQ4GBF x + 2 * (i.val : ZMod 4) * ((x 1).val : ZMod 4)) := by
  rfl

@[simp, grind =]
theorem unscaledQ4ZCZSet_apply (i : Fin 2) :
    unscaledQ4ZCZSet i =
      ebfComplexSeq 2 4 4 16
        (fun x ↦ unscaledQ4GBF x + 2 * (i.val : ZMod 4) * ((x 1).val : ZMod 4)) := by
  rfl

/-- The first sequence ($t_2 = 0$) of `unscaledQ4ZCZSet` is
`ebfComplexSeq 2 4 4 16 unscaledQ4GBF`. -/
theorem unscaledQ4ZCZSet_zero :
    unscaledQ4ZCZSet 0 = ebfComplexSeq 2 4 4 16 unscaledQ4GBF := by
  rw [unscaledQ4ZCZSet_apply]
  congr 1
  ext x
  simp

/-- The periodic auto-correlation of $\Psi(\mathrm{unscaledQ4GBF})$ at shift $u = 1$ equals
$2i$. -/
theorem periodicCrossCorr_unscaledQ4GBF_one_eq :
    periodicCrossCorr (ebfComplexSeq 2 4 4 16 unscaledQ4GBF)
      (ebfComplexSeq 2 4 4 16 unscaledQ4GBF) 1 = 2 * Complex.I := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  change periodicCrossCorr (ebfComplexSeq 2 4 4 (2 ^ 4) unscaledQ4GBF)
      (ebfComplexSeq 2 4 4 (2 ^ 4) unscaledQ4GBF) ((1 : ℕ) : ℤ) = 2 * Complex.I
  rw [periodicCrossCorr_ebfComplexSeq_four_natCast]
  have hre :
      (∑ i : Fin (2 ^ 4),
        phase4Re (unscaledQ4GBF (pAryDigits 2 4 i.val) -
          unscaledQ4GBF (pAryDigits 2 4 ((i.val + 1) % 2 ^ 4)))) = 0 := by
    decide
  have him :
      (∑ i : Fin (2 ^ 4),
        phase4Im (unscaledQ4GBF (pAryDigits 2 4 i.val) -
          unscaledQ4GBF (pAryDigits 2 4 ((i.val + 1) % 2 ^ 4)))) = 2 := by
    decide
  rw [hre, him]
  push_cast
  ring

/-- The periodic auto-correlation of $\Psi(\mathrm{unscaledQ4GBF})$ at shift $u = 1$ (inside the
target zero correlation zone $1 \le |u| \le 2^m = 4$) is nonzero. -/
theorem periodicCrossCorr_unscaledQ4GBF_one_ne_zero :
    periodicCrossCorr (ebfComplexSeq 2 4 4 16 unscaledQ4GBF)
      (ebfComplexSeq 2 4 4 16 unscaledQ4GBF) 1 ≠ 0 := by
  rw [periodicCrossCorr_unscaledQ4GBF_one_eq]
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero

/-- Any sequence set $S$ containing $\Psi(\mathrm{unscaledQ4GBF})$ fails to be a ZCZ sequence set of
zone width $Z = 4$. -/
theorem not_isZCZSequenceSet_of_mem_unscaledQ4GBF {K : ℕ} {S : Fin K → Fin 16 → ℂ} (i : Fin K)
    (hi : S i = ebfComplexSeq 2 4 4 16 unscaledQ4GBF) :
    ¬IsZCZSequenceSet 4 S := by
  intro hZCZ
  rw [isZCZSequenceSet_iff] at hZCZ
  have hauto := hZCZ.2.1 i 1 (by norm_num) (by norm_num)
  rw [hi] at hauto
  exact periodicCrossCorr_unscaledQ4GBF_one_ne_zero hauto

/-- The two-element sequence set `unscaledQ4ZCZSet` from the unscaled $q = 4, m = 2, k = 0, s = 0$
construction is not a $(2, 4, 16)$-ZCZ sequence set. -/
theorem not_isZCZSequenceSet_unscaledQ4 : ¬IsZCZSequenceSet 4 unscaledQ4ZCZSet :=
  not_isZCZSequenceSet_of_mem_unscaledQ4GBF 0 unscaledQ4ZCZSet_zero

/-! ### Sharp Repair for Even $q \ge 2$: $\frac{q}{2}$-Scaling of $h$ -/

/-- When $q = 2$, scaling by $q / 2 = 1$ via `halfScale 2` is the identity map on $\mathbb{Z}_2$. -/
theorem halfScale_two_eq_id : halfScale 2 = id := by
  ext b
  exact halfScale_two b

/-- At $q = 2$, placing $h$ inside the $\frac{q}{2}$-scaled term $f + \frac{q}{2}(h + r)$ produces
the exact same GBF as the unscaled expression $f + h + \frac{q}{2} r$. -/
theorem scaled_eq_unscaled_at_q_eq_two {m : ℕ} (f h r : GBF m 2) (x : Fin m → ZMod 2) :
    f x + halfScale 2 (h x + r x) = f x + h x + halfScale 2 (r x) := by
  rw [halfScale_two, halfScale_two, add_assoc]

/-- For any even modulus $q \ge 2$ and binary values $a, b \in \mathbb{Z}_2$, the product
$\omega^{(q/2) a} \overline{\omega^{(q/2) b}}$ equals $(-1)^{a + b}$. -/
theorem phaseRoot_halfScale_mul_star {q : ℕ} (hq : Even q) (hq2 : 2 ≤ q) (a b : ZMod 2) :
    phaseRoot q (halfScale q a) * star (phaseRoot q (halfScale q b)) = (-1 : ℂ) ^ (a + b).val := by
  have : NeZero q := ⟨by omega⟩
  rw [InformationTheory.GolayComplementary.phaseRoot_mul_star, sub_eq_add_neg, halfScale_neg hq,
    ← halfScale_add hq, phaseRoot_halfScale hq hq2]

/-- Repair of the cross-block phase cancellation for all even moduli $q \ge 2$: when a
Liu–Guan–Parampalli Boolean function $h$ is scaled by $q / 2$ via `halfScale q`, the cross-block
phase multiplier sum vanishes at every shift $\tau \in \mathbb{N}$:
$$\omega^{(q/2) h_\tau} \overline{\omega^{(q/2) h_{\tau+1}}}
  + \omega^{(q/2) h_{\tau+2^{k+1}}} \overline{\omega^{(q/2) h_{\tau+1+2^{k+1}}}} = 0.$$ -/
theorem halfScale_lgp_phase_cancel {k q : ℕ} (hq : Even q) (hq2 : 2 ≤ q) {h : GBF (k + 2) 2}
    (hh : IsLGPBooleanFunction h) (τ : ℕ) :
    phaseRoot q (halfScale q (hBitAt h τ)) *
        star (phaseRoot q (halfScale q (hBitAt h (τ + 1)))) +
      phaseRoot q (halfScale q (hBitAt h (τ + 2 ^ (k + 1)))) *
        star (phaseRoot q (halfScale q (hBitAt h (τ + 1 + 2 ^ (k + 1))))) =
      0 := by
  rw [phaseRoot_halfScale_mul_star hq hq2, phaseRoot_halfScale_mul_star hq hq2]
  exact lgp_phase_cancel hh τ

/-- The repaired $q = 4, m = 2, k = 0, s = 0$ GBF family indexed by $t_2 \in \{0, 1\}$, where the
binary Boolean function $h(x_2, x_3) = x_3 x_2$ is scaled by $\frac{q}{2} = 2$ via `halfScale 4`:
$$z_{\mathrm{repaired}, i}(x_0, x_1, x_2, x_3)
  = 2 x_0 x_1 + 2 h(x_2, x_3) + 2 x_2 x_0 + 2 i x_1 \pmod 4.$$ -/
def repairedQ4GBF (i : Fin 2) : GBF 4 4 :=
  fun x ↦
    2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) +
      halfScale 4 (baseLGP0 (fun α ↦ x ⟨α.val + 2, by omega⟩)) +
      2 * ((x 2).val : ZMod 4) * ((x 0).val : ZMod 4) +
      2 * (i.val : ZMod 4) * ((x 1).val : ZMod 4)

theorem repairedQ4GBF_def (i : Fin 2) :
    repairedQ4GBF i =
      fun x ↦
        2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) +
          halfScale 4 (baseLGP0 (fun α ↦ x ⟨α.val + 2, by omega⟩)) +
          2 * ((x 2).val : ZMod 4) * ((x 0).val : ZMod 4) +
          2 * (i.val : ZMod 4) * ((x 1).val : ZMod 4) := by
  rfl

@[simp, grind =]
theorem repairedQ4GBF_apply (i : Fin 2) (x : Fin 4 → ZMod 2) :
    repairedQ4GBF i x =
      2 * ((x 0).val : ZMod 4) * ((x 1).val : ZMod 4) +
        halfScale 4 (baseLGP0 (fun α ↦ x ⟨α.val + 2, by omega⟩)) +
        2 * ((x 2).val : ZMod 4) * ((x 0).val : ZMod 4) +
        2 * (i.val : ZMod 4) * ((x 1).val : ZMod 4) := by
  rfl

/-- The repaired two-element sequence set in $\mathbb{C}^{16}$ for $q = 4, m = 2, k = 0, s = 0$. -/
noncomputable def repairedQ4ZCZSet : Fin 2 → Fin 16 → ℂ :=
  fun i ↦ ebfComplexSeq 2 4 4 16 (repairedQ4GBF i)

theorem repairedQ4ZCZSet_def :
    repairedQ4ZCZSet = fun i ↦ ebfComplexSeq 2 4 4 16 (repairedQ4GBF i) := by
  rfl

@[simp, grind =]
theorem repairedQ4ZCZSet_apply (i : Fin 2) :
    repairedQ4ZCZSet i = ebfComplexSeq 2 4 4 16 (repairedQ4GBF i) := by
  rfl

private lemma periodicCrossCorr_repairedQ4ZCZSet_eq_of_decidable (i j : Fin 2) (u : ℕ) (r : ℤ)
    (hre :
      (∑ n : Fin (2 ^ 4),
        phase4Re (repairedQ4GBF i (pAryDigits 2 4 n.val) -
          repairedQ4GBF j (pAryDigits 2 4 ((n.val + u) % 2 ^ 4)))) = r)
    (him :
      (∑ n : Fin (2 ^ 4),
        phase4Im (repairedQ4GBF i (pAryDigits 2 4 n.val) -
          repairedQ4GBF j (pAryDigits 2 4 ((n.val + u) % 2 ^ 4)))) = 0) :
    periodicCrossCorr (repairedQ4ZCZSet i) (repairedQ4ZCZSet j) (u : ℤ) = (r : ℂ) := by
  rw [repairedQ4ZCZSet_apply, repairedQ4ZCZSet_apply]
  change periodicCrossCorr (ebfComplexSeq 2 4 4 (2 ^ 4) (repairedQ4GBF i))
    (ebfComplexSeq 2 4 4 (2 ^ 4) (repairedQ4GBF j)) (u : ℤ) = (r : ℂ)
  rw [periodicCrossCorr_ebfComplexSeq_four_natCast, hre, him]
  ring

/-- The $\frac{q}{2}$-scaled repair `repairedQ4ZCZSet` for $q = 4, m = 2, k = 0, s = 0$ forms a
valid $(2, 4, 16)$-ZCZ sequence set. -/
theorem isZCZSequenceSet_repairedQ4ZCZSet : IsZCZSequenceSet 4 repairedQ4ZCZSet := by
  refine IsZCZSequenceSet.of_nonneg ?_ ?_ ?_
  · intro i
    have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
    have h16 : ((16 : ℕ) : ℂ) = ((16 : ℤ) : ℂ) := by norm_num
    rw [h0, h16]
    fin_cases i <;>
      exact periodicCrossCorr_repairedQ4ZCZSet_eq_of_decidable _ _ 0 16 (by decide) (by decide)
  · intro i u hu1 hu4
    have hu_cases : u = (1 : ℕ) ∨ u = (2 : ℕ) ∨ u = (3 : ℕ) ∨ u = (4 : ℕ) := by omega
    have h0 : (0 : ℂ) = ((0 : ℤ) : ℂ) := by norm_num
    rw [h0]
    fin_cases i <;> rcases hu_cases with rfl | rfl | rfl | rfl <;>
      exact periodicCrossCorr_repairedQ4ZCZSet_eq_of_decidable _ _ _ 0 (by decide) (by decide)
  · intro i j hij u hu0 hu4
    have hu_cases : u = (0 : ℕ) ∨ u = (1 : ℕ) ∨ u = (2 : ℕ) ∨ u = (3 : ℕ) ∨ u = (4 : ℕ) := by
      omega
    have h0 : (0 : ℂ) = ((0 : ℤ) : ℂ) := by norm_num
    rw [h0]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rcases hu_cases with rfl | rfl | rfl | rfl | rfl <;>
        exact periodicCrossCorr_repairedQ4ZCZSet_eq_of_decidable _ _ _ 0 (by decide) (by decide)
    · rcases hu_cases with rfl | rfl | rfl | rfl | rfl <;>
        exact periodicCrossCorr_repairedQ4ZCZSet_eq_of_decidable _ _ _ 0 (by decide) (by decide)
    · exact absurd rfl hij

/-! ### Discrepancy 2: Summation Bounds in the Boolean Function $h$ -/

/-- A Boolean function on $k + 2 = 4$ variables ($k = 2$) containing a quadratic term
$d_{2, 3} y_2 y_3$ coupling an intermediate variable $y_2$ with the most significant variable $y_3$
(corresponding to allowing the unbound upper summation index $t$ to reach $\nu = k + 1 = 3$):
$$h_{\mathrm{coupled}}(y_0, y_1, y_2, y_3) = y_3 y_0 + y_2 y_3.$$ -/
def coupledTopBitGBF : GBF 4 2 :=
  fun y ↦ y 3 * y 0 + y 2 * y 3

theorem coupledTopBitGBF_def : coupledTopBitGBF = fun y ↦ y 3 * y 0 + y 2 * y 3 := by
  rfl

@[simp, grind =]
theorem coupledTopBitGBF_apply (y : Fin 4 → ZMod 2) :
    coupledTopBitGBF y = y 3 * y 0 + y 2 * y 3 := by
  rfl

/-- At index $\tau = 3$ (binary $(1, 1, 0, 0)$), `coupledTopBitGBF` evaluates to $0$. -/
theorem hBitAt_coupledTopBitGBF_three : hBitAt coupledTopBitGBF 3 = 0 := by
  decide

/-- At index $\tau = 4$ (binary $(0, 0, 1, 0)$), `coupledTopBitGBF` evaluates to $0$. -/
theorem hBitAt_coupledTopBitGBF_four : hBitAt coupledTopBitGBF 4 = 0 := by
  decide

/-- At index $\tau = 11 = 3 + 2^3$ (binary $(1, 1, 0, 1)$), `coupledTopBitGBF` evaluates to $1$. -/
theorem hBitAt_coupledTopBitGBF_eleven : hBitAt coupledTopBitGBF 11 = 1 := by
  decide

/-- At index $\tau = 12 = 4 + 2^3$ (binary $(0, 0, 1, 1)$), `coupledTopBitGBF` evaluates to $1$. -/
theorem hBitAt_coupledTopBitGBF_twelve : hBitAt coupledTopBitGBF 12 = 1 := by
  decide

/-- At $\tau = 3 \le 2^{k+1} - 1 = 7$ ($k = 2$), the half-period phase sum for `coupledTopBitGBF`
equals $2$: because $y_2$ flips from $0$ at $\tau = 3$ to $1$ at $\tau + 1 = 4$, the term $y_2 y_3$
cancels the sign flip of $y_3 y_0$ on the upper half-period $y_3 = 1$. -/
theorem coupledTopBitGBF_phase_cancel_eq_two :
    (-1 : ℂ) ^ (hBitAt coupledTopBitGBF 3 + hBitAt coupledTopBitGBF 4).val +
      (-1 : ℂ) ^ (hBitAt coupledTopBitGBF (3 + 8) + hBitAt coupledTopBitGBF (4 + 8)).val =
      2 := by
  change (-1 : ℂ) ^ (hBitAt coupledTopBitGBF 3 + hBitAt coupledTopBitGBF 4).val +
      (-1 : ℂ) ^ (hBitAt coupledTopBitGBF 11 + hBitAt coupledTopBitGBF 12).val = 2
  rw [hBitAt_coupledTopBitGBF_three, hBitAt_coupledTopBitGBF_four,
    hBitAt_coupledTopBitGBF_eleven, hBitAt_coupledTopBitGBF_twelve]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [add_zero, h11, ZMod.val_zero, pow_zero]
  norm_num

/-- At $\tau = 3 \le 2^{k+1} - 1 = 7$, the half-period phase sum for `coupledTopBitGBF` does not
vanish. -/
theorem coupledTopBitGBF_phase_cancel_ne_zero :
    (-1 : ℂ) ^ (hBitAt coupledTopBitGBF 3 + hBitAt coupledTopBitGBF 4).val +
      (-1 : ℂ) ^ (hBitAt coupledTopBitGBF (3 + 8) + hBitAt coupledTopBitGBF (4 + 8)).val ≠
      0 := by
  rw [coupledTopBitGBF_phase_cancel_eq_two]
  exact two_ne_zero

/-- The Boolean function `coupledTopBitGBF` does not belong to the Liu–Guan–Parampalli class
`IsLGPBooleanFunction`. -/
theorem not_isLGPBooleanFunction_coupledTopBitGBF :
    ¬IsLGPBooleanFunction coupledTopBitGBF := by
  intro hh
  exact coupledTopBitGBF_phase_cancel_ne_zero (lgp_phase_cancel hh 3)

/-! ### Repair of Summation Bounds and Verification of Example 1's $h$ -/

/-- For any Liu–Guan–Parampalli Boolean function on $k + 2$ variables, the sum of its values at the
zero vector $0$ and the first standard basis vector $(1, 0, \dots, 0)$ recovers the linear
coefficient $e_0$ of the lowest variable $y_0$. -/
theorem lgpBooleanFunction_zero_add_single_zero {k : ℕ} (c : Fin (k + 1) → ZMod 2)
    (d : Fin k → Fin k → ZMod 2) (e : Fin (k + 2) → ZMod 2) (e' : ZMod 2) :
    lgpBooleanFunction c d e e' 0 +
      lgpBooleanFunction c d e e' (fun α ↦ if α = ⟨0, by omega⟩ then 1 else 0) =
      e ⟨0, by omega⟩ := by
  have hzero : lgpBooleanFunction c d e e' 0 = e' := by
    simp [lgpBooleanFunction_apply]
  rw [hzero, lgpBooleanFunction_apply]
  have hsum1 :
      (∑ β : Fin (k + 1),
        c β * (if (⟨β.val + 1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ then 1 else 0) *
          (if (⟨0, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : (⟨β.val + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨0, by omega⟩ := by
      intro h
      have hval : β.val + 1 = 0 := congrArg Fin.val h
      omega
    rw [ite_eq_right hne, mul_zero, zero_mul]
  have hsum2 :
      (∑ μ : Fin k, ∑ ν : Fin k,
        if μ.val < ν.val then
          d μ ν * (if (⟨μ.val + 1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ then 1 else 0) *
            (if (⟨ν.val + 1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ then 1 else 0)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
    have hne : (⟨μ.val + 1, by omega⟩ : Fin (k + 2)) ≠ ⟨0, by omega⟩ := by
      intro h
      have hval : μ.val + 1 = 0 := congrArg Fin.val h
      omega
    rw [ite_eq_right hne, mul_zero, zero_mul, ite_self]
  have hsum3 :
      (∑ α : Fin (k + 2), e α * (if α = ⟨0, by omega⟩ then 1 else 0)) = e ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k + 2))]
    · rw [ite_eq_left rfl, mul_one]
    · intro α _ hne
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum1, hsum2, hsum3]
  have htwo : e' + e' = 0 := by
    fin_cases e' <;> rfl
  calc
    e' + (0 + 0 + e ⟨0, by omega⟩ + e') = e ⟨0, by omega⟩ + (e' + e') := by ring
    _ = e ⟨0, by omega⟩ := by rw [htwo, add_zero]

/-- The Boolean function $h(y_0, y_1, y_2, y_3) = y_0 y_1 + y_0 y_2 + y_0 y_3 + y_0$ on $k + 2 = 4$
variables $(y_0, y_1, y_2, y_3) = (x_4, x_5, x_6, x_7)$ from the paper's $m = 4, k = 2$ example. -/
def example1H : GBF 4 2 :=
  fun y ↦ y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 0

theorem example1H_def : example1H = fun y ↦ y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 0 := by
  rfl

@[simp, grind =]
theorem example1H_apply (y : Fin 4 → ZMod 2) :
    example1H y = y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 0 := by
  rfl

/-- Any Liu–Guan–Parampalli Boolean function with $e_0 = 0$ (omitting the $\beta = 0$ linear term
$e_0 x_m$) differs from `example1H`. -/
theorem example1H_not_eq_lgpBooleanFunction_of_e_zero_eq_zero (c : Fin 3 → ZMod 2)
    (d : Fin 2 → Fin 2 → ZMod 2) (e : Fin 4 → ZMod 2) (e' : ZMod 2) (he0 : e 0 = 0) :
    lgpBooleanFunction c d e e' ≠ example1H := by
  intro h
  have hval := lgpBooleanFunction_zero_add_single_zero c d e e'
  change lgpBooleanFunction c d e e' 0 +
    lgpBooleanFunction c d e e' (fun α ↦ if α = 0 then 1 else 0) = e 0 at hval
  rw [h, he0] at hval
  have hex : example1H 0 + example1H (fun α ↦ if α = 0 then 1 else 0) = 1 := by
    decide
  rw [hex] at hval
  exact one_ne_zero hval

/-- When the linear sum starts at $\beta = 0$ and the quadratic $d_{\mu\nu}$ sum is bounded by
$1 \le \mu < \nu \le k$, the example function `example1H` belongs to `IsLGPBooleanFunction` (with
$c = (1, 1, 1)$, $d = 0$, $e = (1, 0, 0, 0)$, and $e' = 0$). -/
theorem isLGPBooleanFunction_example1H : IsLGPBooleanFunction example1H := by
  rw [isLGPBooleanFunction_iff]
  refine ⟨fun _ ↦ 1, 0, fun α ↦ if α = 0 then 1 else 0, 0, rfl, ?_⟩
  ext y
  rw [example1H_apply, lgpBooleanFunction_apply]
  rw [Fin.sum_univ_three]
  have hd :
      (∑ μ : Fin 2, ∑ ν : Fin 2,
        if μ.val < ν.val then (0 : Fin 2 → Fin 2 → ZMod 2) μ ν *
          y ⟨μ.val + 1, by omega⟩ * y ⟨ν.val + 1, by omega⟩
        else 0) = 0 := by
    simp
  have he :
      (∑ α : Fin 4, (if α = (0 : Fin 4) then (1 : ZMod 2) else 0) * y α) = y 0 := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [ite_eq_left rfl, one_mul]
    · intro α _ hne
      rw [ite_eq_right hne, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hd, he]
  change y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 0 =
    (1 * y 1 * y 0 + 1 * y 2 * y 0 + 1 * y 3 * y 0) + 0 + y 0 + 0
  ring

/-- The example Boolean function `example1H` satisfies the half-period phase cancellation identity
at every shift $\tau \in \mathbb{N}$. -/
theorem example1H_phase_cancel (τ : ℕ) :
    (-1 : ℂ) ^ (hBitAt example1H τ + hBitAt example1H (τ + 1)).val +
      (-1 : ℂ) ^ (hBitAt example1H (τ + 8) + hBitAt example1H (τ + 1 + 8)).val =
      0 :=
  lgp_phase_cancel isLGPBooleanFunction_example1H τ

end Papers.arxiv_2301_02144
