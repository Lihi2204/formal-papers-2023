module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantum Hamiltonians and Eigenvalue ODEs for the Regularized $(XP)^2$ Model

This module formalizes Section 4a (`article2-v5.tex:355-423`, `arXiv:2308.11648v2`) of Chen and
Ge on the quantum descriptions of the regularized $(XP)^2$ model:

1. **Canonical commutation and $\hbar$-rescaling** (`article2-v5.tex:364`): equivalence between
   `[x, p] = i * ħ • 1` and `IsWeylPair` on `Unit`, the sharp $\hbar$-rescaling
   (`x_old = √ħ x`, `p_old = √ħ p`, `a_old = √ħ a`, `E_old = ħ E`), and counterexamples to the
   compiled `a_old = ħ a`.
2. **Abstract Form I symmetry and factorizations (`H₁`, `H'₁`, `H''₁`, `A`, `B`)**:
   `x ↔ p` exchange symmetry (`algH1_swap`, `article2-v5.tex:370`) and proofs of `H'₁ = H₁ + 3/4`
   and the repaired `H''₁(B_corr) = H₁ + 3/4` (`article2-v5.tex:370-402`, Eqs. `H-1` L374,
   `H-4` L380, `A` L385, `H-5` L390 with `H''_1` typo fixed in v2, `B` L396, `H1-H4,5` L402) in
   any complex star-algebra with `[x, p] = i • 1`, instantiated on adjointable operators on
   `𝓢(ℝ, ℂ)`, bridged to `WeylAlgebra.lift ℂ`, and accompanied by counterexamples on `𝓢(ℝ, ℂ)`
   to the compiled `B` (`article2-v5.tex:396`).
3. **Position-space operators `H₁`, `H₂`, `H₃`** (`H-1` L374, `H-2` L411, `H-3` L419; formalized
   in `QuantumODEs`): differential operators, formal `L²(ℝ)` symmetry on `𝓢(ℝ, ℂ)` via
   integration by parts, parity invariance, and boundary conditions at `0`.
4. **Second-order eigenvalue ODEs** (formalized in `QuantumODEs`): equivalence of
   `H_I ψ = (E^2 + a^4) ψ` with Eqs. (`eq:1`), (`eq:2`), (`eq:2-1`), the repaired (`eq:3`),
   (`eq:3-1`), counterexamples to the compiled (`eq:3`), and the unified ODE (`eq:123`), together
   with real-valued ODE compatibility.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_11648

open scoped SchwartzMap

noncomputable section

section CommutationAndRescaling

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- In any complex algebra `A`, `[x, p] = (i * ħ) • 1` (`ħ ≠ 0`) holds if and only if
`x` and `(i * ħ⁻¹) • p` form a Weyl pair on `Unit`. -/
theorem commutator_hbar_iff_isWeylPair {x p : A} {ħ : ℝ} (hħ : ħ ≠ 0) :
    x * p - p * x = (Complex.I * (ħ : ℂ)) • (1 : A) ↔
      IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ (Complex.I * (ħ : ℂ)⁻¹) • p) := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have h1 : -(Complex.I * (ħ : ℂ)⁻¹) * (Complex.I * (ħ : ℂ)) = 1 := by
    calc -(Complex.I * (ħ : ℂ)⁻¹) * (Complex.I * (ħ : ℂ))
        = -(Complex.I * Complex.I) * ((ħ : ℂ)⁻¹ * (ħ : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ hħc]; ring
  have h2 : (Complex.I * (ħ : ℂ)) * -(Complex.I * (ħ : ℂ)⁻¹) = 1 := by rw [mul_comm, h1]
  rw [isWeylPair_iff]
  refine ⟨fun h ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ hij ↦ (hij rfl).elim, fun _ ↦ ?_⟩,
    fun ⟨_, _, _, h⟩ ↦ ?_⟩
  · apply eq_add_of_sub_eq'
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← neg_sub (x * p) (p * x), smul_neg,
      ← neg_smul, h, smul_smul, h1, one_smul]
  · have hsub := sub_eq_of_eq_add' (h ())
    calc x * p - p * x
        = (Complex.I * (ħ : ℂ)) • (-(Complex.I * (ħ : ℂ)⁻¹)) • (x * p - p * x) := by
          rw [smul_smul, h2, one_smul]
      _ = (Complex.I * (ħ : ℂ)) • (1 : A) := by
          rw [neg_smul, ← smul_neg, neg_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hsub]

/-- Specialization of `commutator_hbar_iff_isWeylPair` at `ħ = 1`. -/
theorem commutator_one_iff_isWeylPair {x p : A} :
    x * p - p * x = Complex.I • (1 : A) ↔
      IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ Complex.I • p) := by
  simpa using commutator_hbar_iff_isWeylPair (x := x) (p := p) one_ne_zero

/-- Under `x_old = √ħ • x`, `p_old = √ħ • p` (`0 < ħ`), `[x_old, p_old] = i * ħ • 1` holds iff
`[x, p] = i • 1`. -/
theorem rescaled_commutator_iff {x p : A} {ħ : ℝ} (hħ : 0 < ħ) :
    ((Real.sqrt ħ : ℂ) • x) * ((Real.sqrt ħ : ℂ) • p) -
        ((Real.sqrt ħ : ℂ) • p) * ((Real.sqrt ħ : ℂ) • x) = (Complex.I * (ħ : ℂ)) • (1 : A) ↔
      x * p - p * x = Complex.I • (1 : A) := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hsq : (Real.sqrt ħ : ℂ) * (Real.sqrt ħ : ℂ) = (ħ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hħ.le
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, hsq,
    ← smul_sub, show (Complex.I * (ħ : ℂ)) • (1 : A) = (ħ : ℂ) • (Complex.I • (1 : A)) by
      rw [smul_smul, mul_comm]]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg ((ħ : ℂ)⁻¹ • ·) h
  rw [smul_smul, inv_mul_cancel₀ hħc, one_smul, smul_smul, inv_mul_cancel₀ hħc, one_smul] at h'
  exact h'

/-- Algebraic Form I Hamiltonian
`H₁(x, p) = (1/2) ((x^2 + a^2)(p^2 + a^2) + (p^2 + a^2)(x^2 + a^2))` (`article2-v5.tex:374`,
Eq. `H-1`). -/
def algH1 (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) •
    ((x ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) * (p ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) +
      (p ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) * (x ^ 2 + ((a : ℂ) ^ 2) • (1 : A)))

/-- Definitional formula for `algH1`. -/
theorem algH1_def (a : ℝ) (x p : A) :
    algH1 a x p =
      (1 / 2 : ℂ) •
        ((x ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) * (p ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) +
          (p ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) * (x ^ 2 + ((a : ℂ) ^ 2) • (1 : A))) := by rfl

/-- `x ↔ p` exchange symmetry `H₁(p, x) = H₁(x, p)` of Form I (`article2-v5.tex:370`,
Eq. `H-1`). -/
theorem algH1_swap (a : ℝ) (x p : A) : algH1 a p x = algH1 a x p := by
  rw [algH1_def, algH1_def, add_comm]

/-- Algebraic ladder operator `A = (1/2)(xp + px) + i a (x + p) - a^2`
(`article2-v5.tex:385`, Eq. `A`). -/
def algA (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x + p) - ((a : ℂ) ^ 2) • (1 : A)

/-- Definitional formula for `algA`. -/
theorem algA_def (a : ℝ) (x p : A) :
    algA a x p =
      (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x + p) -
        ((a : ℂ) ^ 2) • (1 : A) := by rfl

/-- Compiled ladder operator `B = (1/2)(xp + px) + i a (x - p) - a^2`
(`article2-v5.tex:396`, Eq. `B`). -/
def algB (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x - p) - ((a : ℂ) ^ 2) • (1 : A)

/-- Definitional formula for `algB`. -/
theorem algB_def (a : ℝ) (x p : A) :
    algB a x p =
      (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x - p) -
        ((a : ℂ) ^ 2) • (1 : A) := by rfl

/-- Repaired ladder operator `B_corr = (1/2)(xp + px) + i a (x - p) + a^2`
(correcting the sign of `a^2` in `article2-v5.tex:396`, Eq. `B`). -/
def algBCorr (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x - p) + ((a : ℂ) ^ 2) • (1 : A)

/-- Definitional formula for `algBCorr`. -/
theorem algBCorr_def (a : ℝ) (x p : A) :
    algBCorr a x p =
      (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x - p) +
        ((a : ℂ) ^ 2) • (1 : A) := by rfl

/-- Expanded algebraic form of `algH1 a x p`. -/
theorem algH1_expand (a : ℝ) (x p : A) :
    algH1 a x p =
      (1 / 2 : ℂ) • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) +
        ((a : ℂ) ^ 2) • (x ^ 2 + p ^ 2) + ((a : ℂ) ^ 4) • (1 : A) := by
  have ha4 : (a : ℂ) ^ 2 * (a : ℂ) ^ 2 = (a : ℂ) ^ 4 := by ring
  have hmul : ∀ u v : A,
      (u + ((a : ℂ) ^ 2) • (1 : A)) * (v + ((a : ℂ) ^ 2) • (1 : A)) =
        u * v + ((a : ℂ) ^ 2) • (u + v) + ((a : ℂ) ^ 4) • (1 : A) := fun u v ↦ by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, ha4]
    abel
  rw [algH1_def, hmul (x ^ 2) (p ^ 2), hmul (p ^ 2) (x ^ 2), add_comm (p ^ 2) (x ^ 2)]
  have hsum :
      (x ^ 2 * p ^ 2 + ((a : ℂ) ^ 2) • (x ^ 2 + p ^ 2) + ((a : ℂ) ^ 4) • (1 : A)) +
          (p ^ 2 * x ^ 2 + ((a : ℂ) ^ 2) • (x ^ 2 + p ^ 2) + ((a : ℂ) ^ 4) • (1 : A)) =
        (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) +
          (2 : ℂ) • (((a : ℂ) ^ 2) • (x ^ 2 + p ^ 2) + ((a : ℂ) ^ 4) • (1 : A)) := by
    rw [two_smul]; abel
  rw [hsum, smul_add, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, add_assoc]

/-- Sharp $\hbar$-rescaling of `algH1`: under `x_old = √ħ • x`, `p_old = √ħ • p`,
and `a_old = √ħ * a` (`0 < ħ`), `algH1 a_old x_old p_old = ħ^2 • algH1 a x p`. -/
theorem algH1_rescaling {a ħ : ℝ} (hħ : 0 < ħ) (x p : A) :
    algH1 (Real.sqrt ħ * a) ((Real.sqrt ħ : ℂ) • x) ((Real.sqrt ħ : ℂ) • p) =
      ((ħ : ℂ) ^ 2) • algH1 a x p := by
  have hsq : (Real.sqrt ħ : ℂ) ^ 2 = (ħ : ℂ) := by exact_mod_cast Real.sq_sqrt hħ.le
  have ha2 : ((Real.sqrt ħ * a : ℝ) : ℂ) ^ 2 = (ħ : ℂ) * (a : ℂ) ^ 2 := by
    exact_mod_cast (by rw [mul_pow, Real.sq_sqrt hħ.le] : (Real.sqrt ħ * a) ^ 2 = ħ * a ^ 2)
  have hs : ∀ y : A,
      ((Real.sqrt ħ : ℂ) • y) ^ 2 + (((Real.sqrt ħ * a : ℝ) : ℂ) ^ 2) • (1 : A) =
        (ħ : ℂ) • (y ^ 2 + ((a : ℂ) ^ 2) • (1 : A)) := fun y ↦ by
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hsq, ha2, ← smul_smul, ← smul_add,
      ← sq]
  rw [algH1_def, hs x, hs p, algH1_def]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
  congr 1; ring

/-- Sharp energy rescaling identity (`E_old = ħ * E`, `a_old = √ħ * a`, `0 < ħ`):
`E_old^2 + a_old^4 = ħ^2 * (E^2 + a^4)`. -/
theorem energy_rescaling (E a : ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    (ħ * E) ^ 2 + (Real.sqrt ħ * a) ^ 4 = ħ ^ 2 * (E ^ 2 + a ^ 4) := by
  have h4 : Real.sqrt ħ ^ 4 = ħ ^ 2 := by
    calc Real.sqrt ħ ^ 4 = (Real.sqrt ħ ^ 2) ^ 2 := by ring
      _ = ħ ^ 2 := by rw [Real.sq_sqrt hħ.le]
  rw [mul_pow, mul_pow, h4]; ring

/-- Erratum counterexample (`article2-v5.tex:364`): the compiled rescaling `a_old = ħ * a` fails
the classical scaling `H(√ħ x, √ħ p; ħ a) = ħ^2 H(x, p; a)` whenever `ħ > 0`, `ħ ≠ 1`, `a ≠ 0`. -/
theorem compiled_rescaling_ne_real {a ħ : ℝ} (hħ : 0 < ħ) (hħ1 : ħ ≠ 1) (ha : a ≠ 0) :
    ((Real.sqrt ħ * 0) ^ 2 + (ħ * a) ^ 2) * ((Real.sqrt ħ * 0) ^ 2 + (ħ * a) ^ 2) ≠
      ħ ^ 2 * ((0 ^ 2 + a ^ 2) * (0 ^ 2 + a ^ 2)) := by
  intro h
  have h' : ħ ^ 2 * (ħ ^ 2 - 1) * a ^ 4 = 0 := by linarith
  have hħ2 : ħ ^ 2 - 1 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : ħ ^ 2 = 1 ^ 2) with rfl | rfl
    · exact hħ1 rfl
    · linarith
  rcases mul_eq_zero.mp h' with h1 | ha4
  · rcases mul_eq_zero.mp h1 with hħ0 | hħ20
    · exact hħ.ne' (eq_zero_of_pow_eq_zero hħ0)
    · exact hħ2 hħ20
  · exact ha (eq_zero_of_pow_eq_zero ha4)

private theorem xp_add_px_sq {x p : A} (hxp : x * p - p * x = Complex.I • (1 : A)) :
    (x * p + p * x) ^ 2 = 2 • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) + (3 : ℂ) • (1 : A) := by
  have hpx : p * x - x * p = (-Complex.I) • (1 : A) := by
    rw [← neg_sub (x * p) (p * x), hxp, neg_smul]
  have h1 : x ^ 2 * p ^ 2 - x * p * x * p = Complex.I • (x * p) := by
    calc x ^ 2 * p ^ 2 - x * p * x * p = x * (x * p - p * x) * p := by noncomm_ring
      _ = Complex.I • (x * p) := by rw [hxp]; simp
  have h2 : p ^ 2 * x ^ 2 - p * x * p * x = (-Complex.I) • (p * x) := by
    calc p ^ 2 * x ^ 2 - p * x * p * x = p * (p * x - x * p) * x := by noncomm_ring
      _ = (-Complex.I) • (p * x) := by rw [hpx]; simp
  have h3 : x ^ 2 * p ^ 2 - x * p ^ 2 * x = (2 * Complex.I) • (x * p) := by
    have hc : x * p ^ 2 - p ^ 2 * x = (2 * Complex.I) • p := by
      calc x * p ^ 2 - p ^ 2 * x = (x * p - p * x) * p + p * (x * p - p * x) := by noncomm_ring
        _ = (2 * Complex.I) • p := by rw [hxp]; simp [two_mul, add_smul]
    calc x ^ 2 * p ^ 2 - x * p ^ 2 * x = x * (x * p ^ 2 - p ^ 2 * x) := by noncomm_ring
      _ = (2 * Complex.I) • (x * p) := by rw [hc]; simp
  have h4 : p ^ 2 * x ^ 2 - p * x ^ 2 * p = (-2 * Complex.I) • (p * x) := by
    have hc : p * x ^ 2 - x ^ 2 * p = (-2 * Complex.I) • x := by
      calc p * x ^ 2 - x ^ 2 * p = (p * x - x * p) * x + x * (p * x - x * p) := by noncomm_ring
        _ = (-2 * Complex.I) • x := by
          rw [hpx]; simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← add_smul]; ring_nf
    calc p ^ 2 * x ^ 2 - p * x ^ 2 * p = p * (p * x ^ 2 - x ^ 2 * p) := by noncomm_ring
      _ = (-2 * Complex.I) • (p * x) := by rw [hc]; simp
  have hdiff :
      2 • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) - (x * p + p * x) ^ 2 = (-3 : ℂ) • (1 : A) := by
    calc 2 • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) - (x * p + p * x) ^ 2
          = (x ^ 2 * p ^ 2 - x * p * x * p) + (x ^ 2 * p ^ 2 - x * p ^ 2 * x) +
              ((p ^ 2 * x ^ 2 - p * x * p * x) + (p ^ 2 * x ^ 2 - p * x ^ 2 * p)) := by
            rw [two_smul]; noncomm_ring
      _ = (Complex.I • (x * p) + (2 * Complex.I) • (x * p)) +
            ((-Complex.I) • (p * x) + (-2 * Complex.I) • (p * x)) := by rw [h1, h2, h3, h4]
      _ = (3 * Complex.I) • (x * p - p * x) := by
            rw [← add_smul, ← add_smul, smul_sub,
              show Complex.I + 2 * Complex.I = 3 * Complex.I by ring,
              show -Complex.I + -2 * Complex.I = -(3 * Complex.I) by ring,
              neg_smul, sub_eq_add_neg]
      _ = (-3 : ℂ) • (1 : A) := by
            rw [hxp, smul_smul, mul_assoc, Complex.I_mul_I]; ring_nf
  calc (x * p + p * x) ^ 2
      = 2 • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) - (-3 : ℂ) • (1 : A) := by rw [← hdiff]; abel
    _ = 2 • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) + (3 : ℂ) • (1 : A) := by
        rw [sub_eq_add_neg, ← neg_smul, neg_neg]

private theorem algH1_plus_three_quarters {a : ℝ} {x p : A}
    (hxp : x * p - p * x = Complex.I • (1 : A)) :
    algH1 a x p + (3 / 4 : ℂ) • (1 : A) =
      ((1 / 2 : ℂ) • (x * p + p * x)) ^ 2 + ((a : ℂ) ^ 2) • (x ^ 2 + p ^ 2) +
        ((a : ℂ) ^ 4) • (1 : A) := by
  have hQ2 :
      ((1 / 2 : ℂ) • (x * p + p * x)) ^ 2 =
        (1 / 2 : ℂ) • (x ^ 2 * p ^ 2 + p ^ 2 * x ^ 2) + (3 / 4 : ℂ) • (1 : A) := by
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq (x * p + p * x), xp_add_px_sq hxp,
      smul_add, two_smul, smul_add, ← two_smul ℂ, smul_smul, smul_smul]
    norm_num
  rw [algH1_expand, hQ2]; abel

end CommutationAndRescaling

section AbstractStarFactorizations

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Factorized Form I Hamiltonian `H'₁ = (1/2) (A A^* + A^* A)`
(`article2-v5.tex:380`, Eq. `H-4`). -/
def algH1Prime (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • (algA a x p * star (algA a x p) + star (algA a x p) * algA a x p)

/-- Definitional formula for `algH1Prime`. -/
theorem algH1Prime_def (a : ℝ) (x p : A) :
    algH1Prime a x p =
      (1 / 2 : ℂ) • (algA a x p * star (algA a x p) + star (algA a x p) * algA a x p) := by rfl

/-- Compiled second factorized Form I Hamiltonian `H''₁ = (1/2) (B B^* + B^* B)`
(`article2-v5.tex:390`, Eq. `H-5`, `H''_1` notation typo fixed in v2). -/
def algH1DoublePrime (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • (algB a x p * star (algB a x p) + star (algB a x p) * algB a x p)

/-- Definitional formula for `algH1DoublePrime`. -/
theorem algH1DoublePrime_def (a : ℝ) (x p : A) :
    algH1DoublePrime a x p =
      (1 / 2 : ℂ) • (algB a x p * star (algB a x p) + star (algB a x p) * algB a x p) := by rfl

/-- Repaired second factorized Form I Hamiltonian
`H''₁,corr = (1/2) (B_corr B_corr^* + B_corr^* B_corr)`. -/
def algH1DoublePrimeCorr (a : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) •
    (algBCorr a x p * star (algBCorr a x p) + star (algBCorr a x p) * algBCorr a x p)

/-- Definitional formula for `algH1DoublePrimeCorr`. -/
theorem algH1DoublePrimeCorr_def (a : ℝ) (x p : A) :
    algH1DoublePrimeCorr a x p =
      (1 / 2 : ℂ) •
        (algBCorr a x p * star (algBCorr a x p) + star (algBCorr a x p) * algBCorr a x p) := by
  rfl

variable [StarModule ℂ A]

private theorem symm_star_quad (s : ℂ) (hs : star s = s) (t : ℝ) (ε : ℂ) (hεs : star ε = ε)
    (hε : ε * ε = 1) {x p : A} (hx : IsSelfAdjoint x) (hp : IsSelfAdjoint p)
    (hxp : x * p - p * x = Complex.I • (1 : A)) :
    let Q := (1 / 2 : ℂ) • (x * p + p * x)
    let C := Q + (Complex.I * (t : ℂ)) • (x + ε • p) + s • (1 : A)
    (1 / 2 : ℂ) • (C * star C + star C * C) =
      algH1 t x p + (3 / 4 : ℂ) • (1 : A) +
        ((s ^ 2 - (t : ℂ) ^ 4) • (1 : A) + (2 * s + 2 * (t : ℂ) ^ 2 * ε) • Q) := by
  intro Q C
  set U : A := Q + s • (1 : A)
  set V : A := (Complex.I * (t : ℂ)) • (x + ε • p)
  have hQstar : star Q = Q := by
    dsimp [Q]; simp [star_smul, star_add, hx.star_eq, hp.star_eq, add_comm]
  have hUstar : star U = U := by
    dsimp [U]; simp [star_add, star_smul, hQstar, hs]
  have hVstar : star V = -V := by
    dsimp [V]
    simp [star_smul, star_add, hx.star_eq, hp.star_eq, hεs, neg_smul, add_comm]
  have hC : C = U + V := by dsimp [C, U, V]; abel
  have hhalf : (1 / 2 : ℂ) • ((U + V) * star (U + V) + star (U + V) * (U + V)) = U ^ 2 - V ^ 2 := by
    rw [star_add, hUstar, hVstar]
    have hc : (U + V) * (U + -V) + (U + -V) * (U + V) = (2 : ℂ) • (U ^ 2 - V ^ 2) := by
      rw [two_smul]; noncomm_ring
    rw [hc, smul_smul]; norm_num
  have hU2 : U ^ 2 = Q ^ 2 + (2 * s) • Q + (s ^ 2) • (1 : A) := by
    dsimp [U]; rw [sq, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [smul_smul s s (1 : A), ← pow_two s, ← sq Q, two_mul s, add_smul]
    abel
  have hV2 : V ^ 2 = -(((t : ℂ) ^ 2) • (x ^ 2 + p ^ 2)) - (2 * (t : ℂ) ^ 2 * ε) • Q := by
    have hi2 : (Complex.I * (t : ℂ)) * (Complex.I * (t : ℂ)) = -((t : ℂ) ^ 2) := by
      rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
    have hxp2 : (x + ε • p) ^ 2 = x ^ 2 + p ^ 2 + (2 * ε) • Q := by
      dsimp [Q]
      rw [sq, add_mul, mul_add, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [smul_smul ε ε (p * p), hε, one_smul, ← sq x, ← sq p, ← add_assoc, add_assoc (x ^ 2),
        ← smul_add, smul_smul (2 * ε) (1 / 2 : ℂ),
        show 2 * ε * (1 / 2 : ℂ) = ε by ring]
      abel
    dsimp [V]
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, hi2, ← sq, hxp2, neg_smul, smul_add,
      smul_smul, neg_add, sub_eq_add_neg, show (t : ℂ) ^ 2 * (2 * ε) = 2 * (t : ℂ) ^ 2 * ε by ring]
  rw [hC, hhalf, hU2, hV2, algH1_plus_three_quarters hxp]
  have hs4 : (s ^ 2) • (1 : A) - ((t : ℂ) ^ 4) • (1 : A) = (s ^ 2 - (t : ℂ) ^ 4) • (1 : A) :=
    (sub_smul _ _ (1 : A)).symm
  have hQsum : (2 * s) • Q + (2 * (t : ℂ) ^ 2 * ε) • Q = (2 * s + 2 * (t : ℂ) ^ 2 * ε) • Q :=
    (add_smul _ _ Q).symm
  rw [← hs4, ← hQsum]; abel

/-- Identity `H'₁ = H₁ + 3/4` (`article2-v5.tex:402`, Eq. `H1-H4,5`) in any complex star-algebra
with self-adjoint `x`, `p` and `[x, p] = i • 1`. -/
theorem algH1Prime_eq (a : ℝ) {x p : A} (hx : IsSelfAdjoint x) (hp : IsSelfAdjoint p)
    (hxp : x * p - p * x = Complex.I • (1 : A)) :
    algH1Prime a x p = algH1 a x p + (3 / 4 : ℂ) • (1 : A) := by
  have h := symm_star_quad (-((a : ℂ) ^ 2)) (by simp) a (1 : ℂ) (by simp) (mul_one 1) hx hp hxp
  have hA : algA a x p =
      (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x + (1 : ℂ) • p) +
        (-((a : ℂ) ^ 2)) • (1 : A) := by
    rw [algA_def, one_smul, neg_smul, sub_eq_add_neg]
  rw [algH1Prime_def, hA, h, show (-((a : ℂ) ^ 2)) ^ 2 - (a : ℂ) ^ 4 = 0 by ring,
    show 2 * (-((a : ℂ) ^ 2)) + 2 * (a : ℂ) ^ 2 * (1 : ℂ) = 0 by ring,
    zero_smul, zero_smul, add_zero, add_zero]

/-- Repaired identity `H''₁,corr = H₁ + 3/4` for `B_corr = (1/2)(xp + px) + i a (x - p) + a^2`
in any complex star-algebra with self-adjoint `x`, `p` and `[x, p] = i • 1`. -/
theorem algH1DoublePrimeCorr_eq (a : ℝ) {x p : A} (hx : IsSelfAdjoint x) (hp : IsSelfAdjoint p)
    (hxp : x * p - p * x = Complex.I • (1 : A)) :
    algH1DoublePrimeCorr a x p = algH1 a x p + (3 / 4 : ℂ) • (1 : A) := by
  have h := symm_star_quad ((a : ℂ) ^ 2) (by simp) a (-1 : ℂ) (by simp) (by ring) hx hp hxp
  have hBc : algBCorr a x p =
      (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x + (-1 : ℂ) • p) +
        ((a : ℂ) ^ 2) • (1 : A) := by
    rw [algBCorr_def, neg_one_smul, ← sub_eq_add_neg]
  rw [algH1DoublePrimeCorr_def, hBc, h, show ((a : ℂ) ^ 2) ^ 2 - (a : ℂ) ^ 4 = 0 by ring,
    show 2 * (a : ℂ) ^ 2 + 2 * (a : ℂ) ^ 2 * (-1 : ℂ) = 0 by ring,
    zero_smul, zero_smul, add_zero, add_zero]

/-- Exact discrepancy formula for compiled `algB` (`article2-v5.tex:390, 396, 402`, Eqs. `H-5`,
`B`, `H1-H4,5`):
`algH1DoublePrime a x p - (algH1 a x p + 3/4 • 1) = -2 a^2 • (x p + p x)`. -/
theorem algH1DoublePrime_sub_eq (a : ℝ) {x p : A} (hx : IsSelfAdjoint x) (hp : IsSelfAdjoint p)
    (hxp : x * p - p * x = Complex.I • (1 : A)) :
    algH1DoublePrime a x p - (algH1 a x p + (3 / 4 : ℂ) • (1 : A)) =
      (-2 * (a : ℂ) ^ 2) • (x * p + p * x) := by
  have h := symm_star_quad (-((a : ℂ) ^ 2)) (by simp) a (-1 : ℂ) (by simp) (by ring) hx hp hxp
  have hB : algB a x p =
      (1 / 2 : ℂ) • (x * p + p * x) + (Complex.I * (a : ℂ)) • (x + (-1 : ℂ) • p) +
        (-((a : ℂ) ^ 2)) • (1 : A) := by
    rw [algB_def, neg_one_smul, ← sub_eq_add_neg, neg_smul, sub_eq_add_neg]
  rw [algH1DoublePrime_def, hB, h]
  have hs0 : (-((a : ℂ) ^ 2)) ^ 2 - (a : ℂ) ^ 4 = 0 := by ring
  have hq : (2 * (-((a : ℂ) ^ 2)) + 2 * (a : ℂ) ^ 2 * (-1 : ℂ)) •
      ((1 / 2 : ℂ) • (x * p + p * x)) = (-2 * (a : ℂ) ^ 2) • (x * p + p * x) := by
    rw [smul_smul]; congr 1; ring
  rw [hs0, zero_smul, zero_add, add_sub_cancel_left, hq]

end AbstractStarFactorizations

section SchwartzRepresentation

open MeasureTheory

/-- Formal $L^2(\mathbb{R}, \mathbb{C})$ inner product on Schwartz space `𝓢(ℝ, ℂ)`. -/
def l2Inner (φ ψ : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ x : ℝ, star (φ x) * ψ x

/-- Definitional formula for `l2Inner`. -/
theorem l2Inner_def (φ ψ : 𝓢(ℝ, ℂ)) : l2Inner φ ψ = ∫ x : ℝ, star (φ x) * ψ x := by rfl

private def schwartzConj (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  φ.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp]
private theorem schwartzConj_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : schwartzConj φ x = star (φ x) := rfl

private theorem deriv_schwartzConj (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (schwartzConj φ) x = star (deriv φ x) := by
  have h : HasDerivAt (fun y : ℝ ↦ Complex.conjCLE (φ y)) (Complex.conjCLE (deriv φ x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (φ.hasDerivAt x)
  rw [show (schwartzConj φ : ℝ → ℂ) = fun y ↦ Complex.conjCLE (φ y) from rfl, h.deriv]
  rfl

/-- Integrability of `star (φ x) * ψ x` for Schwartz functions `φ, ψ : 𝓢(ℝ, ℂ)`. -/
theorem l2Inner_integrable (φ ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ star (φ x) * ψ x) := by
  have h := (SchwartzMap.smulLeftCLM ℂ (schwartzConj φ : ℝ → ℂ) ψ).integrable (μ := volume)
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change (SchwartzMap.smulLeftCLM ℂ (schwartzConj φ : ℝ → ℂ) ψ) x = star (φ x) * ψ x
  rw [SchwartzMap.smulLeftCLM_apply_apply (schwartzConj φ).hasTemperateGrowth]
  rfl

/-- Conjugate symmetry `l2Inner ψ φ = star (l2Inner φ ψ)`. -/
theorem l2Inner_conj_symm (φ ψ : 𝓢(ℝ, ℂ)) : l2Inner ψ φ = star (l2Inner φ ψ) := by
  rw [l2Inner_def, l2Inner_def]
  simp_rw [Complex.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- Right-additivity of `l2Inner`. -/
theorem l2Inner_add_right (φ ψ₁ ψ₂ : 𝓢(ℝ, ℂ)) :
    l2Inner φ (ψ₁ + ψ₂) = l2Inner φ ψ₁ + l2Inner φ ψ₂ := by
  simp only [l2Inner_def, add_apply, mul_add]
  exact integral_add (l2Inner_integrable φ ψ₁) (l2Inner_integrable φ ψ₂)

/-- Right `ℂ`-linearity of `l2Inner`. -/
theorem l2Inner_smul_right (φ ψ : 𝓢(ℝ, ℂ)) (c : ℂ) :
    l2Inner φ (c • ψ) = c * l2Inner φ ψ := by
  simp only [l2Inner_def, smul_apply, smul_eq_mul,
    show ∀ x : ℝ, star (φ x) * (c * ψ x) = c * (star (φ x) * ψ x) by intro _; ring]
  exact integral_const_mul c _

/-- Nondegeneracy `l2Inner φ φ = 0 ↔ φ = 0` on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_self_eq_zero_iff (φ : 𝓢(ℝ, ℂ)) : l2Inner φ φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [l2Inner_def]⟩
  have hpt : ∀ x : ℝ, star (φ x) * φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hint : Integrable (fun x : ℝ ↦ ‖φ x‖ ^ 2) := by
    refine (l2Inner_integrable φ φ).re.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (star (φ x) * φ x).re = ‖φ x‖ ^ 2
    rw [hpt x, Complex.ofReal_re]
  have h0 : ∫ x : ℝ, ‖φ x‖ ^ 2 = 0 := by
    have hEq : l2Inner φ φ = ((∫ x : ℝ, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [l2Inner_def]
      simp_rw [hpt]
      exact integral_ofReal
    rw [hEq, Complex.ofReal_eq_zero] at h
    exact h
  have hae : (fun x : ℝ ↦ ‖φ x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp h0
  have hfun : (fun x : ℝ ↦ ‖φ x‖ ^ 2) = 0 :=
    ((φ.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const).mp hae
  ext x
  simpa using congrFun hfun x

private theorem hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

/-- Position multiplication operator `(xOp f)(x) = x * f(x)` on `𝓢(ℝ, ℂ)`. -/
def xOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- Definitional formula for `xOp`. -/
theorem xOp_def : xOp = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := by rfl

/-- Pointwise evaluation of `xOp`. -/
@[simp]
theorem xOp_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : xOp φ x = (x : ℂ) * φ x := by
  rw [xOp_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal]
  rfl

/-- Momentum differential operator `(pOp f)(x) = -i f'(x)` on `𝓢(ℝ, ℂ)`. -/
def pOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

/-- Definitional formula for `pOp`. -/
theorem pOp_def : pOp = (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ := by rfl

/-- Pointwise evaluation of `pOp`. -/
@[simp]
theorem pOp_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : pOp φ x = -Complex.I * deriv φ x := by
  rw [pOp_def]; rfl

/-- Canonical Heisenberg commutation relation `[xOp, pOp] = i • 1` on `𝓢(ℝ, ℂ)`. -/
theorem xOp_pOp_commutator :
    xOp * pOp - pOp * xOp = Complex.I • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) := by
  ext φ x
  have hdx : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * φ y) ((1 : ℂ) * φ x + (x : ℂ) * deriv φ x) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).mul (φ.hasDerivAt x)
  have hdrv : deriv (fun y : ℝ ↦ (y : ℂ) * φ y) x = φ x + (x : ℂ) * deriv φ x := by
    simpa using hdx.deriv
  change xOp (pOp φ) x - pOp (xOp φ) x = Complex.I * φ x
  simp only [xOp_apply, pOp_apply]
  rw [show (xOp φ : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * φ y from funext (xOp_apply φ), hdrv]
  ring

/-- `xOp` and `i • pOp = d/dx` form a Weyl pair in `𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)`. -/
theorem isWeylPair_xOp_deriv :
    IsWeylPair (fun _ : Unit ↦ xOp) (fun _ : Unit ↦ Complex.I • pOp) :=
  commutator_one_iff_isWeylPair.mp xOp_pOp_commutator

/-- Canonical `ℂ`-algebra representation `WeylAlgebra ℂ Unit →ₐ[ℂ] (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))`
constructed via `WeylAlgebra.lift ℂ`, sending `X () ↦ xOp` and `D () ↦ i • pOp = d/dx`. -/
def schwartzWeylRep : WeylAlgebra ℂ Unit →ₐ[ℂ] (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :=
  WeylAlgebra.lift ℂ ⟨(fun _ ↦ xOp, fun _ ↦ Complex.I • pOp), isWeylPair_xOp_deriv⟩

/-- Definitional formula for `schwartzWeylRep`. -/
theorem schwartzWeylRep_def :
    schwartzWeylRep =
      WeylAlgebra.lift ℂ ⟨(fun _ ↦ xOp, fun _ ↦ Complex.I • pOp), isWeylPair_xOp_deriv⟩ := by
  rfl

/-- Evaluation of `schwartzWeylRep` on `WeylAlgebra.X ℂ ()`. -/
@[simp]
theorem schwartzWeylRep_X : schwartzWeylRep (WeylAlgebra.X ℂ ()) = xOp := by
  rw [schwartzWeylRep_def, WeylAlgebra.lift_X]

/-- Evaluation of `schwartzWeylRep` on `WeylAlgebra.D ℂ ()`. -/
@[simp]
theorem schwartzWeylRep_D : schwartzWeylRep (WeylAlgebra.D ℂ ()) = Complex.I • pOp := by
  rw [schwartzWeylRep_def, WeylAlgebra.lift_D]

/-- Algebra of continuous endomorphisms of `𝓢(ℝ, ℂ)` admitting a continuous formal `L²(ℝ)`
adjoint on `𝓢(ℝ, ℂ)`. -/
structure SchwartzAdjointOp where
  /-- Underlying continuous linear map on `𝓢(ℝ, ℂ)`. -/
  op : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)
  /-- Formal `L²(ℝ)` adjoint operator on `𝓢(ℝ, ℂ)`. -/
  adj : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)
  /-- Adjointness relation `⟪φ, op ψ⟫ = ⟪adj φ, ψ⟫` on `𝓢(ℝ, ℂ)`. -/
  adjoint_eq : ∀ φ ψ : 𝓢(ℝ, ℂ), l2Inner φ (op ψ) = l2Inner (adj φ) ψ

/-- Extensionality for `SchwartzAdjointOp`: equality of `.op` determines `.adj`. -/
@[ext]
theorem SchwartzAdjointOp.ext {T S : SchwartzAdjointOp} (h : T.op = S.op) : T = S := by
  have hadj : T.adj = S.adj := by
    ext φ x
    have h0 : l2Inner (T.adj φ - S.adj φ) (T.adj φ - S.adj φ) = 0 := by
      set u := T.adj φ - S.adj φ
      have h1 : l2Inner (T.adj φ) u = l2Inner (S.adj φ) u := by
        rw [← T.adjoint_eq, ← S.adjoint_eq, h]
      rw [l2Inner_def]
      have hsub :
          (fun y : ℝ ↦ star (u y) * u y) =
            fun y ↦ star (T.adj φ y) * u y - star (S.adj φ y) * u y := by
        ext y; simp [u, sub_mul]
      rw [hsub, integral_sub (l2Inner_integrable _ _) (l2Inner_integrable _ _)]
      change l2Inner (T.adj φ) u - l2Inner (S.adj φ) u = 0
      rw [h1, sub_self]
    have hφ := sub_eq_zero.mp ((l2Inner_self_eq_zero_iff _).mp h0)
    exact congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f x) hφ
  cases T; cases S; simp only [SchwartzAdjointOp.mk.injEq]; exact ⟨h, hadj⟩

instance : Zero SchwartzAdjointOp :=
  ⟨⟨0, 0, fun _ _ ↦ by simp [l2Inner_def]⟩⟩

instance : One SchwartzAdjointOp :=
  ⟨⟨1, 1, fun _ _ ↦ rfl⟩⟩

instance : Add SchwartzAdjointOp where
  add T S := ⟨T.op + S.op, T.adj + S.adj, fun φ ψ ↦ by
    simp only [l2Inner_def, add_apply, mul_add, add_mul, star_add]
    rw [integral_add (l2Inner_integrable _ _) (l2Inner_integrable _ _),
      integral_add (l2Inner_integrable _ _) (l2Inner_integrable _ _)]
    exact congrArg₂ (· + ·) (T.adjoint_eq φ ψ) (S.adjoint_eq φ ψ)⟩

instance : Neg SchwartzAdjointOp where
  neg T := ⟨-T.op, -T.adj, fun φ ψ ↦ by
    simp only [l2Inner_def, neg_apply, mul_neg, neg_mul, star_neg, integral_neg]
    exact congrArg Neg.neg (T.adjoint_eq φ ψ)⟩

instance : Sub SchwartzAdjointOp where
  sub T S := ⟨T.op - S.op, T.adj - S.adj, fun φ ψ ↦ by
    simp only [l2Inner_def, sub_apply, mul_sub, sub_mul, star_sub]
    rw [integral_sub (l2Inner_integrable _ _) (l2Inner_integrable _ _),
      integral_sub (l2Inner_integrable _ _) (l2Inner_integrable _ _)]
    exact congrArg₂ (· - ·) (T.adjoint_eq φ ψ) (S.adjoint_eq φ ψ)⟩

instance : Mul SchwartzAdjointOp where
  mul T S := ⟨T.op * S.op, S.adj * T.adj, fun φ ψ ↦ by
    change l2Inner φ (T.op (S.op ψ)) = l2Inner (S.adj (T.adj φ)) ψ
    rw [T.adjoint_eq, S.adjoint_eq]⟩

instance : Ring SchwartzAdjointOp where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_mul a := SchwartzAdjointOp.ext (zero_mul a.op)
  mul_zero a := SchwartzAdjointOp.ext (mul_zero a.op)
  one_mul a := SchwartzAdjointOp.ext (one_mul a.op)
  mul_one a := SchwartzAdjointOp.ext (mul_one a.op)
  add_assoc a b c := SchwartzAdjointOp.ext (add_assoc a.op b.op c.op)
  zero_add a := SchwartzAdjointOp.ext (zero_add a.op)
  add_zero a := SchwartzAdjointOp.ext (add_zero a.op)
  add_comm a b := SchwartzAdjointOp.ext (add_comm a.op b.op)
  neg_add_cancel a := SchwartzAdjointOp.ext (neg_add_cancel a.op)
  sub_eq_add_neg a b := SchwartzAdjointOp.ext (sub_eq_add_neg a.op b.op)
  left_distrib a b c := SchwartzAdjointOp.ext (left_distrib a.op b.op c.op)
  right_distrib a b c := SchwartzAdjointOp.ext (right_distrib a.op b.op c.op)
  mul_assoc a b c := SchwartzAdjointOp.ext (mul_assoc a.op b.op c.op)

instance : StarRing SchwartzAdjointOp where
  star T := ⟨T.adj, T.op, fun φ ψ ↦ by
    rw [l2Inner_conj_symm (T.adj ψ) φ, ← T.adjoint_eq ψ φ, ← l2Inner_conj_symm]⟩
  star_involutive _ := SchwartzAdjointOp.ext rfl
  star_add _ _ := SchwartzAdjointOp.ext rfl
  star_mul _ _ := SchwartzAdjointOp.ext rfl

instance : SMul ℂ SchwartzAdjointOp where
  smul c T := ⟨c • T.op, star c • T.adj, fun φ ψ ↦ by
    simp only [l2Inner_def, smul_apply, smul_eq_mul, star_mul']
    have hl : (fun x : ℝ ↦ star (φ x) * (c * T.op ψ x)) = fun x ↦ c * (star (φ x) * T.op ψ x) :=
      funext fun _ ↦ by ring
    have hr : (fun x : ℝ ↦ (star (star c) * star (T.adj φ x)) * ψ x) =
        fun x ↦ c * (star (T.adj φ x) * ψ x) := funext fun _ ↦ by simp; ring
    rw [hl, hr, integral_const_mul, integral_const_mul]
    exact congrArg (c * ·) (T.adjoint_eq φ ψ)⟩

namespace SchwartzAdjointOp

/-- Underlying operator of `0 : SchwartzAdjointOp`. -/
@[simp] theorem op_zero : (0 : SchwartzAdjointOp).op = 0 := rfl
/-- Underlying operator of `1 : SchwartzAdjointOp`. -/
@[simp] theorem op_one : (1 : SchwartzAdjointOp).op = 1 := rfl
/-- Underlying operator of `T + S : SchwartzAdjointOp`. -/
@[simp] theorem op_add (T S : SchwartzAdjointOp) : (T + S).op = T.op + S.op := rfl
/-- Underlying operator of `T - S : SchwartzAdjointOp`. -/
@[simp] theorem op_sub (T S : SchwartzAdjointOp) : (T - S).op = T.op - S.op := rfl
/-- Underlying operator of `T * S : SchwartzAdjointOp`. -/
@[simp] theorem op_mul (T S : SchwartzAdjointOp) : (T * S).op = T.op * S.op := rfl
/-- Underlying operator of `c • T : SchwartzAdjointOp`. -/
@[simp] theorem op_smul (c : ℂ) (T : SchwartzAdjointOp) : (c • T).op = c • T.op := rfl
/-- Underlying operator of `T ^ n : SchwartzAdjointOp`. -/
@[simp] theorem op_pow (T : SchwartzAdjointOp) (n : ℕ) : (T ^ n).op = T.op ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, op_mul, ih]
/-- Underlying operator of `star T : SchwartzAdjointOp`. -/
@[simp] theorem op_star (T : SchwartzAdjointOp) : (star T).op = T.adj := rfl
/-- Underlying adjoint of `star T : SchwartzAdjointOp`. -/
@[simp] theorem adj_star (T : SchwartzAdjointOp) : (star T).adj = T.op := rfl
/-- Self-adjointness on `SchwartzAdjointOp` implies `T.adj = T.op`. -/
theorem adj_eq_of_isSelfAdjoint {T : SchwartzAdjointOp} (hT : IsSelfAdjoint T) :
    T.adj = T.op := by
  simpa using congrArg SchwartzAdjointOp.op hT.star_eq

end SchwartzAdjointOp

instance : Algebra ℂ SchwartzAdjointOp where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : SchwartzAdjointOp)
      map_one' := SchwartzAdjointOp.ext (one_smul ℂ _)
      map_mul' := fun c d ↦ SchwartzAdjointOp.ext (by
        simp only [SchwartzAdjointOp.op_mul, SchwartzAdjointOp.op_smul, SchwartzAdjointOp.op_one,
          mul_smul_comm, mul_one, smul_smul, mul_comm])
      map_zero' := SchwartzAdjointOp.ext (zero_smul ℂ _)
      map_add' := fun c d ↦ SchwartzAdjointOp.ext (add_smul c d _) }
  commutes' c T := SchwartzAdjointOp.ext (Algebra.commutes c T.op)
  smul_def' c T := SchwartzAdjointOp.ext (Algebra.smul_def c T.op)

instance : StarModule ℂ SchwartzAdjointOp where
  star_smul _ _ := SchwartzAdjointOp.ext rfl

/-- Self-adjoint real multiplication operator `f ↦ (x ↦ g(x) * f(x))` on `𝓢(ℝ, ℂ)` for
real-valued `g` of temperate growth. -/
def realMulOpStar (g : ℝ → ℝ) (hg : g.HasTemperateGrowth) : SchwartzAdjointOp where
  op := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (g x : ℂ))
  adj := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (g x : ℂ))
  adjoint_eq φ ψ := by
    have hgc : Function.HasTemperateGrowth (fun x : ℝ ↦ (g x : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp hg
    simp only [l2Inner_def, SchwartzMap.smulLeftCLM_apply_apply hgc, smul_eq_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [mul_assoc, mul_left_comm]

/-- `realMulOpStar` is self-adjoint in `SchwartzAdjointOp`. -/
theorem isSelfAdjoint_realMulOpStar (g : ℝ → ℝ) (hg : g.HasTemperateGrowth) :
    IsSelfAdjoint (realMulOpStar g hg) :=
  SchwartzAdjointOp.ext rfl

/-- Position multiplication operator `xOpStar` in `SchwartzAdjointOp`. -/
def xOpStar : SchwartzAdjointOp :=
  realMulOpStar (fun x : ℝ ↦ x) Function.HasTemperateGrowth.id'

/-- `xOpStar` has underlying CLM `xOp`. -/
@[simp]
theorem xOpStar_op : xOpStar.op = xOp := by rfl

/-- `xOpStar` has underlying formal adjoint `xOp`. -/
@[simp]
theorem xOpStar_adj : xOpStar.adj = xOp := by rfl

/-- `xOpStar` is self-adjoint in `SchwartzAdjointOp`. -/
theorem isSelfAdjoint_xOpStar : IsSelfAdjoint xOpStar :=
  isSelfAdjoint_realMulOpStar _ Function.HasTemperateGrowth.id'

/-- Momentum operator `pOpStar` in `SchwartzAdjointOp`, self-adjoint via integration by parts. -/
def pOpStar : SchwartzAdjointOp where
  op := pOp
  adj := pOp
  adjoint_eq φ ψ := by
    have hibp := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (schwartzConj φ) ψ
    have hl : l2Inner φ (pOp ψ) = -Complex.I * ∫ x : ℝ, schwartzConj φ x * deriv ψ x := by
      rw [l2Inner_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
      simp [pOp_apply]; ring
    have hr : l2Inner (pOp φ) ψ = Complex.I * ∫ x : ℝ, deriv (schwartzConj φ) x * ψ x := by
      rw [l2Inner_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
      dsimp only
      rw [deriv_schwartzConj, pOp_apply, star_mul', star_neg, Complex.star_def, Complex.conj_I]
      ring
    rw [hl, hr, hibp, neg_mul_neg]

/-- `pOpStar` has underlying CLM `pOp`. -/
@[simp]
theorem pOpStar_op : pOpStar.op = pOp := by rfl

/-- `pOpStar` has underlying formal adjoint `pOp`. -/
@[simp]
theorem pOpStar_adj : pOpStar.adj = pOp := by rfl

/-- `pOpStar` is self-adjoint in `SchwartzAdjointOp`. -/
theorem isSelfAdjoint_pOpStar : IsSelfAdjoint pOpStar := SchwartzAdjointOp.ext rfl

/-- Canonical commutation `[xOpStar, pOpStar] = i • 1` in `SchwartzAdjointOp`. -/
theorem xOpStar_pOpStar_commutator :
    xOpStar * pOpStar - pOpStar * xOpStar = Complex.I • (1 : SchwartzAdjointOp) := by
  ext1
  simpa [SchwartzAdjointOp.op_sub, SchwartzAdjointOp.op_mul, SchwartzAdjointOp.op_smul,
    SchwartzAdjointOp.op_one] using xOp_pOp_commutator

/-- Star-algebra representation `WeylAlgebra ℂ Unit →ₐ[ℂ] SchwartzAdjointOp`. -/
def schwartzStarWeylRep : WeylAlgebra ℂ Unit →ₐ[ℂ] SchwartzAdjointOp :=
  WeylAlgebra.lift ℂ
    ⟨(fun _ ↦ xOpStar, fun _ ↦ Complex.I • pOpStar),
      commutator_one_iff_isWeylPair.mp xOpStar_pOpStar_commutator⟩

/-- Definitional formula for `schwartzStarWeylRep`. -/
theorem schwartzStarWeylRep_def :
    schwartzStarWeylRep =
      WeylAlgebra.lift ℂ
        ⟨(fun _ ↦ xOpStar, fun _ ↦ Complex.I • pOpStar),
          commutator_one_iff_isWeylPair.mp xOpStar_pOpStar_commutator⟩ := by
  rfl

/-- Evaluation of `schwartzStarWeylRep` on `WeylAlgebra.X ℂ ()`. -/
@[simp]
theorem schwartzStarWeylRep_X : schwartzStarWeylRep (WeylAlgebra.X ℂ ()) = xOpStar := by
  rw [schwartzStarWeylRep_def, WeylAlgebra.lift_X]

/-- Evaluation of `schwartzStarWeylRep` on `WeylAlgebra.D ℂ ()`. -/
@[simp]
theorem schwartzStarWeylRep_D :
    schwartzStarWeylRep (WeylAlgebra.D ℂ ()) = Complex.I • pOpStar := by
  rw [schwartzStarWeylRep_def, WeylAlgebra.lift_D]

private theorem xp_add_px_gaussian_half_zero :
    ((xOpStar * pOpStar + pOpStar * xOpStar).op
      (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re))) 0 = -Complex.I := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
  have hg0 : g 0 = 1 := by simp [g, SchwartzMap.gaussian_apply]
  have hdx : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * g y) ((1 : ℂ) * g 0 + (0 : ℂ) * deriv g 0) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul (g.hasDerivAt 0)
  have hdrv : deriv (fun y : ℝ ↦ (y : ℂ) * g y) 0 = 1 := by simpa [hg0] using hdx.deriv
  change xOp (pOp g) 0 + pOp (xOp g) 0 = -Complex.I
  simp only [xOp_apply, pOp_apply, Complex.ofReal_zero, zero_mul, zero_add]
  rw [show (xOp g : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * g y from funext (xOp_apply g), hdrv, mul_one]

private theorem deriv_gaussian_one_zero :
    deriv (deriv (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re) : 𝓢(ℝ, ℂ))) 0 =
      -2 := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  have hgfun : (g : ℝ → ℂ) = fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2) := by
    ext y
    simp only [g, SchwartzMap.gaussian_apply, Real.norm_eq_abs, one_mul, ← Complex.ofReal_pow,
      sq_abs, neg_mul]
  have hd1 : ∀ y : ℝ, deriv g y = -2 * (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2) := fun y ↦ by
    have hy : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) ^ 2) (-2 * (y : ℂ)) y := by
      simpa [mul_comm] using (((hasDerivAt_id y).ofReal_comp).fun_pow 2).fun_neg
    rw [show deriv g y = deriv (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2)) y by simp [hgfun]]
    simpa [mul_comm] using hy.cexp.deriv
  have hd2 :
      HasDerivAt (fun t : ℝ ↦ -2 * (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2))
        (-2 * Complex.exp (-(0 : ℂ) ^ 2) + 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (t : ℂ)) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-2 : ℂ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2)) 0 0 := by
      have hy : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) ^ 2) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).fun_pow 2).fun_neg
      simpa using hy.cexp
    simpa using h1.fun_mul h2
  rw [show deriv g = fun t : ℝ ↦ -2 * (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2) from funext hd1]
  simpa using hd2.deriv

/-- Erratum counterexample (`article2-v5.tex:364`): in `WeylAlgebra ℂ Unit`, the compiled rescaling
`a_old = ħ * a` fails `H₁(√ħ X, √ħ (-i D); ħ a) = ħ^2 H₁(X, -i D; a)` for `ħ > 0, ħ ≠ 1`,
`a ≠ 0`. -/
theorem compiled_rescaling_ne_weylAlgebra {a ħ : ℝ} (hħ : 0 < ħ) (hħ1 : ħ ≠ 1) (ha : a ≠ 0) :
    algH1 (ħ * a) ((Real.sqrt ħ : ℂ) • WeylAlgebra.X ℂ ())
        ((Real.sqrt ħ : ℂ) • ((-Complex.I) • WeylAlgebra.D ℂ ())) ≠
      ((ħ : ℂ) ^ 2) • algH1 a (WeylAlgebra.X ℂ ()) ((-Complex.I) • WeylAlgebra.D ℂ ()) := by
  intro heq
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  have hrep := congrArg (fun w ↦ schwartzWeylRep w g 0) heq
  have hp : schwartzWeylRep ((-Complex.I) • WeylAlgebra.D ℂ ()) = pOp := by
    rw [map_smul, schwartzWeylRep_D, smul_smul, show (-Complex.I) * Complex.I = 1 by
      rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul]
  have halg : ∀ (b : ℝ) (x p : WeylAlgebra ℂ Unit),
      schwartzWeylRep (algH1 b x p) = algH1 b (schwartzWeylRep x) (schwartzWeylRep p) := by
    intro b x p; simp only [algH1_def, map_smul, map_add, map_mul, map_pow, map_one]
  simp only [halg, map_smul, schwartzWeylRep_X, hp] at hrep
  have hres := algH1_rescaling (a := Real.sqrt ħ * a) hħ xOp pOp
  rw [show Real.sqrt ħ * (Real.sqrt ħ * a) = ħ * a by
    rw [← mul_assoc, Real.mul_self_sqrt hħ.le]] at hres
  rw [hres] at hrep
  have h0 : (ħ : ℂ) ^ 2 * ((algH1 (Real.sqrt ħ * a) xOp pOp - algH1 a xOp pOp) g 0) = 0 := by
    simpa [sub_apply, smul_apply, smul_eq_mul, mul_sub] using sub_eq_zero.mpr hrep
  have ha2 : ((Real.sqrt ħ * a : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 = ((ħ - 1 : ℝ) : ℂ) * (a : ℂ) ^ 2 := by
    exact_mod_cast (by rw [mul_pow, Real.sq_sqrt hħ.le]; ring :
      (Real.sqrt ħ * a) ^ 2 - a ^ 2 = (ħ - 1) * a ^ 2)
  have ha4 : ((Real.sqrt ħ * a : ℝ) : ℂ) ^ 4 - (a : ℂ) ^ 4 =
      ((ħ - 1 : ℝ) : ℂ) * (a : ℂ) ^ 2 * (((ħ + 1) * a ^ 2 : ℝ) : ℂ) := by
    have h4 : Real.sqrt ħ ^ 4 = ħ ^ 2 := by
      calc Real.sqrt ħ ^ 4 = (Real.sqrt ħ ^ 2) ^ 2 := by ring
        _ = ħ ^ 2 := by rw [Real.sq_sqrt hħ.le]
    exact_mod_cast (by rw [mul_pow, h4]; ring :
      (Real.sqrt ħ * a) ^ 4 - a ^ 4 = (ħ - 1) * a ^ 2 * ((ħ + 1) * a ^ 2))
  have hpg : pOp (pOp g) 0 = 2 := by
    simp only [pOp_apply]
    have hdrv : deriv (fun y : ℝ ↦ -Complex.I * deriv g y) 0 = -Complex.I * deriv (deriv g) 0 := by
      simp
    change -Complex.I * deriv (fun y : ℝ ↦ -Complex.I * deriv g y) 0 = 2
    rw [hdrv, deriv_gaussian_one_zero,
      show -Complex.I * (-Complex.I * -2) = -2 * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; ring
  have hxg : xOp (xOp g) 0 = 0 := by simp
  have hg0 : g 0 = 1 := by simp [g, SchwartzMap.gaussian_apply]
  have hval : ((algH1 (Real.sqrt ħ * a) xOp pOp - algH1 a xOp pOp) g) 0 =
      ((ħ - 1 : ℝ) : ℂ) * (a : ℂ) ^ 2 * (2 + (((ħ + 1) * a ^ 2 : ℝ) : ℂ)) := by
    have hdiff : algH1 (Real.sqrt ħ * a) xOp pOp - algH1 a xOp pOp =
        (((ħ - 1 : ℝ) : ℂ) * (a : ℂ) ^ 2) • (xOp ^ 2 + pOp ^ 2) +
          (((ħ - 1 : ℝ) : ℂ) * (a : ℂ) ^ 2 * (((ħ + 1) * a ^ 2 : ℝ) : ℂ)) •
            (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) := by
      rw [← ha4, ← ha2]
      simp only [algH1_expand, sub_smul]; abel
    rw [hdiff]
    simp [pow_two, hxg, hpg, hg0]; ring
  rw [hval] at h0
  have hnz1 : (ħ : ℂ) ^ 2 * (((ħ - 1 : ℝ) : ℂ) * (a : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hħ.ne'))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hħ1))
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha)))
  have hnz2 : (2 : ℂ) + (((ħ + 1) * a ^ 2 : ℝ) : ℂ) ≠ 0 := fun hc ↦ by
    have hre := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.re_ofNat, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [show 0 < (2 : ℝ) + (ħ + 1) * a ^ 2 by positivity]
  exact mul_ne_zero hnz1 hnz2 (by linear_combination h0)

/-- Erratum counterexample (`article2-v5.tex:396`, Eq. `B`): on `𝓢(ℝ, ℂ)` (`SchwartzAdjointOp`),
the compiled `B = (1/2)(xp + px) + i a (x - p) - a^2` fails `(1/2)(B B^* + B^* B) = H₁ + 3/4`
for every `a ≠ 0`. -/
theorem algH1DoublePrime_schwartz_ne {a : ℝ} (ha : a ≠ 0) :
    algH1DoublePrime a xOpStar pOpStar ≠
      algH1 a xOpStar pOpStar + (3 / 4 : ℂ) • (1 : SchwartzAdjointOp) := by
  intro heq
  have hsub := algH1DoublePrime_sub_eq a isSelfAdjoint_xOpStar isSelfAdjoint_pOpStar
    xOpStar_pOpStar_commutator
  rw [heq, sub_self] at hsub
  have h0 := congrArg (fun T : SchwartzAdjointOp ↦
    T.op (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)) 0) hsub.symm
  simp only [SchwartzAdjointOp.op_smul, SchwartzAdjointOp.op_zero, smul_apply, zero_apply,
    smul_eq_mul, xp_add_px_gaussian_half_zero] at h0
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha)))
    (neg_ne_zero.mpr Complex.I_ne_zero) h0

/-- Explicit Gaussian `exp(-x^2/2)` witness at `a = 1` for the compiled `B` erratum
(`article2-v5.tex:396`, Eq. `B`). -/
theorem algH1DoublePrime_gaussian_ne :
    (algH1DoublePrime 1 xOpStar pOpStar).op
        (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)) ≠
      (algH1 1 xOpStar pOpStar + (3 / 4 : ℂ) • (1 : SchwartzAdjointOp)).op
        (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)) := by
  intro heq
  have hsub := algH1DoublePrime_sub_eq 1 isSelfAdjoint_xOpStar isSelfAdjoint_pOpStar
    xOpStar_pOpStar_commutator
  have h0 : ((algH1DoublePrime 1 xOpStar pOpStar -
      (algH1 1 xOpStar pOpStar + (3 / 4 : ℂ) • (1 : SchwartzAdjointOp))).op
        (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re))) 0 = 0 := by
    simp only [SchwartzAdjointOp.op_sub, sub_apply, heq, sub_self, zero_apply]
  rw [hsub, SchwartzAdjointOp.op_smul] at h0
  change (-2 * ((1 : ℝ) : ℂ) ^ 2) *
      ((xOpStar * pOpStar + pOpStar * xOpStar).op
        (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)) 0) = 0 at h0
  rw [xp_add_px_gaussian_half_zero] at h0
  exact (by simp [Complex.I_ne_zero] : (-2 * ((1 : ℝ) : ℂ) ^ 2) * (-Complex.I) ≠ 0) h0

end SchwartzRepresentation

end

end Papers.arxiv_2308_11648
