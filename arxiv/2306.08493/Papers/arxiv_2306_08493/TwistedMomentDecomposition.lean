module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08493.MainTermLemma
public import Papers.arxiv_2306_08493.OffDiagBounds
public import Papers.arxiv_2306_08493.TwistedMoments

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Slice Decompositions and Explicit Error Bounds for Twisted Second Moments over $\mathbb{F}_q[T]$

Parity-resolved functional-equation slice decompositions, diagonal coprime monic harmonic sum
reductions, cumulative off-diagonal divisor bounds, and explicit deterministic error bounds under
standard Lean axioms for the two-twist and single-twist central second moments of primitive
Dirichlet $L$-functions modulo a monic polynomial $R \in \mathbb{F}_q[T]$. Asymptotic corollaries,
pure-diagonal degree regimes, and $\mathbb{F}_3[T]$ sharpness counterexamples are derived in
`Papers.arxiv_2306_08493.TwistedMomentAsymptotics`.

## Main declarations

* `Papers.arxiv_2306_08493.norm_twistedSecondMomentTwo_sub_le_explicit`: explicit deterministic
  upper bound on the difference between `twistedSecondMomentTwo R H K` and the repaired main term
  $|H K|^{-1/2} \frac{\phi(R)}{|R|} (\deg(R) - \deg(H) - \deg(K))$ for coprime monic twists $H, K$
  coprime to $R$ with $\deg(H) + \deg(K) < \deg(R)$ and $\phi^*(R) > 0$.
* `Papers.arxiv_2306_08493.norm_twistedSecondMomentOne_sub_le_explicit`: explicit deterministic
  upper bound on the difference between `twistedSecondMomentOne R H` and the repaired main term
  $|H|^{-1/2} \frac{\phi(R)}{|R|} (\deg(R) - \deg(H))$ for a monic twist $H$ coprime to $R$ with
  $\deg(H) < \deg(R)$ and $\phi^*(R) > 0$.

## Source correspondence

* `main.tex`, Sections 4 and 5:
  * Section 4, Proof of Theorem 1.6 `\thlabel{onetwist}` (lines 438–490), including orthogonality
    identity `\label{onetwistorthog}` (line 450), diagonal parameterization (lines 459–467), and
    off-diagonal bounds `\label{onetwistoffdiagbound1}`–`\label{onetwistoffdiagbound3}`
    (lines 470–487): `norm_twistedSecondMomentOne_sub_le_explicit`.
  * Section 5, Proof of Theorem 1.7 `\thlabel{twotwist}` (lines 492–548), including orthogonality
    identity `\label{twotwistsumsplit}` (line 505), diagonal parameterization $A H = B K$
    (lines 514–523), and off-diagonal bounds `\label{twotwisterror1}`–`\label{twotwisterror3}`
    (lines 527–545): `norm_twistedSecondMomentTwo_sub_le_explicit`.

## Formalization Notes

* In `arXiv:2306.08493v1`, Sections 4 and 5 (lines 444–467 and 499–523):
  1. On the diagonal $A H = B K$ for coprime monic $H, K$ (eq. (4.4), line 461 and eq. (5.3),
     line 516), every monic solution has the form $A = M K$, $B = M H$ with monic $M$ of degree
     $\deg(M) < (\deg(R) - \deg(H) - \deg(K) + 1) / 2$ and weight
     $|A B|^{-1/2} = |H K|^{-1/2} |M|^{-1}$. Together with the repaired harmonic sum asymptotics
     of Lemma 3.2 (`MainTermLemma`), this produces the main term
     $|H K|^{-1/2} \frac{\phi(R)}{|R|} (\deg(R) - \deg(H) - \deg(K))$ rather than
     $|H K|^{1/2} \frac{\phi(R)}{|R|} (\deg(R) + \deg(H) + \deg(K))$.
  2. Replacing the unrepaired single-character remainder of Lemma 3.1 (`OffDiagBounds`) in
     lines 445 and 500 by the exact parity-resolved central functional equations
     (`PreliminaryLemmas`) yields explicit boundary slices at $z = \deg(R) - 1$ and
     geometric-weight even-character slices over $0 \le z \le \deg(R) - 2$, which are bounded here
     via primitive and primitive-even character orthogonality (`TwistedMoments`).
-/

public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### Diagonal, Off-Diagonal, and Exact Functional-Equation Boundary Assembly -/

section MomentAssembly

variable {Fq : Type*} [Field Fq] [Finite Fq]

omit [Finite Fq] in
private theorem divByMonic_mul_self_of_dvd {R E : Fq[X]} (hEm : E.Monic) (hdvd : E ∣ R) :
    E * (R /ₘ E) = R := by
  have hm := Polynomial.modByMonic_add_div R E
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hEm).mpr hdvd, zero_add] at hm

omit [Finite Fq] in
private theorem coprime_monic_mul_eq_iff {H K A B : Fq[X]} (_hH : H.Monic) (hK : K.Monic)
    (hcopHK : IsCoprime H K) (hAm : A.Monic) :
    A * H = B * K ↔ ∃ M : Fq[X], M.Monic ∧ A = M * K ∧ B = M * H := by
  refine ⟨fun heq ↦ ?_, fun ⟨M, _, hA, hB⟩ ↦ by rw [hA, hB]; ring⟩
  have hKA : K ∣ A := hcopHK.symm.dvd_of_dvd_mul_right ⟨B, by linear_combination heq⟩
  obtain ⟨M, rfl⟩ := hKA
  have hMm : M.Monic := monic_of_mul_monic_left hK hAm
  have hBM : B = M * H := mul_right_cancel₀ hK.ne_zero (by linear_combination -heq)
  exact ⟨M, hMm, mul_comm K M, hBM⟩

private noncomputable def unitTwistedSliceReal (R H K : Fq[X]) (c : Fqˣ) (z : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ IsCoprime R (p.1 * p.2 * H * K)),
    ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
      ∑ F ∈ (Polynomial.monicDivisors R).filter
          (fun F ↦ F ∣ p.1 * H - C (c : Fq) * p.2 * K),
        (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ)

private noncomputable def diagSliceSum (R H K : Fq[X]) (z : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ p.1 * H = p.2 * K ∧
        IsCoprime R (p.1 * p.2 * H * K)),
    ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹

omit [Finite Fq] in
private theorem ofReal_inv_polyNorm_rpow_half (f : Fq[X]) :
    ((((Polynomial.polyNorm f : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) =
      ((Polynomial.polyNorm f : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
  have hhalf : (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_inv, hhalf, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow (Nat.cast_nonneg _)]

private theorem sum_primitiveChars_afeSliceSum_eq {R H K : Fq[X]} (hR : R.Monic) {z : ℕ}
    (hz : z < R.natDegree) :
    ∑ χ ∈ primitiveChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K) =
      (unitTwistedSliceReal R H K 1 z : ℂ) := by
  classical
  have hdom : (monicPolysLt Fq R.natDegree ×ˢ monicPolysLt Fq R.natDegree).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = z) =
      (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
        (fun p ↦ p.1.natDegree + p.2.natDegree = z) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_monicPolysLt, mem_monicPolysLe]
    exact ⟨fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hd⟩ ↦ ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hd⟩,
      fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hd⟩ ↦ ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hd⟩⟩
  have hχ_term : ∀ χ ∈ primitiveChars R,
      afeSliceSum χ z * evalChar χ H * star (evalChar χ K) =
        ∑ p ∈ (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
            (fun p ↦ p.1.natDegree + p.2.natDegree = z),
          ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
            (evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K))) := fun χ _ ↦ by
    rw [afeSliceSum_def, hdom, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ofReal_inv_polyNorm_rpow_half, div_eq_mul_inv, evalChar_mul, evalChar_mul, star_mul']
    ring
  rw [Finset.sum_congr rfl hχ_term, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  unfold unitTwistedSliceReal
  rw [Complex.ofReal_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ⟨A, B⟩ _ ↦ ?_
  by_cases hdeg : A.natDegree + B.natDegree = z
  · rw [ite_eq_left hdeg]
    by_cases hcop : IsCoprime R (A * B * H * K)
    · rw [ite_eq_left ⟨hdeg, hcop⟩]
      have hcop' : IsCoprime R ((A * H) * (B * K)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hcop
      rw [sum_primitiveChars_evalChar_mul_conj hR hcop']
      simp only [Units.val_one, C_1, one_mul]
      push_cast; rfl
    · rw [ite_eq_right (fun h ↦ hcop h.2)]
      have hncop' : ¬ IsCoprime R ((A * H) * (B * K)) := fun hc ↦
        hcop (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc)
      have hzero :
          ∑ χ ∈ primitiveChars R, evalChar χ (A * H) * star (evalChar χ (B * K)) = 0 := by
        refine Finset.sum_eq_zero fun χ _ ↦ ?_
        rw [IsCoprime.mul_right_iff] at hncop'
        rcases not_and_or.mp hncop' with h1 | h2
        · rw [(evalChar_eq_zero_iff χ _).mpr h1, zero_mul]
        · rw [(evalChar_eq_zero_iff χ _).mpr h2, star_zero, mul_zero]
      rw [hzero, mul_zero]
  · rw [ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1)]

private theorem sum_primitiveEvenChars_afeSliceSum_eq {R H K : Fq[X]} (hR : R.Monic) {z : ℕ}
    (hz : z < R.natDegree) :
    ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K) =
      ((((Nat.card Fq : ℝ) - 1)⁻¹ *
        ∑ c ∈ fqUnitsFinset Fq, unitTwistedSliceReal R H K c z : ℝ) : ℂ) := by
  classical
  have hdom : (monicPolysLt Fq R.natDegree ×ˢ monicPolysLt Fq R.natDegree).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = z) =
      (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
        (fun p ↦ p.1.natDegree + p.2.natDegree = z) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_monicPolysLt, mem_monicPolysLe]
    exact ⟨fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hd⟩ ↦ ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hd⟩,
      fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hd⟩ ↦ ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hd⟩⟩
  have hχ_term : ∀ χ ∈ primitiveEvenChars R,
      afeSliceSum χ z * evalChar χ H * star (evalChar χ K) =
        ∑ p ∈ (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
            (fun p ↦ p.1.natDegree + p.2.natDegree = z),
          ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
            (evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K))) := fun χ _ ↦ by
    rw [afeSliceSum_def, hdom, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ofReal_inv_polyNorm_rpow_half, div_eq_mul_inv, evalChar_mul, evalChar_mul, star_mul']
    ring
  rw [Finset.sum_congr rfl hχ_term, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  let Pz := (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
    (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ IsCoprime R (p.1 * p.2 * H * K))
  have hfilt : (∑ p ∈ (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
        (fun p ↦ p.1.natDegree + p.2.natDegree = z),
      ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
        ∑ χ ∈ primitiveEvenChars R, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K))) =
      ∑ p ∈ Pz,
        ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
          ∑ χ ∈ primitiveEvenChars R, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K)) := by
    dsimp only [Pz]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨A, B⟩ _ ↦ ?_
    by_cases hdeg : A.natDegree + B.natDegree = z
    · rw [ite_eq_left hdeg]
      by_cases hcop : IsCoprime R (A * B * H * K)
      · rw [ite_eq_left ⟨hdeg, hcop⟩]
      · rw [ite_eq_right (fun h ↦ hcop h.2)]
        have hncop' : ¬ IsCoprime R ((A * H) * (B * K)) := fun hc ↦
          hcop (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc)
        have hzero :
            ∑ χ ∈ primitiveEvenChars R, evalChar χ (A * H) * star (evalChar χ (B * K)) = 0 := by
          refine Finset.sum_eq_zero fun χ _ ↦ ?_
          rw [IsCoprime.mul_right_iff] at hncop'
          rcases not_and_or.mp hncop' with h1 | h2
          · rw [(evalChar_eq_zero_iff χ _).mpr h1, zero_mul]
          · rw [(evalChar_eq_zero_iff χ _).mpr h2, star_zero, mul_zero]
        rw [hzero, mul_zero]
    · rw [ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1)]
  rw [hfilt]
  have hp_eval : ∀ p ∈ Pz,
      ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
        (∑ χ ∈ primitiveEvenChars R, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K))) =
      (((Nat.card Fq : ℂ) - 1))⁻¹ *
        ∑ c ∈ fqUnitsFinset Fq,
          ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
            ∑ F ∈ (Polynomial.monicDivisors R).filter
                (fun F ↦ F ∣ p.1 * H - C (c : Fq) * p.2 * K),
              (polyMoebius (R /ₘ F) : ℂ) * (Polynomial.polyTotient F : ℂ) := by
    rintro ⟨A, B⟩ hp
    have hcop : IsCoprime R (A * B * H * K) := (Finset.mem_filter.mp hp).2.2
    have hcop' : IsCoprime R ((A * H) * (B * K)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcop
    rw [sum_primitiveEvenChars_evalChar_mul_conj hR hcop'.of_mul_right_left
      hcop'.of_mul_right_right]
    simp_rw [← mul_assoc (C _ : Fq[X])]
    rw [← mul_assoc, mul_comm _ (((Nat.card Fq : ℂ) - 1))⁻¹, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl hp_eval, ← Finset.mul_sum, Finset.sum_comm]
  unfold unitTwistedSliceReal
  change (((Nat.card Fq : ℂ) - 1))⁻¹ * ∑ c ∈ fqUnitsFinset Fq, _ = _
  push_cast; rfl

private theorem unitTwistedSliceReal_eq_diag_add_offDiag {R H K : Fq[X]} (hR : R.Monic)
    (hH : H.Monic) (hK : K.Monic) (c : Fqˣ) (z : ℕ) [Decidable (c = 1)] :
    unitTwistedSliceReal R H K c z =
      (if c = 1 then (polyPrimitiveTotient R : ℝ) * diagSliceSum R H K z else 0) +
        ∑ F ∈ Polynomial.monicDivisors R,
          (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
            offDiagSumTwisted F H K R (c : Fq) z := by
  classical
  unfold unitTwistedSliceReal
  let Pz := (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
    (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ IsCoprime R (p.1 * p.2 * H * K))
  let term : Fq[X] × Fq[X] → ℝ := fun p ↦
    ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
      ∑ F ∈ (Polynomial.monicDivisors R).filter (fun F ↦ F ∣ p.1 * H - C (c : Fq) * p.2 * K),
        (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ)
  change ∑ p ∈ Pz, term p = _
  rw [← Finset.sum_filter_add_sum_filter_not Pz (fun p ↦ p.1 * H = C (c : Fq) * p.2 * K) term]
  congr 1
  · by_cases hc1 : c = 1
    · subst hc1
      rw [ite_eq_left rfl]
      have hset : Pz.filter (fun p ↦ p.1 * H = C ((1 : Fqˣ) : Fq) * p.2 * K) =
          (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
            (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ p.1 * H = p.2 * K ∧
              IsCoprime R (p.1 * p.2 * H * K)) := by
        ext ⟨A, B⟩
        simp only [Pz, Finset.mem_filter, Units.val_one, C_1, one_mul]
        tauto
      rw [hset]
      have hdiag_term : ∀ p ∈ (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
          (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ p.1 * H = p.2 * K ∧
            IsCoprime R (p.1 * p.2 * H * K)),
          term p = (polyPrimitiveTotient R : ℝ) *
            ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := fun ⟨A, B⟩ hp ↦ by
        obtain ⟨_, _, heq, _⟩ := Finset.mem_filter.mp hp
        dsimp only [term]
        simp only [Units.val_one, C_1, one_mul, heq, sub_self]
        have hall : (Polynomial.monicDivisors R).filter (fun F ↦ F ∣ (0 : Fq[X])) =
            Polynomial.monicDivisors R := by ext F; simp
        rw [hall]
        have hφs := congrArg (Int.cast : ℤ → ℝ)
          (polyPrimitiveTotient_eq_sum_moebius_mul_totient_divisors hR)
        push_cast at hφs
        rw [← hφs]; ring
      rw [Finset.sum_congr rfl hdiag_term, ← Finset.mul_sum]; rfl
    · rw [ite_eq_right hc1]
      refine Finset.sum_eq_zero fun ⟨A, B⟩ hp ↦ ?_
      obtain ⟨hp_z, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hAB_mem, _⟩ := Finset.mem_filter.mp hp_z
      obtain ⟨hA_mem, hB_mem⟩ := Finset.mem_product.mp hAB_mem
      have hAm : A.Monic := (mem_monicPolysLe.mp hA_mem).1
      have hBm : B.Monic := (mem_monicPolysLe.mp hB_mem).1
      have hlc := congrArg Polynomial.leadingCoeff heq
      rw [(hAm.mul hH).leadingCoeff, mul_assoc (C (c : Fq)), Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, (hBm.mul hK).leadingCoeff, mul_one] at hlc
      exact (hc1 (Units.ext hlc.symm)).elim
  · have hoff_term : ∀ p ∈ Pz.filter (fun p ↦ ¬ p.1 * H = C (c : Fq) * p.2 * K),
        term p = ∑ F ∈ Polynomial.monicDivisors R,
          if F ∣ p.1 * H - C (c : Fq) * p.2 * K then
            (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
              ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹
          else 0 := fun p _ ↦ by
      dsimp only [term]
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hoff_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, offDiagSumTwisted_def]
    congr 1
    have hset : (Pz.filter (fun p ↦ ¬ p.1 * H = C (c : Fq) * p.2 * K)).filter
        (fun p ↦ F ∣ p.1 * H - C (c : Fq) * p.2 * K) =
        offDiagPairsTwisted F H K R (c : Fq) z := by
      ext ⟨A, B⟩
      simp only [Pz, Finset.mem_filter, Finset.mem_product, mem_monicPolysLe,
        mem_offDiagPairsTwisted]
      refine ⟨fun ⟨⟨⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hd, hcop⟩, hne⟩, hdvd⟩ ↦
        ⟨hAm, hBm, hd, hdvd, hne, hcop⟩,
        fun ⟨hAm, hBm, hd, hdvd, hne, hcop⟩ ↦
          ⟨⟨⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hd, hcop⟩, hne⟩, hdvd⟩⟩
    rw [hset]

private theorem diag_weight_eq {H K M : Fq[X]} (hM : M ≠ 0) :
    ((Polynomial.polyNorm ((M * K) * (M * H)) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
      (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) * (Polynomial.polyNorm M : ℝ)⁻¹ := by
  have hM_pos : 0 < (Polynomial.polyNorm M : ℝ) :=
    Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hM)
  have hHK_nn : 0 ≤ (Polynomial.polyNorm (H * K) : ℝ) := Nat.cast_nonneg _
  have hprod : (M * K) * (M * H) = (H * K) * (M * M) := by ring
  have hMM :
      ((Polynomial.polyNorm (M * M) : ℝ) ^ ((1 : ℝ) / 2)) = (Polynomial.polyNorm M : ℝ) := by
    rw [Polynomial.polyNorm_mul, Nat.cast_mul, ← sq, ← Real.rpow_natCast,
      ← Real.rpow_mul hM_pos.le]
    norm_num
  rw [hprod, Polynomial.polyNorm_mul, Nat.cast_mul,
    Real.mul_rpow hHK_nn (Nat.cast_nonneg _), hMM, mul_inv,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hHK_nn]

private theorem diagSliceSum_nonneg_and_le {R H K : Fq[X]} (hH : H.Monic) (hK : K.Monic)
    (hcopHK : IsCoprime H K) (z : ℕ) :
    0 ≤ diagSliceSum R H K z ∧
      diagSliceSum R H K z ≤ (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  unfold diagSliceSum
  let Dset := (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter
    (fun p ↦ p.1.natDegree + p.2.natDegree = z ∧ p.1 * H = p.2 * K ∧
      IsCoprime R (p.1 * p.2 * H * K))
  let k := (z - (H.natDegree + K.natDegree)) / 2
  have hsub : ∃ φ : Fq[X] × Fq[X] → Fq[X],
      (∀ p ∈ Dset, φ p ∈ Polynomial.monicPolysOfNatDegree Fq k ∧
        p = (φ p * K, φ p * H)) ∧ Set.InjOn φ ↑Dset := by
    refine ⟨fun p ↦ p.1 /ₘ K, fun ⟨A, B⟩ hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
    · obtain ⟨hAB, hdeg, heq, _⟩ := Finset.mem_filter.mp hp
      have hAm : A.Monic := (mem_monicPolysLe.mp (Finset.mem_product.mp hAB).1).1
      obtain ⟨M, hMm, hA_eq, hB_eq⟩ := (coprime_monic_mul_eq_iff hH hK hcopHK hAm).mp heq
      subst hA_eq hB_eq
      have hMK : (M * K) /ₘ K = M := by
        have hm := divByMonic_mul_self_of_dvd hK ⟨M, mul_comm M K⟩
        exact mul_left_cancel₀ hK.ne_zero (hm.trans (mul_comm M K))
      dsimp only
      rw [hMK, mem_monicPolysOfNatDegree]
      rw [hMm.natDegree_mul hK, hMm.natDegree_mul hH] at hdeg
      exact ⟨⟨hMm, by dsimp only [k]; omega⟩, rfl⟩
    · obtain ⟨hAB₁, _, heq₁, _⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hAB₂, _, heq₂, _⟩ := Finset.mem_filter.mp hp₂
      have hA₁m : p₁.1.Monic := (mem_monicPolysLe.mp (Finset.mem_product.mp hAB₁).1).1
      have hA₂m : p₂.1.Monic := (mem_monicPolysLe.mp (Finset.mem_product.mp hAB₂).1).1
      obtain ⟨M₁, _, hA₁, hB₁⟩ := (coprime_monic_mul_eq_iff hH hK hcopHK hA₁m).mp heq₁
      obtain ⟨M₂, _, hA₂, hB₂⟩ := (coprime_monic_mul_eq_iff hH hK hcopHK hA₂m).mp heq₂
      have hMK₁ : p₁.1 /ₘ K = M₁ := by
        rw [hA₁]; exact mul_left_cancel₀ hK.ne_zero
          ((divByMonic_mul_self_of_dvd hK ⟨M₁, mul_comm M₁ K⟩).trans (mul_comm M₁ K))
      have hMK₂ : p₂.1 /ₘ K = M₂ := by
        rw [hA₂]; exact mul_left_cancel₀ hK.ne_zero
          ((divByMonic_mul_self_of_dvd hK ⟨M₂, mul_comm M₂ K⟩).trans (mul_comm M₂ K))
      change p₁.1 /ₘ K = p₂.1 /ₘ K at heq
      rw [hMK₁, hMK₂] at heq
      exact Prod.ext (hA₁.trans (heq ▸ hA₂.symm)) (hB₁.trans (heq ▸ hB₂.symm))
  obtain ⟨φ, hφ_spec, hφ_inj⟩ := hsub
  have hle_img : (∑ p ∈ Dset, ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹) =
      ∑ M ∈ Dset.image φ,
        (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) * (Polynomial.polyNorm M : ℝ)⁻¹ := by
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hmem, hp_eq⟩ := hφ_spec p hp
    have hMm : (φ p).Monic := ((mem_monicPolysOfNatDegree k).mp hmem).1
    conv_lhs => rw [hp_eq]
    exact diag_weight_eq hMm.ne_zero
  have hsub_fin : Dset.image φ ⊆ Polynomial.monicPolysOfNatDegree Fq k := by
    intro M hM
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hM
    exact (hφ_spec p hp).1
  have hslice_one : ∑ M ∈ Polynomial.monicPolysOfNatDegree Fq k, (Polynomial.polyNorm M : ℝ)⁻¹ =
      1 := by
    have hcongr : ∀ M ∈ Polynomial.monicPolysOfNatDegree Fq k,
        (Polynomial.polyNorm M : ℝ)⁻¹ = ((Nat.card Fq : ℝ) ^ k)⁻¹ := fun M hM ↦ by
      obtain ⟨hMm, hd⟩ := (mem_monicPolysOfNatDegree k).mp hM
      rw [hMm.polyNorm, hd, Nat.cast_pow]
    have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) :=
      Nat.cast_pos.mpr (lt_trans zero_lt_one Finite.one_lt_card)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Polynomial.card_monicPolysOfNatDegree,
      nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero k hq_pos.ne')]
  change ∑ p ∈ Dset, _ ≤ _
  rw [hle_img]
  calc ∑ M ∈ Dset.image φ,
        (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) * (Polynomial.polyNorm M : ℝ)⁻¹
    _ ≤ ∑ M ∈ Polynomial.monicPolysOfNatDegree Fq k,
          (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) * (Polynomial.polyNorm M : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ by positivity
    _ = (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Finset.mul_sum, hslice_one, mul_one]

private theorem sum_range_diagSliceSum_eq {R H K : Fq[X]} (hH : H.Monic) (hK : K.Monic)
    (hcopR : IsCoprime R (H * K)) (hcopHK : IsCoprime H K) {d : ℕ}
    (hdeg : H.natDegree + K.natDegree < d)
    [DecidablePred fun M : Fq[X] ↦ IsCoprime R (M * 1)] :
    ∑ z ∈ Finset.range d, diagSliceSum R H K z =
      (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
        ∑ M ∈ (monicPolysLt Fq ((d - (H.natDegree + K.natDegree) + 1) / 2)).filter
            (fun M ↦ IsCoprime R (M * 1)),
          (Polynomial.polyNorm M : ℝ)⁻¹ := by
  classical
  unfold diagSliceSum
  rw [Finset.sum_sigma', Finset.mul_sum]
  let m := (d - (H.natDegree + K.natDegree) + 1) / 2
  symm
  refine Finset.sum_bij
    (fun M _ ↦ ⟨(M * K).natDegree + (M * H).natDegree, (M * K, M * H)⟩) ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hM_lt, hM_cop⟩ := Finset.mem_filter.mp hM
    obtain ⟨hMm, hdM⟩ := mem_monicPolysLt.mp hM_lt
    rw [mul_one] at hM_cop
    have hz_lt : (M * K).natDegree + (M * H).natDegree < d := by
      rw [hMm.natDegree_mul hK, hMm.natDegree_mul hH]; omega
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
      mem_monicPolysLe]
    refine ⟨hz_lt, ⟨⟨hMm.mul hK, le_self_add⟩, ⟨hMm.mul hH, le_add_self⟩⟩, trivial, by ring, ?_⟩
    have hprod_eq : (M * K) * (M * H) * H * K = M * M * (H * K) * (H * K) := by ring
    rw [hprod_eq]
    exact ((hM_cop.mul_right hM_cop).mul_right hcopR).mul_right hcopR
  · intro M₁ _ M₂ _ heq
    have h1 : M₁ * K = M₂ * K := congrArg (fun x ↦ x.2.1) heq
    exact mul_right_cancel₀ hK.ne_zero h1
  · rintro ⟨z, ⟨A, B⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
      mem_monicPolysLe] at hp
    obtain ⟨hz_lt, ⟨⟨hAm, _⟩, _⟩, rfl, heq, hcop_all⟩ := hp
    obtain ⟨M, hMm, hA_eq, hB_eq⟩ := (coprime_monic_mul_eq_iff hH hK hcopHK hAm).mp heq
    subst hA_eq hB_eq
    have hdM : M.natDegree < m := by
      rw [hMm.natDegree_mul hK, hMm.natDegree_mul hH] at hz_lt
      dsimp only [m]; omega
    have hM_cop : IsCoprime R (M * 1) := by
      rw [mul_one]
      exact isCoprime_of_dvd_of_dvd hcop_all dvd_rfl ⟨K * (M * H) * H * K, by ring⟩
    exact ⟨M, Finset.mem_filter.mpr ⟨mem_monicPolysLt.mpr ⟨hMm, hdM⟩, hM_cop⟩, rfl⟩
  · intro M hM
    have hMm : M.Monic := (mem_monicPolysLt.mp (Finset.mem_filter.mp hM).1).1
    exact (diag_weight_eq hMm.ne_zero).symm

omit [Finite Fq] in
private theorem sum_monicDivisors_abs_moebius_div {R : Fq[X]} (hR : R.Monic) :
    ∑ F ∈ Polynomial.monicDivisors R, |(polyMoebius (R /ₘ F) : ℝ)| =
      (2 : ℝ) ^ polyOmega R := by
  have hdiv_inv : ∀ F ∈ Polynomial.monicDivisors R,
      (R /ₘ F) ∈ Polynomial.monicDivisors R ∧ R /ₘ (R /ₘ F) = F := fun F hF ↦ by
    obtain ⟨hFm, hdvd⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hF
    have hRF := (divByMonic_mul_self_of_dvd hFm hdvd).symm
    have hqm : (R /ₘ F).Monic := monic_of_mul_monic_left hFm (hRF ▸ hR)
    have hQdvd : (R /ₘ F) ∣ R := ⟨F, hRF.trans (mul_comm _ _)⟩
    refine ⟨(mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hqm, hQdvd⟩,
      mul_left_cancel₀ hqm.ne_zero ?_⟩
    exact (divByMonic_mul_self_of_dvd hqm hQdvd).trans (hRF.trans (mul_comm _ _))
  have hbij : ∑ F ∈ Polynomial.monicDivisors R, |(polyMoebius (R /ₘ F) : ℝ)| =
      ∑ E ∈ Polynomial.monicDivisors R, |(polyMoebius E : ℝ)| :=
    Finset.sum_bij (fun F _ ↦ R /ₘ F) (fun F hF ↦ (hdiv_inv F hF).1)
      (fun F₁ hF₁ F₂ hF₂ heq ↦ by rw [← (hdiv_inv F₁ hF₁).2, heq, (hdiv_inv F₂ hF₂).2])
      (fun E hE ↦ ⟨R /ₘ E, (hdiv_inv E hE).1, (hdiv_inv E hE).2⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_monicDivisors_abs_polyMoebius_real hR]

private theorem abs_sum_offDiag_slice_le {R H K : Fq[X]} (hR : R.Monic) (hH : H.Monic)
    (hK : K.Monic) (c : Fqˣ) {z : ℕ} (hz : z < R.natDegree) :
    |∑ F ∈ Polynomial.monicDivisors R,
        (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
          offDiagSumTwisted F H K R (c : Fq) z| ≤
      3 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
        (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) :=
    by exact_mod_cast (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq)))
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := lt_of_lt_of_le zero_lt_one hq1
  have hR_half : (Nat.card Fq : ℝ) ^ ((R.natDegree : ℝ) / 2) =
      (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hR.polyNorm, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  have hqz_le : (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) ≤
      (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← hR_half]
    have hle : (z : ℝ) ≤ (R.natDegree : ℝ) := by exact_mod_cast hz.le
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hz1_le : (z : ℝ) + 1 ≤ (R.natDegree : ℝ) := by exact_mod_cast hz
  have hterm : ∀ F ∈ Polynomial.monicDivisors R,
      |(polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
          offDiagSumTwisted F H K R (c : Fq) z| ≤
        |(polyMoebius (R /ₘ F) : ℝ)| *
          (3 * (Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) := fun F hF ↦ by
    obtain ⟨hFm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hF
    have hF_pos : (0 : ℝ) < (Polynomial.polyNorm F : ℝ) :=
      Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hFm.ne_zero)
    have hφ_le : (Polynomial.polyTotient F : ℝ) ≤ (Polynomial.polyNorm F : ℝ) := by
      exact_mod_cast Polynomial.polyTotient_le_polyNorm F
    have hoff_nn : 0 ≤ offDiagSumTwisted F H K R (c : Fq) z := by
      rw [offDiagSumTwisted_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [abs_mul, abs_mul,
      abs_of_nonneg (a := (Polynomial.polyTotient F : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := offDiagSumTwisted F H K R (c : Fq) z) hoff_nn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hb := offDiagSumTwisted_le (R := R) hFm hH hK c.ne_zero z
    have hmul_F : (Polynomial.polyTotient F : ℝ) *
        (3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
          (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) ≤
        3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
          (Polynomial.polyNorm (H * K) : ℝ) := by
      have hdiv1 : (Polynomial.polyTotient F : ℝ) / (Polynomial.polyNorm F : ℝ) ≤ 1 :=
        (div_le_one hF_pos).mpr hφ_le
      calc (Polynomial.polyTotient F : ℝ) *
            (3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
              (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ))
        _ = ((Polynomial.polyTotient F : ℝ) / (Polynomial.polyNorm F : ℝ)) *
              (3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
                (Polynomial.polyNorm (H * K) : ℝ)) := by ring
        _ ≤ 1 * (3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
              (Polynomial.polyNorm (H * K) : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiv1 (by positivity)
        _ = _ := one_mul _
    calc (Polynomial.polyTotient F : ℝ) * offDiagSumTwisted F H K R (c : Fq) z
      _ ≤ (Polynomial.polyTotient F : ℝ) *
            (3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
              (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ ≤ 3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
            (Polynomial.polyNorm (H * K) : ℝ) := hmul_F
      _ ≤ 3 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
            (Polynomial.polyNorm (H * K) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul (by linarith) hqz_le (by positivity) (by positivity)
      _ = 3 * (Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ) := by ring
  calc |∑ F ∈ Polynomial.monicDivisors R,
        (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
          offDiagSumTwisted F H K R (c : Fq) z|
    _ ≤ ∑ F ∈ Polynomial.monicDivisors R,
          |(polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
            offDiagSumTwisted F H K R (c : Fq) z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ Polynomial.monicDivisors R,
          |(polyMoebius (R /ₘ F) : ℝ)| *
            (3 * (Polynomial.polyNorm (H * K) : ℝ) *
              (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = (∑ F ∈ Polynomial.monicDivisors R, |(polyMoebius (R /ₘ F) : ℝ)|) *
          (3 * (Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
    _ = 3 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ) := by
          rw [sum_monicDivisors_abs_moebius_div hR]; ring

private theorem abs_unitTwistedSliceReal_le {R H K : Fq[X]} (hR : R.Monic) (hH : H.Monic)
    (hK : K.Monic) (hcopHK : IsCoprime H K) (c : Fqˣ) {z : ℕ} (hz : z < R.natDegree)
    [Decidable (c = 1)] :
    |unitTwistedSliceReal R H K c z| ≤
      (if c = 1 then
        (polyPrimitiveTotient R : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)
      else 0) +
        3 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ) := by
  rw [unitTwistedSliceReal_eq_diag_add_offDiag hR hH hK c z]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sum_offDiag_slice_le hR hH hK c hz))
  obtain ⟨hd_nn, hd_le⟩ := diagSliceSum_nonneg_and_le (R := R) hH hK hcopHK z
  by_cases hc1 : c = 1
  · rw [ite_eq_left hc1, ite_eq_left hc1,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hd_nn)]
    exact mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
  · rw [ite_eq_right hc1, ite_eq_right hc1, abs_zero]

private theorem norm_evenSliceAvg_le {R H K : Fq[X]} (hR : R.Monic) (hH : H.Monic) (hK : K.Monic)
    (hφs : 0 < polyPrimitiveTotient R) (hcopHK : IsCoprime H K) {z : ℕ} (hz : z < R.natDegree) :
    ‖((polyPrimitiveTotient R : ℂ))⁻¹ *
        ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K)‖ ≤
      (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
        3 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
          (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) *
          (Polynomial.polyNorm (H * K) : ℝ) := by
  classical
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hq1_pos : (0 : ℝ) < (Nat.card Fq : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast hq2
    linarith
  have hq1_ge1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast hq2
    linarith
  have hφs_pos : (0 : ℝ) < (polyPrimitiveTotient R : ℝ) := Nat.cast_pos.mpr hφs
  rw [sum_primitiveEvenChars_afeSliceSum_eq hR hz, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hφs_pos), abs_of_pos (inv_pos.mpr hq1_pos)]
  let OffB : ℝ := 3 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
    (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)
  have hsum_c : |∑ c ∈ fqUnitsFinset Fq, unitTwistedSliceReal R H K c z| ≤
      (polyPrimitiveTotient R : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
        ((Nat.card Fq : ℝ) - 1) * OffB := by
    have hcard_r : ((fqUnitsFinset Fq).card : ℝ) = (Nat.card Fq : ℝ) - 1 := by
      rw [card_fqUnitsFinset, Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_one]
    have h1 : ∑ c ∈ fqUnitsFinset Fq,
        ((if c = 1 then
          (polyPrimitiveTotient R : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)
        else 0) + OffB) =
        (polyPrimitiveTotient R : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
          ((Nat.card Fq : ℝ) - 1) * OffB := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (fqUnitsFinset Fq) 1,
        ite_eq_left (mem_fqUnitsFinset 1), Finset.sum_const, nsmul_eq_mul, hcard_r]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun c _ ↦ abs_unitTwistedSliceReal_le hR hH hK hcopHK c hz).trans_eq h1)
  have hinv_le1 : ((Nat.card Fq : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1_ge1
  calc (polyPrimitiveTotient R : ℝ)⁻¹ *
        (((Nat.card Fq : ℝ) - 1)⁻¹ * |∑ c ∈ fqUnitsFinset Fq, unitTwistedSliceReal R H K c z|)
    _ ≤ (polyPrimitiveTotient R : ℝ)⁻¹ * (((Nat.card Fq : ℝ) - 1)⁻¹ *
          ((polyPrimitiveTotient R : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
            ((Nat.card Fq : ℝ) - 1) * OffB)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_c (by positivity))
            (by positivity)
    _ = ((Nat.card Fq : ℝ) - 1)⁻¹ * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
          (polyPrimitiveTotient R : ℝ)⁻¹ * OffB := by
          field_simp [hφs_pos.ne', hq1_pos.ne']
    _ ≤ 1 * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
          (polyPrimitiveTotient R : ℝ)⁻¹ * OffB :=
          add_le_add (mul_le_mul_of_nonneg_right hinv_le1 (by positivity)) le_rfl
    _ = _ := by dsimp only [OffB]; ring

private theorem norm_allSliceAvg_le {R H K : Fq[X]} (hR : R.Monic) (hH : H.Monic) (hK : K.Monic)
    (hφs : 0 < polyPrimitiveTotient R) (hcopHK : IsCoprime H K) {z : ℕ} (hz : z < R.natDegree) :
    ‖((polyPrimitiveTotient R : ℂ))⁻¹ *
        ∑ χ ∈ primitiveChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K)‖ ≤
      (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
        3 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
          (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) *
          (Polynomial.polyNorm (H * K) : ℝ) := by
  classical
  have hφs_pos : (0 : ℝ) < (polyPrimitiveTotient R : ℝ) := Nat.cast_pos.mpr hφs
  rw [sum_primitiveChars_afeSliceSum_eq hR hz, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (inv_pos.mpr hφs_pos)]
  have hb := abs_unitTwistedSliceReal_le hR hH hK hcopHK 1 hz
  rw [ite_eq_left rfl] at hb
  calc (polyPrimitiveTotient R : ℝ)⁻¹ * |unitTwistedSliceReal R H K 1 z|
    _ ≤ (polyPrimitiveTotient R : ℝ)⁻¹ *
          ((polyPrimitiveTotient R : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) +
            3 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
              (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp [hφs_pos.ne']

private theorem twistedSecondMomentTwo_decomp {R H K : Fq[X]} (hR : R.Monic)
    (hd : 1 ≤ R.natDegree) :
    twistedSecondMomentTwo R H K =
      2 * ((polyPrimitiveTotient R : ℂ))⁻¹ *
          (∑ z ∈ Finset.range R.natDegree, (unitTwistedSliceReal R H K 1 z : ℂ)) -
        ((polyPrimitiveTotient R : ℂ))⁻¹ *
          (∑ χ ∈ primitiveChars R,
            afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)) -
        ((polyPrimitiveTotient R : ℂ))⁻¹ *
          (∑ χ ∈ primitiveEvenChars R,
            afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)) +
        ∑ z ∈ Finset.range (R.natDegree - 1),
          (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
            (((polyPrimitiveTotient R : ℂ))⁻¹ *
              ∑ χ ∈ primitiveEvenChars R,
                afeSliceSum χ z * evalChar χ H * star (evalChar χ K)) := by
  classical
  have hnorm_cast : ∀ χ : DirichletCharMod R,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) = ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
    fun _ ↦ by push_cast; rfl
  have hrem_χ : ∀ χ ∈ primitiveChars R,
      ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        2 * afeDoubleSum χ R.natDegree - afeSliceSum χ (R.natDegree - 1) +
          if IsEvenChar χ then
            -afeSliceSum χ (R.natDegree - 1) +
              ∑ z ∈ Finset.range (R.natDegree - 1),
                (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) * afeSliceSum χ z
          else 0 := fun χ hχ ↦ by
    have hprim : IsPrimitiveChar χ := (mem_primitiveChars hR.ne_zero).mp hχ
    by_cases hev : IsEvenChar χ
    · have hd2 : 2 ≤ R.natDegree :=
        two_le_natDegree_of_isPrimitiveChar_of_isEvenChar hR hd hprim hev
      have heq := norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isEvenChar hR hd2 hprim hev
      rw [ite_eq_left hev]
      linear_combination heq
    · have heq := norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isOddChar hR hd hprim hev
      rw [ite_eq_right hev]
      linear_combination heq
  have hterm : ∀ χ ∈ primitiveChars R,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) =
        2 * (afeDoubleSum χ R.natDegree * evalChar χ H * star (evalChar χ K)) -
          afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K) +
          if IsEvenChar χ then
            -(afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)) +
              ∑ z ∈ Finset.range (R.natDegree - 1),
                (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
                  (afeSliceSum χ z * evalChar χ H * star (evalChar χ K))
          else 0 := fun χ hχ ↦ by
    rw [hnorm_cast χ, hrem_χ χ hχ]
    split_ifs
    · rw [add_mul, add_mul, add_mul, add_mul, sub_mul, sub_mul, neg_mul, neg_mul,
        Finset.sum_mul, Finset.sum_mul]
      have hmul_z : ∀ z ∈ Finset.range (R.natDegree - 1),
          (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) * afeSliceSum χ z *
              evalChar χ H * star (evalChar χ K) =
            (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
              (afeSliceSum χ z * evalChar χ H * star (evalChar χ K)) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hmul_z]; ring
    · ring
  rw [twistedSecondMomentTwo_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← primitiveEvenChars_def,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm (s := primitiveEvenChars R)]
  have hdouble : ∑ χ ∈ primitiveChars R,
      afeDoubleSum χ R.natDegree * evalChar χ H * star (evalChar χ K) =
      ∑ z ∈ Finset.range R.natDegree, (unitTwistedSliceReal R H K 1 z : ℂ) := by
    have hexp_d : ∀ χ ∈ primitiveChars R,
        afeDoubleSum χ R.natDegree * evalChar χ H * star (evalChar χ K) =
          ∑ z ∈ Finset.range R.natDegree,
            afeSliceSum χ z * evalChar χ H * star (evalChar χ K) := fun χ _ ↦ by
      rw [afeDoubleSum_def, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl hexp_d, Finset.sum_comm]
    exact Finset.sum_congr rfl fun z hz ↦
      sum_primitiveChars_afeSliceSum_eq hR (Finset.mem_range.mp hz)
  rw [hdouble]
  have hev_z : ∑ x ∈ Finset.range (R.natDegree - 1),
      ∑ χ ∈ primitiveEvenChars R,
        (evenAfeWeight Fq (R.natDegree - 2 - x) : ℂ) *
          (afeSliceSum χ x * evalChar χ H * star (evalChar χ K)) =
      ∑ z ∈ Finset.range (R.natDegree - 1),
        (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
          ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K) :=
    Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hev_z]
  have hpush_inv : ((polyPrimitiveTotient R : ℂ))⁻¹ *
      (∑ z ∈ Finset.range (R.natDegree - 1),
        (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
          ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K)) =
      ∑ z ∈ Finset.range (R.natDegree - 1),
        (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
          (((polyPrimitiveTotient R : ℂ))⁻¹ *
            ∑ χ ∈ primitiveEvenChars R,
              afeSliceSum χ z * evalChar χ H * star (evalChar χ K)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination hpush_inv

/-- **Explicit deterministic two-twist moment error bound**: for any finite field `Fq` and monic
polynomials `R, H, K : Fq[X]` with `0 < polyPrimitiveTotient R`, `IsCoprime R (H * K)`,
`IsCoprime H K`, and `H.natDegree + K.natDegree < R.natDegree`, the central two-twist second
moment `twistedSecondMomentTwo R H K` differs from
`|H * K|^(-1/2) * (φ(R) / |R|) * (deg(R) - deg(H) - deg(K))` by at most
`50 * |H * K|^(-1/2) * log(ω(R) + 2) + 2 * 2^ω(R) * |H * K| * |R|^(-1/2) +
67 * (2^ω(R) * |R|^(1/2) * deg(R) / φ*(R)) * |H * K|`. -/
theorem norm_twistedSecondMomentTwo_sub_le_explicit {R H K : Fq[X]} (hR : R.Monic) (hH : H.Monic)
    (hK : K.Monic) (hφs : 0 < polyPrimitiveTotient R) (hcopR : IsCoprime R (H * K))
    (hcopHK : IsCoprime H K) (hdeg : H.natDegree + K.natDegree < R.natDegree) :
    ‖twistedSecondMomentTwo R H K -
        ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
          ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
      50 * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2) +
        2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) +
        67 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
          (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) *
          (Polynomial.polyNorm (H * K) : ℝ) := by
  classical
  have hd1 : 1 ≤ R.natDegree := by omega
  have hφs_pos : (0 : ℝ) < (polyPrimitiveTotient R : ℝ) := Nat.cast_pos.mpr hφs
  let HKinv : ℝ := (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)
  let ErrOff : ℝ := ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
    (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) * (Polynomial.polyNorm (H * K) : ℝ)
  -- 1. Bound the exact-AFE boundary terms (`1 + 1 + 13 = 15` slices):
  let RemBnd : ℂ :=
    -(((polyPrimitiveTotient R : ℂ))⁻¹ *
        ∑ χ ∈ primitiveChars R,
          afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)) -
      ((polyPrimitiveTotient R : ℂ))⁻¹ *
        (∑ χ ∈ primitiveEvenChars R,
          afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)) +
      ∑ z ∈ Finset.range (R.natDegree - 1),
        (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
          (((polyPrimitiveTotient R : ℂ))⁻¹ *
            ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K))
  have hBnd_le : ‖RemBnd‖ ≤ 15 * HKinv + 45 * ErrOff := by
    have hd_sub_lt : R.natDegree - 1 < R.natDegree := by omega
    have hb1 := norm_allSliceAvg_le hR hH hK hφs hcopHK hd_sub_lt
    have hb2 := norm_evenSliceAvg_le hR hH hK hφs hcopHK hd_sub_lt
    have hw_sum : ∑ z ∈ Finset.range (R.natDegree - 1),
        |evenAfeWeight Fq (R.natDegree - 2 - z)| ≤ 13 := by
      rcases eq_or_lt_of_le hd1 with h1 | hd2
      · rw [← h1, Nat.sub_self, Finset.range_zero, Finset.sum_empty]; norm_num
      · have hbij : ∑ z ∈ Finset.range (R.natDegree - 1),
            |evenAfeWeight Fq (R.natDegree - 2 - z)| =
            ∑ k ∈ Finset.range (R.natDegree - 1), |evenAfeWeight Fq k| :=
          Finset.sum_bij (fun z _ ↦ R.natDegree - 2 - z)
            (fun z hz ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega))
            (fun z₁ hz₁ z₂ hz₂ heq ↦ by
              have := Finset.mem_range.mp hz₁; have := Finset.mem_range.mp hz₂; omega)
            (fun k hk ↦ ⟨R.natDegree - 2 - k,
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
              by have := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]; exact sum_range_abs_evenAfeWeight_le (R.natDegree - 1)
    have hb3 : ‖∑ z ∈ Finset.range (R.natDegree - 1),
          (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
            (((polyPrimitiveTotient R : ℂ))⁻¹ *
              ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K))‖ ≤
        13 * (HKinv + 3 * ErrOff) := by
      have hterm_z : ∀ z ∈ Finset.range (R.natDegree - 1),
          ‖(evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
              (((polyPrimitiveTotient R : ℂ))⁻¹ *
                ∑ χ ∈ primitiveEvenChars R,
                  afeSliceSum χ z * evalChar χ H * star (evalChar χ K))‖ ≤
            |evenAfeWeight Fq (R.natDegree - 2 - z)| * (HKinv + 3 * ErrOff) := fun z hz ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hz_lt : z < R.natDegree := by have := Finset.mem_range.mp hz; omega
        have hb_z : ‖((polyPrimitiveTotient R : ℂ))⁻¹ *
            ∑ χ ∈ primitiveEvenChars R, afeSliceSum χ z * evalChar χ H * star (evalChar χ K)‖ ≤
            HKinv + 3 * ErrOff := by
          have := norm_evenSliceAvg_le hR hH hK hφs hcopHK hz_lt
          dsimp only [HKinv, ErrOff]; linarith
        exact mul_le_mul_of_nonneg_left hb_z (abs_nonneg _)
      calc ‖∑ z ∈ Finset.range (R.natDegree - 1), _‖
        _ ≤ ∑ z ∈ Finset.range (R.natDegree - 1), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ Finset.range (R.natDegree - 1),
              |evenAfeWeight Fq (R.natDegree - 2 - z)| * (HKinv + 3 * ErrOff) :=
              Finset.sum_le_sum hterm_z
        _ = (∑ z ∈ Finset.range (R.natDegree - 1),
              |evenAfeWeight Fq (R.natDegree - 2 - z)|) * (HKinv + 3 * ErrOff) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ 13 * (HKinv + 3 * ErrOff) :=
              mul_le_mul_of_nonneg_right hw_sum (by dsimp only [HKinv, ErrOff]; positivity)
    have htri : ‖RemBnd‖ ≤
        ‖((polyPrimitiveTotient R : ℂ))⁻¹ *
            ∑ χ ∈ primitiveChars R,
              afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)‖ +
          ‖((polyPrimitiveTotient R : ℂ))⁻¹ *
              ∑ χ ∈ primitiveEvenChars R,
                afeSliceSum χ (R.natDegree - 1) * evalChar χ H * star (evalChar χ K)‖ +
          ‖∑ z ∈ Finset.range (R.natDegree - 1),
              (evenAfeWeight Fq (R.natDegree - 2 - z) : ℂ) *
                (((polyPrimitiveTotient R : ℂ))⁻¹ *
                  ∑ χ ∈ primitiveEvenChars R,
                    afeSliceSum χ z * evalChar χ H * star (evalChar χ K))‖ := by
      dsimp only [RemBnd]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
    dsimp only [HKinv, ErrOff] at hb3 ⊢
    linarith
  -- 2. Split the truncated AFE term into diagonal and off-diagonal parts:
  have htrunc_split : 2 * ((polyPrimitiveTotient R : ℝ))⁻¹ *
        (∑ z ∈ Finset.range R.natDegree, unitTwistedSliceReal R H K 1 z) =
      2 * (∑ z ∈ Finset.range R.natDegree, diagSliceSum R H K z) +
        2 * ((polyPrimitiveTotient R : ℝ))⁻¹ *
          ∑ F ∈ Polynomial.monicDivisors R,
            (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
              ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z := by
    have hz_eq : ∀ z ∈ Finset.range R.natDegree,
        unitTwistedSliceReal R H K 1 z =
          (polyPrimitiveTotient R : ℝ) * diagSliceSum R H K z +
            ∑ F ∈ Polynomial.monicDivisors R,
              (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
                offDiagSumTwo F H K R z := fun z _ ↦ by
      rw [unitTwistedSliceReal_eq_diag_add_offDiag hR hH hK 1 z, ite_eq_left rfl]
      congr 1
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [offDiagSumTwo_eq_twisted, Units.val_one]
    rw [Finset.sum_congr rfl hz_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range R.natDegree)]
    have hsum_F : ∑ F ∈ Polynomial.monicDivisors R,
          ∑ z ∈ Finset.range R.natDegree,
            (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
              offDiagSumTwo F H K R z =
        ∑ F ∈ Polynomial.monicDivisors R,
          (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
            ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_F]
    field_simp [hφs_pos.ne']
  -- 3. Bound the cumulative off-diagonal sum (`2 * 11 = 22 * ErrOff`):
  have hoff_cum_le : |2 * ((polyPrimitiveTotient R : ℝ))⁻¹ *
        ∑ F ∈ Polynomial.monicDivisors R,
          (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
            ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z| ≤ 22 * ErrOff := by
    have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) :=
      Nat.cast_pos.mpr (lt_trans zero_lt_one Finite.one_lt_card)
    have hR_half : (Nat.card Fq : ℝ) ^ ((R.natDegree : ℝ) / 2) =
        (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hR.polyNorm, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      congr 1; ring
    have hF_term : ∀ F ∈ Polynomial.monicDivisors R,
        |(polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
            ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z| ≤
          |(polyMoebius (R /ₘ F) : ℝ)| *
            (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
              (Polynomial.polyNorm (H * K) : ℝ)) := fun F hF ↦ by
      obtain ⟨hFm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hF
      have hF_pos : (0 : ℝ) < (Polynomial.polyNorm F : ℝ) :=
        Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hFm.ne_zero)
      have hdiv1 : (Polynomial.polyTotient F : ℝ) / (Polynomial.polyNorm F : ℝ) ≤ 1 :=
        (div_le_one hF_pos).mpr (by exact_mod_cast Polynomial.polyTotient_le_polyNorm F)
      have hsum_nn : 0 ≤ ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z :=
        Finset.sum_nonneg fun z _ ↦ by
          rw [offDiagSumTwo_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [abs_mul, abs_mul,
        abs_of_nonneg (a := (Polynomial.polyTotient F : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (a := ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z) hsum_nn,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hb := sum_range_offDiagSumTwo_le (R := R) hFm hH hK R.natDegree
      rw [hR_half] at hb
      calc (Polynomial.polyTotient F : ℝ) *
            ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z
        _ ≤ (Polynomial.polyTotient F : ℝ) *
              (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
                (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) :=
              mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
        _ = ((Polynomial.polyTotient F : ℝ) / (Polynomial.polyNorm F : ℝ)) *
              (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
                (Polynomial.polyNorm (H * K) : ℝ)) := by ring
        _ ≤ 1 * (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
              (Polynomial.polyNorm (H * K) : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiv1 (by positivity)
        _ = _ := one_mul _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (polyPrimitiveTotient R : ℝ)⁻¹)]
    have hsum_le : |∑ F ∈ Polynomial.monicDivisors R,
          (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
            ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z| ≤
        (2 : ℝ) ^ polyOmega R *
          (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
            (Polynomial.polyNorm (H * K) : ℝ)) := by
      calc |∑ F ∈ Polynomial.monicDivisors R, _|
        _ ≤ ∑ F ∈ Polynomial.monicDivisors R, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ F ∈ Polynomial.monicDivisors R,
              |(polyMoebius (R /ₘ F) : ℝ)| *
                (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
                  (Polynomial.polyNorm (H * K) : ℝ)) := Finset.sum_le_sum hF_term
        _ = (∑ F ∈ Polynomial.monicDivisors R, |(polyMoebius (R /ₘ F) : ℝ)|) * _ :=
              (Finset.sum_mul _ _ _).symm
        _ = _ := by rw [sum_monicDivisors_abs_moebius_div hR]
    calc 2 * (polyPrimitiveTotient R : ℝ)⁻¹ * |∑ F ∈ Polynomial.monicDivisors R, _|
      _ ≤ 2 * (polyPrimitiveTotient R : ℝ)⁻¹ *
            ((2 : ℝ) ^ polyOmega R *
              (11 * (R.natDegree : ℝ) * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
                (Polynomial.polyNorm (H * K) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 22 * ErrOff := by dsimp only [ErrOff]; ring
  -- 4. Bound the diagonal main-term discrepancy via `MainTermLemma`:
  let m := (R.natDegree - (H.natDegree + K.natDegree) + 1) / 2
  have hdiag_le : |2 * (∑ z ∈ Finset.range R.natDegree, diagSliceSum R H K z) -
        HKinv * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))| ≤
      HKinv * (18 * Real.log ((polyOmega R : ℝ) + 2) + 1) +
        2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [sum_range_diagSliceSum_eq hH hK hcopR hcopHK hdeg]
    let Sm := ∑ M ∈ (monicPolysLt Fq m).filter (fun M ↦ IsCoprime R (M * 1)),
      (Polynomial.polyNorm M : ℝ)⁻¹
    let ρ := (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)
    have hSm_b := abs_sum_monicPolysLt_filter_inv_polyNorm_sub_le (H := (1 : Fq[X])) hR
      isCoprime_one_right m
    change |Sm - ρ * (m : ℝ)| ≤ 9 * Real.log ((polyOmega R : ℝ) + 2) +
      (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(m : ℝ)) at hSm_b
    have h2m_ge : R.natDegree - (H.natDegree + K.natDegree) ≤ 2 * m := by dsimp only [m]; omega
    have h2m_le : 2 * m ≤ R.natDegree - (H.natDegree + K.natDegree) + 1 := by dsimp only [m]; omega
    have hpar_abs : |2 * (m : ℝ) -
        ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))| ≤ 1 := by
      have h1 : ((R.natDegree - (H.natDegree + K.natDegree) : ℕ) : ℝ) =
          (R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ) := by
        rw [Nat.cast_sub hdeg.le, Nat.cast_add]; ring
      have hge_r : ((R.natDegree - (H.natDegree + K.natDegree) : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast h2m_ge
      have hle_r : 2 * (m : ℝ) ≤ ((R.natDegree - (H.natDegree + K.natDegree) : ℕ) : ℝ) + 1 := by
        exact_mod_cast h2m_le
      rw [abs_le]; constructor <;> linarith
    have hρ_le1 : |ρ| ≤ 1 := by
      dsimp only [ρ]
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hR.ne_zero))).mpr
        (by exact_mod_cast Polynomial.polyTotient_le_polyNorm R)
    have hsplit_d : 2 * (HKinv * Sm) -
        HKinv * ρ * ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) =
        HKinv * (2 * (Sm - ρ * (m : ℝ)) +
          ρ * (2 * (m : ℝ) - ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)))) := by
      ring
    change |2 * (HKinv * Sm) -
      HKinv * ρ * ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))| ≤ _
    rw [hsplit_d, abs_mul, abs_of_nonneg (by dsimp only [HKinv]; positivity)]
    have hinner_b : |2 * (Sm - ρ * (m : ℝ)) +
          ρ * (2 * (m : ℝ) - ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)))| ≤
        18 * Real.log ((polyOmega R : ℝ) + 2) + 1 +
          2 * (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(m : ℝ)) := by
      have h_a := abs_add_le (2 * (Sm - ρ * (m : ℝ)))
        (ρ * (2 * (m : ℝ) - ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))))
      rw [abs_mul (2 : ℝ), abs_of_nonneg (a := (2 : ℝ)) two_pos.le, abs_mul ρ] at h_a
      have h_p : |ρ| * |2 * (m : ℝ) -
          ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))| ≤ 1 * 1 :=
        mul_le_mul hρ_le1 hpar_abs (abs_nonneg _) zero_le_one
      linarith
    have htail_le : HKinv * ((Nat.card Fq : ℝ) ^ (-(m : ℝ))) ≤
        (Polynomial.polyNorm (H * K) : ℝ) * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) :=
        by exact_mod_cast (Nat.one_le_of_lt (Finite.one_lt_card (α := Fq)))
      have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := lt_of_lt_of_le zero_lt_one hq1
      have hHK_eq : HKinv =
          (Nat.card Fq : ℝ) ^ (-((H.natDegree : ℝ) + (K.natDegree : ℝ)) / 2) := by
        dsimp only [HKinv]
        rw [(hH.mul hK).polyNorm, hH.natDegree_mul hK, Nat.cast_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul hq_pos.le, Nat.cast_add]
        congr 1; ring
      have hR_eq : (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) =
          (Nat.card Fq : ℝ) ^ (-(R.natDegree : ℝ) / 2) := by
        rw [hR.polyNorm, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 1; ring
      have hHK_ge1 : (1 : ℝ) ≤ (Polynomial.polyNorm (H * K) : ℝ) := by
        exact_mod_cast Polynomial.one_le_polyNorm (hH.mul hK).ne_zero
      have hexp_le : -((H.natDegree : ℝ) + (K.natDegree : ℝ)) / 2 + (-(m : ℝ)) ≤
          -(R.natDegree : ℝ) / 2 := by
        have hge_r : ((R.natDegree - (H.natDegree + K.natDegree) : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
          exact_mod_cast h2m_ge
        rw [Nat.cast_sub hdeg.le, Nat.cast_add] at hge_r
        linarith
      calc HKinv * (Nat.card Fq : ℝ) ^ (-(m : ℝ))
        _ = (Nat.card Fq : ℝ) ^ (-((H.natDegree : ℝ) + (K.natDegree : ℝ)) / 2 + (-(m : ℝ))) := by
              rw [hHK_eq, ← Real.rpow_add hq_pos]
        _ ≤ (Nat.card Fq : ℝ) ^ (-(R.natDegree : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
        _ = 1 * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← hR_eq, one_mul]
        _ ≤ (Polynomial.polyNorm (H * K) : ℝ) * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hHK_ge1 (by positivity)
    calc HKinv * |2 * (Sm - ρ * (m : ℝ)) +
          ρ * (2 * (m : ℝ) - ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)))|
      _ ≤ HKinv * (18 * Real.log ((polyOmega R : ℝ) + 2) + 1 +
            2 * (2 : ℝ) ^ polyOmega R * (Nat.card Fq : ℝ) ^ (-(m : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner_b (by dsimp only [HKinv]; positivity)
      _ = HKinv * (18 * Real.log ((polyOmega R : ℝ) + 2) + 1) +
            2 * (2 : ℝ) ^ polyOmega R * (HKinv * (Nat.card Fq : ℝ) ^ (-(m : ℝ))) := by ring
      _ ≤ HKinv * (18 * Real.log ((polyOmega R : ℝ) + 2) + 1) +
            2 * (2 : ℝ) ^ polyOmega R *
              ((Polynomial.polyNorm (H * K) : ℝ) *
                (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_le (by positivity))
      _ = _ := by ring
  -- 5. Assemble truncated diagonal + truncated off-diagonal + boundary slices:
  have hlog2_le : Real.log 2 ≤ Real.log ((polyOmega R : ℝ) + 2) :=
    Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (polyOmega R)])
  have hone_le_2log : (1 : ℝ) ≤ 2 * Real.log ((polyOmega R : ℝ) + 2) := by
    linarith [Real.log_two_gt_d9]
  have hdiff_eq : twistedSecondMomentTwo R H K -
        ((HKinv * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ) =
      (((2 * (∑ z ∈ Finset.range R.natDegree, diagSliceSum R H K z) -
          HKinv * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))) +
        2 * ((polyPrimitiveTotient R : ℝ))⁻¹ *
          ∑ F ∈ Polynomial.monicDivisors R,
            (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
              ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z : ℝ) : ℂ) + RemBnd := by
    rw [twistedSecondMomentTwo_decomp hR hd1]
    have htr_c := congrArg (Complex.ofReal : ℝ → ℂ) htrunc_split
    push_cast at htr_c ⊢
    dsimp only [RemBnd]
    linear_combination htr_c
  change ‖twistedSecondMomentTwo R H K -
    ((HKinv * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
      ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤ _
  rw [hdiff_eq]
  have hnorm_split : ‖(((2 * (∑ z ∈ Finset.range R.natDegree, diagSliceSum R H K z) -
          HKinv * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))) +
        2 * ((polyPrimitiveTotient R : ℝ))⁻¹ *
          ∑ F ∈ Polynomial.monicDivisors R,
            (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
              ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z : ℝ) : ℂ) + RemBnd‖ ≤
      |2 * (∑ z ∈ Finset.range R.natDegree, diagSliceSum R H K z) -
          HKinv * ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))| +
        |2 * ((polyPrimitiveTotient R : ℝ))⁻¹ *
          ∑ F ∈ Polynomial.monicDivisors R,
            (polyMoebius (R /ₘ F) : ℝ) * (Polynomial.polyTotient F : ℝ) *
              ∑ z ∈ Finset.range R.natDegree, offDiagSumTwo F H K R z| + ‖RemBnd‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_add_le _ _
  have h16_le : 16 * HKinv ≤ 32 * HKinv * Real.log ((polyOmega R : ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_left hone_le_2log
      (show 0 ≤ 16 * HKinv by dsimp only [HKinv]; positivity)
    linarith
  dsimp only [HKinv, ErrOff] at hdiag_le hoff_cum_le hBnd_le hnorm_split h16_le ⊢
  linarith

/-- **Explicit deterministic single-twist moment error bound**: for any finite field `Fq` and
monic polynomials `R, H : Fq[X]` with `0 < polyPrimitiveTotient R`, `IsCoprime R H`, and
`H.natDegree < R.natDegree`, the central single-twist second moment `twistedSecondMomentOne R H`
differs from `|H|^(-1/2) * (φ(R) / |R|) * (deg(R) - deg(H))` by at most
`50 * |H|^(-1/2) * log(ω(R) + 2) + 2 * 2^ω(R) * |H| * |R|^(-1/2) +
67 * (2^ω(R) * |R|^(1/2) * deg(R) / φ*(R)) * |H|`. -/
theorem norm_twistedSecondMomentOne_sub_le_explicit {R H : Fq[X]} (hR : R.Monic) (hH : H.Monic)
    (hφs : 0 < polyPrimitiveTotient R) (hcopR : IsCoprime R H)
    (hdeg : H.natDegree < R.natDegree) :
    ‖twistedSecondMomentOne R H -
        ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
          ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
          ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
      50 * (Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.log ((polyOmega R : ℝ) + 2) +
        2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm H : ℝ) *
          (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) +
        67 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
          (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) *
          (Polynomial.polyNorm H : ℝ) := by
  rw [twistedSecondMomentOne_eq_two]
  have hb := norm_twistedSecondMomentTwo_sub_le_explicit hR hH monic_one hφs
    (by simpa only [mul_one] using hcopR) isCoprime_one_right
    (by simpa only [natDegree_one, add_zero] using hdeg)
  simpa only [mul_one, natDegree_one, Nat.cast_zero, sub_zero] using hb

end MomentAssembly

end Papers.arxiv_2306_08493
