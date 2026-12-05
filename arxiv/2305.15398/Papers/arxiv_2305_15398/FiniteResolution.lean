module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15398.AlgebraicStructure
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite Resolution of Pauli Expectations for $t$-Doped Stabilizer States

This module formalizes Section 2 Eq. (272) and Appendix C.4 (L434–537) of Leone, Oliviero, and
Hamma, *Learning $t$-doped stabilizer states* (`arXiv:2305.15398`):
- Exact single-qubit $T$-gate conjugation on Pauli matrices (`placedPhaseT_conj_pauliMat`) and
  closure of `IsTDopedUnitary` under multiplication and inversion (`IsTDopedUnitary.inv`),
- The Galois-norm $\mathbb{Z}[\sqrt{2}]$ expansion for $t$-doped Clifford+$T$ circuits, proving
  the sharp finite-resolution bounds:
  - $|\mathrm{tr}(P \psi_t)| \ge (\sqrt{2})^{-3t} = 2^{-3t/2}$ for $P \in S_{\psi_t}$,
  - $|\mathrm{tr}(P \psi_t) - \mathrm{tr}(Q \psi_t)| \ge \frac{1}{2} 2^{-3t/2}$ whenever
    $\mathrm{tr}(P \psi_t) \neq \mathrm{tr}(Q \psi_t)$,
  - $1 - |\mathrm{tr}(P \psi_t)| \ge \frac{1}{2} 2^{-3t/2}$ for $P \notin G_{\psi_t}$,
- The discrete $\mathbb{Z}[\sqrt{2}]$ grid `zSqrtTwoGrid t` and exact finite-resolution rounding
  function `roundToGrid`,
- The paper's explicit Appendix C.4 steps: ternary Pauli expansion (Eq. (455)), Hamming-weight
  counting (Eq. (466)), elementary Liouville bound for $\sqrt{2}$ with $c(\sqrt{2}) = 1/6$
  (Eq. (500)), binomial bound on $|B(t)|$ (Eqs. (507)–(512)), and the paper's exact bounds
  Eq. (437) and Eq. (272) / Eq. (441) / Eq. (536).
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### Single-qubit $T$-gate conjugation and closure of $t$-doped unitaries -/

private theorem exp_I_pi_div_four :
    Complex.exp (Complex.I * (Real.pi / 4)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
  rw [mul_comm, Complex.exp_mul_I]
  have hinv : (Real.sqrt 2 : ℝ) / 2 = (Real.sqrt 2)⁻¹ := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hpos.ne']
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h4 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hinv]
  ring

private theorem conj_exp_I_pi_div_four :
    star (Complex.exp (Complex.I * (Real.pi / 4))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) := by
  rw [exp_I_pi_div_four, star_mul', star_add, star_one, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- Identity $T_q^\dagger = T_q S_q^\dagger$ (also used in Section 4, L310 for $T^* = T S^*$). -/
theorem placedPhaseT_inv_eq {n : ℕ} (q : Fin n) :
    (placedPhaseT q)⁻¹ = placedPhaseT q * (placedPhaseS q).1⁻¹ := by
  apply Subtype.ext
  ext y x
  have hinv : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) = U.valᴴ := fun U ↦ by
    simp [star_eq_conjTranspose]
  change ((placedPhaseT q)⁻¹).val y x =
    ((placedPhaseT q).val * ((placedPhaseS q).1⁻¹).val) y x
  rw [hinv (placedPhaseT q), hinv (placedPhaseS q).1, Matrix.conjTranspose_apply,
    placedPhaseT_apply, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [placedPhaseT_apply, Matrix.conjTranspose_apply, placedPhaseS_val, phaseSUnitary_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      cases hy : y q
      · simp
      · simp only [↓reduceIte]
        rw [conj_exp_I_pi_div_four, exp_I_pi_div_four, Complex.star_def, Complex.conj_I]
        linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I_mul_I
    · simp [hyx, Ne.symm hyx]
  · intro w _ hwx
    rw [Matrix.conjTranspose_apply, placedPhaseS_val, phaseSUnitary_apply]
    simp [Ne.symm hwx]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Exact conjugation of a Pauli matrix by a single-qubit $T$-gate $T_q$:
- if $x_q = 0$, then $T_q^\dagger P T_q = P$;
- if $x_q = 1$, then $T_q^\dagger P T_q = \frac{1}{\sqrt{2}} (P \pm P^{(z_q \oplus 1)})$,
  with minus when $z_q = 0$ ($X \mapsto \frac{X - Y}{\sqrt{2}}$) and plus when $z_q = 1$
  ($Y \mapsto \frac{Y + X}{\sqrt{2}}$). -/
theorem placedPhaseT_conj_pauliMat {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    (p.1 q = 0 →
      (placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val = pauliMat p) ∧
    (p.1 q = 1 →
      (placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (pauliMat p + ((if p.2 q = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) •
            pauliMat (p.1, p.2 + Pi.single q 1))) := by
  have hEntry : ∀ y z : Fin n → Bool,
      ((placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val) y z =
        (if y q then star (Complex.exp (Complex.I * (Real.pi / 4))) else 1) *
          pauliMat p y z *
          (if z q then Complex.exp (Complex.I * (Real.pi / 4)) else 1) := by
    intro y z
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · simp only [Matrix.conjTranspose_apply, placedPhaseT_apply, ↓reduceIte]
        cases y q <;> simp
      · intro w _ hwy; simp [Matrix.conjTranspose_apply, placedPhaseT_apply, hwy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro w _ hwz; simp [placedPhaseT_apply, hwz]
    · intro h; exact absurd (Finset.mem_univ z) h
  constructor
  · intro hxq
    ext y z
    rw [hEntry y z, pauliMat_apply]
    by_cases hzy : z = y + vecToBool p.1
    · subst hzy
      simp only [↓reduceIte]
      have hzq : (y + vecToBool p.1) q = y q := by
        simp [vecToBool_apply, hxq, zmodToBool_zero, Bool.add_eq_xor]
      rw [hzq]
      cases y q
      · simp
      · simp only [↓reduceIte]
        rw [conj_exp_I_pi_div_four, exp_I_pi_div_four]
        have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; rfl
        have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)) = 1 := by
          calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                  (1 - Complex.I * Complex.I) := by ring
            _ = (2 : ℂ)⁻¹ * (1 - (-1)) := by rw [hs2, Complex.I_mul_I]
            _ = 1 := by norm_num
        calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)) *
                (Complex.I ^ yCount p *
                  (signVal (vecToBool p.2 ⬝ᵥ (y + vecToBool p.1)) : ℂ)) := by ring
          _ = Complex.I ^ yCount p * (signVal (vecToBool p.2 ⬝ᵥ (y + vecToBool p.1)) : ℂ) := by
                rw [h1, one_mul]
    · simp [hzy]
  · intro hxq
    have hdot_add : ∀ z : Fin n → Bool,
        vecToBool (p.2 + Pi.single q 1) ⬝ᵥ z = Bool.xor (vecToBool p.2 ⬝ᵥ z) (z q) := fun z ↦ by
      rw [vecToBool_add, add_dotProduct, vecToBool_single_dotProduct, Bool.add_eq_xor]
    ext y z
    rw [hEntry y z, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, pauliMat_apply, pauliMat_apply]
    by_cases hzy : z = y + vecToBool p.1
    · subst hzy
      simp only [↓reduceIte]
      have hzq : (y + vecToBool p.1) q = !(y q) := by
        simp [vecToBool_apply, hxq, zmodToBool_one, Bool.add_eq_xor]
      rcases zmod2_eq_zero_or_one (p.2 q) with hzq0 | hzq1
      · have hyc := yCount_add_single_snd_of_zero q p hxq hzq0
        rw [hzq0, hyc, pow_succ, hdot_add, signVal_xor, Complex.ofReal_mul, hzq]
        cases y q
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, signVal_true,
            exp_I_pi_div_four, Complex.ofReal_one, Complex.ofReal_neg, one_mul, mul_one,
            mul_neg, neg_mul]
          ring
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, signVal_false,
            conj_exp_I_pi_div_four, Complex.ofReal_one, Complex.ofReal_neg, one_mul, mul_one,
            neg_mul]
          ring
      · have hyc := yCount_add_single_snd_of_one q p hxq hzq1
        have h10 : ¬((1 : ZMod 2) = 0) := by decide
        rw [hzq1, hyc, pow_succ, hdot_add, signVal_xor, Complex.ofReal_mul, hzq]
        simp only [h10, ↓reduceIte, Complex.ofReal_one, one_mul]
        cases y q
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, signVal_true,
            exp_I_pi_div_four, Complex.ofReal_one, Complex.ofReal_neg, one_mul, mul_one, mul_neg]
          linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.I ^ yCount (p.1, p.2 + Pi.single q 1)) *
            (signVal (vecToBool p.2 ⬝ᵥ (y + vecToBool p.1)) : ℂ) * Complex.I_mul_I
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, signVal_false,
            conj_exp_I_pi_div_four, Complex.ofReal_one, mul_one]
          linear_combination -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (Complex.I ^ yCount (p.1, p.2 + Pi.single q 1)) *
            (signVal (vecToBool p.2 ⬝ᵥ (y + vecToBool p.1)) : ℂ) * Complex.I_mul_I
    · simp [hzy]

/-- Right multiplication of a $t$-doped unitary by a Clifford unitary stays $t$-doped. -/
theorem IsTDopedUnitary.mul_right_clifford {n t : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsTDopedUnitary t U)
    (C : cliffordGroup n) : IsTDopedUnitary t (U * C.1) := by
  induction hU with
  | clifford D => exact .clifford (D * C)
  | mul_clifford D _ ih => rw [mul_assoc]; exact .mul_clifford D ih
  | mul_phaseT q _ ih => rw [mul_assoc]; exact .mul_phaseT q ih

/-- Product of a $t_1$-doped unitary and a $t_2$-doped unitary is $(t_1 + t_2)$-doped. -/
theorem IsTDopedUnitary.mul {n t₁ t₂ : ℕ}
    {U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (h₁ : IsTDopedUnitary t₁ U₁) (h₂ : IsTDopedUnitary t₂ U₂) :
    IsTDopedUnitary (t₁ + t₂) (U₁ * U₂) := by
  induction h₁ with
  | clifford C => simpa using IsTDopedUnitary.mul_clifford C h₂
  | mul_clifford C _ ih => rw [mul_assoc]; exact .mul_clifford C ih
  | mul_phaseT q _ ih =>
      rw [Nat.succ_add, mul_assoc]
      exact .mul_phaseT q ih

/-- Inverse (adjoint) of a $t$-doped Clifford+$T$ unitary is again a $t$-doped Clifford+$T$
unitary (using $T^\dagger = T S^\dagger$). -/
theorem IsTDopedUnitary.inv {n t : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsTDopedUnitary t U) : IsTDopedUnitary t U⁻¹ := by
  induction hU with
  | clifford C => exact .clifford C⁻¹
  | mul_clifford C _ ih =>
      rw [_root_.mul_inv_rev]
      exact ih.mul_right_clifford C⁻¹
  | mul_phaseT q _ ih =>
      rw [_root_.mul_inv_rev, placedPhaseT_inv_eq]
      exact ih.mul (.mul_phaseT q (.clifford (placedPhaseS q)⁻¹))

/-! ### Galois-norm $\mathbb{Z}[\sqrt{2}]$ expansion and sharp finite resolution -/

/-- **Galois-norm $\mathbb{Z}[\sqrt{2}]$ Pauli expansion**:
for any $t$-doped Clifford+$T$ unitary $U$ and Pauli $P$, $\sqrt{2}^t U^\dagger P U$ expands as
$\sum_Q (a_Q + b_Q \sqrt{2}) Q$ with $a_Q, b_Q \in \mathbb{Z}$ and
$\sum_Q (|a_Q| + |b_Q| \sqrt{2}) \le 2^t$. -/
theorem exists_zSqrtTwo_pauli_expansion {n t : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsTDopedUnitary t U) (p : PauliLabel n) :
    ∃ a b : PauliLabel n → ℤ,
      ((Real.sqrt 2 ^ t : ℝ) : ℂ) • (U.valᴴ * pauliMat p * U.val) =
        ∑ q : PauliLabel n,
          (((a q : ℝ) + (b q : ℝ) * Real.sqrt 2 : ℝ) : ℂ) • pauliMat q ∧
      ∑ q : PauliLabel n, (|(a q : ℝ)| + |(b q : ℝ)| * Real.sqrt 2) ≤ (2 : ℝ) ^ t := by
  induction hU generalizing p with
  | clifford C =>
      let s : ℤ := if cliffordConjSign C p = 1 then 1 else -1
      have hs : (s : ℝ) = cliffordConjSign C p := by
        rcases cliffordConjSign_eq_pm_one C p with h | h <;> simp only [s, h] <;> norm_num
      refine ⟨Pi.single (cliffordConjLabel C p) s, 0, ?_, ?_⟩
      · rw [pow_zero, Complex.ofReal_one, one_smul, cliffordConj_eq C p]
        rw [Finset.sum_eq_single (cliffordConjLabel C p)]
        · simp [hs]
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (cliffordConjLabel C p)]
        · simp only [Pi.single_eq_same, Pi.zero_apply, Int.cast_zero, abs_zero, zero_mul,
            add_zero, pow_zero]
          rcases cliffordConjSign_eq_pm_one C p with h | h <;> simp only [s, h] <;> norm_num
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · intro h; exact absurd (Finset.mem_univ _) h
  | mul_clifford C hU ih =>
      obtain ⟨a, b, hexp, hnorm⟩ := ih (cliffordConjLabel C p)
      let s : ℤ := if cliffordConjSign C p = 1 then 1 else -1
      have hs : (s : ℝ) = cliffordConjSign C p := by
        rcases cliffordConjSign_eq_pm_one C p with h | h <;> simp only [s, h] <;> norm_num
      have hsabs : |(s : ℝ)| = 1 := by
        rcases cliffordConjSign_eq_pm_one C p with h | h <;> simp only [s, h] <;> norm_num
      refine ⟨fun q ↦ s * a q, fun q ↦ s * b q, ?_, ?_⟩
      · rename_i t' U'
        have hstep : ((C.1 * U').valᴴ * pauliMat p * (C.1 * U').val) =
            (cliffordConjSign C p : ℂ) • (U'.valᴴ * pauliMat (cliffordConjLabel C p) * U'.val) := by
          change (C.1.val * U'.val)ᴴ * pauliMat p * (C.1.val * U'.val) = _
          calc (C.1.val * U'.val)ᴴ * pauliMat p * (C.1.val * U'.val)
              = U'.valᴴ * (C.1.valᴴ * pauliMat p * C.1.val) * U'.val := by
                  rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
            _ = U'.valᴴ * ((cliffordConjSign C p : ℂ) • pauliMat (cliffordConjLabel C p)) *
                  U'.val := by rw [cliffordConj_eq C p]
            _ = (cliffordConjSign C p : ℂ) •
                  (U'.valᴴ * pauliMat (cliffordConjLabel C p) * U'.val) := by
                  rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [hstep, smul_comm, hexp, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [smul_smul, ← Complex.ofReal_mul]
        congr 2
        push_cast
        rw [hs]
        ring
      · refine le_trans ?_ hnorm
        refine Finset.sum_le_sum fun q _ ↦ ?_
        push_cast
        rw [abs_mul, abs_mul, hsabs, one_mul, one_mul]
  | mul_phaseT q hU ih =>
      rename_i t' U'
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hstep : ((placedPhaseT q * U').valᴴ * pauliMat p * (placedPhaseT q * U').val) =
          U'.valᴴ * ((placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val) * U'.val := by
        have hmul : (placedPhaseT q * U').val = (placedPhaseT q).val * U'.val := rfl
        rw [hmul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rcases zmod2_eq_zero_or_one (p.1 q) with hxq | hxq
      · obtain ⟨a, b, hexp, hnorm⟩ := ih p
        refine ⟨fun r ↦ 2 * b r, fun r ↦ a r, ?_, ?_⟩
        · rw [hstep, (placedPhaseT_conj_pauliMat q p).1 hxq, pow_succ, Complex.ofReal_mul,
            mul_comm, mul_smul, hexp, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          push_cast
          calc Real.sqrt 2 * ((a r : ℝ) + (b r : ℝ) * Real.sqrt 2)
              = (b r : ℝ) * (Real.sqrt 2 * Real.sqrt 2) + (a r : ℝ) * Real.sqrt 2 := by ring
            _ = 2 * (b r : ℝ) + (a r : ℝ) * Real.sqrt 2 := by rw [hsq2]; ring
        · have hle2 : Real.sqrt 2 ≤ 2 := by
            have : (Real.sqrt 2) ^ 2 ≤ 2 ^ 2 := by
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          calc _ = ∑ r : PauliLabel n, Real.sqrt 2 * (|(a r : ℝ)| + |(b r : ℝ)| * Real.sqrt 2) := by
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  push_cast
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                  calc 2 * |(b r : ℝ)| + |(a r : ℝ)| * Real.sqrt 2
                      = (Real.sqrt 2 * Real.sqrt 2) * |(b r : ℝ)| + |(a r : ℝ)| * Real.sqrt 2 := by
                          rw [hsq2]
                    _ = Real.sqrt 2 * (|(a r : ℝ)| + |(b r : ℝ)| * Real.sqrt 2) := by ring
            _ = Real.sqrt 2 * ∑ r : PauliLabel n, (|(a r : ℝ)| + |(b r : ℝ)| * Real.sqrt 2) := by
                  rw [Finset.mul_sum]
            _ ≤ 2 * (2 : ℝ) ^ t' := by
                  have hnn : 0 ≤ ∑ r : PauliLabel n, (|(a r : ℝ)| + |(b r : ℝ)| * Real.sqrt 2) :=
                    Finset.sum_nonneg fun _ _ ↦ by positivity
                  exact mul_le_mul hle2 hnorm hnn (by norm_num)
            _ = (2 : ℝ) ^ (t' + 1) := by rw [pow_succ, mul_comm]
      · let p' : PauliLabel n := (p.1, p.2 + Pi.single q 1)
        let s : ℤ := if p.2 q = 0 then -1 else 1
        have hs : (s : ℝ) = if p.2 q = 0 then -1 else 1 := by
          by_cases h : p.2 q = 0 <;> simp [s, h]
        have hsabs : |(s : ℝ)| = 1 := by
          by_cases h : p.2 q = 0 <;> simp [s, h]
        obtain ⟨a₁, b₁, hexp₁, hnorm₁⟩ := ih p
        obtain ⟨a₂, b₂, hexp₂, hnorm₂⟩ := ih p'
        refine ⟨fun r ↦ a₁ r + s * a₂ r, fun r ↦ b₁ r + s * b₂ r, ?_, ?_⟩
        · have hT := (placedPhaseT_conj_pauliMat q p).2 hxq
          have hpos : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hmul_sqrt : ((Real.sqrt 2 : ℝ) : ℂ) •
              ((placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val) =
              pauliMat p + (s : ℂ) • pauliMat p' := by
            rw [hT, smul_smul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', Complex.ofReal_one, one_smul]
            congr 2
            exact_mod_cast hs.symm
          rw [hstep, pow_succ, Complex.ofReal_mul, mul_smul]
          have hpull : ((Real.sqrt 2 : ℝ) : ℂ) •
              (U'.valᴴ * ((placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val) * U'.val) =
              U'.valᴴ * pauliMat p * U'.val + (s : ℂ) • (U'.valᴴ * pauliMat p' * U'.val) := by
            calc _ = U'.valᴴ * (((Real.sqrt 2 : ℝ) : ℂ) •
                    ((placedPhaseT q).valᴴ * pauliMat p * (placedPhaseT q).val)) * U'.val := by
                    rw [Matrix.mul_smul, Matrix.smul_mul]
              _ = U'.valᴴ * (pauliMat p + (s : ℂ) • pauliMat p') * U'.val := by rw [hmul_sqrt]
              _ = U'.valᴴ * pauliMat p * U'.val + (s : ℂ) • (U'.valᴴ * pauliMat p' * U'.val) := by
                    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hpull, smul_add, smul_comm ((Real.sqrt 2 ^ t' : ℝ) : ℂ), hexp₁, hexp₂,
            Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [smul_smul, ← add_smul]
          congr 1
          push_cast
          ring
        · calc ∑ r : PauliLabel n,
                (|((a₁ r + s * a₂ r : ℤ) : ℝ)| + |((b₁ r + s * b₂ r : ℤ) : ℝ)| * Real.sqrt 2)
              ≤ ∑ r : PauliLabel n,
                  ((|(a₁ r : ℝ)| + |(b₁ r : ℝ)| * Real.sqrt 2) +
                    (|(a₂ r : ℝ)| + |(b₂ r : ℝ)| * Real.sqrt 2)) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                push_cast
                have h1 : |(a₁ r : ℝ) + (s : ℝ) * (a₂ r : ℝ)| ≤ |(a₁ r : ℝ)| + |(a₂ r : ℝ)| := by
                  calc _ ≤ |(a₁ r : ℝ)| + |(s : ℝ) * (a₂ r : ℝ)| := abs_add_le _ _
                    _ = |(a₁ r : ℝ)| + |(a₂ r : ℝ)| := by rw [abs_mul, hsabs, one_mul]
                have h2 : |(b₁ r : ℝ) + (s : ℝ) * (b₂ r : ℝ)| ≤ |(b₁ r : ℝ)| + |(b₂ r : ℝ)| := by
                  calc _ ≤ |(b₁ r : ℝ)| + |(s : ℝ) * (b₂ r : ℝ)| := abs_add_le _ _
                    _ = |(b₁ r : ℝ)| + |(b₂ r : ℝ)| := by rw [abs_mul, hsabs, one_mul]
                nlinarith [Real.sqrt_nonneg 2]
            _ = (∑ r : PauliLabel n, (|(a₁ r : ℝ)| + |(b₁ r : ℝ)| * Real.sqrt 2)) +
                (∑ r : PauliLabel n, (|(a₂ r : ℝ)| + |(b₂ r : ℝ)| * Real.sqrt 2)) :=
                  Finset.sum_add_distrib
            _ ≤ (2 : ℝ) ^ t' + (2 : ℝ) ^ t' := add_le_add hnorm₁ hnorm₂
            _ = (2 : ℝ) ^ (t' + 1) := by rw [pow_succ]; ring

/-- The canonical finite $\mathbb{Z}[\sqrt{2}]$ grid containing all Pauli expectation values of
$t$-doped stabilizer states (depending only on $t$, independent of $n$ and $|\psi_t\rangle$). -/
def zSqrtTwoGrid (t : ℕ) : Set ℝ :=
  { μ : ℝ | ∃ a b : ℤ,
      |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 ≤ (2 : ℝ) ^ t ∧
      μ = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t }

/-- Every Pauli expectation value of a $t$-doped stabilizer state lies in `zSqrtTwoGrid t`. -/
theorem pauliExpect_mem_zSqrtTwoGrid {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    (p : PauliLabel n) : pauliExpect ψ p ∈ zSqrtTwoGrid t := by
  obtain ⟨U, hU, rfl⟩ := hψ
  obtain ⟨a, b, hexp, hnorm⟩ := exists_zSqrtTwo_pauli_expansion hU p
  have hket0 : IsStabilizerState (ket (0 : Fin n → Bool)) := ⟨1, by simp⟩
  let ε : PauliLabel n → ℤ := fun q ↦
    if pauliExpect (ket (0 : Fin n → Bool)) q = 1 then 1
    else if pauliExpect (ket (0 : Fin n → Bool)) q = -1 then -1 else 0
  have hε_eq : ∀ q : PauliLabel n, (ε q : ℝ) = pauliExpect (ket (0 : Fin n → Bool)) q := fun q ↦ by
    rcases pauliExpect_mem_neg_one_zero_one_of_isStabilizerState hket0 q with h | h | h <;>
      simp only [ε, h] <;> norm_num
  have hε_abs : ∀ q : PauliLabel n, |(ε q : ℝ)| ≤ 1 := fun q ↦ by
    rcases pauliExpect_mem_neg_one_zero_one_of_isStabilizerState hket0 q with h | h | h <;>
      simp only [ε, h] <;> norm_num
  refine ⟨∑ q : PauliLabel n, a q * ε q, ∑ q : PauliLabel n, b q * ε q, ?_, ?_⟩
  · calc |((∑ q : PauliLabel n, a q * ε q : ℤ) : ℝ)| +
            |((∑ q : PauliLabel n, b q * ε q : ℤ) : ℝ)| * Real.sqrt 2
        ≤ (∑ q : PauliLabel n, |(a q : ℝ) * (ε q : ℝ)|) +
            (∑ q : PauliLabel n, |(b q : ℝ) * (ε q : ℝ)|) * Real.sqrt 2 := by
          push_cast
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : PauliLabel n, (|(a q : ℝ)| + |(b q : ℝ)| * Real.sqrt 2) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h1 : |(a q : ℝ)| * |(ε q : ℝ)| ≤ |(a q : ℝ)| :=
            mul_le_of_le_one_right (abs_nonneg _) (hε_abs q)
          have h2 : |(b q : ℝ)| * |(ε q : ℝ)| ≤ |(b q : ℝ)| :=
            mul_le_of_le_one_right (abs_nonneg _) (hε_abs q)
          nlinarith [Real.sqrt_nonneg 2]
      _ ≤ (2 : ℝ) ^ t := hnorm
  · have htr : ((Real.sqrt 2 ^ t : ℝ) : ℂ) * (pauliExpect (unitaryEquiv U (ket 0)) p : ℂ) =
        ∑ q : PauliLabel n,
          (((a q : ℝ) + (b q : ℝ) * Real.sqrt 2 : ℝ) : ℂ) *
            (pauliExpect (ket (0 : Fin n → Bool)) q : ℂ) := by
      rw [← trace_pauliMat_mul_pureState, pureState_unitaryEquiv]
      have hcyc : (pauliMat p * (U.val * pureState (ket (0 : Fin n → Bool)) * U.valᴴ)).trace =
          ((U.valᴴ * pauliMat p * U.val) * pureState (ket (0 : Fin n → Bool))).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hcyc, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hexp, Finset.sum_mul,
        Matrix.trace_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliMat_mul_pureState]
    have hreal : Real.sqrt 2 ^ t * pauliExpect (unitaryEquiv U (ket 0)) p =
        ((∑ q : PauliLabel n, a q * ε q : ℤ) : ℝ) +
          ((∑ q : PauliLabel n, b q * ε q : ℤ) : ℝ) * Real.sqrt 2 := by
      have hre := congrArg Complex.re htr
      simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hε_eq q]
      ring
    have hpos : (0 : ℝ) < Real.sqrt 2 ^ t := by positivity
    rw [eq_div_iff hpos.ne', mul_comm]
    exact hreal

/-- Core Galois-norm lower bound in $\mathbb{Z}[\sqrt{2}]$: if $A + B\sqrt{2} \neq 0$ and
$|A| + |B|\sqrt{2} \le M$ with $M > 0$, then $|A + B\sqrt{2}| \ge M^{-1}$. -/
theorem abs_add_mul_sqrt_two_ge {A B : ℤ} {M : ℝ} (hM : 0 < M)
    (hne : (A : ℝ) + (B : ℝ) * Real.sqrt 2 ≠ 0)
    (hbound : |(A : ℝ)| + |(B : ℝ)| * Real.sqrt 2 ≤ M) :
    M⁻¹ ≤ |(A : ℝ) + (B : ℝ) * Real.sqrt 2| := by
  have hnorm_ne : A ^ 2 - 2 * B ^ 2 ≠ 0 := by
    intro h0
    have hreal : ((A : ℝ) + (B : ℝ) * Real.sqrt 2) * ((A : ℝ) - (B : ℝ) * Real.sqrt 2) = 0 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc _ = (A : ℝ) ^ 2 - (B : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = ((A ^ 2 - 2 * B ^ 2 : ℤ) : ℝ) := by rw [hsq]; push_cast; ring
        _ = 0 := by rw [h0]; simp
    rcases mul_eq_zero.mp hreal with h | h
    · exact hne h
    · have hB0 : B = 0 := by
        by_contra hB
        apply irrational_sqrt_two
        refine ⟨(A : ℚ) / (B : ℚ), ?_⟩
        have hB' : (B : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
        push_cast
        rw [div_eq_iff hB']
        linarith
      have hA0 : A = 0 := by
        rw [hB0, Int.cast_zero, zero_mul, sub_zero] at h
        exact Int.cast_eq_zero.mp h
      exact hne (by simp [hA0, hB0])
  have hnorm_ge_one : (1 : ℝ) ≤ |((A : ℝ) + (B : ℝ) * Real.sqrt 2) *
      ((A : ℝ) - (B : ℝ) * Real.sqrt 2)| := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have heq : ((A : ℝ) + (B : ℝ) * Real.sqrt 2) * ((A : ℝ) - (B : ℝ) * Real.sqrt 2) =
        ((A ^ 2 - 2 * B ^ 2 : ℤ) : ℝ) := by
      calc _ = (A : ℝ) ^ 2 - (B : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = ((A ^ 2 - 2 * B ^ 2 : ℤ) : ℝ) := by rw [hsq]; push_cast; ring
    rw [heq, ← Int.cast_abs]
    have h1 : (1 : ℤ) ≤ |A ^ 2 - 2 * B ^ 2| := Int.one_le_abs hnorm_ne
    exact_mod_cast h1
  have hconj_le : |(A : ℝ) - (B : ℝ) * Real.sqrt 2| ≤ M := by
    calc |(A : ℝ) - (B : ℝ) * Real.sqrt 2|
        ≤ |(A : ℝ)| + |(B : ℝ) * Real.sqrt 2| := abs_sub _ _
      _ = |(A : ℝ)| + |(B : ℝ)| * Real.sqrt 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ M := hbound
  rw [abs_mul] at hnorm_ge_one
  have hpos : 0 < |(A : ℝ) + (B : ℝ) * Real.sqrt 2| := abs_pos.mpr hne
  have hprod : 1 ≤ |(A : ℝ) + (B : ℝ) * Real.sqrt 2| * M :=
    hnorm_ge_one.trans (mul_le_mul_of_nonneg_left hconj_le hpos.le)
  rw [inv_le_iff_one_le_mul₀' hM]
  linarith

private theorem two_mul_sqrt_two_pow (t : ℕ) :
    (2 : ℝ) ^ t * Real.sqrt 2 ^ t = Real.sqrt 2 ^ (3 * t) := by
  have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  calc (2 : ℝ) ^ t * Real.sqrt 2 ^ t
      = (Real.sqrt 2 ^ 2) ^ t * Real.sqrt 2 ^ t := by rw [← h2]
    _ = Real.sqrt 2 ^ (2 * t) * Real.sqrt 2 ^ t := by rw [← pow_mul]
    _ = Real.sqrt 2 ^ (2 * t + t) := by rw [← pow_add]
    _ = Real.sqrt 2 ^ (3 * t) := by ring_nf

/-- Sharp lower bound on nonzero elements of `zSqrtTwoGrid t`: $|\mu| \ge (\sqrt{2})^{-3t}$. -/
theorem zSqrtTwoGrid_abs_ge {t : ℕ} {μ : ℝ} (hμ : μ ∈ zSqrtTwoGrid t) (hne : μ ≠ 0) :
    (Real.sqrt 2 ^ (3 * t))⁻¹ ≤ |μ| := by
  obtain ⟨a, b, hbound, rfl⟩ := hμ
  have hspos : (0 : ℝ) < Real.sqrt 2 ^ t := by positivity
  have hab_ne : (a : ℝ) + (b : ℝ) * Real.sqrt 2 ≠ 0 := by
    intro h0; exact hne (by rw [h0, zero_div])
  have hgal := abs_add_mul_sqrt_two_ge (by positivity : (0 : ℝ) < (2 : ℝ) ^ t) hab_ne hbound
  rw [abs_div, abs_of_pos hspos, ← two_mul_sqrt_two_pow, mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hgal (inv_nonneg.mpr hspos.le)

/-- Sharp separation between distinct elements of `zSqrtTwoGrid t`:
$|\mu_1 - \mu_2| \ge \frac{1}{2} (\sqrt{2})^{-3t}$. -/
theorem zSqrtTwoGrid_sub_abs_ge {t : ℕ} {μ₁ μ₂ : ℝ}
    (h₁ : μ₁ ∈ zSqrtTwoGrid t) (h₂ : μ₂ ∈ zSqrtTwoGrid t) (hne : μ₁ ≠ μ₂) :
    (2 * Real.sqrt 2 ^ (3 * t))⁻¹ ≤ |μ₁ - μ₂| := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := h₂
  have hspos : (0 : ℝ) < Real.sqrt 2 ^ t := by positivity
  have hdiff : ((a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t -
      ((a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t =
      (((a₁ - a₂ : ℤ) : ℝ) + ((b₁ - b₂ : ℤ) : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t := by
    push_cast; ring
  rw [hdiff]
  have hab_ne : ((a₁ - a₂ : ℤ) : ℝ) + ((b₁ - b₂ : ℤ) : ℝ) * Real.sqrt 2 ≠ 0 := by
    intro h0
    apply hne
    have : (((a₁ - a₂ : ℤ) : ℝ) + ((b₁ - b₂ : ℤ) : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t = 0 := by
      rw [h0, zero_div]
    rw [← hdiff] at this
    exact sub_eq_zero.mp this
  have hbound : |((a₁ - a₂ : ℤ) : ℝ)| + |((b₁ - b₂ : ℤ) : ℝ)| * Real.sqrt 2 ≤ 2 * (2 : ℝ) ^ t := by
    push_cast
    have ha : |(a₁ : ℝ) - (a₂ : ℝ)| ≤ |(a₁ : ℝ)| + |(a₂ : ℝ)| := abs_sub _ _
    have hb : |(b₁ : ℝ) - (b₂ : ℝ)| ≤ |(b₁ : ℝ)| + |(b₂ : ℝ)| := abs_sub _ _
    nlinarith [Real.sqrt_nonneg 2]
  have hgal := abs_add_mul_sqrt_two_ge (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ t) hab_ne hbound
  rw [abs_div, abs_of_pos hspos, ← two_mul_sqrt_two_pow, ← mul_assoc, mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hgal (inv_nonneg.mpr hspos.le)

/-- `1 ∈ zSqrtTwoGrid t` and `-1 ∈ zSqrtTwoGrid t` for every `t`. -/
theorem one_mem_zSqrtTwoGrid (t : ℕ) : (1 : ℝ) ∈ zSqrtTwoGrid t := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨2 ^ k, 0, ?_, ?_⟩
    · simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_zero, abs_zero, zero_mul, add_zero,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    · rw [← two_mul, pow_mul, h2]
      simp
  · refine ⟨0, 2 ^ k, ?_, ?_⟩
    · simp only [Int.cast_zero, abs_zero, zero_add, Int.cast_pow, Int.cast_ofNat,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
      have hs : Real.sqrt 2 ≤ 2 := by
        have : (Real.sqrt 2) ^ 2 ≤ 2 ^ 2 := by rw [h2]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      calc (2 : ℝ) ^ k * Real.sqrt 2
          ≤ (2 : ℝ) ^ (2 * k) * 2 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hs (Real.sqrt_nonneg 2)
              (by positivity)
        _ = (2 : ℝ) ^ (2 * k + 1) := by rw [pow_succ]
    · rw [pow_succ, pow_mul, h2]
      simp

theorem neg_one_mem_zSqrtTwoGrid (t : ℕ) : (-1 : ℝ) ∈ zSqrtTwoGrid t := by
  obtain ⟨a, b, hb, h1⟩ := one_mem_zSqrtTwoGrid t
  refine ⟨-a, -b, ?_, ?_⟩
  · simpa using hb
  · push_cast
    calc (-1 : ℝ) = -(((a : ℝ) + (b : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t) := by rw [← h1]
      _ = (-(a : ℝ) + -(b : ℝ) * Real.sqrt 2) / Real.sqrt 2 ^ t := by ring

/-- **Sharp nonzero Pauli expectation lower bound**:
for every $t$-doped stabilizer state $\psi_t$ and $P \in S_{\psi_t}$,
$|\mathrm{tr}(P \psi_t)| \ge (\sqrt{2})^{-3t} = 2^{-3t/2}$. -/
theorem abs_pauliExpect_ge_sharp {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    {p : PauliLabel n} (hp : pauliExpect ψ p ≠ 0) :
    (Real.sqrt 2 ^ (3 * t))⁻¹ ≤ |pauliExpect ψ p| :=
  zSqrtTwoGrid_abs_ge (pauliExpect_mem_zSqrtTwoGrid hψ p) hp

/-- **Sharp finite-resolution gap bound**:
for every $t$-doped stabilizer state $\psi_t$ and $P, Q \in \mathbb{P}_n$ with
$\mathrm{tr}(P\psi_t) \neq \mathrm{tr}(Q\psi_t)$,
$|\mathrm{tr}(P\psi_t) - \mathrm{tr}(Q\psi_t)| \ge \frac{1}{2} (\sqrt{2})^{-3t}$. -/
theorem abs_sub_pauliExpect_ge_sharp {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    {p q : PauliLabel n} (hne : pauliExpect ψ p ≠ pauliExpect ψ q) :
    (2 * Real.sqrt 2 ^ (3 * t))⁻¹ ≤ |pauliExpect ψ p - pauliExpect ψ q| :=
  zSqrtTwoGrid_sub_abs_ge (pauliExpect_mem_zSqrtTwoGrid hψ p)
    (pauliExpect_mem_zSqrtTwoGrid hψ q) hne

/-- **Sharp gap from $1$ for non-stabilizer Paulis** (Section 3, L298):
for every $P \notin G_{\psi_t}$, $1 - |\mathrm{tr}(P\psi_t)| \ge \frac{1}{2} (\sqrt{2})^{-3t}$. -/
theorem one_sub_abs_pauliExpect_ge_sharp {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    {p : PauliLabel n} (hp : p ∉ stabilizerGroup ψ (norm_of_isTDopedState hψ)) :
    (2 * Real.sqrt 2 ^ (3 * t))⁻¹ ≤ 1 - |pauliExpect ψ p| := by
  have hle : |pauliExpect ψ p| ≤ 1 := abs_pauliExpect_le_one (norm_of_isTDopedState hψ) p
  have hlt : |pauliExpect ψ p| < 1 :=
    lt_of_le_of_ne hle (fun h ↦ hp ((mem_stabilizerGroup_iff _).mpr h))
  by_cases hpos : 0 ≤ pauliExpect ψ p
  · rw [abs_of_nonneg hpos]
    have hne : (1 : ℝ) ≠ pauliExpect ψ p := by linarith [abs_of_nonneg hpos]
    have hgap := zSqrtTwoGrid_sub_abs_ge (one_mem_zSqrtTwoGrid t)
      (pauliExpect_mem_zSqrtTwoGrid hψ p) hne
    rwa [abs_of_nonneg (by linarith [abs_of_nonneg hpos])] at hgap
  · push Not at hpos
    rw [abs_of_neg hpos]
    have hne : pauliExpect ψ p ≠ -1 := by linarith [abs_of_neg hpos]
    have hgap := zSqrtTwoGrid_sub_abs_ge (pauliExpect_mem_zSqrtTwoGrid hψ p)
      (neg_one_mem_zSqrtTwoGrid t) hne
    have hnn : 0 ≤ pauliExpect ψ p - (-1) := by linarith [abs_of_neg hpos]
    rw [abs_of_nonneg hnn] at hgap
    linarith

/-- Discrete finite-resolution rounding onto `zSqrtTwoGrid t`: returns the unique grid point
within distance $< \frac{1}{4} (\sqrt{2})^{-3t}$ of `x` (or `0` if none exists). -/
noncomputable def roundToGrid (t : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ μ ∈ zSqrtTwoGrid t, |x - μ| < (4 * Real.sqrt 2 ^ (3 * t))⁻¹ then h.choose else 0

/-- Any estimate within `< (4 * √2^(3t))⁻¹` of a grid point `μ ∈ zSqrtTwoGrid t` rounds to `μ`
exactly. -/
theorem roundToGrid_eq_of_dist_lt {t : ℕ} {μ x : ℝ} (hμ : μ ∈ zSqrtTwoGrid t)
    (hdist : |x - μ| < (4 * Real.sqrt 2 ^ (3 * t))⁻¹) :
    roundToGrid t x = μ := by
  classical
  have hex : ∃ ν ∈ zSqrtTwoGrid t, |x - ν| < (4 * Real.sqrt 2 ^ (3 * t))⁻¹ := ⟨μ, hμ, hdist⟩
  unfold roundToGrid
  simp only [hex, ↓reduceDIte]
  set ν := hex.choose
  have hν_mem : ν ∈ zSqrtTwoGrid t := hex.choose_spec.1
  have hν_dist : |x - ν| < (4 * Real.sqrt 2 ^ (3 * t))⁻¹ := hex.choose_spec.2
  by_contra hne
  have hsep := zSqrtTwoGrid_sub_abs_ge hν_mem hμ hne
  have htri : |ν - μ| ≤ |x - ν| + |x - μ| := by
    calc |ν - μ| = |(x - μ) - (x - ν)| := by ring_nf
      _ ≤ |x - μ| + |x - ν| := abs_sub _ _
      _ = |x - ν| + |x - μ| := add_comm _ _
  have hhalf : (4 * Real.sqrt 2 ^ (3 * t))⁻¹ + (4 * Real.sqrt 2 ^ (3 * t))⁻¹ =
      (2 * Real.sqrt 2 ^ (3 * t))⁻¹ := by
    have hpos : (Real.sqrt 2 ^ (3 * t) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  linarith

/-! ### Paper's Appendix C.4 steps (Eqs. (455), (466), (500), (507)–(512), (437), (272)) -/

/-- Hamming weight of a ternary string $s : \mathrm{Fin}\; t \to \mathrm{Fin}\; 3$ (number of
nonzero coordinates, i.e., $T$-gate splits). -/
def ternaryWeight {t : ℕ} (s : Fin t → Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ s i ≠ 0).card

/-- **Appendix C.4, Eq. (466)**: the number of ternary strings of length $t$ and Hamming weight
$k$ is $|S_k| = 2^k \binom{t}{k}$. -/
theorem card_ternaryStrings_weight (t k : ℕ) :
    (Finset.univ.filter fun s : Fin t → Fin 3 ↦ ternaryWeight s = k).card =
      2 ^ k * Nat.choose t k := by
  classical
  have hfiber : (Finset.univ.filter fun s : Fin t → Fin 3 ↦ ternaryWeight s = k).card =
      ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin t)),
        (Finset.univ.filter fun s : Fin t → Fin 3 ↦
          (Finset.univ.filter fun i ↦ s i ≠ 0) = A).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.mem_filter, ternaryWeight]
      constructor
      · intro h; exact ⟨Finset.univ.filter fun i ↦ s i ≠ 0, h, rfl⟩
      · rintro ⟨A, hA, rfl⟩; exact hA
    · intro A _ B _ hAB
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hA hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      exact hAB (hA.symm.trans hB)
  rw [hfiber]
  have hconst : ∀ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin t)),
      (Finset.univ.filter fun s : Fin t → Fin 3 ↦
        (Finset.univ.filter fun i ↦ s i ≠ 0) = A).card = 2 ^ k := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    let e : { s : Fin t → Fin 3 // (Finset.univ.filter fun i ↦ s i ≠ 0) = A } ≃ (A → Bool) :=
      { toFun := fun s i ↦ decide (s.1 i.1 = 1)
        invFun := fun f ↦
          ⟨fun i ↦ if hi : i ∈ A then (if f ⟨i, hi⟩ then 1 else 2) else 0, by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ A
            · simp only [hi, ↓reduceDIte, iff_true]
              cases f ⟨i, hi⟩ <;> decide
            · simp [hi]⟩
        left_inv := fun s ↦ by
          apply Subtype.ext; ext i
          by_cases hi : i ∈ A
          · have hne : s.1 i ≠ 0 := by
              have : i ∈ Finset.univ.filter fun j ↦ s.1 j ≠ 0 := s.2.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            simp only [hi, ↓reduceDIte]
            have hv : ∀ v : Fin 3, v ≠ 0 →
                (if decide (v = 1) = true then (1 : Fin 3) else 2) = v := by decide
            exact congrArg Fin.val (hv (s.1 i) hne)
          · have h0 : s.1 i = 0 := by
              by_contra hne
              have : i ∈ A := s.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              exact hi this
            simp [hi, h0]
        right_inv := fun f ↦ by
          funext ⟨i, hi⟩
          simp only [hi, ↓reduceDIte]
          cases f ⟨i, hi⟩ <;> decide }
    rw [← Fintype.card_coe]
    have hcard_eq : Fintype.card { s : Fin t → Fin 3 //
        (Finset.univ.filter fun i ↦ s i ≠ 0) = A } = Fintype.card (A → Bool) :=
      Fintype.card_congr e
    simpa [Fintype.card_coe, hA.2] using hcard_eq
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Appendix C.4, Eq. (455)**: ternary-string expansion of $C_t P C_t^\dagger$ for any $t$-doped
Clifford+$T$ unitary $C_t$. -/
theorem exists_ternary_pauli_expansion {n t : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsTDopedUnitary t U) (p : PauliLabel n) :
    ∃ (x : (Fin t → Fin 3) → ℤ) (P : (Fin t → Fin 3) → PauliLabel n),
      (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧
      U.val * pauliMat p * U.valᴴ =
        ∑ s : Fin t → Fin 3,
          (((x s : ℝ) / Real.sqrt 2 ^ ternaryWeight s : ℝ) : ℂ) • pauliMat (P s) := by
  -- Prove for `U.valᴴ * pauliMat p * U.val` by induction on `IsTDopedUnitary`, then apply `.inv`.
  have hmain : ∀ {m : ℕ} {V : Matrix.unitaryGroup (Fin n → Bool) ℂ},
      IsTDopedUnitary m V → ∀ q : PauliLabel n,
        ∃ (x : (Fin m → Fin 3) → ℤ) (P : (Fin m → Fin 3) → PauliLabel n),
          (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧
          V.valᴴ * pauliMat q * V.val =
            ∑ s : Fin m → Fin 3,
              (((x s : ℝ) / Real.sqrt 2 ^ ternaryWeight s : ℝ) : ℂ) • pauliMat (P s) := by
    intro m V hV
    induction hV with
    | clifford C =>
        intro q
        let sgn : ℤ := if cliffordConjSign C q = 1 then 1 else -1
        have hsgn : (sgn : ℝ) = cliffordConjSign C q := by
          rcases cliffordConjSign_eq_pm_one C q with h | h <;> simp only [sgn, h] <;> norm_num
        refine ⟨fun _ ↦ sgn, fun _ ↦ cliffordConjLabel C q, ?_, ?_⟩
        · intro _; by_cases h : cliffordConjSign C q = 1 <;> simp [sgn, h]
        · rw [Fintype.sum_unique, cliffordConj_eq C q]
          dsimp only
          have hw : ∀ s : Fin 0 → Fin 3, ternaryWeight s = 0 := fun s ↦ by simp [ternaryWeight]
          rw [hw, pow_zero, div_one, hsgn]
    | mul_clifford C hV' ih =>
        rename_i m' V'
        intro q
        obtain ⟨x, P, hx, hexp⟩ := ih (cliffordConjLabel C q)
        let sgn : ℤ := if cliffordConjSign C q = 1 then 1 else -1
        have hsgn : (sgn : ℝ) = cliffordConjSign C q := by
          rcases cliffordConjSign_eq_pm_one C q with h | h <;> simp only [sgn, h] <;> norm_num
        refine ⟨fun s ↦ sgn * x s, P, ?_, ?_⟩
        · intro s
          rcases hx s with h | h | h <;>
          by_cases hc : cliffordConjSign C q = 1 <;> simp [sgn, h, hc]
        · have hstep : (C.1 * V').valᴴ * pauliMat q * (C.1 * V').val =
              (cliffordConjSign C q : ℂ) • (V'.valᴴ * pauliMat (cliffordConjLabel C q) * V'.val)
                := by
            change (C.1.val * V'.val)ᴴ * pauliMat q * (C.1.val * V'.val) = _
            calc _ = V'.valᴴ * (C.1.valᴴ * pauliMat q * C.1.val) * V'.val := by
                    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = V'.valᴴ * ((cliffordConjSign C q : ℂ) • pauliMat (cliffordConjLabel C q)) *
                    V'.val := by rw [cliffordConj_eq C q]
              _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]
          rw [hstep, hexp, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          push_cast
          rw [hsgn, mul_div_assoc]
    | mul_phaseT q₀ hV' ih =>
        rename_i m' V'
        intro q
        have hstep : (placedPhaseT q₀ * V').valᴴ * pauliMat q * (placedPhaseT q₀ * V').val =
            V'.valᴴ * ((placedPhaseT q₀).valᴴ * pauliMat q * (placedPhaseT q₀).val) * V'.val := by
          have hmul : (placedPhaseT q₀ * V').val = (placedPhaseT q₀).val * V'.val := rfl
          rw [hmul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        let e : (Fin (m' + 1) → Fin 3) ≃ Fin 3 × (Fin m' → Fin 3) :=
          { toFun := fun s ↦ (s 0, fun i ↦ s i.succ)
            invFun := fun ⟨c, s⟩ ↦ Fin.cons c s
            left_inv := fun s ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun ⟨c, s⟩ ↦ by ext <;> simp }
        have hwt : ∀ (c : Fin 3) (s : Fin m' → Fin 3),
            ternaryWeight (Fin.cons c s) = (if c = 0 then 0 else 1) + ternaryWeight s := by
          intro c s
          simp only [ternaryWeight]
          let S0 : Finset (Fin (m' + 1)) :=
            Finset.univ.filter fun i ↦ (Fin.cons c s : Fin (m' + 1) → Fin 3) i ≠ 0
          let S1 : Finset (Fin m') := Finset.univ.filter fun i ↦ s i ≠ 0
          have hbij : (S0.erase 0).card = S1.card := by
            refine Finset.card_bij (fun i _ ↦ i.pred (by
              intro h0; exact (Finset.mem_erase.mp ‹_›).1 h0)) ?_ ?_ ?_
            · intro i hi
              have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
              have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hcons : (Fin.cons c s : Fin (m' + 1) → Fin 3) i = s (i.pred hne) :=
                (congrArg (Fin.cons (α := fun _ ↦ Fin 3) c s) (Fin.succ_pred i hne).symm).trans
                  (Fin.cons_succ (α := fun _ ↦ Fin 3) c s (i.pred hne))
              rwa [hcons] at hmem
            · intro i₁ hi₁ i₂ hi₂ h
              have h1 := (Finset.mem_erase.mp hi₁).1
              have h2 := (Finset.mem_erase.mp hi₂).1
              rw [← Fin.succ_pred i₁ h1, ← Fin.succ_pred i₂ h2, h]
            · intro j hj
              refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Fin.pred_succ j⟩
              simpa using (Finset.mem_filter.mp hj).2
          by_cases hc : c = 0
          · subst hc
            have hnot : (0 : Fin (m' + 1)) ∉ S0 := by simp [S0]
            simp only [↓reduceIte, zero_add]
            rw [Finset.erase_eq_of_notMem hnot] at hbij
            exact hbij
          · have hmem0 : (0 : Fin (m' + 1)) ∈ S0 := by simp [S0, hc]
            have hadd := Finset.card_erase_add_one hmem0
            rw [hbij] at hadd
            simp only [hc, ↓reduceIte]
            dsimp only [S0, S1] at hadd
            omega
        rcases zmod2_eq_zero_or_one (q.1 q₀) with hxq | hxq
        · obtain ⟨x₀, P₀, hx₀, hexp₀⟩ := ih q
          refine ⟨fun s ↦ if s 0 = 0 then x₀ (fun i ↦ s i.succ) else 0,
            fun s ↦ P₀ (fun i ↦ s i.succ), ?_, ?_⟩
          · intro s
            by_cases hs0 : s 0 = 0
            · simp only [hs0, ↓reduceIte]; exact hx₀ _
            · simp [hs0]
          · rw [hstep, (placedPhaseT_conj_pauliMat q₀ q).1 hxq, hexp₀]
            rw [Fintype.sum_equiv e _ (fun p : Fin 3 × (Fin m' → Fin 3) ↦
              ((((if p.1 = 0 then x₀ p.2 else 0 : ℤ) : ℝ) /
                Real.sqrt 2 ^ ternaryWeight (Fin.cons p.1 p.2) : ℝ) : ℂ) • pauliMat (P₀ p.2))]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 3)]
              · refine Finset.sum_congr rfl fun s _ ↦ ?_
                simp [hwt]
              · intro c _ hc; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro s
              have hs : Fin.cons (s 0) (fun i ↦ s i.succ) = s := by
                ext i; refine Fin.cases ?_ ?_ i <;> simp
              simp only [e, Equiv.coe_fn_mk, hs]
        · let q' : PauliLabel n := (q.1, q.2 + Pi.single q₀ 1)
          let sgn : ℤ := if q.2 q₀ = 0 then -1 else 1
          have hsgn : (sgn : ℝ) = if q.2 q₀ = 0 then -1 else 1 := by
            by_cases h : q.2 q₀ = 0 <;> simp [sgn, h]
          obtain ⟨x₁, P₁, hx₁, hexp₁⟩ := ih q
          obtain ⟨x₂, P₂, hx₂, hexp₂⟩ := ih q'
          refine ⟨fun s ↦ if s 0 = 1 then x₁ (fun i ↦ s i.succ)
                else if s 0 = 2 then sgn * x₂ (fun i ↦ s i.succ) else 0,
            fun s ↦ if s 0 = 1 then P₁ (fun i ↦ s i.succ) else P₂ (fun i ↦ s i.succ), ?_, ?_⟩
          · intro s
            by_cases h1 : s 0 = 1
            · simp only [h1, ↓reduceIte]; exact hx₁ _
            · by_cases h2 : s 0 = 2
              · simp only [h2, ↓reduceIte]
                rcases hx₂ (fun i ↦ s i.succ) with h | h | h <;>
                by_cases hq : q.2 q₀ = 0 <;> simp [sgn, h, hq]
              · simp [h1, h2]
          · rw [hstep, (placedPhaseT_conj_pauliMat q₀ q).2 hxq, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hexp₁, hexp₂,
              Finset.smul_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
            rw [Fintype.sum_equiv e _ (fun p : Fin 3 × (Fin m' → Fin 3) ↦
              ((((if p.1 = 1 then x₁ p.2 else if p.1 = 2 then sgn * x₂ p.2 else 0 : ℤ) : ℝ) /
                Real.sqrt 2 ^ ternaryWeight (Fin.cons p.1 p.2) : ℝ) : ℂ) •
                pauliMat (if p.1 = 1 then P₁ p.2 else P₂ p.2))]
            · rw [Fintype.sum_prod_type, Fin.sum_univ_three]
              have h0 : ∑ s : Fin m' → Fin 3,
                  ((((if (0 : Fin 3) = 1 then x₁ s else if (0 : Fin 3) = 2 then sgn * x₂ s
                    else 0 : ℤ) : ℝ) / Real.sqrt 2 ^ ternaryWeight (Fin.cons 0 s) : ℝ) : ℂ) •
                    pauliMat (if (0 : Fin 3) = 1 then P₁ s else P₂ s) = 0 :=
                Finset.sum_eq_zero fun _ _ ↦ by simp
              rw [h0, zero_add]
              congr 1
              · refine Finset.sum_congr rfl fun s _ ↦ ?_
                have h10 : (1 : Fin 3) ≠ 0 := by decide
                rw [hwt 1 s]
                simp only [h10, ↓reduceIte, pow_add, pow_one, smul_smul, ← Complex.ofReal_mul]
                congr 2
                ring
              · refine Finset.sum_congr rfl fun s _ ↦ ?_
                have h20 : (2 : Fin 3) ≠ 0 := by decide
                have h21 : (2 : Fin 3) ≠ 1 := by decide
                rw [hwt 2 s]
                simp only [h20, h21, ↓reduceIte, pow_add, pow_one, smul_smul, ← Complex.ofReal_mul]
                congr 2
                push_cast
                rw [hsgn]
                ring
            · intro s
              have hs : Fin.cons (s 0) (fun i ↦ s i.succ) = s := by
                ext i; refine Fin.cases ?_ ?_ i <;> simp
              simp only [e, Equiv.coe_fn_mk, hs]
  obtain ⟨x, P, hx, hexp⟩ := hmain hU.inv p
  refine ⟨x, P, hx, ?_⟩
  have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) = U.valᴴ := by
    simp [star_eq_conjTranspose]
  rw [hinv, Matrix.conjTranspose_conjTranspose] at hexp
  exact hexp

/-- **Appendix C.4, Eq. (500)**: elementary Liouville bound for $\sqrt{2}$ with $c(\sqrt{2}) = 1/6$:
$|\sqrt{2} - p/q| \ge \frac{1}{6 q^2}$ for all $p \in \mathbb{Z}$ and
$q \in \mathbb{Z} \setminus \{0\}$. -/
theorem liouville_sqrt_two (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    (1 : ℝ) / (6 * (q : ℝ) ^ 2) ≤ |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
  have hqr : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ q ^ 2 := by nlinarith [Int.one_le_abs hq, sq_abs q]
    exact_mod_cast this
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  by_cases hbig : 2 ≤ |(p : ℝ) / (q : ℝ)|
  · have hge : 2 - Real.sqrt 2 ≤ |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) (Real.sqrt 2)
      rw [abs_sub_comm, abs_of_nonneg (Real.sqrt_nonneg 2)] at this
      linarith
    have h16 : (1 : ℝ) / (6 * (q : ℝ) ^ 2) ≤ 1 / 6 := by
      have : (6 : ℝ) ≤ 6 * (q : ℝ) ^ 2 := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have hsqrt_lt : Real.sqrt 2 < 11 / 6 := by
      have : (Real.sqrt 2) ^ 2 < (11 / 6 : ℝ) ^ 2 := by rw [hs2]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  · push Not at hbig
    have hne : 2 * q ^ 2 - p ^ 2 ≠ 0 := by
      intro h0
      apply irrational_sqrt_two
      refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
      have heq : ((p : ℝ) / (q : ℝ)) ^ 2 = 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hqr)]
        have : (2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = 0 := by exact_mod_cast h0
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans hs2.symm) with h | h
      · exact_mod_cast h
      · exfalso
        have hneg : ((-((p : ℚ) / (q : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by push_cast; linarith
        exact irrational_sqrt_two ⟨-((p : ℚ) / (q : ℚ)), hneg⟩
    have hnum_ge : (1 : ℝ) ≤ |(2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2)| := by
      have : (1 : ℤ) ≤ |2 * q ^ 2 - p ^ 2| := Int.one_le_abs hne
      exact_mod_cast this
    have hsum_le : |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| ≤ 6 := by
      calc |Real.sqrt 2 + (p : ℝ) / (q : ℝ)|
          ≤ |Real.sqrt 2| + |(p : ℝ) / (q : ℝ)| := abs_add_le _ _
        _ = Real.sqrt 2 + |(p : ℝ) / (q : ℝ)| := by rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
        _ ≤ 6 := by linarith
    have hprod : |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| * |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| =
        |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 := by
      calc _ = |(Real.sqrt 2 - (p : ℝ) / (q : ℝ)) * (Real.sqrt 2 + (p : ℝ) / (q : ℝ))| :=
              (abs_mul _ _).symm
        _ = |(2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2| := by
              congr 1; field_simp [hqr]; nlinarith [hs2]
        _ = |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]
    have hsum_pos : 0 < |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| := by
      by_contra h0
      push Not at h0
      have hz : Real.sqrt 2 + (p : ℝ) / (q : ℝ) = 0 :=
        abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      have h0' : |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 = 0 := by
        rw [← hprod, hz, abs_zero, mul_zero]
      have : |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| = 0 :=
        (div_eq_zero_iff.mp h0').resolve_right (by positivity)
      linarith
    have hdiv : (1 : ℝ) / (6 * (q : ℝ) ^ 2) ≤
        |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / ((q : ℝ) ^ 2 * |Real.sqrt 2 + (p : ℝ) / (q : ℝ)|) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((q : ℝ) ^ 2 * |Real.sqrt 2 + (p : ℝ) / (q : ℝ)|)
          ≤ 1 * ((q : ℝ) ^ 2 * 6) := by gcongr
        _ ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| * (6 * (q : ℝ) ^ 2) := by
            have : (1 : ℝ) * (6 * (q : ℝ) ^ 2) ≤
              |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| * (6 * (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hnum_ge (by positivity)
            linarith
    calc (1 : ℝ) / (6 * (q : ℝ) ^ 2)
        ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / ((q : ℝ) ^ 2 * |Real.sqrt 2 + (p : ℝ) / (q : ℝ)|) :=
          hdiv
      _ = (|2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2) / |Real.sqrt 2 + (p : ℝ) / (q : ℝ)| := by
          rw [div_div]
      _ = |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| := by
          rw [← hprod, mul_div_cancel_right₀ _ hsum_pos.ne']

/-- **Appendix C.4, Eqs. (507)–(512)**: exact closed form and upper bound for the odd-index
binomial sum bounding $|B(t)|$:
$\sum_{2l+1 \le t} 2^l \cdot 2^{t - (2l+1)} \binom{t}{2l+1}
= \frac{2^t}{\sqrt{8}} \left[(1 + \tfrac{1}{\sqrt{2}})^t - (1 - \tfrac{1}{\sqrt{2}})^t\right]
\le \frac{1}{\sqrt{8}} (1 - \tfrac{1}{\sqrt{2}})^{-t}$. -/
theorem binomial_odd_sum_eq_and_le (t : ℕ) :
    ∑ l ∈ Finset.range ((t + 1) / 2),
        (2 : ℝ) ^ l * (2 : ℝ) ^ (t - (2 * l + 1)) * (Nat.choose t (2 * l + 1) : ℝ) =
      (Real.sqrt 8)⁻¹ * (2 : ℝ) ^ t *
        ((1 + (Real.sqrt 2)⁻¹) ^ t - (1 - (Real.sqrt 2)⁻¹) ^ t) ∧
    (Real.sqrt 8)⁻¹ * (2 : ℝ) ^ t *
        ((1 + (Real.sqrt 2)⁻¹) ^ t - (1 - (Real.sqrt 2)⁻¹) ^ t) ≤
      (Real.sqrt 8)⁻¹ * ((1 - (Real.sqrt 2)⁻¹)⁻¹) ^ t := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [add_comm (1 : ℝ), add_pow, sub_eq_add_neg (1 : ℝ), add_comm (1 : ℝ), add_pow,
      ← Finset.sum_sub_distrib]
    simp only [one_pow, mul_one]
    have hterm : ∀ j ∈ Finset.range (t + 1),
        (Real.sqrt 2)⁻¹ ^ j * (Nat.choose t j : ℝ) -
          (-(Real.sqrt 2)⁻¹) ^ j * (Nat.choose t j : ℝ) =
        if j % 2 = 1 then 2 * (Real.sqrt 2)⁻¹ ^ j * (Nat.choose t j : ℝ) else 0 := by
      intro j _
      rw [neg_pow]
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmod : ¬((k + k) % 2 = 1) := by omega
        have hev : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
        simp [hmod, hev]
      · have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        simp only [hmod, ↓reduceIte, hodd]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij (fun l ↦ 2 * l + 1) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro l₁ _ l₂ _ h; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro l hl
      rw [Finset.mem_range] at hl
      have hle : 2 * l + 1 ≤ t := by omega
      have hpow2 : (2 : ℝ) ^ l * (2 : ℝ) ^ (t - (2 * l + 1)) =
          (2 : ℝ) ^ t / ((2 : ℝ) * (2 : ℝ) ^ l) := by
        rw [← pow_add, eq_div_iff (by positivity)]
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hpow_s2 : (Real.sqrt 2)⁻¹ ^ (2 * l + 1) = ((2 : ℝ) ^ l * Real.sqrt 2)⁻¹ := by
        rw [inv_pow, pow_succ, pow_mul, hsq2]
      rw [hpow2, hpow_s2, hsq8]
      field_simp [hs2pos.ne', (by positivity : (2 : ℝ) ^ l ≠ 0)]
      rw [hsq2]; ring
  · have h1m : 0 ≤ (1 - (Real.sqrt 2)⁻¹) ^ t := by
      have : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hsq2, Real.sqrt_nonneg 2])
      exact pow_nonneg (by linarith) t
    have hident : (2 : ℝ) * (1 + (Real.sqrt 2)⁻¹) = (1 - (Real.sqrt 2)⁻¹)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by field_simp [hs2pos.ne']; nlinarith [hsq2])
    calc (Real.sqrt 8)⁻¹ * (2 : ℝ) ^ t *
            ((1 + (Real.sqrt 2)⁻¹) ^ t - (1 - (Real.sqrt 2)⁻¹) ^ t)
        ≤ (Real.sqrt 8)⁻¹ * (2 : ℝ) ^ t * (1 + (Real.sqrt 2)⁻¹) ^ t := by
          have hnn : 0 ≤ (Real.sqrt 8)⁻¹ * (2 : ℝ) ^ t := by positivity
          nlinarith
      _ = (Real.sqrt 8)⁻¹ * ((2 : ℝ) * (1 + (Real.sqrt 2)⁻¹)) ^ t := by
          rw [mul_assoc, mul_pow]
      _ = (Real.sqrt 8)⁻¹ * ((1 - (Real.sqrt 2)⁻¹)⁻¹) ^ t := by rw [hident]

private theorem paper_base_le_sharp_base :
    (Real.sqrt 2)⁻¹ - (1 : ℝ) / 2 ≤ (Real.sqrt 2 ^ 3)⁻¹ := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [hs2, Real.sqrt_nonneg 2]
  have hpow3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2]
  rw [hpow3]
  field_simp [hs2pos.ne']
  nlinarith [hs2]

private theorem paper_base_nonneg : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ - (1 : ℝ) / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith [hs2, Real.sqrt_nonneg 2]
  rw [sub_nonneg, one_div, inv_le_inv₀ (by norm_num) hs2pos]
  linarith

private theorem paper_bound_le_sharp_bound (t : ℕ) :
    Real.sqrt 2 / 3 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t ≤ (Real.sqrt 2 ^ (3 * t))⁻¹ := by
  have hcoeff : Real.sqrt 2 / 3 ≤ 1 := by
    have : Real.sqrt 2 ≤ 3 := by
      have : Real.sqrt 2 ^ 2 ≤ 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hpow : ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t ≤ (Real.sqrt 2 ^ (3 * t))⁻¹ := by
    rw [pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ paper_base_nonneg paper_base_le_sharp_base t
  calc Real.sqrt 2 / 3 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t
      ≤ 1 * (Real.sqrt 2 ^ (3 * t))⁻¹ :=
        mul_le_mul hcoeff hpow (pow_nonneg paper_base_nonneg t) (by norm_num)
    _ = (Real.sqrt 2 ^ (3 * t))⁻¹ := one_mul _

private theorem paper_gap_le_sharp_gap (t : ℕ) :
    Real.sqrt 2 / 6 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t ≤ (2 * Real.sqrt 2 ^ (3 * t))⁻¹ := by
  have h := mul_le_mul_of_nonneg_left (paper_bound_le_sharp_bound t) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [show (1 / 2 : ℝ) * (Real.sqrt 2 / 3 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t) =
      Real.sqrt 2 / 6 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t by ring,
    show (1 / 2 : ℝ) * (Real.sqrt 2 ^ (3 * t))⁻¹ = (2 * Real.sqrt 2 ^ (3 * t))⁻¹ by
      rw [mul_inv, one_div]] at h
  exact h

/-- **Appendix C.4, Eq. (437) / Eq. (515)**:
for every $t$-doped stabilizer state $\psi_t$ and $P \in S_{\psi_t}$,
$|\mathrm{tr}(P\psi_t)| \ge \frac{\sqrt{2}}{3}\left(\frac{1}{\sqrt{2}} - \frac{1}{2}\right)^t$. -/
theorem abs_pauliExpect_ge_paper {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    {p : PauliLabel n} (hp : pauliExpect ψ p ≠ 0) :
    Real.sqrt 2 / 3 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t ≤ |pauliExpect ψ p| :=
  (paper_bound_le_sharp_bound t).trans (abs_pauliExpect_ge_sharp hψ hp)

/-- **Section 2 Eq. (272) / Appendix C.4 Eq. (441) & Eq. (536)**:
for every $t$-doped stabilizer state $\psi_t$ and $P, Q \in \mathbb{P}_n$ with
$\mathrm{tr}(P\psi_t) \neq \mathrm{tr}(Q\psi_t)$,
$|\mathrm{tr}(P\psi_t) - \mathrm{tr}(Q\psi_t)|
\ge \frac{\sqrt{2}}{6}\left(\frac{1}{\sqrt{2}} - \frac{1}{2}\right)^t$. -/
theorem abs_sub_pauliExpect_ge_paper {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    {p q : PauliLabel n} (hne : pauliExpect ψ p ≠ pauliExpect ψ q) :
    Real.sqrt 2 / 6 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t ≤ |pauliExpect ψ p - pauliExpect ψ q| :=
  (paper_gap_le_sharp_gap t).trans (abs_sub_pauliExpect_ge_sharp hψ hne)

/-- **Section 3 (L298)**: gap from $1$ in the paper's form:
for every $P \notin G_{\psi_t}$,
$1 - |\mathrm{tr}(P\psi_t)| \ge \frac{\sqrt{2}}{6}\left(\frac{1}{\sqrt{2}} -
  \frac{1}{2}\right)^t$. -/
theorem one_sub_abs_pauliExpect_ge_paper {n t : ℕ} {ψ : Qubits n} (hψ : IsTDopedState t ψ)
    {p : PauliLabel n} (hp : p ∉ stabilizerGroup ψ (norm_of_isTDopedState hψ)) :
    Real.sqrt 2 / 6 * ((Real.sqrt 2)⁻¹ - 1 / 2) ^ t ≤ 1 - |pauliExpect ψ p| :=
  (paper_gap_le_sharp_gap t).trans (one_sub_abs_pauliExpect_ge_sharp hψ hp)

end Papers.arxiv_2305_15398
