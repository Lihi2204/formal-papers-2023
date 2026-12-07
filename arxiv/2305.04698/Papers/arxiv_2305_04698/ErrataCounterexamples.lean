module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Roy, Sudhan Majhi, "Direct
   Constructions of Multiple Shift Complementary Sets of Flexible Lengths", arXiv:2305.04698
   (v2), https://arxiv.org/abs/2305.04698. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Basic
public import PaperLib.InformationTheory.Coding.ComplementarySeq.Pmepr
public import Papers.arxiv_2305_04698.MultiPrimeMscs
import Mathlib.Tactic.FinCases

/-!
# Compiled-Source Counterexamples and Convention Witnesses for `arXiv:2305.04698v2`

This module formalizes concrete Lean witnesses distinguishing the repaired mathematical hypothesis
in Theorem 2 from the implicit notation, domain-exponent, normalization, and summation-index
conventions in Theorem 3, Lemma 2, and Equation (34) of `Abhishek_MSCS_v7.tex`
(`arXiv:2305.04698v2`):

1. **Missing prime distinctness / coprimality hypothesis in Theorem 2
   (`Abhishek_MSCS_v7.tex:447-464`)**:
   For $k = 2$, $(p_1, p_2) = (2, 2)$, $\lambda = 2$, $(m_1, m_2) = (1, 2)$, and
   $(s_1, s_2) = (1, 2)$, the four phase-coded sequences
   `Papers.arxiv_2305_04698.thmGenCounterSeq` of length $8$ agree pointwise with
   `Papers.arxiv_2305_04698.multiPrimePhaseSeq`
   (`Papers.arxiv_2305_04698.thmGenCounterSeq_eq_multiPrimePhaseSeq`), are pairwise distinct
   (`Papers.arxiv_2305_04698.injective_thmGenCounterSeq`), and have aperiodic autocorrelation sum
   $16 \ne 0$ at lag $\tau = 2$
   (`Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGenCounterSeq_two`), so they do not form
   a $(4, 8, 2)$-MSCS (`Papers.arxiv_2305_04698.not_isMscs_thmGenCounterSeq`,
   `Papers.arxiv_2305_04698.not_isMscs_multiPrimePhaseSeq_counterexample`).
2. **Extension exponent $m_{k+1} = 1$ and $\omega_\lambda$-phase coding conventions in Theorem 3
   (`Abhishek_MSCS_v7.tex:566-568`)**:
   - Consistent with the formula, length $p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}$, and
     proof of Theorem 3, $m_{k+1} = 1$ is required: for $k = 1$, $p_1 = 2, m_1 = 1, s_1 = 1$,
     $p_2 = 3, m_2 = 2$, $\lambda = 6$, and $g_{3,1} = g_3 = 0$, the two phase-coded sequences
     `Papers.arxiv_2305_04698.thmGen2CounterSeqM2` of length $18$ agree pointwise with
     `PaperLib.InformationTheory.ComplementarySeq.phaseCode 6` applied to
     `Papers.arxiv_2305_04698.multivarSeq` in the paper's Kronecker block order
     $f_{p_2} \otimes a^\gamma$
     (`Papers.arxiv_2305_04698.thmGen2CounterSeqM2_eq_phaseCode_multivarSeq`) and have aperiodic
     autocorrelation sum $24 \ne 0$ at lag $\tau = 6$
     (`Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGen2CounterSeqM2_six`), showing that
     $m_2 = 2$ does not yield a $(2, 18, 3)$-MSCS
     (`Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqM2`).
   - Similarly, per Section II-A and Section III-A, $\{b^{\bm{\gamma}}\}$ denotes the
     $\omega_\lambda$-phase-coded sequences rather than unexponentiated $\mathbb{Z}_\lambda$
     residues: taking $b^{\bm{\gamma}}$ literally as an unexponentiated $\mathbb{Z}_6$-valued
     sequence cast into $\mathbb{C}$ (`Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp`, for
     $k = 1, p_1 = 2, m_1 = 1, s_1 = 1, p_2 = 3, m_2 = 1, \lambda = 6, g_{3,1} = 0, g_3 = 1$),
     which matches `Papers.arxiv_2305_04698.multivarSeq` applied to
     `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun`
     (`Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp_eq_natCast_multivarSeq`), the aperiodic
     autocorrelation sum at lag $\tau = 3$ equals $15 \ne 0$
     (`Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGen2CounterSeqUnexp_three`), so the
     unexponentiated cast is not a $(2, 6, 3)$-MSCS
     (`Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqUnexp`).
3. **Implicit phase-sequence normalization in Lemma 2 and $k = 1$ index in Equation (34)
   (`Abhishek_MSCS_v7.tex:608-627`)**:
   - Consistent with Section III-A's phase-sequence PMEPR definition, for $M = 2, L = 2, S = 1$,
     the unnormalized complex family `Papers.arxiv_2305_04698.pmeprCounterFamily`
     ($\mathbf{a}_0 = (3, 0)$, $\mathbf{a}_1 = (0, 3)$) is a $(2, 2, 1)$-MSCS
     (`Papers.arxiv_2305_04698.isMscs_pmeprCounterFamily`), yet
     $\mathrm{IAPR}_{\mathbf{a}_0}(0, 1, 0) = 9/2$
     (`Papers.arxiv_2305_04698.iapr_pmeprCounterFamily_zero`), so
     $\mathrm{PMEPR}(\mathbf{a}_0, 0, 1) \not\le 2 \cdot 1$
     (`Papers.arxiv_2305_04698.not_pmepr_le_pmeprCounterFamily`), illustrating why unit-modulus
     or $\ell^2$-energy normalization is required.
   - In Equation (34) (`Abhishek_MSCS_v7.tex:617`), the zero-lag term $LS$ is already separated
     out, so indexing the remaining autocorrelation sum from $k = 0$ rather than $k = 1$
     double-counts the zero-lag energy term
     (`Papers.arxiv_2305_04698.eq34_zero_index_discrepancy`).

## Main declarations

* `Papers.arxiv_2305_04698.thmGenCounterSeq`,
  `Papers.arxiv_2305_04698.thmGenCounterSeq_eq_multiPrimePhaseSeq`,
  `Papers.arxiv_2305_04698.injective_thmGenCounterSeq`,
  `Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGenCounterSeq_two`,
  `Papers.arxiv_2305_04698.not_isMscs_thmGenCounterSeq`,
  `Papers.arxiv_2305_04698.not_isMscs_multiPrimePhaseSeq_counterexample`: counterexample to the
  multi-prime construction without prime distinctness / coprimality.
* `Papers.arxiv_2305_04698.thmGen2CounterSeqM2`,
  `Papers.arxiv_2305_04698.thmGen2CounterSeqM2_eq_phaseCode_multivarSeq`,
  `Papers.arxiv_2305_04698.injective_thmGen2CounterSeqM2`,
  `Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGen2CounterSeqM2_six`,
  `Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqM2`: witness that the second construction
  does not hold with $m_{k+1} = 2$.
* `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp`,
  `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp_eq_natCast_multivarSeq`,
  `Papers.arxiv_2305_04698.injective_thmGen2CounterSeqUnexp`,
  `Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGen2CounterSeqUnexp_three`,
  `Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqUnexp`: witness that the second
  construction requires $\omega_\lambda$-phase coding rather than unexponentiated residues.
* `Papers.arxiv_2305_04698.pmeprCounterFamily`,
  `Papers.arxiv_2305_04698.isMscs_pmeprCounterFamily`,
  `Papers.arxiv_2305_04698.iapr_pmeprCounterFamily_zero`,
  `Papers.arxiv_2305_04698.not_pmepr_le_pmeprCounterFamily`,
  `Papers.arxiv_2305_04698.eq34_zero_index_discrepancy`,
  `Papers.arxiv_2305_04698.eq34_actual_envelope_sum_one`: witness to the normalization requirement
  in Lemma 2 and verification of the $k = 1$ summation-index start in Equation (34).

## Source correspondence

Corresponds to `Abhishek_MSCS_v7.tex`:
* Theorem 2 (`Abhishek_MSCS_v7.tex:447-464`): disproved without pairwise prime distinctness /
  coprimality by `Papers.arxiv_2305_04698.not_isMscs_thmGenCounterSeq` and
  `Papers.arxiv_2305_04698.not_isMscs_multiPrimePhaseSeq_counterexample`.
* Theorem 3 (`Abhishek_MSCS_v7.tex:566-568`): $m_{k+1} = 2$ and unexponentiated literal readings
  refuted by `Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqM2` and
  `Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqUnexp`.
* Lemma 2 and Equation (34) (`Abhishek_MSCS_v7.tex:608-627`): unnormalized complex PMEPR bound
  refuted by `Papers.arxiv_2305_04698.not_pmepr_le_pmeprCounterFamily`, and the $k = 0$
  summation-index typo verified in `Papers.arxiv_2305_04698.eq34_zero_index_discrepancy`.

See `README.md#formalization-notes` for details and sharp formulations.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_04698

open PaperLib.InformationTheory

/-! ### Private Character Evaluation Helpers -/

section PrivateHelpers

private def zmod2SignInt (x : ZMod 2) : ℤ :=
  if x = 0 then 1 else -1

private lemma stdAddChar_zmod2_one :
    ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
  have h1 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by rfl
  rw [h1, ZMod.stdAddChar_coe]
  have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (2 : ℕ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma stdAddChar_zmod2_eq_intCast (x : ZMod 2) :
    ZMod.stdAddChar x = (zmod2SignInt x : ℂ) := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
  · simp [zmod2SignInt]
  · rw [stdAddChar_zmod2_one]
    simp [zmod2SignInt]

private lemma aperiodicAutoCorr_phaseCode_zmod2 {L : ℕ} (f : ℕ → ZMod 2)
    {τ : ℤ} (hτ : 0 ≤ τ) :
    ComplementarySeq.aperiodicAutoCorr
        (ComplementarySeq.phaseCode 2 fun j : Fin L ↦ f j.val) τ =
      ((∑ k ∈ Finset.range (L - τ.toNat),
        if k + τ.toNat < L then
          zmod2SignInt (f k - f (k + τ.toNat))
        else 0 : ℤ) : ℂ) := by
  rw [ComplementarySeq.aperiodicAutoCorr_phaseCode_of_nonneg 2 _ hτ, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · exact stdAddChar_zmod2_eq_intCast _
  · simp

private def zmod6HalfSignInt (x : ZMod 6) : ℤ :=
  if x = 0 then 1 else -1

private lemma stdAddChar_zmod6_three :
    ZMod.stdAddChar (3 : ZMod 6) = (-1 : ℂ) := by
  have h3 : (3 : ZMod 6) = ((3 : ℤ) : ZMod 6) := by rfl
  rw [h3, ZMod.stdAddChar_coe]
  have harg : 2 * Real.pi * Complex.I * ((3 : ℤ) : ℂ) / (6 : ℕ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma stdAddChar_zmod6_eq_intCast {x : ZMod 6} (hx : x = 0 ∨ x = 3) :
    ZMod.stdAddChar x = (zmod6HalfSignInt x : ℂ) := by
  rcases hx with rfl | rfl
  · simp [zmod6HalfSignInt]
  · have hne : (3 : ZMod 6) ≠ 0 := by decide
    rw [stdAddChar_zmod6_three]
    simp [zmod6HalfSignInt, hne]

private lemma zmod6_sub_half {a b : ZMod 6} (ha : a = 0 ∨ a = 3) (hb : b = 0 ∨ b = 3) :
    a - b = 0 ∨ a - b = 3 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma aperiodicAutoCorr_phaseCode_zmod6_half {L : ℕ} (f : ℕ → ZMod 6)
    (hf : ∀ j : ℕ, j < L → f j = 0 ∨ f j = 3) {τ : ℤ} (hτ : 0 ≤ τ) :
    ComplementarySeq.aperiodicAutoCorr
        (ComplementarySeq.phaseCode 6 fun j : Fin L ↦ f j.val) τ =
      ((∑ k ∈ Finset.range (L - τ.toNat),
        if k + τ.toNat < L then
          zmod6HalfSignInt (f k - f (k + τ.toNat))
        else 0 : ℤ) : ℂ) := by
  rw [ComplementarySeq.aperiodicAutoCorr_phaseCode_of_nonneg 6 _ hτ, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k + τ.toNat < L
  · simp only [hk, ↓reduceDIte, ↓reduceIte]
    exact stdAddChar_zmod6_eq_intCast
      (zmod6_sub_half (hf k (Nat.lt_of_add_right_lt hk)) (hf (k + τ.toNat) hk))
  · simp [hk]

private lemma aperiodicAutoCorr_natCast_of_nonneg {L : ℕ} (f : ℕ → ℕ)
    {τ : ℤ} (hτ : 0 ≤ τ) :
    ComplementarySeq.aperiodicAutoCorr (fun j : Fin L ↦ (f j.val : ℂ)) τ =
      ((∑ k ∈ Finset.range (L - τ.toNat),
        if k + τ.toNat < L then
          f k * f (k + τ.toNat)
        else 0 : ℕ) : ℂ) := by
  rw [ComplementarySeq.aperiodicAutoCorr_apply,
    ComplementarySeq.aperiodicCrossCorr_of_nonneg _ _ hτ, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

end PrivateHelpers

/-! ### Counterexample 1: Multi-Prime Construction Without Distinct Primes -/

section CounterexampleOne

private def thmGenPhase (γ : Fin 4) (j : ℕ) : ZMod 2 :=
  (((j % 2) * (γ.val % 2) + (j / 4) * (γ.val / 2) : ℕ) : ZMod 2)

/-- Binary phase-coded family `a^{(γ₁, γ₂)}(v₁, u₁, u₂) = v₁ γ₁ + u₂ γ₂ (mod 2)` of four
length-`8` sequences for `k = 2`, `p = (2, 2)`, `lam = 2`, `m = (1, 2)`, and `s = (1, 2)`,
with `v₁ = j % 2`, `u₁ = (j / 2) % 2`, `u₂ = (j / 4) % 2`, `γ₁ = γ % 2`, and `γ₂ = γ / 2`. -/
noncomputable def thmGenCounterSeq (γ : Fin 4) : Fin 8 → ℂ :=
  ComplementarySeq.phaseCode 2 fun j : Fin 8 ↦ thmGenPhase γ j.val

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.thmGenCounterSeq`. -/
theorem thmGenCounterSeq_def (γ : Fin 4) :
    thmGenCounterSeq γ =
      ComplementarySeq.phaseCode 2 fun j : Fin 8 ↦
        (((j.val % 2) * (γ.val % 2) + (j.val / 4) * (γ.val / 2) : ℕ) : ZMod 2) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.thmGenCounterSeq`. -/
@[simp, grind =]
theorem thmGenCounterSeq_apply (γ : Fin 4) (j : Fin 8) :
    thmGenCounterSeq γ j =
      ZMod.stdAddChar (N := 2)
        (((j.val % 2 : ℕ) : ZMod 2) * ((γ.val % 2 : ℕ) : ZMod 2) +
          ((j.val / 4 : ℕ) : ZMod 2) * ((γ.val / 2 : ℕ) : ZMod 2)) := by
  rw [thmGenCounterSeq_def, ComplementarySeq.phaseCode_apply]
  push_cast
  rfl

/-- `Papers.arxiv_2305_04698.thmGenCounterSeq` coincides pointwise with
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` at `k = 2`, `p = (2, 2)`, `m = (1, 2)`,
`s = (1, 2)`, `lam = 2`, identity permutations, and zero coefficients `g = 0`, `g₀ = 0`, `h = 0`.
-/
theorem thmGenCounterSeq_eq_multiPrimePhaseSeq (γ : Fin 4) (j : Fin 8) :
    thmGenCounterSeq γ j =
      multiPrimePhaseSeq (fun _ : Fin 2 ↦ 2) ![1, 2] ![1, 2] 2
        (fun α ↦ by fin_cases α <;> decide)
        (fun α ↦ by fin_cases α <;> decide)
        (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (γ.cast (by decide)) (j.cast (by decide)) := by
  rw [thmGenCounterSeq_apply, multiPrimePhaseSeq_apply]
  congr 1
  rw [multiPrimePhaseFun_apply, Fin.sum_univ_two, singlePrimePhaseFun_apply,
    singlePrimePhaseFun_apply, singlePrimeBaseFun_apply, singlePrimeBaseFun_apply]
  have h0 : ∀ f : Fin ((![1, 2] : Fin 2 → ℕ) 0 - (![1, 2] : Fin 2 → ℕ) 0) → ZMod 2,
      ∑ i, f i = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by simp)
  have h1 : ∀ f : Fin ((![1, 2] : Fin 2 → ℕ) 1 - (![1, 2] : Fin 2 → ℕ) 1) → ZMod 2,
      ∑ i, f i = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by simp)
  rw [h0, h1]
  simp only [Equiv.refl_apply, ite_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    mul_zero, Nat.div_self (by decide : 0 < 2), Nat.cast_one, one_mul]
  have hprodJ : (∏ α : Fin 1, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α.castSucc) = 2 := by decide
  have htotJ : (∏ α : Fin 2, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α) = 8 := by decide
  have hlastJ : (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) ⟨1, by decide⟩ = 4 := by decide
  have hjeq :
      j.cast (by decide : 8 = ∏ α : Fin 2, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α) =
        ⟨(⟨j.val / 2, by omega⟩ : Fin ((2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) ⟨1, by decide⟩)).val *
          (∏ α : Fin 1, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α.castSucc) +
          (⟨j.val % 2, by omega⟩ :
            Fin (∏ α : Fin 1, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α.castSucc)).val, by
            dsimp only; rw [hprodJ, htotJ]; omega⟩ := by
    ext
    simp only [Fin.val_cast, hprodJ]
    omega
  have hv0 : ∀ k : Fin ((![1, 2] : Fin 2 → ℕ) 0 - (![1, 2] : Fin 2 → ℕ) 0 + 1),
      ((multiBlockEquiv 2 (fun _ : Fin 2 ↦ 2) ![1, 2] (j.cast (by decide)) 0
          (liftTailCoord ((![1, 2] : Fin 2 → ℕ) 0) ((![1, 2] : Fin 2 → ℕ) 0)
            (by decide) (by decide) k) : Fin 2) : ℕ) = j.val % 2 := by
    intro k
    rw [hjeq, multiBlockEquiv_mul_add (k := 1) (fun _ : Fin 2 ↦ 2) (![1, 2] : Fin 2 → ℕ)]
    change (Fin.snoc (α := fun α : Fin 2 ↦ Fin ((![1, 2] : Fin 2 → ℕ) α) → Fin 2) _ _
      (0 : Fin 1).castSucc (liftTailCoord _ _ _ _ k) : Fin 2).val = j.val % 2
    rw [Fin.snoc_castSucc, multiBlockEquiv_one]
    change (radixVecEquiv 2 1 ⟨j.val % 2, by omega⟩
      (liftTailCoord 1 1 (by decide) (by decide) k) : Fin 2).val = j.val % 2
    rw [val_radixVecEquiv_apply]
    have hk : k.val = 0 := by have := k.isLt; simp at this; omega
    change j.val % 2 / 2 ^ (0 + k.val) % 2 = j.val % 2
    rw [hk]
    omega
  have hv1 : ∀ k : Fin ((![1, 2] : Fin 2 → ℕ) 1 - (![1, 2] : Fin 2 → ℕ) 1 + 1),
      ((multiBlockEquiv 2 (fun _ : Fin 2 ↦ 2) ![1, 2] (j.cast (by decide)) 1
          (liftTailCoord ((![1, 2] : Fin 2 → ℕ) 1) ((![1, 2] : Fin 2 → ℕ) 1)
            (by decide) (by decide) k) : Fin 2) : ℕ) = j.val / 4 := by
    intro k
    rw [hjeq, multiBlockEquiv_mul_add (k := 1) (fun _ : Fin 2 ↦ 2) (![1, 2] : Fin 2 → ℕ)]
    change (Fin.snoc (α := fun α : Fin 2 ↦ Fin ((![1, 2] : Fin 2 → ℕ) α) → Fin 2) _ _
      (Fin.last 1) (liftTailCoord _ _ _ _ k) : Fin 2).val = j.val / 4
    rw [Fin.snoc_last]
    change (radixVecEquiv 2 2 ⟨j.val / 2, by omega⟩
      (liftTailCoord 2 2 (by decide) (by decide) k) : Fin 2).val = j.val / 4
    rw [val_radixVecEquiv_apply]
    have hk : k.val = 0 := by have := k.isLt; simp at this; omega
    change j.val / 2 / 2 ^ (1 + k.val) % 2 = j.val / 4
    rw [hk]
    omega
  have hprodG : (∏ _ : Fin 1, (2 : ℕ)) = 2 := by decide
  have htotG : (∏ _ : Fin 2, (2 : ℕ)) = 4 := by decide
  have hγeq :
      γ.cast (by decide : 4 = ∏ _ : Fin 2, (2 : ℕ)) =
        ⟨(⟨γ.val / 2, by omega⟩ : Fin 2).val * (∏ _ : Fin 1, (2 : ℕ)) +
          (⟨γ.val % 2, by omega⟩ : Fin (∏ _ : Fin 1, (2 : ℕ))).val, by
            dsimp only; rw [hprodG, htotG]; omega⟩ := by
    ext
    simp only [Fin.val_cast, hprodG]
    omega
  have hγ0 :
      ((multiGammaEquiv 2 (fun _ : Fin 2 ↦ 2) (γ.cast (by decide)) 0 : Fin 2) : ℕ) =
        γ.val % 2 := by
    rw [hγeq, multiGammaEquiv_mul_add (k := 1) (fun _ : Fin 2 ↦ 2)]
    change (Fin.snoc (α := fun _ : Fin 2 ↦ Fin 2) _ _ (0 : Fin 1).castSucc : Fin 2).val = _
    rw [Fin.snoc_castSucc, multiGammaEquiv_one]
    rfl
  have hγ1 :
      ((multiGammaEquiv 2 (fun _ : Fin 2 ↦ 2) (γ.cast (by decide)) 1 : Fin 2) : ℕ) =
        γ.val / 2 := by
    rw [hγeq, multiGammaEquiv_mul_add (k := 1) (fun _ : Fin 2 ↦ 2)]
    change (Fin.snoc (α := fun _ : Fin 2 ↦ Fin 2) _ _ (Fin.last 1) : Fin 2).val = _
    rw [Fin.snoc_last]
  rw [hv0, hv1, hγ0, hγ1]

/-- The four sequences in `Papers.arxiv_2305_04698.thmGenCounterSeq` are pairwise distinct. -/
theorem injective_thmGenCounterSeq : Function.Injective thmGenCounterSeq := by
  intro γ₁ γ₂ hEq
  have hsign :
      (fun j : Fin 8 ↦ zmod2SignInt (thmGenPhase γ₁ j.val)) =
      (fun j : Fin 8 ↦ zmod2SignInt (thmGenPhase γ₂ j.val)) := by
    ext j
    have hj := congrFun hEq j
    simp only [thmGenCounterSeq, ComplementarySeq.phaseCode_apply,
      stdAddChar_zmod2_eq_intCast] at hj
    exact Int.cast_injective hj
  have hdec :
      ∀ a b : Fin 4,
        (fun j : Fin 8 ↦ zmod2SignInt (thmGenPhase a j.val)) =
        (fun j : Fin 8 ↦ zmod2SignInt (thmGenPhase b j.val)) →
        a = b := by
    decide
  exact hdec γ₁ γ₂ hsign

/-- At shift `τ = 2`, the sum of aperiodic autocorrelations of
`Papers.arxiv_2305_04698.thmGenCounterSeq` equals `16`. -/
theorem sum_aperiodicAutoCorr_thmGenCounterSeq_two :
    ∑ γ : Fin 4, ComplementarySeq.aperiodicAutoCorr (thmGenCounterSeq γ) 2 = 16 := by
  have h2 : ∀ γ : Fin 4,
      ComplementarySeq.aperiodicAutoCorr (thmGenCounterSeq γ) 2 =
        ((∑ k ∈ Finset.range (8 - (2 : ℤ).toNat),
          if k + (2 : ℤ).toNat < 8 then
            zmod2SignInt (thmGenPhase γ k - thmGenPhase γ (k + (2 : ℤ).toNat))
          else 0 : ℤ) : ℂ) :=
    fun γ ↦ aperiodicAutoCorr_phaseCode_zmod2 (thmGenPhase γ) (τ := 2) (by omega)
  simp_rw [h2]
  rw [← Int.cast_sum]
  have hsum :
      (∑ γ : Fin 4, ∑ k ∈ Finset.range (8 - (2 : ℤ).toNat),
        if k + (2 : ℤ).toNat < 8 then
          zmod2SignInt (thmGenPhase γ k - thmGenPhase γ (k + (2 : ℤ).toNat))
        else 0) = 16 := by
    decide
  rw [hsum]
  norm_num

/-- `Papers.arxiv_2305_04698.thmGenCounterSeq` is not a `(4, 8, 2)`-multiple shift complementary
set. -/
theorem not_isMscs_thmGenCounterSeq :
    ¬ ComplementarySeq.IsMultipleShiftComplementarySet 4 8 2 thmGenCounterSeq := by
  rw [ComplementarySeq.isMultipleShiftComplementarySet_iff]
  rintro ⟨_, h⟩
  have h2 := h 2 (by decide) (by decide)
  rw [sum_aperiodicAutoCorr_thmGenCounterSeq_two] at h2
  norm_num at h2

/-- Direct refutation of the un-coprime multi-prime construction on
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` for `k = 2`, `p = (2, 2)`, `m = (1, 2)`,
`s = (1, 2)`, and `lam = 2`. -/
theorem not_isMscs_multiPrimePhaseSeq_counterexample :
    ¬ ComplementarySeq.IsMultipleShiftComplementarySet
        (∏ _ : Fin 2, (2 : ℕ))
        (∏ α : Fin 2, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α)
        (∏ α : Fin 2, (2 : ℕ) ^ ((![1, 2] : Fin 2 → ℕ) α - 1))
        (multiPrimePhaseSeq (fun _ : Fin 2 ↦ 2) ![1, 2] ![1, 2] 2
          (fun α ↦ by fin_cases α <;> decide)
          (fun α ↦ by fin_cases α <;> decide)
          (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)) := by
  intro hMscs
  apply not_isMscs_thmGenCounterSeq
  rw [ComplementarySeq.isMultipleShiftComplementarySet_iff] at hMscs ⊢
  refine ⟨by omega, fun τ hτ₀ hτS ↦ ?_⟩
  have hS : (∏ α : Fin 2, (2 : ℕ) ^ ((![1, 2] : Fin 2 → ℕ) α - 1)) = 2 := by decide
  have hM : (∏ _ : Fin 2, (2 : ℕ)) = 4 := by decide
  have hL : (∏ α : Fin 2, (2 : ℕ) ^ (![1, 2] : Fin 2 → ℕ) α) = 8 := by decide
  have hzero := hMscs.2 τ hτ₀ (by simpa [hS] using hτS)
  have hEq :
      (∑ γ : Fin 4, ComplementarySeq.aperiodicAutoCorr (thmGenCounterSeq γ) τ) =
        ∑ γ : Fin (∏ _ : Fin 2, (2 : ℕ)),
          ComplementarySeq.aperiodicAutoCorr
            (multiPrimePhaseSeq (fun _ : Fin 2 ↦ 2) ![1, 2] ![1, 2] 2
              (fun α ↦ by fin_cases α <;> decide)
              (fun α ↦ by fin_cases α <;> decide)
              (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) γ) τ := by
    refine Fintype.sum_equiv (finCongr hM.symm) _ _ fun γ ↦ ?_
    have hseq :
        thmGenCounterSeq γ =
          (multiPrimePhaseSeq (fun _ : Fin 2 ↦ 2) ![1, 2] ![1, 2] 2
            (fun α ↦ by fin_cases α <;> decide)
            (fun α ↦ by fin_cases α <;> decide)
            (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
            (finCongr hM.symm γ)) ∘ Fin.cast hL.symm := by
      ext j
      exact thmGenCounterSeq_eq_multiPrimePhaseSeq γ j
    rw [hseq]
    cases hL
    rfl
  rw [hEq, hzero]

end CounterexampleOne

/-! ### Counterexample 2: Second Construction for `m_{k+1} = 2` and Unexponentiated Phases -/

section CounterexampleTwo

private def thmGen2PhaseM2 (γ : Fin 2) (j : ℕ) : ZMod 6 :=
  (((3 * (j % 2) * γ.val : ℕ) : ZMod 6))

private lemma thmGen2PhaseM2_half (γ : Fin 2) (j : ℕ) (hj : j < 18) :
    thmGen2PhaseM2 γ j = 0 ∨ thmGen2PhaseM2 γ j = 3 := by
  have hdec :
      ∀ a : Fin 2, ∀ n : Fin 18,
        thmGen2PhaseM2 a n.val = 0 ∨ thmGen2PhaseM2 a n.val = 3 := by
    decide
  exact hdec γ ⟨j, hj⟩

/-- Phase-coded sequence family `b^γ(v₁, u₁, u₂) = 3 v₁ γ (mod 6)` of two length-`18` sequences
for `k = 1`, `p₁ = 2`, `m₁ = 1`, `s₁ = 1`, `p₂ = 3`, `m₂ = 2`, `lam = 6`, and `g_{3,1} = g_3 = 0`,
in the paper's Kronecker block order $f_{p_2} \otimes a^\gamma$ (`v₁ = j % 2`). -/
noncomputable def thmGen2CounterSeqM2 (γ : Fin 2) : Fin 18 → ℂ :=
  ComplementarySeq.phaseCode 6 fun j : Fin 18 ↦ thmGen2PhaseM2 γ j.val

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.thmGen2CounterSeqM2`. -/
theorem thmGen2CounterSeqM2_def (γ : Fin 2) :
    thmGen2CounterSeqM2 γ =
      ComplementarySeq.phaseCode 6 fun j : Fin 18 ↦
        (((3 * (j.val % 2) * γ.val : ℕ) : ZMod 6)) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.thmGen2CounterSeqM2`. -/
@[simp, grind =]
theorem thmGen2CounterSeqM2_apply (γ : Fin 2) (j : Fin 18) :
    thmGen2CounterSeqM2 γ j =
      ZMod.stdAddChar (N := 6)
        ((3 : ZMod 6) * ((j.val % 2 : ℕ) : ZMod 6) * ((γ.val : ℕ) : ZMod 6)) := by
  rw [thmGen2CounterSeqM2_def, ComplementarySeq.phaseCode_apply]
  push_cast
  rfl

/-- `Papers.arxiv_2305_04698.thmGen2CounterSeqM2` coincides pointwise with
`PaperLib.InformationTheory.ComplementarySeq.phaseCode 6` applied to
`Papers.arxiv_2305_04698.multivarSeq` for the `k = 1`, `p₁ = 2`, `m₁ = 1`, `s₁ = 1`, `p₂ = 3`,
`m₂ = 2`, `lam = 6` multivariable function $b^\gamma(v_1, u_1, u_2) = a^\gamma(v_1)$ in the
paper's Kronecker block order. -/
theorem thmGen2CounterSeqM2_eq_phaseCode_multivarSeq (γ : Fin 2) (j : Fin 18) :
    thmGen2CounterSeqM2 γ j =
      ComplementarySeq.phaseCode 6
        (@multivarSeq 6 2 (![2, 3] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℕ)
          (fun α ↦ ⟨by fin_cases α <;> decide⟩)
          (fun v ↦
            multiPrimePhaseFun (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) 6
              (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ Equiv.refl _)
              (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ γ) (fun _ ↦ v 0)))
        (j.cast (by decide)) := by
  let : ∀ α : Fin 2, NeZero ((![2, 3] : Fin 2 → ℕ) α) := fun α ↦ ⟨by fin_cases α <;> decide⟩
  rw [thmGen2CounterSeqM2_apply, ComplementarySeq.phaseCode_apply, multivarSeq_apply]
  congr 1
  let v0 : MultivarDom 1 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) :=
    fun _ ↦ multiBlockEquiv 2 (![2, 3] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℕ) (j.cast (by decide)) 0
  change (3 : ZMod 6) * ((j.val % 2 : ℕ) : ZMod 6) * ((γ.val : ℕ) : ZMod 6) =
    multiPrimePhaseFun (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) 6
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ Equiv.refl _)
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ γ) v0
  rw [multiPrimePhaseFun_apply, Fin.sum_univ_one, singlePrimePhaseFun_apply,
    singlePrimeBaseFun_apply]
  have h0 : ∀ f : Fin (1 - 1) → ZMod 6, ∑ i, f i = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
  rw [h0]
  simp only [Equiv.refl_apply, ite_self, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    mul_zero]
  have hdiv : ((6 / 2 : ℕ) : ZMod 6) = (3 : ZMod 6) := by decide
  rw [hdiv]
  have hv0 : ∀ k : Fin (1 - 1 + 1),
      ((v0 0 (liftTailCoord 1 1 le_rfl le_rfl k) : Fin 2) : ℕ) = j.val % 2 := by
    intro k
    dsimp only [v0]
    have hprod :
        (∏ α : Fin 1, (![2, 3] : Fin 2 → ℕ) α.castSucc ^ (![1, 2] : Fin 2 → ℕ) α.castSucc) = 2 := by
      decide
    have hlast : (![2, 3] : Fin 2 → ℕ) ⟨1, by decide⟩ ^ (![1, 2] : Fin 2 → ℕ) ⟨1, by decide⟩ = 9 :=
      by decide
    have htot : (∏ α : Fin 2, (![2, 3] : Fin 2 → ℕ) α ^ (![1, 2] : Fin 2 → ℕ) α) = 18 := by decide
    have hjeq :
        j.cast (by decide : 18 = ∏ α : Fin 2, (![2, 3] : Fin 2 → ℕ) α ^ (![1, 2] : Fin 2 → ℕ) α) =
          ⟨(⟨j.val / 2, by omega⟩ : Fin ((![2, 3] : Fin 2 → ℕ) ⟨1, by decide⟩ ^
              (![1, 2] : Fin 2 → ℕ) ⟨1, by decide⟩)).val *
            (∏ α : Fin 1, (![2, 3] : Fin 2 → ℕ) α.castSucc ^ (![1, 2] : Fin 2 → ℕ) α.castSucc) +
            (⟨j.val % 2, by omega⟩ : Fin (∏ α : Fin 1,
              (![2, 3] : Fin 2 → ℕ) α.castSucc ^ (![1, 2] : Fin 2 → ℕ) α.castSucc)).val, by
              dsimp only; rw [hprod, htot]; omega⟩ := by
      ext
      simp only [Fin.val_cast, hprod]
      omega
    rw [hjeq, multiBlockEquiv_mul_add (k := 1) (![2, 3] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℕ)]
    change (Fin.snoc (α := fun α : Fin 2 ↦ Fin ((![1, 2] : Fin 2 → ℕ) α) →
      Fin ((![2, 3] : Fin 2 → ℕ) α)) _ _ (0 : Fin 1).castSucc
        (liftTailCoord 1 1 le_rfl le_rfl k) : Fin 2).val = j.val % 2
    rw [Fin.snoc_castSucc, multiBlockEquiv_one]
    change (radixVecEquiv 2 1 ⟨j.val % 2, by omega⟩
      (liftTailCoord 1 1 le_rfl le_rfl k) : Fin 2).val = j.val % 2
    rw [val_radixVecEquiv_apply]
    have hk : k.val = 0 := by omega
    simp only [val_liftTailCoord, Nat.sub_self, hk, add_zero, pow_zero, Nat.div_one,
      Nat.mod_mod_of_dvd _ (dvd_refl 2)]
  rw [hv0]

/-- The two sequences in `Papers.arxiv_2305_04698.thmGen2CounterSeqM2` are distinct. -/
theorem injective_thmGen2CounterSeqM2 : Function.Injective thmGen2CounterSeqM2 := by
  intro γ₁ γ₂ hEq
  have hsign :
      (fun j : Fin 18 ↦ zmod6HalfSignInt (thmGen2PhaseM2 γ₁ j.val)) =
      (fun j : Fin 18 ↦ zmod6HalfSignInt (thmGen2PhaseM2 γ₂ j.val)) := by
    ext j
    have hj := congrFun hEq j
    simp only [thmGen2CounterSeqM2, ComplementarySeq.phaseCode_apply] at hj
    rw [stdAddChar_zmod6_eq_intCast (thmGen2PhaseM2_half γ₁ j.val j.isLt),
      stdAddChar_zmod6_eq_intCast (thmGen2PhaseM2_half γ₂ j.val j.isLt)] at hj
    exact Int.cast_injective hj
  have hdec :
      ∀ a b : Fin 2,
        (fun j : Fin 18 ↦ zmod6HalfSignInt (thmGen2PhaseM2 a j.val)) =
        (fun j : Fin 18 ↦ zmod6HalfSignInt (thmGen2PhaseM2 b j.val)) →
        a = b := by
    decide
  exact hdec γ₁ γ₂ hsign

/-- At shift `τ = 6`, the sum of aperiodic autocorrelations of
`Papers.arxiv_2305_04698.thmGen2CounterSeqM2` equals `24`. -/
theorem sum_aperiodicAutoCorr_thmGen2CounterSeqM2_six :
    ∑ γ : Fin 2, ComplementarySeq.aperiodicAutoCorr (thmGen2CounterSeqM2 γ) 6 = 24 := by
  have h6 : ∀ γ : Fin 2,
      ComplementarySeq.aperiodicAutoCorr (thmGen2CounterSeqM2 γ) 6 =
        ((∑ k ∈ Finset.range (18 - (6 : ℤ).toNat),
          if k + (6 : ℤ).toNat < 18 then
            zmod6HalfSignInt (thmGen2PhaseM2 γ k - thmGen2PhaseM2 γ (k + (6 : ℤ).toNat))
          else 0 : ℤ) : ℂ) :=
    fun γ ↦ aperiodicAutoCorr_phaseCode_zmod6_half
      (thmGen2PhaseM2 γ) (thmGen2PhaseM2_half γ) (τ := 6) (by omega)
  simp_rw [h6]
  rw [← Int.cast_sum]
  have hsum :
      (∑ γ : Fin 2, ∑ k ∈ Finset.range (18 - (6 : ℤ).toNat),
        if k + (6 : ℤ).toNat < 18 then
          zmod6HalfSignInt (thmGen2PhaseM2 γ k - thmGen2PhaseM2 γ (k + (6 : ℤ).toNat))
        else 0) = 24 := by
    decide
  rw [hsum]
  norm_num

/-- `Papers.arxiv_2305_04698.thmGen2CounterSeqM2` is not a `(2, 18, 3)`-multiple shift
complementary set. -/
theorem not_isMscs_thmGen2CounterSeqM2 :
    ¬ ComplementarySeq.IsMultipleShiftComplementarySet 2 18 3 thmGen2CounterSeqM2 := by
  rw [ComplementarySeq.isMultipleShiftComplementarySet_iff]
  rintro ⟨_, h⟩
  have h6 := h 6 (by decide) (by decide)
  rw [sum_aperiodicAutoCorr_thmGen2CounterSeqM2_six] at h6
  norm_num at h6

private def thmGen2UnexpNat (γ : Fin 2) (j : ℕ) : ℕ :=
  (3 * (j % 2) * γ.val + 1) % 6

/-- Unexponentiated integer sequence family `b^γ(v₁, u₁) = (3 v₁ γ + 1) mod 6` cast directly
into `ℂ` on `Fin 6` for `γ : Fin 2`, in the paper's Kronecker block order $f_{p_2} \otimes a^\gamma$
(`v₁ = j % 2`). -/
def thmGen2CounterSeqUnexp (γ : Fin 2) : Fin 6 → ℂ :=
  fun j : Fin 6 ↦ (thmGen2UnexpNat γ j.val : ℂ)

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp`. -/
theorem thmGen2CounterSeqUnexp_def (γ : Fin 2) :
    thmGen2CounterSeqUnexp γ =
      fun j : Fin 6 ↦ (((3 * (j.val % 2) * γ.val + 1) % 6 : ℕ) : ℂ) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp`. -/
@[simp, grind =]
theorem thmGen2CounterSeqUnexp_apply (γ : Fin 2) (j : Fin 6) :
    thmGen2CounterSeqUnexp γ j = (((3 * (j.val % 2) * γ.val + 1) % 6 : ℕ) : ℂ) := by
  rfl

/-- `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp` coincides pointwise with the unexponentiated
`ZMod.val` cast of `Papers.arxiv_2305_04698.multivarSeq` applied to
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun` for `k = 1`, `p₁ = 2`, `m₁ = 1`, `s₁ = 1`,
`p₂ = 3`, `m₂ = 1`, `lam = 6`, `g_{3,1} = 0`, and `g_3 = 1`. -/
theorem thmGen2CounterSeqUnexp_eq_natCast_multivarSeq (γ : Fin 2) (j : Fin 6) :
    thmGen2CounterSeqUnexp γ j =
      ((@multivarSeq 6 2 (![2, 3] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ)
          (fun α ↦ ⟨by fin_cases α <;> decide⟩)
          (fun v ↦
            extendedMultiPrimePhaseFun (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) 3 6
              (fun _ ↦ le_rfl) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 1
              (fun _ ↦ γ) (fun _ ↦ v 0) (v 1 ⟨0, by decide⟩))
          (j.cast (by decide))).val : ℂ) := by
  let : ∀ α : Fin 2, NeZero ((![2, 3] : Fin 2 → ℕ) α) := fun α ↦ ⟨by fin_cases α <;> decide⟩
  rw [thmGen2CounterSeqUnexp_apply, multivarSeq_apply]
  have hcast :
      (3 * (j.val % 2) * γ.val + 1) % 6 =
        (((3 * (j.val % 2) * γ.val + 1 : ℕ) : ZMod 6)).val :=
    (ZMod.val_natCast (n := 6) _).symm
  rw [hcast]
  congr 2
  let v0 : MultivarDom 1 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) :=
    fun _ ↦ multiBlockEquiv 2 (![2, 3] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) (j.cast (by decide)) 0
  let v1 : Fin 3 :=
    multiBlockEquiv 2 (![2, 3] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ) (j.cast (by decide)) 1
      ⟨0, by decide⟩
  change (((3 * (j.val % 2) * γ.val + 1 : ℕ) : ZMod 6)) =
    extendedMultiPrimePhaseFun (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) 3 6
      (fun _ ↦ le_rfl) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ ↦ 0) 0 1
      (fun _ ↦ γ) v0 v1
  rw [extendedMultiPrimePhaseFun_apply, multiPrimePhaseFun_apply, Fin.sum_univ_one,
    singlePrimePhaseFun_apply, singlePrimeBaseFun_apply]
  have h0 : ∀ f : Fin (1 - 1) → ZMod 6, ∑ i, f i = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
  rw [h0]
  simp only [Equiv.permCongr_apply, Equiv.refl_apply, Equiv.apply_symm_apply, ite_self, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, mul_zero]
  have hv0 : ∀ k : Fin (1 - 1 + 1),
      ((v0 0 (liftTailCoord 1 1 le_rfl le_rfl k) : Fin 2) : ℕ) = j.val % 2 := by
    intro k
    dsimp only [v0]
    have hprod :
        (∏ α : Fin 1, (![2, 3] : Fin 2 → ℕ) α.castSucc ^ (![1, 1] : Fin 2 → ℕ) α.castSucc) = 2 := by
      decide
    have hlast : (![2, 3] : Fin 2 → ℕ) ⟨1, by decide⟩ ^ (![1, 1] : Fin 2 → ℕ) ⟨1, by decide⟩ = 3 :=
      by decide
    have htot : (∏ α : Fin 2, (![2, 3] : Fin 2 → ℕ) α ^ (![1, 1] : Fin 2 → ℕ) α) = 6 := by decide
    have hjeq :
        j.cast (by decide : 6 = ∏ α : Fin 2, (![2, 3] : Fin 2 → ℕ) α ^ (![1, 1] : Fin 2 → ℕ) α) =
          ⟨(⟨j.val / 2, by omega⟩ : Fin ((![2, 3] : Fin 2 → ℕ) ⟨1, by decide⟩ ^
              (![1, 1] : Fin 2 → ℕ) ⟨1, by decide⟩)).val *
            (∏ α : Fin 1, (![2, 3] : Fin 2 → ℕ) α.castSucc ^ (![1, 1] : Fin 2 → ℕ) α.castSucc) +
            (⟨j.val % 2, by omega⟩ : Fin (∏ α : Fin 1,
              (![2, 3] : Fin 2 → ℕ) α.castSucc ^ (![1, 1] : Fin 2 → ℕ) α.castSucc)).val, by
              dsimp only; rw [hprod, htot]; omega⟩ := by
      ext
      simp only [Fin.val_cast, hprod]
      omega
    rw [hjeq, multiBlockEquiv_mul_add (k := 1) (![2, 3] : Fin 2 → ℕ) (![1, 1] : Fin 2 → ℕ)]
    change (Fin.snoc (α := fun α : Fin 2 ↦ Fin ((![1, 1] : Fin 2 → ℕ) α) →
      Fin ((![2, 3] : Fin 2 → ℕ) α)) _ _ (0 : Fin 1).castSucc
        (liftTailCoord 1 1 le_rfl le_rfl k) : Fin 2).val = j.val % 2
    rw [Fin.snoc_castSucc, multiBlockEquiv_one]
    change (radixVecEquiv 2 1 ⟨j.val % 2, by omega⟩
      (liftTailCoord 1 1 le_rfl le_rfl k) : Fin 2).val = j.val % 2
    rw [val_radixVecEquiv_apply]
    have hk : k.val = 0 := by omega
    simp only [val_liftTailCoord, Nat.sub_self, hk, add_zero, pow_zero, Nat.div_one,
      Nat.mod_mod_of_dvd _ (dvd_refl 2)]
  rw [hv0]
  have hdiv : ((6 / 2 : ℕ) : ZMod 6) = (3 : ZMod 6) := by decide
  rw [hdiv]
  push_cast
  ring

/-- The two sequences in `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp` are distinct. -/
theorem injective_thmGen2CounterSeqUnexp : Function.Injective thmGen2CounterSeqUnexp := by
  intro γ₁ γ₂ hEq
  have hnat :
      (fun j : Fin 6 ↦ thmGen2UnexpNat γ₁ j.val) =
      (fun j : Fin 6 ↦ thmGen2UnexpNat γ₂ j.val) := by
    ext j
    have hj := congrFun hEq j
    simp only [thmGen2CounterSeqUnexp] at hj
    exact Nat.cast_injective hj
  have hdec :
      ∀ a b : Fin 2,
        (fun j : Fin 6 ↦ thmGen2UnexpNat a j.val) =
        (fun j : Fin 6 ↦ thmGen2UnexpNat b j.val) →
        a = b := by
    decide
  exact hdec γ₁ γ₂ hnat

/-- At shift `τ = 3`, the sum of aperiodic autocorrelations of
`Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp` equals `15`. -/
theorem sum_aperiodicAutoCorr_thmGen2CounterSeqUnexp_three :
    ∑ γ : Fin 2, ComplementarySeq.aperiodicAutoCorr (thmGen2CounterSeqUnexp γ) 3 = 15 := by
  have h3 : ∀ γ : Fin 2,
      ComplementarySeq.aperiodicAutoCorr (thmGen2CounterSeqUnexp γ) 3 =
        ((∑ k ∈ Finset.range (6 - (3 : ℤ).toNat),
          if k + (3 : ℤ).toNat < 6 then
            thmGen2UnexpNat γ k * thmGen2UnexpNat γ (k + (3 : ℤ).toNat)
          else 0 : ℕ) : ℂ) :=
    fun γ ↦ aperiodicAutoCorr_natCast_of_nonneg (thmGen2UnexpNat γ) (τ := 3) (by omega)
  simp_rw [h3]
  rw [← Nat.cast_sum]
  have hsum :
      (∑ γ : Fin 2, ∑ k ∈ Finset.range (6 - (3 : ℤ).toNat),
        if k + (3 : ℤ).toNat < 6 then
          thmGen2UnexpNat γ k * thmGen2UnexpNat γ (k + (3 : ℤ).toNat)
        else 0) = 15 := by
    decide
  rw [hsum]
  norm_num

/-- `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp` is not a `(2, 6, 3)`-multiple shift
complementary set. -/
theorem not_isMscs_thmGen2CounterSeqUnexp :
    ¬ ComplementarySeq.IsMultipleShiftComplementarySet 2 6 3 thmGen2CounterSeqUnexp := by
  rw [ComplementarySeq.isMultipleShiftComplementarySet_iff]
  rintro ⟨_, h⟩
  have h3 := h 3 (by decide) (by decide)
  rw [sum_aperiodicAutoCorr_thmGen2CounterSeqUnexp_three] at h3
  norm_num at h3

end CounterexampleTwo

/-! ### Counterexample 3: Unnormalized PMEPR Bound and Zero-Index Offset -/

section CounterexampleThree

/-- Two-sequence family `A 0 = ![3, 0]`, `A 1 = ![0, 3]` of length `2` over `ℂ`. -/
def pmeprCounterFamily : Fin 2 → Fin 2 → ℂ
  | 0 => ![3, 0]
  | 1 => ![0, 3]

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.pmeprCounterFamily`. -/
theorem pmeprCounterFamily_def :
    pmeprCounterFamily = Fin.cases ![3, 0] (fun _ ↦ ![0, 3]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.pmeprCounterFamily`. -/
@[simp, grind =]
theorem pmeprCounterFamily_apply (i j : Fin 2) :
    pmeprCounterFamily i j = if i = j then 3 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The two sequences in `Papers.arxiv_2305_04698.pmeprCounterFamily` are distinct. -/
theorem injective_pmeprCounterFamily : Function.Injective pmeprCounterFamily := by
  intro i₁ i₂ hEq
  have h0 := congrFun hEq 0
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all

/-- `Papers.arxiv_2305_04698.pmeprCounterFamily` is a `(2, 2, 1)`-multiple shift complementary
set. -/
theorem isMscs_pmeprCounterFamily :
    ComplementarySeq.IsMultipleShiftComplementarySet 2 2 1 pmeprCounterFamily := by
  rw [ComplementarySeq.isMultipleShiftComplementarySet_iff_pos]
  refine ⟨by omega, fun τ hτ₀ hτL _ ↦ ?_⟩
  have hτ1 : τ = 1 := by omega
  subst hτ1
  simp only [Fin.sum_univ_two, ComplementarySeq.aperiodicAutoCorr_apply]
  rw [ComplementarySeq.aperiodicCrossCorr_of_nonneg _ _ (τ := 1) (by omega),
    ComplementarySeq.aperiodicCrossCorr_of_nonneg _ _ (τ := 1) (by omega)]
  have hsub : 2 - (1 : ℤ).toNat = 1 := by decide
  rw [hsub, Finset.sum_range_one]
  simp

/-- At `f = 0`, `df = 1`, `t = 0`, the instantaneous-to-average power ratio of
`pmeprCounterFamily 0` equals `9 / 2`. -/
theorem iapr_pmeprCounterFamily_zero :
    ComplementarySeq.iapr (pmeprCounterFamily 0) 0 1 0 = 9 / 2 := by
  rw [ComplementarySeq.iapr_apply, ComplementarySeq.ofdmEnvelope_zero_time]
  simp
  norm_num

/-- The peak-to-mean envelope power ratio of `pmeprCounterFamily 0` at `f = 0`, `df = 1` exceeds
`2 * 1`. -/
theorem not_pmepr_le_pmeprCounterFamily :
    ¬ (ComplementarySeq.pmepr (pmeprCounterFamily 0) 0 1 ≤ (2 * 1 : ℝ)) := by
  intro hle
  have hiapr :=
    ComplementarySeq.iapr_le_pmepr (pmeprCounterFamily 0) 0 1 0 (by simp) (by simp)
  rw [iapr_pmeprCounterFamily_zero] at hiapr
  linarith

/-- At `L = 1`, `S = 1`, `a = fun _ : Fin 1 ↦ (1 : ℂ)`, and `t = 0`, starting the folded
autocorrelation sum of Equation (34) at `k = 0` (`Finset.range 1`) yields `3 ≠ 1`, whereas starting
at `k = 1` (`Finset.Ico 1 1 = ∅`) yields `1`. -/
theorem eq34_zero_index_discrepancy :
    ((1 : ℝ) * 1 +
        2 * ∑ k ∈ Finset.range 1,
          (ComplementarySeq.aperiodicAutoCorr (fun _ : Fin 1 ↦ (1 : ℂ)) k * 1).re * 1 =
        (3 : ℝ)) ∧
      ((3 : ℝ) ≠ (1 : ℝ) * 1) ∧
      ((1 : ℝ) * 1 +
        2 * ∑ k ∈ Finset.Ico 1 1,
          (ComplementarySeq.aperiodicAutoCorr (fun _ : Fin 1 ↦ (1 : ℂ)) k * 1).re * 1 =
        (1 : ℝ) * 1) := by
  have ha0 :
      ComplementarySeq.aperiodicAutoCorr (fun _ : Fin 1 ↦ (1 : ℂ)) 0 = 1 := by
    simpa using
      ComplementarySeq.aperiodicAutoCorr_zero_of_norm_eq_one
        (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ ↦ norm_one)
  refine ⟨?_, by norm_num, ?_⟩
  · rw [Finset.sum_range_one]
    simp [ha0]
    norm_num
  · simp

/-- At `L = 1`, `S = 1`, `a = fun _ : Fin 1 ↦ (1 : ℂ)`, `f = 0`, `df = 1`, and `t = 0`, the
modulated envelope power sum in Equation (34) equals `1 * 1`. -/
theorem eq34_actual_envelope_sum_one :
    ∑ u : Fin 1,
      ‖ComplementarySeq.ofdmEnvelope
        (ComplementarySeq.freqModSeq 1 (fun _ : Fin 1 ↦ (1 : ℂ)) u) 0 1 0‖ ^ 2 =
      (1 : ℝ) * 1 := by
  simp

end CounterexampleThree

end Papers.arxiv_2305_04698
