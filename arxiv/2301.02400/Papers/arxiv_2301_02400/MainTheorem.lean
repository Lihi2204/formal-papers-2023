module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Theorem 1 of `arXiv:2301.02400v1`: 2D-ZCACS Construction, Unit-Exponent Optimality,
and Case-2 Disproof

This module formalizes Section 3 (`Theorem \ref{VrindavanBihari}`, `sn-article.tex:448-451`) of
Ghosh–Majhi–Paul (`arXiv:2301.02400v1`) for the proposed family
$S = \{\Omega_t^{\mathbf{c},\mathbf{d}}\}$ (`proposedFamilyS`):

1. **Outer block-weight orthogonality (`outerWeightMatrix_ortho`)**: the $m' \times n'$ character
   matrices $W_{\mathbf{c},\mathbf{d}}$ are mutually Frobenius-orthogonal via mixed-radix
   character orthogonality (`InformationTheory.sum_prod_rootOfUnity_mixedRadix_eq_ite`).
2. **Exact correlation structure for all $k_i, r_j \ge 1$**:
   - Off-zero-lag ZCZ vanishing inside $| \tau_1 | < m$, $| \tau_2 | < n$ holds unconditionally
     for all $k_i, r_j \ge 1$ (`proposedFamilyS_codeCrossCorr2D_of_ne_zero`).
   - Zero-lag cross-correlation (`proposedFamilyS_codeCrossCorr2D_zero`) vanishes unless outer
     indices agree and inner indices satisfy $p_i \mid (x_i - x'_i)$ and $q_j \mid (y_j - y'_j)$
     for all $i, j$.
3. **Positive unit-exponent theorem (`theorem1_unit_regime_isZCACS2D`,
   `theorem1_unit_regime_isOptimalZCACS2D`)**: whenever
   $(\forall i,\, p_i = 1 \lor k_i = 1)$ and $(\forall j,\, q_j = 1 \lor r_j = 1)$,
   `proposedFamilyS` is an optimal
   $2\text{D}\text{-}(\alpha_1, m \times n)\text{-}\mathrm{ZCACS}_\alpha^{(m'm)\times(n'n)}$.
4. **Case-2 refutation (`theorem1_disproof_of_exponent_ge_two`, `theorem1_literal_false`,
   `theorem1_standing_hypotheses_nonvacuous`)**: whenever some prime-or-$1$ base has exponent
   $\ge 2$, `proposedFamilyS` has a zero-lag collision between distinct codes and is neither a
   2D-ZCACS nor optimal.

## Main declarations

* `outerWeightMatrix_ortho`: Frobenius orthogonality of the outer modulation matrices.
* `proposedFamilyS_codeCrossCorr2D_zero`, `proposedFamilyS_codeCrossCorr2D_of_ne_zero`: exact
  zero-lag and off-zero-lag ZCZ correlation formulas for `proposedFamilyS`.
* `theorem1_unit_regime_isZCACS2D`, `theorem1_unit_regime_isOptimalZCACS2D`: positive Theorem 1
  in the unit-exponent regime.
* `theorem1_disproof_of_exponent_ge_two`, `theorem1_literal_false`,
  `theorem1_standing_hypotheses_nonvacuous`: Case-2 disproof of Theorem 1 and joint witness.

## Source correspondence

* `sn-article.tex`:
  - Section 3, Theorem 1 (`\label{VrindavanBihari}`, `sn-article.tex:448-451`):
    `outerWeightMatrix_ortho`, `proposedFamilyS_codeCrossCorr2D_zero`,
    `proposedFamilyS_codeCrossCorr2D_of_ne_zero`, `theorem1_unit_regime_isZCACS2D`,
    `theorem1_unit_regime_isOptimalZCACS2D`, `theorem1_disproof_of_exponent_ge_two`,
    `theorem1_literal_false`, `theorem1_standing_hypotheses_nonvacuous`.

## Formalization Notes

* **Theorem 1 (`\label{VrindavanBihari}`, `sn-article.tex:448-451`)**: inherits Lemma 3's zero-lag
  collision whenever $2 \le r_{j_0}$ (for prime $q_{j_0}$) or $2 \le p_{i_0} \land 2 \le k_{i_0}$
  (Case 2).
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section OuterOrthogonality

private noncomputable def indexedOuterWeight {a' b' : ℕ} (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (w : Fin (outerRowLen p' * outerColLen q')) :
    Matrix (Fin (outerRowLen p')) (Fin (outerColLen q')) ℂ :=
  outerWeightMatrix p' q' hp' hq'
    (fun i' ↦ ((outerWeightEquiv p' q' hp' hq' w).1 i').val)
    (fun j' ↦ ((outerWeightEquiv p' q' hp' hq' w).2 j').val)

/-- Frobenius orthogonality of the outer $m' \times n'$ character modulation matrices
$W_{\mathbf{c},\mathbf{d}}$. -/
theorem outerWeightMatrix_ortho {a' b' : ℕ} (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (w₁ w₂ : Fin (outerRowLen p' * outerColLen q')) :
    (∑ σ : Fin (outerRowLen p'), ∑ ρ : Fin (outerColLen q'),
      outerWeightMatrix p' q' hp' hq'
        (fun i' ↦ ((outerWeightEquiv p' q' hp' hq' w₁).1 i').val)
        (fun j' ↦ ((outerWeightEquiv p' q' hp' hq' w₁).2 j').val) σ ρ *
      star (outerWeightMatrix p' q' hp' hq'
        (fun i' ↦ ((outerWeightEquiv p' q' hp' hq' w₂).1 i').val)
        (fun j' ↦ ((outerWeightEquiv p' q' hp' hq' w₂).2 j').val) σ ρ)) =
      if w₁ = w₂ then ((outerRowLen p' * outerColLen q' : ℕ) : ℂ) else 0 := by
  let c₁ := (outerWeightEquiv p' q' hp' hq' w₁).1
  let d₁ := (outerWeightEquiv p' q' hp' hq' w₁).2
  let c₂ := (outerWeightEquiv p' q' hp' hq' w₂).1
  let d₂ := (outerWeightEquiv p' q' hp' hq' w₂).2
  have hterm : ∀ (σ : Fin (outerRowLen p')) (ρ : Fin (outerColLen q')),
      outerWeightMatrix p' q' hp' hq' (fun i' ↦ (c₁ i').val) (fun j' ↦ (d₁ j').val) σ ρ *
        star (outerWeightMatrix p' q' hp' hq'
          (fun i' ↦ (c₂ i').val) (fun j' ↦ (d₂ j').val) σ ρ) =
      (∏ i' : Fin a', InformationTheory.rootOfUnity (p' i') (hp' i')
        ((((c₁ i').val : ZMod (p' i')) - ((c₂ i').val : ZMod (p' i'))) *
          ((InformationTheory.mixedRadixDigit p' hp' σ i').val : ZMod (p' i')))) *
      (∏ j' : Fin b', InformationTheory.rootOfUnity (q' j') (hq' j')
        ((((d₁ j').val : ZMod (q' j')) - ((d₂ j').val : ZMod (q' j'))) *
          ((InformationTheory.mixedRadixDigit q' hq' ρ j').val : ZMod (q' j')))) := by
    intro σ ρ
    rw [outerWeightMatrix_apply, outerWeightMatrix_apply]
    have hstar :
        star ((∏ i' : Fin a', omegaRoot (p' i') (hp' i') ^
          (((c₂ i').val : ℤ) *
            (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ))) *
          (∏ j' : Fin b', omegaRoot (q' j') (hq' j') ^
            (((d₂ j').val : ℤ) *
              (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ)))) =
        (∏ i' : Fin a', star (omegaRoot (p' i') (hp' i') ^
          (((c₂ i').val : ℤ) *
            (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ)))) *
        (∏ j' : Fin b', star (omegaRoot (q' j') (hq' j') ^
          (((d₂ j').val : ℤ) *
            (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ)))) := by
      change starRingEnd ℂ _ = _
      rw [map_mul, map_prod, map_prod]
      rfl
    rw [hstar]
    calc
      (∏ i' : Fin a', omegaRoot (p' i') (hp' i') ^
          (((c₁ i').val : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ))) *
        (∏ j' : Fin b', omegaRoot (q' j') (hq' j') ^
          (((d₁ j').val : ℤ) * (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ))) *
        ((∏ i' : Fin a', star (omegaRoot (p' i') (hp' i') ^
          (((c₂ i').val : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ)))) *
        (∏ j' : Fin b', star (omegaRoot (q' j') (hq' j') ^
          (((d₂ j').val : ℤ) * (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ)))))
      = (∏ i' : Fin a', (omegaRoot (p' i') (hp' i') ^
            (((c₁ i').val : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ)) *
          star (omegaRoot (p' i') (hp' i') ^
            (((c₂ i').val : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ))))) *
        (∏ j' : Fin b', (omegaRoot (q' j') (hq' j') ^
            (((d₁ j').val : ℤ) * (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ)) *
          star (omegaRoot (q' j') (hq' j') ^
            (((d₂ j').val : ℤ) * (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ))))) := by
          rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = _ := by
        congr 1
        · refine Finset.prod_congr rfl fun i' _ ↦ ?_
          rw [omegaRoot_zpow_sub_eq]
          congr 1
          push_cast
          ring
        · refine Finset.prod_congr rfl fun j' _ ↦ ?_
          rw [omegaRoot_zpow_sub_eq]
          congr 1
          push_cast
          ring
  rw [Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ hterm σ ρ,
    ← Finset.sum_mul_sum]
  change (∑ σ : Fin (∏ i', p' i'),
      ∏ i', InformationTheory.rootOfUnity (p' i') (hp' i')
        ((((c₁ i').val : ZMod (p' i')) - ((c₂ i').val : ZMod (p' i'))) *
          ((InformationTheory.mixedRadixDigit p' hp' σ i').val : ZMod (p' i')))) *
      (∑ ρ : Fin (∏ j', q' j'),
      ∏ j', InformationTheory.rootOfUnity (q' j') (hq' j')
        ((((d₁ j').val : ZMod (q' j')) - ((d₂ j').val : ZMod (q' j'))) *
          ((InformationTheory.mixedRadixDigit q' hq' ρ j').val : ZMod (q' j')))) = _
  rw [InformationTheory.sum_prod_rootOfUnity_mixedRadix_eq_ite p' hp' c₁ c₂,
    InformationTheory.sum_prod_rootOfUnity_mixedRadix_eq_ite q' hq' d₁ d₂]
  have heq_iff : (c₁ = c₂ ∧ d₁ = d₂) ↔ w₁ = w₂ := by
    constructor
    · rintro ⟨hc, hd⟩
      exact (outerWeightEquiv p' q' hp' hq').injective (Prod.ext hc hd)
    · intro hw
      subst hw
      exact ⟨rfl, rfl⟩
  by_cases hc : c₁ = c₂
  · by_cases hd : d₁ = d₂
    · rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left (heq_iff.mp ⟨hc, hd⟩),
        outerRowLen_def, outerColLen_def]
      push_cast
      rfl
    · rw [ite_eq_left hc, ite_eq_right hd, mul_zero,
        ite_eq_right (fun h ↦ hd (heq_iff.mpr h).2)]
  · rw [ite_eq_right hc, zero_mul, ite_eq_right (fun h ↦ hc (heq_iff.mpr h).1)]

private theorem proposedFamilyS_eq_blockModArray2D {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (idx : Fin (setSizeVal p k q r p' q'))
    (θ : Fin (alphaVal p k q r)) :
    proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx θ =
      Matrix.blockModArray2D (innerRowLen_pos hp) (innerColLen_pos hq)
        (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx).1 θ)
        (indexedOuterWeight p' q' hp' hq' (finProdFinEquiv.symm idx).2) := by
  rw [proposedFamilyS_apply, proposedSetEquiv_apply, zcacsArrayOmega_eq_blockModArray2D]
  rfl

end OuterOrthogonality

section ProposedFamilyCorrelations

/-- Exact zero-lag 2D aperiodic cross-correlation formula for `proposedFamilyS` (valid for all
positive exponents $k_i, r_j \ge 1$). -/
theorem proposedFamilyS_codeCrossCorr2D_zero {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (idx₁ idx₂ : Fin (setSizeVal p k q r p' q')) :
    InformationTheory.codeCrossCorr2D
      (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
      (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂) 0 0 =
      if ((finProdFinEquiv.symm idx₁).2 = (finProdFinEquiv.symm idx₂).2 ∧
          (∀ i : Fin a, (p i : ℤ) ∣
            (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₁).1).1 i).val : ℤ) -
              (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₂).1).1 i).val : ℤ)) ∧
          (∀ j : Fin b, (q j : ℤ) ∣
            (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₁).1).2 j).val : ℤ) -
              (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₂).1).2 j).val : ℤ)))
      then (alphaVal p k q r : ℂ) * ((outerRowLen p' * innerRowLen p m : ℕ) : ℂ) *
        ((outerColLen q' * innerColLen q n : ℕ) : ℂ)
      else 0 := by
  have hS_eq : ∀ idx θ,
      proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx θ =
      Matrix.blockModArray2D (innerRowLen_pos hp) (innerColLen_pos hq)
        (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx).1 θ)
        (indexedOuterWeight p' q' hp' hq' (finProdFinEquiv.symm idx).2) :=
    proposedFamilyS_eq_blockModArray2D p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta
  simp_rw [InformationTheory.codeCrossCorr2D_apply, hS_eq]
  simp_rw [Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_lt
    (innerRowLen_pos hp) (innerColLen_pos hq) _ _ _ _ le_rfl (by exact_mod_cast innerRowLen_pos hp)
    le_rfl (by exact_mod_cast innerColLen_pos hq)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← InformationTheory.codeCrossCorr2D_apply]
  have hm0 : 0 < innerRowLen p m := innerRowLen_pos hp
  have hn0 : 0 < innerColLen q n := innerColLen_pos hq
  have h01 : InformationTheory.codeCrossCorr2D
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx₁).1)
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx₂).1)
      (0 - (innerRowLen p m : ℤ)) 0 = 0 :=
    InformationTheory.codeCrossCorr2D_eq_zero_of_le_left _ _
      (by rw [zero_sub, abs_neg, abs_of_nonneg]; omega)
  have h02 : InformationTheory.codeCrossCorr2D
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx₁).1)
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx₂).1)
      0 (0 - (innerColLen q n : ℤ)) = 0 :=
    InformationTheory.codeCrossCorr2D_eq_zero_of_le_right _ _
      (by rw [zero_sub, abs_neg, abs_of_nonneg]; omega)
  have h03 : InformationTheory.codeCrossCorr2D
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx₁).1)
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx₂).1)
      (0 - (innerRowLen p m : ℤ)) (0 - (innerColLen q n : ℤ)) = 0 :=
    InformationTheory.codeCrossCorr2D_eq_zero_of_le_left _ _
      (by rw [zero_sub, abs_neg, abs_of_nonneg]; omega)
  rw [h01, h02, h03, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  dsimp only [indexedOuterWeight]
  rw [cccArrayA_codeCrossCorr2D_zero, outerWeightMatrix_ortho p' q' hp' hq'
    (finProdFinEquiv.symm idx₁).2 (finProdFinEquiv.symm idx₂).2]
  by_cases hw : (finProdFinEquiv.symm idx₁).2 = (finProdFinEquiv.symm idx₂).2
  · by_cases hxy :
        (∀ i : Fin a, (p i : ℤ) ∣
          (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₁).1).1 i).val : ℤ) -
            (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₂).1).1 i).val : ℤ)) ∧
        (∀ j : Fin b, (q j : ℤ) ∣
          (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₁).1).2 j).val : ℤ) -
            (((thetaEquiv p k q r hp hq (finProdFinEquiv.symm idx₂).1).2 j).val : ℤ))
    · rw [ite_eq_left hxy, ite_eq_left hw, ite_eq_left ⟨hw, hxy⟩]
      push_cast
      ring
    · rw [ite_eq_right hxy, zero_mul, ite_eq_right (fun h ↦ hxy ⟨h.2.1, h.2.2⟩)]
  · rw [ite_eq_right hw, mul_zero, ite_eq_right (fun h ↦ hw h.1)]

/-- Unconditional off-zero-lag ZCZ vanishing for `proposedFamilyS`: for all positive exponents
$k_i, r_j \ge 1$ and every shift $(\tau_1, \tau_2) \neq (0, 0)$ in $| \tau_1 | < m$,
$| \tau_2 | < n$, the 2D aperiodic cross-correlation vanishes. -/
theorem proposedFamilyS_codeCrossCorr2D_of_ne_zero {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (idx₁ idx₂ : Fin (setSizeVal p k q r p' q')) {τ₁ τ₂ : ℤ}
    (hτ₁ : |τ₁| < (innerRowLen p m : ℤ)) (hτ₂ : |τ₂| < (innerColLen q n : ℤ))
    (hne : ¬ (τ₁ = 0 ∧ τ₂ = 0)) :
    InformationTheory.codeCrossCorr2D
      (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
      (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂) τ₁ τ₂ = 0 := by
  have hnonneg : ∀ (idx₁ idx₂ : Fin (setSizeVal p k q r p' q')) (τ₁ τ₂ : ℤ),
      0 ≤ τ₁ → τ₁ < (innerRowLen p m : ℤ) → |τ₂| < (innerColLen q n : ℤ) →
      ¬ (τ₁ = 0 ∧ τ₂ = 0) →
      InformationTheory.codeCrossCorr2D
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂)
        τ₁ τ₂ = 0 := by
    intro j₁ j₂ s₁ s₂ hs₁_nn hs₁_lt hs₂_abs hs_ne
    have hS_eq : ∀ idx θ,
        proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx θ =
        Matrix.blockModArray2D (innerRowLen_pos hp) (innerColLen_pos hq)
          (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta (finProdFinEquiv.symm idx).1 θ)
          (indexedOuterWeight p' q' hp' hq' (finProdFinEquiv.symm idx).2) :=
      proposedFamilyS_eq_blockModArray2D p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta
    simp_rw [InformationTheory.codeCrossCorr2D_apply, hS_eq]
    by_cases hs₂_nn : 0 ≤ s₂
    · have hs₂_lt : s₂ < (innerColLen q n : ℤ) := by rwa [abs_of_nonneg hs₂_nn] at hs₂_abs
      simp_rw [Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_lt
        (innerRowLen_pos hp) (innerColLen_pos hq) _ _ _ _ hs₁_nn hs₁_lt hs₂_nn hs₂_lt]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
        ← InformationTheory.codeCrossCorr2D_apply]
      have h1 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1 hs_ne
      have h2 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1
        (show ¬ (s₁ - (innerRowLen p m : ℤ) = 0 ∧ s₂ = 0) by rintro ⟨h, _⟩; omega)
      have h3 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1
        (show ¬ (s₁ = 0 ∧ s₂ - (innerColLen q n : ℤ) = 0) by rintro ⟨_, h⟩; omega)
      have h4 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1
        (show ¬ (s₁ - (innerRowLen p m : ℤ) = 0 ∧ s₂ - (innerColLen q n : ℤ) = 0) by
          rintro ⟨h, _⟩; omega)
      rw [h1, h2, h3, h4, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    · have hs₂_neg : s₂ < 0 := lt_of_not_ge hs₂_nn
      have hs₂_gt : -(innerColLen q n : ℤ) < s₂ := by
        rw [abs_of_neg hs₂_neg] at hs₂_abs
        omega
      simp_rw [Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_neg_lt
        (innerRowLen_pos hp) (innerColLen_pos hq) _ _ _ _ hs₁_nn hs₁_lt hs₂_neg hs₂_gt]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
        ← InformationTheory.codeCrossCorr2D_apply]
      have h1 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1 hs_ne
      have h2 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1
        (show ¬ (s₁ - (innerRowLen p m : ℤ) = 0 ∧ s₂ = 0) by rintro ⟨h, _⟩; omega)
      have h3 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1
        (show ¬ (s₁ = 0 ∧ s₂ + (innerColLen q n : ℤ) = 0) by rintro ⟨_, h⟩; omega)
      have h4 := cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr
        π σ d c dTheta (finProdFinEquiv.symm j₁).1 (finProdFinEquiv.symm j₂).1
        (show ¬ (s₁ - (innerRowLen p m : ℤ) = 0 ∧ s₂ + (innerColLen q n : ℤ) = 0) by
          rintro ⟨_, h⟩; omega)
      rw [h1, h2, h3, h4, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  by_cases hsign : 0 ≤ τ₁
  · exact hnonneg idx₁ idx₂ τ₁ τ₂ hsign (by rwa [abs_of_nonneg hsign] at hτ₁) hτ₂ hne
  · have hneg : 0 ≤ -τ₁ := by omega
    have hlt1 : -τ₁ < (innerRowLen p m : ℤ) := by rwa [abs_of_neg (not_le.mp hsign)] at hτ₁
    have hlt2 : |-τ₂| < (innerColLen q n : ℤ) := by simpa [abs_neg] using hτ₂
    have hne' : ¬ (-τ₁ = 0 ∧ -τ₂ = 0) := by
      rintro ⟨h1, h2⟩
      exact hne ⟨by omega, by omega⟩
    have h := hnonneg idx₂ idx₁ (-τ₁) (-τ₂) hneg hlt1 hlt2 hne'
    have hsym : InformationTheory.codeCrossCorr2D
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂) τ₁ τ₂ =
        star (InformationTheory.codeCrossCorr2D
          (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂)
          (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
          (-τ₁) (-τ₂)) := by
      have h' := InformationTheory.codeCrossCorr2D_neg
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂)
        (-τ₁) (-τ₂)
      rwa [neg_neg, neg_neg] at h'
    rw [hsym, h, star_zero]

end ProposedFamilyCorrelations

section Theorem1

/-- Positive Theorem 1 (`\label{VrindavanBihari}`, `sn-article.tex:448-451`) in the unit-exponent
regime $(\forall i,\, p_i = 1 \lor k_i = 1) \land (\forall j,\, q_j = 1 \lor r_j = 1)$:
`proposedFamilyS` forms a
$2\text{D}\text{-}(\alpha_1, m \times n)\text{-}\mathrm{ZCACS}_\alpha^{(m'm)\times(n'n)}$. -/
theorem theorem1_unit_regime_isZCACS2D {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (hunit_p : ∀ i, p i = 1 ∨ k i = 1) (hunit_q : ∀ j, q j = 1 ∨ r j = 1)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ) :
    InformationTheory.IsZCACS2D
      (setSizeVal p k q r p' q') (alphaVal p k q r)
      (innerRowLen p m) (innerColLen q n)
      (outerRowLen p' * innerRowLen p m) (outerColLen q' * innerColLen q n)
      (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta) := by
  have hccc := lemma3_unit_regime_isCompleteComplementaryCode2D p m k q n r
    hp hq hm hn hk hr hunit_p hunit_q π σ d c dTheta
  have hzc := InformationTheory.isZCACS2D_blockModArray2D_of_isCCC2D
    (innerRowLen_pos hp) (innerColLen_pos hq) hccc
    (outerWeightMatrix_ortho p' q' hp' hq')
  refine (InformationTheory.isZCACS2D_congr rfl rfl rfl rfl rfl rfl (fun idx θ g i ↦ ?_)).mpr hzc
  rw [proposedFamilyS_eq_blockModArray2D]
  rfl

/-- Positive Theorem 1 optimality in the unit-exponent regime
$(\forall i,\, p_i = 1 \lor k_i = 1) \land (\forall j,\, q_j = 1 \lor r_j = 1)$:
`proposedFamilyS` forms an optimal
$2\text{D}\text{-}(\alpha_1, m \times n)\text{-}\mathrm{ZCACS}_\alpha^{(m'm)\times(n'n)}$. -/
theorem theorem1_unit_regime_isOptimalZCACS2D {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (hunit_p : ∀ i, p i = 1 ∨ k i = 1) (hunit_q : ∀ j, q j = 1 ∨ r j = 1)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ) :
    InformationTheory.IsOptimalZCACS2D
      (setSizeVal p k q r p' q') (alphaVal p k q r)
      (innerRowLen p m) (innerColLen q n)
      (outerRowLen p' * innerRowLen p m) (outerColLen q' * innerColLen q n)
      (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta) := by
  refine InformationTheory.isOptimalZCACS2D_of_dvd (innerRowLen_pos hp) (innerColLen_pos hq)
    (Nat.mul_pos (outerRowLen_pos hp') (innerRowLen_pos hp))
    (Nat.mul_pos (outerColLen_pos hq') (innerColLen_pos hq))
    ⟨outerRowLen p', mul_comm _ _⟩ ⟨outerColLen q', mul_comm _ _⟩
    (theorem1_unit_regime_isZCACS2D p m k q n r p' q' hp hq hm hn hk hr hp' hq'
      hunit_p hunit_q π σ d c dTheta) ?_
  rw [Nat.mul_div_cancel _ (innerRowLen_pos hp), Nat.mul_div_cancel _ (innerColLen_pos hq),
    setSizeVal_def]
  ring

/-- Zero-lag collision witness for `proposedFamilyS` whenever some prime-or-1 base has exponent
$\ge 2$. -/
theorem proposedFamilyS_collision_of_exponent_ge_two {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (hexp : (∃ i₀ : Fin a, 2 ≤ p i₀ ∧ 2 ≤ k i₀) ∨ (∃ j₀ : Fin b, 2 ≤ q j₀ ∧ 2 ≤ r j₀)) :
    ∃ idx₁ idx₂ : Fin (setSizeVal p k q r p' q'), idx₁ ≠ idx₂ ∧
      InformationTheory.codeCrossCorr2D
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₁)
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx₂) 0 0 =
        (alphaVal p k q r : ℂ) * ((outerRowLen p' * innerRowLen p m : ℕ) : ℂ) *
          ((outerColLen q' * innerColLen q n : ℕ) : ℂ) := by
  obtain ⟨t₁, t₂, hne_t, hcorr_t⟩ :=
    cccArrayA_collision_of_exponent_ge_two p m k q n r hp hq hm hn π σ d c dTheta hexp
  have hwPos : 0 < outerRowLen p' * outerColLen q' :=
    Nat.mul_pos (outerRowLen_pos hp') (outerColLen_pos hq')
  let w0 : Fin (outerRowLen p' * outerColLen q') := ⟨0, hwPos⟩
  let idx₁ : Fin (setSizeVal p k q r p' q') := finProdFinEquiv (t₁, w0)
  let idx₂ : Fin (setSizeVal p k q r p' q') := finProdFinEquiv (t₂, w0)
  have hne : idx₁ ≠ idx₂ := by
    intro heq
    have hpair := finProdFinEquiv.injective heq
    exact hne_t (congrArg Prod.fst hpair)
  refine ⟨idx₁, idx₂, hne, ?_⟩
  rw [proposedFamilyS_codeCrossCorr2D_zero]
  simp only [idx₁, idx₂, Equiv.symm_apply_apply]
  have hzero_t := cccArrayA_codeCrossCorr2D_zero p m k q n r hp hq hm hn π σ d c dTheta t₁ t₂
  rw [hcorr_t] at hzero_t
  have hpos : 0 < alphaVal p k q r * innerRowLen p m * innerColLen q n :=
    Nat.mul_pos (Nat.mul_pos (alphaVal_pos hp hq) (innerRowLen_pos hp)) (innerColLen_pos hq)
  have hne0 : (alphaVal p k q r : ℂ) * (innerRowLen p m : ℂ) * (innerColLen q n : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpos
  have hcond :
      (∀ i : Fin a, (p i : ℤ) ∣
        (((thetaEquiv p k q r hp hq t₁).1 i).val : ℤ) -
          (((thetaEquiv p k q r hp hq t₂).1 i).val : ℤ)) ∧
      (∀ j : Fin b, (q j : ℤ) ∣
        (((thetaEquiv p k q r hp hq t₁).2 j).val : ℤ) -
          (((thetaEquiv p k q r hp hq t₂).2 j).val : ℤ)) := by
    by_contra hnot
    rw [ite_eq_right hnot] at hzero_t
    exact hne0 hzero_t
  exact ite_eq_left ⟨True.intro, hcond⟩

/-- Case-2 refutation of Theorem 1 (`\label{VrindavanBihari}`, `sn-article.tex:448-451`) under
all standing hypotheses whenever at least one base $\ge 2$ has exponent $\ge 2$. -/
theorem theorem1_disproof_of_exponent_ge_two {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (hexp : (∃ i₀ : Fin a, 2 ≤ p i₀ ∧ 2 ≤ k i₀) ∨ (∃ j₀ : Fin b, 2 ≤ q j₀ ∧ 2 ≤ r j₀)) :
    ¬ InformationTheory.IsZCACS2D
        (setSizeVal p k q r p' q') (alphaVal p k q r)
        (innerRowLen p m) (innerColLen q n)
        (outerRowLen p' * innerRowLen p m) (outerColLen q' * innerColLen q n)
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta) := by
  intro hzc
  rw [InformationTheory.isZCACS2D_iff] at hzc
  obtain ⟨idx₁, idx₂, hne, hcorr⟩ := proposedFamilyS_collision_of_exponent_ge_two
    p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta hexp
  have hzero := (hzc.1 idx₁ idx₂).trans (ite_eq_right hne)
  rw [hcorr] at hzero
  have hpos : 0 < alphaVal p k q r * (outerRowLen p' * innerRowLen p m) *
      (outerColLen q' * innerColLen q n) :=
    Nat.mul_pos
      (Nat.mul_pos (alphaVal_pos hp hq) (Nat.mul_pos (outerRowLen_pos hp') (innerRowLen_pos hp)))
      (Nat.mul_pos (outerColLen_pos hq') (innerColLen_pos hq))
  have hne0 : (alphaVal p k q r : ℂ) * ((outerRowLen p' * innerRowLen p m : ℕ) : ℂ) *
      ((outerColLen q' * innerColLen q n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpos
  exact hne0 hzero

/-- Direct negation of the universal statement of Theorem 1 (`\label{VrindavanBihari}`,
`sn-article.tex:448-451`) under all Section 2–3 standing hypotheses. -/
theorem theorem1_literal_false :
    ¬ (∀ (a b a' b' : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_ha' : 1 ≤ a') (_hb' : 1 ≤ b')
        (p m k : Fin a → ℕ) (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
        (_hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i))
        (_hq_prime : ∀ j, Nat.Prime (q j))
        (_hp'_prime : ∀ i', p' i' = 1 ∨ Nat.Prime (p' i'))
        (_hq'_prime : ∀ j', Nat.Prime (q' j'))
        (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
        (_hk : ∀ i, 1 ≤ k i) (_hr : ∀ j, 1 ≤ r j)
        (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
        (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
        (d : ∀ i : Fin a, Fin (m i) → ℤ)
        (c : ∀ j : Fin b, Fin (n j) → ℤ)
        (dTheta : Fin (alphaVal p k q r) → ℤ)
        (_hd : ∀ i e, 0 ≤ d i e ∧ d i e < lambdaVal p q)
        (_hc : ∀ j o, 0 ≤ c j o ∧ c j o < lambdaVal p q)
        (_hdTheta : ∀ θ, 0 ≤ dTheta θ ∧ dTheta θ < lambdaVal p q),
        let hp : ∀ i, 0 < p i := fun i ↦
          Or.elim (_hp_prime i) (fun h1 ↦ h1 ▸ zero_lt_one) Nat.Prime.pos
        let hq : ∀ j, 0 < q j := fun j ↦ (_hq_prime j).pos
        let hp' : ∀ i', 0 < p' i' := fun i' ↦
          Or.elim (_hp'_prime i') (fun h1 ↦ h1 ▸ zero_lt_one) Nat.Prime.pos
        let hq' : ∀ j', 0 < q' j' := fun j' ↦ (_hq'_prime j').pos
        InformationTheory.IsZCACS2D
          (setSizeVal p k q r p' q') (alphaVal p k q r)
          (innerRowLen p m) (innerColLen q n)
          (outerRowLen p' * innerRowLen p m) (outerColLen q' * innerColLen q n)
          (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta)) := by
  intro hall
  let p : Fin 1 → ℕ := fun _ ↦ 2
  let m : Fin 1 → ℕ := fun _ ↦ 1
  let k : Fin 1 → ℕ := fun _ ↦ 1
  let q : Fin 1 → ℕ := fun _ ↦ 2
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let r : Fin 1 → ℕ := fun _ ↦ 2
  let p' : Fin 1 → ℕ := fun _ ↦ 2
  let q' : Fin 1 → ℕ := fun _ ↦ 2
  have hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i) := fun _ ↦ Or.inr Nat.prime_two
  have hq_prime : ∀ j, Nat.Prime (q j) := fun _ ↦ Nat.prime_two
  have hp'_prime : ∀ i', p' i' = 1 ∨ Nat.Prime (p' i') := fun _ ↦ Or.inr Nat.prime_two
  have hq'_prime : ∀ j', Nat.Prime (q' j') := fun _ ↦ Nat.prime_two
  have hp : ∀ i, 0 < p i := fun _ ↦ by norm_num [p]
  have hq : ∀ j, 0 < q j := fun _ ↦ by norm_num [q]
  have hp' : ∀ i', 0 < p' i' := fun _ ↦ by norm_num [p']
  have hq' : ∀ j', 0 < q' j' := fun _ ↦ by norm_num [q']
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  have hinst := hall 1 1 1 1 le_rfl le_rfl le_rfl le_rfl p m k q n r p' q'
    hp_prime hq_prime hp'_prime hq'_prime
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [r])
    (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩)
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩)
    (fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩)
  exact theorem1_disproof_of_exponent_ge_two p m k q n r p' q' hp hq
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hp' hq'
    (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (Or.inr ⟨0, by norm_num [q], by norm_num [r]⟩) hinst

/-- Joint non-vacuity witness showing all Section 2–3 standing hypotheses of Theorem 1 are
satisfied simultaneously alongside the refutation of the 2D-ZCACS claim. -/
theorem theorem1_standing_hypotheses_nonvacuous :
    ∃ (a b a' b' : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_ha' : 1 ≤ a') (_hb' : 1 ≤ b')
      (p m k : Fin a → ℕ) (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
      (_hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i))
      (_hq_prime : ∀ j, Nat.Prime (q j))
      (_hp'_prime : ∀ i', p' i' = 1 ∨ Nat.Prime (p' i'))
      (_hq'_prime : ∀ j', Nat.Prime (q' j'))
      (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
      (_hk : ∀ i, 1 ≤ k i) (_hr : ∀ j, 1 ≤ r j)
      (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
      (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
      (d : ∀ i : Fin a, Fin (m i) → ℤ)
      (c : ∀ j : Fin b, Fin (n j) → ℤ)
      (dTheta : Fin (alphaVal p k q r) → ℤ),
      (∀ i e, 0 ≤ d i e ∧ d i e < lambdaVal p q) ∧
      (∀ j o, 0 ≤ c j o ∧ c j o < lambdaVal p q) ∧
      (∀ θ, 0 ≤ dTheta θ ∧ dTheta θ < lambdaVal p q) ∧
      ¬ InformationTheory.IsZCACS2D
          (setSizeVal p k q r p' q') (alphaVal p k q r)
          (innerRowLen p m) (innerColLen q n)
          (outerRowLen p' * innerRowLen p m) (outerColLen q' * innerColLen q n)
          (proposedFamilyS p m k q n r p' q'
            (fun i ↦ Or.elim (_hp_prime i) (fun h1 ↦ h1 ▸ zero_lt_one) Nat.Prime.pos)
            (fun j ↦ (_hq_prime j).pos) hm hn
            (fun i' ↦ Or.elim (_hp'_prime i') (fun h1 ↦ h1 ▸ zero_lt_one) Nat.Prime.pos)
            (fun j' ↦ (_hq'_prime j').pos) π σ d c dTheta) := by
  let p : Fin 1 → ℕ := fun _ ↦ 2
  let m : Fin 1 → ℕ := fun _ ↦ 1
  let k : Fin 1 → ℕ := fun _ ↦ 1
  let q : Fin 1 → ℕ := fun _ ↦ 2
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let r : Fin 1 → ℕ := fun _ ↦ 2
  let p' : Fin 1 → ℕ := fun _ ↦ 2
  let q' : Fin 1 → ℕ := fun _ ↦ 2
  have hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i) := fun _ ↦ Or.inr Nat.prime_two
  have hq_prime : ∀ j, Nat.Prime (q j) := fun _ ↦ Nat.prime_two
  have hp'_prime : ∀ i', p' i' = 1 ∨ Nat.Prime (p' i') := fun _ ↦ Or.inr Nat.prime_two
  have hq'_prime : ∀ j', Nat.Prime (q' j') := fun _ ↦ Nat.prime_two
  have hlam : 0 < lambdaVal p q :=
    lambdaVal_pos (fun _ ↦ by norm_num [p]) (fun _ ↦ by norm_num [q])
  refine ⟨1, 1, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl, p, m, k, q, n, r, p', q',
    hp_prime, hq_prime, hp'_prime, hq'_prime,
    (fun _ ↦ le_rfl), (fun _ ↦ le_rfl), (fun _ ↦ le_rfl), (fun _ ↦ by norm_num [r]),
    (fun _ ↦ Equiv.refl _), (fun _ ↦ Equiv.refl _),
    (fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ ↦ 0),
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩),
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩),
    (fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩), ?_⟩
  exact theorem1_disproof_of_exponent_ge_two p m k q n r p' q' _ _
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) _ _
    (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (Or.inr ⟨0, by norm_num [q], by norm_num [r]⟩)

end Theorem1

end Papers.arxiv_2301_02400
