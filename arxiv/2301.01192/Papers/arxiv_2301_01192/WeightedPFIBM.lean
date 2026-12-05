module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lantian Liu, Xinxing Wu, Guanrong Chen,
   "Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and
   Applications to Multi-Criteria Decision Making", arXiv:2301.01192 (v1),
   https://arxiv.org/abs/2301.01192, DOI: https://doi.org/10.1109/TFUZZ.2023.3234589. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01192.PFIBM

import Mathlib.Tactic.FinCases

/-!
# Weighted and Normalized Weighted Picture Fuzzy Interactional Bonferroni Mean Operators

This module formalizes the picture fuzzy interactional weighted Bonferroni mean (PFIWBM) and
picture fuzzy interactional normalized weighted Bonferroni mean (PFINWBM) operators induced by a
strict triangular norm, together with their closed-form additive-generator representations,
co-permuted commutativity (and counterexamples to fixed-weight permutation invariance), sharp
repaired monotonicity with explicit counterexamples to unguarded monotonicity, idempotency of
PFINWBM, non-idempotency of PFIWBM, and boundedness of PFINWBM. All results are proved under
standard Lean axioms.

## Main declarations

- `normPairWeight`, `weight_lt_one`, `normPairWeight_pos`, `sum_normPairWeight_eq_one`: normalized
  off-diagonal pair weights $\frac{\omega_i \omega_j}{1 - \omega_i}$ and their unit-sum identity.
- `pfiwbm`, `pfiwbm_eq_pfibm`, `pfiwbm_eq_weightedOffDiagBM`, `pfinwbm`,
  `pfinwbm_eq_weightedOffDiagBM`, `pfinwbm_uniform_eq_pfibm`: PFIWBM and PFINWBM operators.
- `pfiwbmSmulEtaAddMuUnit`, `pfiwbmPairEtaAddNuUnit`, `pfiwbmInnerGen`, `pfiwbm_formula`,
  `pfinwbmInnerGen`, `pfinwbm_formula`: closed-form additive-generator representations.
- `pfiwbm_comm`, `pfinwbm_comm`, `pfiwbm_not_comm_fixed_weight`, `pfinwbm_not_comm_fixed_weight`:
  co-permuted commutativity and fixed-weight permutation counterexamples.
- `pfinwbm_mono`, `pfiwbm_mono` (with `nu_pos`, `fin_two`, `eta_zero` corollaries and $n = 3$
  counterexamples `pfinwbm_mono_counterexample`, `pfiwbm_mono_counterexample`),
  `pfinwbm_idempotent`, `pfiwbm_not_idempotent`, `pfinwbm_bounded`.

## Source correspondence

From `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`):

- Section 5:
  - Definition 5.1 (`\label{PFIWBM-Def}`, eq. (19), L1306–1321): `pfiwbm`.
  - Definition 5.2 (`\label{PFINWBM-Def}`, eq. (24), L1323–1336): `pfinwbm`, `normPairWeight`.
  - Theorem 5.1 (`\label{PFIWBM-Formula-Thm}`, eq. (20), L1341–1381): `pfiwbmInnerGen`,
    `pfiwbm_formula`, `pfiwbm_μ_eq`, `pfiwbm_η_eq`, `pfiwbm_ν_eq`.
  - Theorem 5.2 (`\label{PFINWBM-Formula-Thm}`, eq. (25), L1384–1419): `pfinwbmInnerGen`,
    `pfinwbm_formula`, `pfinwbm_μ_eq`, `pfinwbm_η_eq`, `pfinwbm_ν_eq`.
  - Theorem 5.3 (`\label{PFIWBM-Commutativity-Thm}`, L1421–1435): `pfiwbm_comm`, `pfinwbm_comm`,
    `pfiwbm_not_comm_fixed_weight`, `pfinwbm_not_comm_fixed_weight`.
  - Theorem 5.4 (`\label{PFIWBM-Monotonicity-Thm}`, L1437–1453): `pfinwbm_mono`, `pfiwbm_mono`,
    `pfinwbm_mono_counterexample`, `pfiwbm_mono_counterexample`.
  - Theorem 5.5 (`\label{PFINWBM-Idempotency-Thm}`, L1461–1476): `pfinwbm_idempotent`.
  - Remark 4 (L1478–1489): `pfiwbm_not_idempotent`.
  - Theorem 5.6 (`\label{PFINWBM-Boundedness-Thm}`, L1491–1507): `pfinwbm_bounded`.

## Formalization Notes

- Definitions 5.1–5.2 and Theorems 5.1–5.6 leave $n \ge 2$ implicit so that $n(n - 1) > 0$ and
  $1 - \omega_i > 0$.
- In Theorem 5.1, the expression for $\bar{\nu}$ contains an
  unmatched closing parenthesis after $\tau(\nu_{\alpha_i})$; `pfiwbmInnerGen` uses the balanced
  expression matching eq. (20).
- Theorem 5.3 holds when weights and inputs are co-permuted
  (`pfiwbm_comm`, `pfinwbm_comm`), and fails if inputs are permuted with fixed non-uniform weights
  (`pfiwbm_not_comm_fixed_weight`, `pfinwbm_not_comm_fixed_weight`).
- Theorem 5.4 as literally stated fails for $n \ge 3$ when at
  least two inputs have $\nu_{\alpha_i} = 0$ and a third input strictly decreases $\nu$
  (`pfinwbm_mono_counterexample`, `pfiwbm_mono_counterexample`). Both operators satisfy sharp
  repaired monotonicity under the same minimal boundary condition (`pfinwbm_mono`, `pfiwbm_mono`).
-/

public section

namespace Papers.arxiv_2301_01192

open PictureFuzzy TNorm
open scoped unitInterval ENNReal

/-! ### Normalized off-diagonal pair weights -/

/-- The normalized off-diagonal pair weight $\frac{\omega_i \omega_j}{1 - \omega_i}$ appearing in
the PFINWBM operator. -/
noncomputable def normPairWeight {n : ℕ} (ω : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ω i * ω j / (1 - ω i)

/-- Definitional unfolding of `normPairWeight`. -/
lemma normPairWeight_def {n : ℕ} :
    normPairWeight (n := n) = fun ω i j ↦ ω i * ω j / (1 - ω i) := by
  ext ω i j; simp [normPairWeight]

/-- Evaluation formula for `normPairWeight`. -/
@[simp] lemma normPairWeight_apply {n : ℕ} (ω : Fin n → ℝ) (i j : Fin n) :
    normPairWeight ω i j = ω i * ω j / (1 - ω i) := by
  simp [normPairWeight]

/-- For $n \ge 2$, every entry of a strictly positive weight vector summing to $1$ satisfies
$\omega_i < 1$. -/
theorem weight_lt_one {n : ℕ} (hn : 2 ≤ n) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (i : Fin n) : ω i < 1 := by
  obtain ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
    · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (h.trans h0.symm) (by simp [Fin.ext_iff])⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hpos : 0 < ∑ k ∈ Finset.univ.erase i, ω k :=
    Finset.sum_pos (fun k _ ↦ hω_pos k) ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩⟩
  linarith [Finset.add_sum_erase Finset.univ ω (Finset.mem_univ i), hω_sum]

/-- For $n \ge 2$ and a strictly positive weight vector summing to $1$, every normalized pair
weight $\frac{\omega_i \omega_j}{1 - \omega_i}$ is strictly positive. -/
theorem normPairWeight_pos {n : ℕ} (hn : 2 ≤ n) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (i j : Fin n) :
    0 < normPairWeight ω i j := by
  rw [normPairWeight_apply]
  exact div_pos (mul_pos (hω_pos i) (hω_pos j)) (sub_pos.mpr (weight_lt_one hn hω_pos hω_sum i))

/-- For $n \ge 2$ and a strictly positive weight vector summing to $1$, the off-diagonal normalized
pair weights sum to $1$: $\sum_{i \ne j} \frac{\omega_i \omega_j}{1 - \omega_i} = 1$. -/
theorem sum_normPairWeight_eq_one {n : ℕ} (hn : 2 ≤ n) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) :
    (∑ x ∈ offDiagPairs n, normPairWeight ω x.1 x.2) = 1 := by
  rw [offDiagPairs_sum_eq]
  have hinner : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, normPairWeight ω i j) = ω i := fun i ↦ by
    have hsub_pos : 0 < 1 - ω i := sub_pos.mpr (weight_lt_one hn hω_pos hω_sum i)
    have herase : (∑ j ∈ Finset.univ.erase i, ω j) = 1 - ω i := by
      linarith [Finset.add_sum_erase Finset.univ ω (Finset.mem_univ i), hω_sum]
    simp_rw [normPairWeight_apply, mul_div_right_comm]
    rw [← Finset.mul_sum, herase, div_mul_cancel₀ _ hsub_pos.ne']
  simp_rw [hinner, hω_sum]

/-! ### Private local helpers -/

private lemma inv_denom_pos' {n : ℕ} (hn : 2 ≤ n) : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact one_div_pos.mpr (by nlinarith)

private lemma ofReal_mul_lt' {c : ℝ} (hc : 0 < c) {x y : ℝ≥0∞} (hxy : x < y) :
    ENNReal.ofReal c * x < ENNReal.ofReal c * y := by
  rw [mul_comm (ENNReal.ofReal c), mul_comm (ENNReal.ofReal c)]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top hxy

private lemma strictGenScale_strictMono' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x : unitInterval ↦ strictGenInv hτ (ENNReal.ofReal lam * τ x)) := fun _ _ hxy ↦
  (strictGenInv_strictAnti hτ) (ofReal_mul_lt' hlam (hτ.strictAnti hxy))

private lemma dualStrictGenScale_strictMono' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x : unitInterval ↦
      dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ x)) := fun _ _ hxy ↦
  (dualStrictGenInv_strictMono hτ) (ofReal_mul_lt' hlam ((dualStrictGen_strictMono hτ) hxy))

private lemma pairStrictGenInv_mono' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) {x₁ y₁ x₂ y₂ : unitInterval} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    strictGenInv hτ (ENNReal.ofReal p * τ x₁ + ENNReal.ofReal q * τ x₂) ≤
      strictGenInv hτ (ENNReal.ofReal p * τ y₁ + ENNReal.ofReal q * τ y₂) :=
  (strictGenInv_strictAnti hτ).antitone (add_le_add
    (mul_le_mul_right (hτ.strictAnti.antitone h₁) _)
    (mul_le_mul_right (hτ.strictAnti.antitone h₂) _))

private lemma pfnSmul_one_pfn {T : TNorm} (hT : T.IsStrict) {lam : ℝ} (hlam : 0 < lam) :
    pfnSmul T hT lam PFN.one = PFN.one := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hl0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  ext
  · rw [pfnSmul_μ_eq hT hτ hg hlam, show PFN.one.μUnit = 1 from Subtype.ext (by simp),
      dualStrictGen_one hτ, ENNReal.mul_top hl0, dualStrictGenInv_top hτ,
      Set.Icc.coe_one, PFN.one_μ]
  · rw [pfnSmul_η_eq hT hτ hg hlam, show PFN.one.ηAddνUnit = 0 from Subtype.ext (by simp),
      show PFN.one.νUnit = 0 from Subtype.ext (by simp), sub_self, PFN.one_η]
  · rw [pfnSmul_ν_eq hT hτ hg hlam, show PFN.one.νUnit = 0 from Subtype.ext (by simp),
      hτ.map_zero, ENNReal.mul_top hl0, strictGenInv_top hτ, Set.Icc.coe_zero, PFN.one_ν]

private lemma offDiagPairs_two :
    offDiagPairs 2 = ({((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} :
      Finset (Fin 2 × Fin 2)) := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

private lemma pfnBigOplus_offDiagPairs_two (T : TNorm) (f : Fin 2 × Fin 2 → PFN) :
    pfnBigOplus T (offDiagPairs 2) f = pfnOplus T (f (0, 1)) (f (1, 0)) := by
  rw [offDiagPairs_two, pfnBigOplus_insert T (by decide), pfnBigOplus_singleton]

/-! ### Definitions of PFIWBM and PFINWBM operators -/

/-- The picture fuzzy interactional weighted Bonferroni mean (PFIWBM) operator
$\mathrm{PFIWBM}_T^{p,q}(\alpha_1, \dots, \alpha_n) =
\bigl[\frac{1}{n(n-1)} \bigoplus_{i \ne j}
((\omega_i \cdot \alpha_i)^p \otimes_T (\omega_j \cdot \alpha_j)^q)\bigr]^{1/(p+q)}$. -/
noncomputable def pfiwbm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) : PFN :=
  pfnPow T hT (1 / (p + q))
    (pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
      (pfnBigOplus T (offDiagPairs n)
        (fun x ↦ pfnOtimes T (pfnPow T hT p (pfnSmul T hT (ω x.1) (α x.1)))
          (pfnPow T hT q (pfnSmul T hT (ω x.2) (α x.2))))))

/-- Definitional unfolding of `pfiwbm`. -/
lemma pfiwbm_def (T : TNorm) (hT : T.IsStrict) {n : ℕ} :
    pfiwbm (n := n) T hT = fun p q ω α ↦
      pfnPow T hT (1 / (p + q))
        (pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
          (pfnBigOplus T (offDiagPairs n)
            (fun x ↦ pfnOtimes T (pfnPow T hT p (pfnSmul T hT (ω x.1) (α x.1)))
              (pfnPow T hT q (pfnSmul T hT (ω x.2) (α x.2)))))) := by
  rfl

/-- Evaluation formula for `pfiwbm`. -/
lemma pfiwbm_apply (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) :
    pfiwbm T hT p q ω α =
      pfnPow T hT (1 / (p + q))
        (pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
          (pfnBigOplus T (offDiagPairs n)
            (fun x ↦ pfnOtimes T (pfnPow T hT p (pfnSmul T hT (ω x.1) (α x.1)))
              (pfnPow T hT q (pfnSmul T hT (ω x.2) (α x.2)))))) := by
  rfl

/-- Identification of `pfiwbm` with `pfibm` applied to the scalar-weighted inputs
`fun i ↦ pfnSmul T hT (ω i) (α i)`. -/
theorem pfiwbm_eq_pfibm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) :
    pfiwbm T hT p q ω α = pfibm T hT p q (fun i ↦ pfnSmul T hT (ω i) (α i)) := by
  rw [pfiwbm_apply, pfibm_apply]

/-- For $n \ge 2$, `pfiwbm` coincides with `weightedOffDiagBM` with uniform off-diagonal weights
$\frac{1}{n(n-1)}$ applied to the scalar-weighted inputs $\omega_i \cdot \alpha_i$. -/
theorem pfiwbm_eq_weightedOffDiagBM (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    pfiwbm T hT p q ω α =
      weightedOffDiagBM T hT p q (fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1)))
        (fun i ↦ pfnSmul T hT (ω i) (α i)) := by
  rw [pfiwbm_eq_pfibm, pfibm_eq_weightedOffDiagBM T hT hn]

/-- The picture fuzzy interactional normalized weighted Bonferroni mean (PFINWBM) operator
$\mathrm{PFINWBM}_T^{p,q}(\alpha_1, \dots, \alpha_n) =
\bigl[\bigoplus_{i \ne j} \frac{\omega_i \omega_j}{1 - \omega_i} \cdot
(\alpha_i^p \otimes_T \alpha_j^q)\bigr]^{1/(p+q)}$. -/
noncomputable def pfinwbm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) : PFN :=
  pfnPow T hT (1 / (p + q))
    (pfnBigOplus T (offDiagPairs n)
      (fun x ↦ pfnSmul T hT (normPairWeight ω x.1 x.2)
        (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))))

/-- Definitional unfolding of `pfinwbm`. -/
lemma pfinwbm_def (T : TNorm) (hT : T.IsStrict) {n : ℕ} :
    pfinwbm (n := n) T hT = fun p q ω α ↦
      pfnPow T hT (1 / (p + q))
        (pfnBigOplus T (offDiagPairs n)
          (fun x ↦ pfnSmul T hT (normPairWeight ω x.1 x.2)
            (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))) := by
  rfl

/-- Evaluation formula for `pfinwbm`. -/
lemma pfinwbm_apply (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) :
    pfinwbm T hT p q ω α =
      pfnPow T hT (1 / (p + q))
        (pfnBigOplus T (offDiagPairs n)
          (fun x ↦ pfnSmul T hT (normPairWeight ω x.1 x.2)
            (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))) := by
  rfl

/-- `pfinwbm` coincides with `weightedOffDiagBM` with weight matrix `normPairWeight ω`. -/
theorem pfinwbm_eq_weightedOffDiagBM (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) :
    pfinwbm T hT p q ω α = weightedOffDiagBM T hT p q (normPairWeight ω) α := by
  rw [pfinwbm_apply, weightedOffDiagBM_apply]

/-- Under uniform weights $\omega_i = \frac{1}{n}$ with $n \ge 2$, `pfinwbm` recovers `pfibm`. -/
theorem pfinwbm_uniform_eq_pfibm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    (p q : ℝ) (α : Fin n → PFN) :
    pfinwbm T hT p q (fun _ ↦ 1 / (n : ℝ)) α = pfibm T hT p q α := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hw : normPairWeight (fun _ : Fin n ↦ 1 / (n : ℝ)) =
      fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    ext i j; rw [normPairWeight_apply]; field_simp [show (n : ℝ) ≠ 0 by linarith,
      show (n : ℝ) - 1 ≠ 0 by linarith]
  rw [pfinwbm_eq_weightedOffDiagBM, hw, pfibm_eq_weightedOffDiagBM T hT hn]

/-! ### Additive-generator formula for PFIWBM -/

private noncomputable def smulGenPFN {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (w : ℝ) (α : PFN) : PFN where
  μ := (dualStrictGenInv hτ (ENNReal.ofReal w * dualStrictGen τ α.μUnit) : ℝ)
  η := (strictGenInv hτ (ENNReal.ofReal w * τ α.ηAddνUnit) : ℝ) -
    (strictGenInv hτ (ENNReal.ofReal w * τ α.νUnit) : ℝ)
  ν := (strictGenInv hτ (ENNReal.ofReal w * τ α.νUnit) : ℝ)
  μ_nonneg := (pfnSmul_closed hτ w α).1
  η_nonneg := (pfnSmul_closed hτ w α).2.1
  ν_nonneg := (pfnSmul_closed hτ w α).2.2.1
  sum_le_one := (pfnSmul_closed hτ w α).2.2.2

private lemma smulGenPFN_μUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (w : ℝ) (α : PFN) :
    (smulGenPFN hτ w α).μUnit =
      dualStrictGenInv hτ (ENNReal.ofReal w * dualStrictGen τ α.μUnit) :=
  Subtype.ext (by rw [PFN.coe_μUnit]; rfl)

private lemma smulGenPFN_νUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (w : ℝ) (α : PFN) :
    (smulGenPFN hτ w α).νUnit = strictGenInv hτ (ENNReal.ofReal w * τ α.νUnit) :=
  Subtype.ext (by rw [PFN.coe_νUnit]; rfl)

private lemma smulGenPFN_eq_pfnSmul {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {w : ℝ} (hw : 0 < w) (α : PFN) :
    smulGenPFN hτ w α = pfnSmul T hT w α :=
  PFN.ext (pfnSmul_μ_eq hT hτ hg hw α).symm (pfnSmul_η_eq hT hτ hg hw α).symm
    (pfnSmul_ν_eq hT hτ hg hw α).symm

/-- The unit-interval sum $\tau^{-1}(w\tau(\eta_\alpha + \nu_\alpha)) -
\tau^{-1}(w\tau(\nu_\alpha)) + \zeta^{-1}(w\zeta(\mu_\alpha))$ representing the neutral-plus-
positive membership degree of $w \cdot \alpha$. -/
noncomputable def pfiwbmSmulEtaAddMuUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (w : ℝ) (α : PFN) : unitInterval :=
  (smulGenPFN hτ w α).ηAddμUnit

/-- Coercion of `pfiwbmSmulEtaAddMuUnit` to `ℝ`. -/
@[simp] lemma coe_pfiwbmSmulEtaAddMuUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (w : ℝ) (α : PFN) :
    (pfiwbmSmulEtaAddMuUnit hτ w α : ℝ) =
      (strictGenInv hτ (ENNReal.ofReal w * τ α.ηAddνUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal w * τ α.νUnit) : ℝ) +
        (dualStrictGenInv hτ (ENNReal.ofReal w * dualStrictGen τ α.μUnit) : ℝ) := by
  rw [pfiwbmSmulEtaAddMuUnit, PFN.coe_ηAddμUnit]; rfl

/-- The unit-interval neutral-plus-negative pairwise argument inside $\bar{\eta}$ of `pfiwbm`. -/
noncomputable def pfiwbmPairEtaAddNuUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q w₁ w₂ : ℝ) (α₁ α₂ : PFN) : unitInterval :=
  pairOtimesEtaAddNuUnit hτ p q (smulGenPFN hτ w₁ α₁) (smulGenPFN hτ w₂ α₂)

/-- Coercion of `pfiwbmPairEtaAddNuUnit` to `ℝ`. -/
@[simp] lemma coe_pfiwbmPairEtaAddNuUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q w₁ w₂ : ℝ) (α₁ α₂ : PFN) :
    (pfiwbmPairEtaAddNuUnit hτ p q w₁ w₂ α₁ α₂ : ℝ) =
      (strictGenInv hτ
          (ENNReal.ofReal p * τ (pfiwbmSmulEtaAddMuUnit hτ w₁ α₁) +
            ENNReal.ofReal q * τ (pfiwbmSmulEtaAddMuUnit hτ w₂ α₂)) : ℝ) -
        (strictGenInv hτ
          (ENNReal.ofReal p *
              τ (dualStrictGenInv hτ (ENNReal.ofReal w₁ * dualStrictGen τ α₁.μUnit)) +
            ENNReal.ofReal q *
              τ (dualStrictGenInv hτ (ENNReal.ofReal w₂ * dualStrictGen τ α₂.μUnit))) : ℝ) +
        (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (strictGenInv hτ (ENNReal.ofReal w₁ * τ α₁.νUnit)) +
            ENNReal.ofReal q *
              dualStrictGen τ (strictGenInv hτ (ENNReal.ofReal w₂ * τ α₂.νUnit))) : ℝ) := by
  rw [pfiwbmPairEtaAddNuUnit, coe_pairOtimesEtaAddNuUnit, smulGenPFN_μUnit, smulGenPFN_μUnit,
    smulGenPFN_νUnit, smulGenPFN_νUnit]; rfl

/-- Explicit additive-generator form $\langle \bar{\mu}, \bar{\eta}, \bar{\nu} \rangle$ of the
intermediate aggregated PFN inside `pfiwbm` for any strict additive generator $\tau$. -/
noncomputable def pfiwbmInnerGen {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) : PFN :=
  pfibmInnerGen hτ p q (fun i ↦ smulGenPFN hτ (ω i) (α i))

/-- Positive membership degree $\bar{\mu}$ of `pfiwbmInnerGen`. -/
@[simp] lemma pfiwbmInnerGen_μ {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    (pfiwbmInnerGen hτ p q ω α).μ =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, dualStrictGen τ (strictGenInv hτ
          (ENNReal.ofReal p *
              τ (dualStrictGenInv hτ (ENNReal.ofReal (ω x.1) * dualStrictGen τ (α x.1).μUnit)) +
            ENNReal.ofReal q *
              τ (dualStrictGenInv hτ
                (ENNReal.ofReal (ω x.2) * dualStrictGen τ (α x.2).μUnit))))) : ℝ) := by
  rw [pfiwbmInnerGen, pfibmInnerGen_μ]; simp only [smulGenPFN_μUnit]

/-- Neutral membership degree $\bar{\eta}$ of `pfiwbmInnerGen`. -/
@[simp] lemma pfiwbmInnerGen_η {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    (pfiwbmInnerGen hτ p q ω α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ x ∈ offDiagPairs n,
            τ (pfiwbmPairEtaAddNuUnit hτ p q (ω x.1) (ω x.2) (α x.1) (α x.2))) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
            (ENNReal.ofReal p *
                dualStrictGen τ (strictGenInv hτ (ENNReal.ofReal (ω x.1) * τ (α x.1).νUnit)) +
              ENNReal.ofReal q *
                dualStrictGen τ
                  (strictGenInv hτ (ENNReal.ofReal (ω x.2) * τ (α x.2).νUnit))))) : ℝ) := by
  rw [pfiwbmInnerGen, pfibmInnerGen_η]; simp only [smulGenPFN_νUnit]; rfl

/-- Negative membership degree $\bar{\nu}$ of `pfiwbmInnerGen`. -/
@[simp] lemma pfiwbmInnerGen_ν {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    (pfiwbmInnerGen hτ p q ω α).ν =
      (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
          (ENNReal.ofReal p *
              dualStrictGen τ (strictGenInv hτ (ENNReal.ofReal (ω x.1) * τ (α x.1).νUnit)) +
            ENNReal.ofReal q *
              dualStrictGen τ
                (strictGenInv hτ (ENNReal.ofReal (ω x.2) * τ (α x.2).νUnit))))) : ℝ) := by
  rw [pfiwbmInnerGen, pfibmInnerGen_ν]; simp only [smulGenPFN_νUnit]

private lemma pfibmInnerGen_pfnSmul_eq_pfiwbmInnerGen {T : TNorm} (hT : T.IsStrict)
    {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ)
    {n : ℕ} (p q : ℝ) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i) (α : Fin n → PFN) :
    pfibmInnerGen hτ p q (fun i ↦ pfnSmul T hT (ω i) (α i)) = pfiwbmInnerGen hτ p q ω α := by
  have hsmul : (fun i ↦ pfnSmul T hT (ω i) (α i)) = fun i ↦ smulGenPFN hτ (ω i) (α i) :=
    funext fun i ↦ (smulGenPFN_eq_pfnSmul hT hτ hg (hω_pos i) (α i)).symm
  rw [hsmul, pfiwbmInnerGen]

/-- Positive membership degree of `pfiwbm` via any strict additive generator $\tau$. -/
theorem pfiwbm_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (α : Fin n → PFN) :
    (pfiwbm T hT p q ω α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfiwbmInnerGen hτ p q ω α).μUnit) : ℝ) := by
  rw [pfiwbm_eq_pfibm, pfibm_μ_eq hT hτ hg hn hp hq,
    pfibmInnerGen_pfnSmul_eq_pfiwbmInnerGen hT hτ hg p q hω_pos]

/-- Neutral membership degree of `pfiwbm` via any strict additive generator $\tau$. -/
theorem pfiwbm_η_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (α : Fin n → PFN) :
    (pfiwbm T hT p q ω α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfiwbmInnerGen hτ p q ω α).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfiwbmInnerGen hτ p q ω α).μUnit) : ℝ) := by
  rw [pfiwbm_eq_pfibm, pfibm_η_eq hT hτ hg hn hp hq,
    pfibmInnerGen_pfnSmul_eq_pfiwbmInnerGen hT hτ hg p q hω_pos]

/-- Negative membership degree of `pfiwbm` via any strict additive generator $\tau$. -/
theorem pfiwbm_ν_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (α : Fin n → PFN) :
    (pfiwbm T hT p q ω α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfiwbmInnerGen hτ p q ω α).νUnit) : ℝ) := by
  rw [pfiwbm_eq_pfibm, pfibm_ν_eq hT hτ hg hn hp hq,
    pfibmInnerGen_pfnSmul_eq_pfiwbmInnerGen hT hτ hg p q hω_pos]

/-- Sum of neutral and positive membership degrees of `pfiwbm` via any strict generator. -/
theorem pfiwbm_η_add_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (α : Fin n → PFN) :
    (pfiwbm T hT p q ω α).η + (pfiwbm T hT p q ω α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfiwbmInnerGen hτ p q ω α).ηAddμUnit) : ℝ) := by
  rw [pfiwbm_η_eq hT hτ hg hn hp hq hω_pos, pfiwbm_μ_eq hT hτ hg hn hp hq hω_pos, sub_add_cancel]

/-- Closure and closed-form additive-generator representation of `pfiwbm` for $n \ge 2$,
$p, q > 0$, strictly positive weights $\omega$, and any strict additive generator $\tau$ of $T$. -/
theorem pfiwbm_formula {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (α : Fin n → PFN) :
    0 ≤ (pfiwbm T hT p q ω α).μ ∧
    0 ≤ (pfiwbm T hT p q ω α).η ∧
    0 ≤ (pfiwbm T hT p q ω α).ν ∧
    (pfiwbm T hT p q ω α).μ + (pfiwbm T hT p q ω α).η + (pfiwbm T hT p q ω α).ν ≤ 1 ∧
    (pfiwbm T hT p q ω α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfiwbmInnerGen hτ p q ω α).μUnit) : ℝ) ∧
    (pfiwbm T hT p q ω α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfiwbmInnerGen hτ p q ω α).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfiwbmInnerGen hτ p q ω α).μUnit) : ℝ) ∧
    (pfiwbm T hT p q ω α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfiwbmInnerGen hτ p q ω α).νUnit) : ℝ) :=
  ⟨(pfiwbm T hT p q ω α).μ_nonneg, (pfiwbm T hT p q ω α).η_nonneg, (pfiwbm T hT p q ω α).ν_nonneg,
    (pfiwbm T hT p q ω α).sum_le_one, pfiwbm_μ_eq hT hτ hg hn hp hq hω_pos α,
    pfiwbm_η_eq hT hτ hg hn hp hq hω_pos α, pfiwbm_ν_eq hT hτ hg hn hp hq hω_pos α⟩

/-! ### Additive-generator formula for PFINWBM -/

private lemma pfinwbmInnerGen_bounds {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    let Sμ := ∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
      dualStrictGen τ (strictGenInv hτ
        (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))
    let Sην := ∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
      τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))
    let Sν := ∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
      τ (dualStrictGenInv hτ
        (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))
    0 ≤ (strictGenInv hτ Sην : ℝ) - (strictGenInv hτ Sν : ℝ) ∧
    (dualStrictGenInv hτ Sμ : ℝ) +
      ((strictGenInv hτ Sην : ℝ) - (strictGenInv hτ Sν : ℝ)) +
      (strictGenInv hτ Sν : ℝ) ≤ 1 := by
  intro Sμ Sην Sν
  have hSην_le_Sν : Sην ≤ Sν := Finset.sum_le_sum fun x _ ↦ mul_le_mul_right
    (hτ.strictAnti.antitone (Subtype.coe_le_coe.mp (by
      rw [coe_pairOtimesEtaAddNuUnit]
      linarith [Subtype.coe_le_coe.mpr (pairStrictGenInv_mono' hτ p q
        (α x.1).μUnit_le_ηAddμUnit (α x.2).μUnit_le_ηAddμUnit)]))) _
  have hSμ_le_Sην : Sμ ≤ Sην := Finset.sum_le_sum fun x _ ↦ mul_le_mul_right (by
    rw [dualStrictGen_def]
    refine hτ.strictAnti.antitone (Subtype.coe_le_coe.mp ?_)
    have hle : ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit ≤
        ENNReal.ofReal p * τ (α x.1).ηAddμUnit + ENNReal.ofReal q * τ (α x.2).ηAddμUnit := by
      rw [dualStrictGen_def, dualStrictGen_def]
      exact add_le_add (mul_le_mul_right (hτ.strictAnti.antitone (α x.1).ηAddμUnit_le_symm_νUnit) _)
        (mul_le_mul_right (hτ.strictAnti.antitone (α x.2).ηAddμUnit_le_symm_νUnit) _)
    have hinv := Subtype.coe_le_coe.mpr ((strictGenInv_strictAnti hτ).antitone hle)
    rw [unitInterval.coe_symm_eq, coe_pairOtimesEtaAddNuUnit, dualStrictGenInv_def,
      unitInterval.coe_symm_eq]; linarith) _
  have h1 := Subtype.coe_le_coe.mpr ((strictGenInv_strictAnti hτ).antitone hSην_le_Sν)
  have h2 := Subtype.coe_le_coe.mpr ((strictGenInv_strictAnti hτ).antitone hSμ_le_Sην)
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq]
  exact ⟨by linarith, by linarith⟩

/-- Explicit additive-generator form $\langle \hat{\mu}, \hat{\eta}, \hat{\nu} \rangle$ of the
intermediate aggregated PFN inside `pfinwbm` for any strict additive generator $\tau$. -/
noncomputable def pfinwbmInnerGen {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) : PFN where
  μ := (dualStrictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
    dualStrictGen τ (strictGenInv hτ
      (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))) : ℝ)
  η := (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
      τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) : ℝ) -
    (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
      τ (dualStrictGenInv hτ
        (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ)
  ν := (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
    τ (dualStrictGenInv hτ
      (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ)
  μ_nonneg := (dualStrictGenInv hτ _).2.1
  η_nonneg := (pfinwbmInnerGen_bounds hτ p q ω α).1
  ν_nonneg := (strictGenInv hτ _).2.1
  sum_le_one := (pfinwbmInnerGen_bounds hτ p q ω α).2

/-- Positive membership degree $\hat{\mu}$ of `pfinwbmInnerGen`. -/
@[simp] lemma pfinwbmInnerGen_μ {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    (pfinwbmInnerGen hτ p q ω α).μ =
      (dualStrictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
        dualStrictGen τ (strictGenInv hτ
          (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))) : ℝ) := by
  rfl

/-- Neutral membership degree $\hat{\eta}$ of `pfinwbmInnerGen`. -/
@[simp] lemma pfinwbmInnerGen_η {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    (pfinwbmInnerGen hτ p q ω α).η =
      (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
          τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) : ℝ) -
        (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
          τ (dualStrictGenInv hτ
            (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
              ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ) := by
  rfl

/-- Negative membership degree $\hat{\nu}$ of `pfinwbmInnerGen`. -/
@[simp] lemma pfinwbmInnerGen_ν {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (ω : Fin n → ℝ) (α : Fin n → PFN) :
    (pfinwbmInnerGen hτ p q ω α).ν =
      (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (normPairWeight ω x.1 x.2) *
        τ (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
            ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ) := by
  rfl

private lemma weightedOffDiagSum_eq_pfinwbmInnerGen {T : TNorm} (hT : T.IsStrict)
    {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ)
    {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ}
    (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    weightedOffDiagSum T hT p q (normPairWeight ω) α = pfinwbmInnerGen hτ p q ω α := by
  obtain ⟨hμ, hν, hην⟩ := weightedOffDiagSum_generator_formula hT hτ hg hp hq
    (fun i j _ ↦ normPairWeight_pos hn hω_pos hω_sum i j) α
  ext
  · rw [← PFN.coe_μUnit, hμ, pfinwbmInnerGen_μ]
  · linarith [show (weightedOffDiagSum T hT p q (normPairWeight ω) α).ν =
        (pfinwbmInnerGen hτ p q ω α).ν by rw [← PFN.coe_νUnit, hν, pfinwbmInnerGen_ν],
      show (weightedOffDiagSum T hT p q (normPairWeight ω) α).η +
        (weightedOffDiagSum T hT p q (normPairWeight ω) α).ν =
        (pfinwbmInnerGen hτ p q ω α).η + (pfinwbmInnerGen hτ p q ω α).ν by
        rw [← PFN.coe_ηAddνUnit, hην, pfinwbmInnerGen_η, pfinwbmInnerGen_ν, sub_add_cancel]]
  · rw [← PFN.coe_νUnit, hν, pfinwbmInnerGen_ν]

/-- Positive membership degree of `pfinwbm` via any strict additive generator $\tau$. -/
theorem pfinwbm_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    (pfinwbm T hT p q ω α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfinwbmInnerGen hτ p q ω α).μUnit) : ℝ) := by
  rw [pfinwbm_eq_weightedOffDiagBM, weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    weightedOffDiagSum_eq_pfinwbmInnerGen hT hτ hg hn hp hq hω_pos hω_sum,
    pfnPow_μ_eq hT hτ hg (one_div_pos.mpr (add_pos hp hq))]

/-- Neutral membership degree of `pfinwbm` via any strict additive generator $\tau$. -/
theorem pfinwbm_η_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    (pfinwbm T hT p q ω α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfinwbmInnerGen hτ p q ω α).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfinwbmInnerGen hτ p q ω α).μUnit) : ℝ) := by
  rw [pfinwbm_eq_weightedOffDiagBM, weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    weightedOffDiagSum_eq_pfinwbmInnerGen hT hτ hg hn hp hq hω_pos hω_sum,
    pfnPow_η_eq hT hτ hg (one_div_pos.mpr (add_pos hp hq))]

/-- Negative membership degree of `pfinwbm` via any strict additive generator $\tau$. -/
theorem pfinwbm_ν_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    (pfinwbm T hT p q ω α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfinwbmInnerGen hτ p q ω α).νUnit) : ℝ) := by
  rw [pfinwbm_eq_weightedOffDiagBM, weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    weightedOffDiagSum_eq_pfinwbmInnerGen hT hτ hg hn hp hq hω_pos hω_sum,
    pfnPow_ν_eq hT hτ hg (one_div_pos.mpr (add_pos hp hq))]

/-- Sum of neutral and positive membership degrees of `pfinwbm` via any strict generator. -/
theorem pfinwbm_η_add_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    (pfinwbm T hT p q ω α).η + (pfinwbm T hT p q ω α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfinwbmInnerGen hτ p q ω α).ηAddμUnit) : ℝ) := by
  rw [pfinwbm_η_eq hT hτ hg hn hp hq hω_pos hω_sum, pfinwbm_μ_eq hT hτ hg hn hp hq hω_pos hω_sum,
    sub_add_cancel]

/-- Closure and closed-form additive-generator representation of `pfinwbm` for $n \ge 2$,
$p, q > 0$, strictly positive weights $\omega$ summing to $1$, and any strict additive generator
$\tau$ of $T$. -/
theorem pfinwbm_formula {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    0 ≤ (pfinwbm T hT p q ω α).μ ∧
    0 ≤ (pfinwbm T hT p q ω α).η ∧
    0 ≤ (pfinwbm T hT p q ω α).ν ∧
    (pfinwbm T hT p q ω α).μ + (pfinwbm T hT p q ω α).η + (pfinwbm T hT p q ω α).ν ≤ 1 ∧
    (pfinwbm T hT p q ω α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfinwbmInnerGen hτ p q ω α).μUnit) : ℝ) ∧
    (pfinwbm T hT p q ω α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfinwbmInnerGen hτ p q ω α).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfinwbmInnerGen hτ p q ω α).μUnit) : ℝ) ∧
    (pfinwbm T hT p q ω α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfinwbmInnerGen hτ p q ω α).νUnit) : ℝ) :=
  ⟨(pfinwbm T hT p q ω α).μ_nonneg, (pfinwbm T hT p q ω α).η_nonneg,
    (pfinwbm T hT p q ω α).ν_nonneg, (pfinwbm T hT p q ω α).sum_le_one,
    pfinwbm_μ_eq hT hτ hg hn hp hq hω_pos hω_sum α,
    pfinwbm_η_eq hT hτ hg hn hp hq hω_pos hω_sum α,
    pfinwbm_ν_eq hT hτ hg hn hp hq hω_pos hω_sum α⟩

/-! ### Commutativity and fixed-weight counterexamples -/

/-- Co-permuted commutativity of `pfiwbm`: simultaneously permuting weights and inputs by any
$\pi \in S_n$ leaves `pfiwbm` unchanged. -/
theorem pfiwbm_comm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) (π : Equiv.Perm (Fin n)) :
    pfiwbm T hT p q (ω ∘ π) (α ∘ π) = pfiwbm T hT p q ω α := by
  rw [pfiwbm_eq_pfibm, pfiwbm_eq_pfibm]
  exact pfibm_comm T hT p q (fun i ↦ pfnSmul T hT (ω i) (α i)) π

/-- Co-permuted commutativity of `pfinwbm`: simultaneously permuting weights and inputs by any
$\pi \in S_n$ leaves `pfinwbm` unchanged. -/
theorem pfinwbm_comm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (ω : Fin n → ℝ) (α : Fin n → PFN) (π : Equiv.Perm (Fin n)) :
    pfinwbm T hT p q (ω ∘ π) (α ∘ π) = pfinwbm T hT p q ω α := by
  rw [pfinwbm_eq_weightedOffDiagBM, pfinwbm_eq_weightedOffDiagBM]
  exact weightedOffDiagBM_comm T hT p q (normPairWeight ω) α π

private noncomputable def halfPosPFN : PFN :=
  ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample showing that `pfiwbm` is not invariant under permuting inputs with a fixed
non-uniform weight vector $\omega$, for every strict triangular norm $T$ (at $n = 2$, $p = q = 1$).
-/
theorem pfiwbm_not_comm_fixed_weight (T : TNorm) (hT : T.IsStrict) :
    ∃ (ω : Fin 2 → ℝ) (α : Fin 2 → PFN) (π : Equiv.Perm (Fin 2)),
      (∀ i, 0 < ω i) ∧ (∑ i, ω i = 1) ∧
      pfiwbm T hT 1 1 ω (α ∘ π) ≠ pfiwbm T hT 1 1 ω α := by
  let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 3 / 4
  let α : Fin 2 → PFN := fun i ↦ if i = 0 then PFN.one else halfPosPFN
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨ω, α, π, fun i ↦ by fin_cases i <;> simp [ω], by simp [Fin.sum_univ_two, ω]; norm_num, ?_⟩
  have hsimp : ∀ w : ℝ, pfnPow T hT (1 / 2) (pfnSmul T hT (1 / 2)
      (pfnOplus T (pfnSmul T hT w halfPosPFN) (pfnSmul T hT w halfPosPFN))) =
      pfnPow T hT (1 / 2) (pfnSmul T hT w halfPosPFN) := fun w ↦ by
    have h2 : pfnOplus T (pfnSmul T hT w halfPosPFN) (pfnSmul T hT w halfPosPFN) =
        pfnSmul T hT 2 (pfnSmul T hT w halfPosPFN) := by
      simpa [pfnSmul_one, one_add_one_eq_two] using
        pfnOplus_pfnSmul_add T hT zero_lt_one zero_lt_one (pfnSmul T hT w halfPosPFN)
    rw [h2, pfnSmul_pfnSmul T hT h12 zero_lt_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      pfnSmul_one]
  intro heq
  rw [pfiwbm_apply, pfiwbm_apply, pfnBigOplus_offDiagPairs_two, pfnBigOplus_offDiagPairs_two,
    Function.comp_apply, Function.comp_apply, show π 0 = 1 from rfl, show π 1 = 0 from rfl,
    show ω 0 = 1 / 4 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    show ω 1 = 3 / 4 from ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    show α 0 = PFN.one from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    show α 1 = halfPosPFN from ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    pfnSmul_one_pfn hT h34, pfnSmul_one_pfn hT h14] at heq
  simp only [pfnPow_one, pfnOtimes_one, one_pfnOtimes] at heq
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    show (1 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 / 2 by norm_num, hsimp, hsimp] at heq
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hμeq := congrArg PFN.μ heq
  rw [pfnPow_μ_eq hT hτ hg h12, pfnPow_μ_eq hT hτ hg h12] at hμeq
  have hunit := (strictGenScale_strictMono' hτ h12).injective (Subtype.ext hμeq)
  rw [pfnSmul_μUnit_eq hT hτ hg h14, pfnSmul_μUnit_eq hT hτ hg h34] at hunit
  have hd0 : dualStrictGen τ halfPosPFN.μUnit ≠ 0 := by
    rw [Ne, dualStrictGen_eq_zero_iff hτ, Subtype.ext_iff, PFN.coe_μUnit]; simp [halfPosPFN]
  have hdtop : dualStrictGen τ halfPosPFN.μUnit ≠ ⊤ := by
    rw [Ne, dualStrictGen_eq_top_iff hτ, Subtype.ext_iff, PFN.coe_μUnit]; simp [halfPosPFN]
  have hlt : ENNReal.ofReal (1 / 4) * dualStrictGen τ halfPosPFN.μUnit <
      ENNReal.ofReal (3 / 4) * dualStrictGen τ halfPosPFN.μUnit := by
    rw [mul_comm (ENNReal.ofReal (1 / 4)), mul_comm (ENNReal.ofReal (3 / 4))]
    exact ENNReal.mul_lt_mul_right hd0 hdtop ((ENNReal.ofReal_lt_ofReal_iff h34).mpr (by norm_num))
  exact hlt.ne ((dualStrictGenInv_strictMono hτ).injective hunit)

/-- Counterexample showing that `pfinwbm` is not invariant under permuting inputs with a fixed
non-uniform weight vector $\omega$, for every strict triangular norm $T$ (at $n = 2$, $p = 1$,
$q = 2$). -/
theorem pfinwbm_not_comm_fixed_weight (T : TNorm) (hT : T.IsStrict) :
    ∃ (ω : Fin 2 → ℝ) (α : Fin 2 → PFN) (π : Equiv.Perm (Fin 2)),
      (∀ i, 0 < ω i) ∧ (∑ i, ω i = 1) ∧
      pfinwbm T hT 1 2 ω (α ∘ π) ≠ pfinwbm T hT 1 2 ω α := by
  let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 3 / 4
  let α : Fin 2 → PFN := fun i ↦ if i = 0 then PFN.one else halfPosPFN
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hω_pos : ∀ i, 0 < ω i := fun i ↦ by fin_cases i <;> simp [ω]
  have hω_sum : ∑ i, ω i = 1 := by simp [Fin.sum_univ_two, ω]; norm_num
  refine ⟨ω, α, π, hω_pos, hω_sum, ?_⟩
  have hω0 : ω 0 = 1 / 4 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hω1 : ω 1 = 3 / 4 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have h13 : (0 : ℝ) < 1 / (1 + 2) := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  intro heq
  have hμeq := congrArg PFN.μ heq
  rw [pfinwbm_eq_weightedOffDiagBM, pfinwbm_eq_weightedOffDiagBM,
    weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum, weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    pfnPow_μ_eq hT hτ hg h13, pfnPow_μ_eq hT hτ hg h13] at hμeq
  have hunit := (strictGenScale_strictMono' hτ h13).injective (Subtype.ext hμeq)
  have hw : ∀ i j, i ≠ j → 0 < normPairWeight ω i j :=
    fun i j _ ↦ normPairWeight_pos le_rfl hω_pos hω_sum i j
  rw [(weightedOffDiagSum_generator_formula hT hτ hg zero_lt_one zero_lt_two hw (α ∘ π)).1,
    (weightedOffDiagSum_generator_formula hT hτ hg zero_lt_one zero_lt_two hw α).1] at hunit
  have hsum := (dualStrictGenInv_strictMono hτ).injective hunit
  rw [offDiagPairs_two, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Function.comp_apply, Function.comp_apply, show π 0 = 1 from rfl, show π 1 = 0 from rfl,
    show normPairWeight ω 0 1 = 1 / 4 by rw [normPairWeight_apply, hω0, hω1]; norm_num,
    show normPairWeight ω 1 0 = 3 / 4 by rw [normPairWeight_apply, hω0, hω1]; norm_num,
    show α 0 = PFN.one from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    show α 1 = halfPosPFN from ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    show PFN.one.μUnit = 1 from Subtype.ext (by simp [PFN.coe_μUnit])] at hsum
  simp only [hτ.map_one, mul_zero, zero_add, add_zero, ENNReal.ofReal_one, one_mul,
    strictGenInv_apply_gen hτ] at hsum
  have hhalf_pos : (0 : unitInterval) < halfPosPFN.μUnit :=
    Subtype.coe_lt_coe.mp (by simp [halfPosPFN])
  have hhalf_lt1 : halfPosPFN.μUnit < 1 := Subtype.coe_lt_coe.mp (by simp [halfPosPFN]; norm_num)
  have h2τ : τ halfPosPFN.μUnit < ENNReal.ofReal 2 * τ halfPosPFN.μUnit := by
    have h12_lt : (1 : ℝ≥0∞) < ENNReal.ofReal 2 :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two
    have h := ENNReal.mul_lt_mul_right (hτ.pos_of_lt_one hhalf_lt1).ne'
      (hτ.lt_top_of_pos hhalf_pos).ne h12_lt
    rwa [mul_one, mul_comm] at h
  have hx : strictGenInv hτ (ENNReal.ofReal 2 * τ halfPosPFN.μUnit) < halfPosPFN.μUnit := by
    simpa [strictGenInv_apply_gen hτ] using (strictGenInv_strictAnti hτ) h2τ
  let A := dualStrictGen τ (strictGenInv hτ (ENNReal.ofReal 2 * τ halfPosPFN.μUnit))
  let B := dualStrictGen τ halfPosPFN.μUnit
  have hAB : A < B := (dualStrictGen_strictMono hτ) hx
  have hBtop : B ≠ ⊤ := by rw [Ne, dualStrictGen_eq_top_iff hτ]; exact hhalf_lt1.ne
  have hbase : ENNReal.ofReal (1 / 4) * A + ENNReal.ofReal (1 / 4) * B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨(ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_trans hAB hBtop.lt_top)).ne,
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBtop.lt_top).ne⟩
  have h34 : ENNReal.ofReal (3 / 4) = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) h12.le]; norm_num
  have hlt : ENNReal.ofReal (1 / 4) * B + ENNReal.ofReal (3 / 4) * A <
      ENNReal.ofReal (1 / 4) * A + ENNReal.ofReal (3 / 4) * B := by
    refine lt_of_eq_of_lt (by rw [h34, add_mul]; ac_rfl)
      (lt_of_lt_of_eq (ENNReal.add_lt_add_right hbase (ofReal_mul_lt' h12 hAB)) ?_)
    rw [h34, add_mul]; ac_rfl
  exact hlt.ne hsum

/-! ### Monotonicity and explicit counterexamples -/

/-- Sharp repaired monotonicity theorem for `pfinwbm` in the Wu linear order under componentwise
dominance and the minimal $\nu = 0$ boundary condition. -/
theorem pfinwbm_mono (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) {α β : Fin n → PFN}
    (hcomp : ∀ i, (α i).compLE (β i))
    (hν : (∃ i j, i ≠ j ∧ (α i).ν = 0 ∧ (α j).ν = 0) → ∀ k, (α k).ν = (β k).ν) :
    (pfinwbm T hT p q ω α).wuLE (pfinwbm T hT p q ω β) := by
  rw [pfinwbm_eq_weightedOffDiagBM, pfinwbm_eq_weightedOffDiagBM]
  exact weightedOffDiagBM_mono T hT hp hq
    (fun i j _ ↦ normPairWeight_pos hn hω_pos hω_sum i j) hcomp hν

/-- Monotonicity of `pfinwbm` holds without extra boundary conditions whenever all lower negative
degrees are strictly positive ($\nu_{\alpha_i} > 0$). -/
theorem pfinwbm_mono_of_nu_pos (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) {α β : Fin n → PFN}
    (hcomp : ∀ i, (α i).compLE (β i)) (hν_pos : ∀ i, 0 < (α i).ν) :
    (pfinwbm T hT p q ω α).wuLE (pfinwbm T hT p q ω β) :=
  pfinwbm_mono T hT hn hp hq hω_pos hω_sum hcomp fun ⟨i, _, _, hi0, _⟩ ↦ absurd hi0 (hν_pos i).ne'

/-- Unconditional monotonicity of `pfinwbm` for $n = 2$ inputs. -/
theorem pfinwbm_mono_fin_two (T : TNorm) (hT : T.IsStrict) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {ω : Fin 2 → ℝ} (hω_pos : ∀ i, 0 < ω i) (hω_sum : ∑ i, ω i = 1) {α β : Fin 2 → PFN}
    (hcomp : ∀ i, (α i).compLE (β i)) :
    (pfinwbm T hT p q ω α).wuLE (pfinwbm T hT p q ω β) := by
  refine pfinwbm_mono T hT le_rfl hp hq hω_pos hω_sum hcomp ?_
  rintro ⟨i, j, hij, hi0, hj0⟩ k
  have hk0 : (α k).ν = 0 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  linarith [hk0 ▸ (PFN.compLE_iff.mp (hcomp k)).2.2, (β k).ν_nonneg]

/-- Unconditional monotonicity of `pfinwbm` on intuitionistic fuzzy inputs
($\eta_{\alpha_i} = \eta_{\beta_i} = 0$). -/
theorem pfinwbm_mono_of_eta_zero (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) {α β : Fin n → PFN}
    (hηα : ∀ i, (α i).η = 0) (hηβ : ∀ i, (β i).η = 0) (hcomp : ∀ i, (α i).compLE (β i)) :
    (pfinwbm T hT p q ω α).wuLE (pfinwbm T hT p q ω β) := by
  rw [pfinwbm_eq_weightedOffDiagBM, pfinwbm_eq_weightedOffDiagBM]
  exact weightedOffDiagBM_mono_of_eta_zero T hT hp hq
    (fun i j _ ↦ normPairWeight_pos hn hω_pos hω_sum i j) hηα hηβ hcomp

/-- Explicit counterexample refuting unguarded componentwise monotonicity of `pfinwbm` at $n = 3$
for every strict triangular norm $T$ and every $p, q > 0$ (using uniform weights
$\omega_i = \frac{1}{3}$). -/
theorem pfinwbm_mono_counterexample (T : TNorm) (hT : T.IsStrict) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ (ω : Fin 3 → ℝ) (α β : Fin 3 → PFN),
      (∀ i, 0 < ω i) ∧ (∑ i, ω i = 1) ∧
      (∀ i, (α i).compLE (β i)) ∧
      (pfinwbm T hT p q ω β).wuLT (pfinwbm T hT p q ω α) ∧
      ¬ (pfinwbm T hT p q ω α).wuLE (pfinwbm T hT p q ω β) := by
  obtain ⟨α, β, hcomp, hlt, hnot⟩ := pfibm_mono_counterexample_strict T hT hp hq
  refine ⟨fun _ ↦ 1 / ((3 : ℕ) : ℝ), α, β, fun _ ↦ by norm_num,
    by simp [Finset.sum_const, nsmul_eq_mul], hcomp, ?_, ?_⟩
  · rwa [pfinwbm_uniform_eq_pfibm T hT (by decide), pfinwbm_uniform_eq_pfibm T hT (by decide)]
  · rwa [pfinwbm_uniform_eq_pfibm T hT (by decide), pfinwbm_uniform_eq_pfibm T hT (by decide)]

private lemma pfnSmul_μ_mono {T : TNorm} (hT : T.IsStrict) {lam : ℝ} (hlam : 0 < lam)
    {α β : PFN} (hμ : α.μ ≤ β.μ) : (pfnSmul T hT lam α).μ ≤ (pfnSmul T hT lam β).μ := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  rw [pfnSmul_μ_eq hT hτ hg hlam, pfnSmul_μ_eq hT hτ hg hlam]
  exact (dualStrictGenScale_strictMono' hτ hlam).monotone
    (by rwa [← Subtype.coe_le_coe, PFN.coe_μUnit, PFN.coe_μUnit])

private lemma pfnSmul_ν_mono {T : TNorm} (hT : T.IsStrict) {lam : ℝ} (hlam : 0 < lam)
    {α β : PFN} (hν : α.ν ≤ β.ν) : (pfnSmul T hT lam α).ν ≤ (pfnSmul T hT lam β).ν := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  rw [pfnSmul_ν_eq hT hτ hg hlam, pfnSmul_ν_eq hT hτ hg hlam]
  exact (strictGenScale_strictMono' hτ hlam).monotone
    (by rwa [← Subtype.coe_le_coe, PFN.coe_νUnit, PFN.coe_νUnit])

private lemma pfnSmul_η_zero {T : TNorm} (hT : T.IsStrict) {lam : ℝ} (hlam : 0 < lam)
    {α : PFN} (hη : α.η = 0) : (pfnSmul T hT lam α).η = 0 := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  rw [pfnSmul_η_eq hT hτ hg hlam,
    (Subtype.ext (by rw [PFN.coe_ηAddνUnit, PFN.coe_νUnit, hη, zero_add]) : α.ηAddνUnit = α.νUnit),
    sub_self]

/-- Sharp repaired monotonicity theorem for `pfiwbm` in the Wu linear order under componentwise
dominance and the minimal $\nu = 0$ boundary condition (valid for every strict t-norm $T$). -/
theorem pfiwbm_mono (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    {α β : Fin n → PFN} (hcomp : ∀ i, (α i).compLE (β i))
    (hν : (∃ i j, i ≠ j ∧ (α i).ν = 0 ∧ (α j).ν = 0) → ∀ k, (α k).ν = (β k).ν) :
    (pfiwbm T hT p q ω α).wuLE (pfiwbm T hT p q ω β) := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  rw [pfiwbm_eq_weightedOffDiagBM T hT hn, pfiwbm_eq_weightedOffDiagBM T hT hn]
  refine weightedOffDiagBM_mono_of_coord T hT hp hq (fun _ _ _ ↦ inv_denom_pos' hn)
    (fun i ↦ pfnSmul_μ_mono hT (hω_pos i) (PFN.compLE_iff.mp (hcomp i)).1)
    (fun i ↦ pfnSmul_ν_mono hT (hω_pos i) (PFN.compLE_iff.mp (hcomp i)).2.2) (fun hν' i ↦ ?_) ?_
  · have hi := hν' i
    rw [pfnSmul_ν_eq hT hτ hg (hω_pos i), pfnSmul_ν_eq hT hτ hg (hω_pos i)] at hi
    have hνi_u := (strictGenScale_strictMono' hτ (hω_pos i)).injective (Subtype.ext hi)
    have hνi : (α i).ν = (β i).ν := by simpa [PFN.coe_νUnit] using congrArg Subtype.val hνi_u
    rw [pfnSmul_η_eq hT hτ hg (hω_pos i), pfnSmul_η_eq hT hτ hg (hω_pos i), hνi_u]
    have hην_u : (α i).ηAddνUnit ≤ (β i).ηAddνUnit := Subtype.coe_le_coe.mp (by
      rw [PFN.coe_ηAddνUnit, PFN.coe_ηAddνUnit]; linarith [(PFN.compLE_iff.mp (hcomp i)).2.1])
    linarith [Subtype.coe_le_coe.mpr ((strictGenScale_strictMono' hτ (hω_pos i)).monotone hην_u)]
  · have hν0 : ∀ {k}, (pfnSmul T hT (ω k) (α k)).ν = 0 → (α k).ν = 0 := fun {k} hk ↦ by
      rw [pfnSmul_ν_eq hT hτ hg (hω_pos k), ← Set.Icc.coe_zero, Subtype.coe_inj,
        strictGenInv_eq_zero_iff hτ, ENNReal.mul_eq_top] at hk
      rcases hk with ⟨_, htop⟩ | ⟨htop, _⟩
      · simpa [PFN.coe_νUnit] using congrArg Subtype.val ((hτ.eq_top_iff).mp htop)
      · exact absurd htop ENNReal.ofReal_ne_top
    rintro ⟨i, j, hij, hi0, hj0⟩ k
    have hν_all := hν ⟨i, j, hij, hν0 hi0, hν0 hj0⟩
    rw [pfnSmul_ν_eq hT hτ hg (hω_pos k), pfnSmul_ν_eq hT hτ hg (hω_pos k),
      (Subtype.ext (by simp [PFN.coe_νUnit, hν_all k]) : (α k).νUnit = (β k).νUnit)]

/-- Monotonicity of `pfiwbm` holds without extra boundary conditions whenever all lower negative
degrees are strictly positive ($\nu_{\alpha_i} > 0$). -/
theorem pfiwbm_mono_of_nu_pos (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    {α β : Fin n → PFN} (hcomp : ∀ i, (α i).compLE (β i)) (hν_pos : ∀ i, 0 < (α i).ν) :
    (pfiwbm T hT p q ω α).wuLE (pfiwbm T hT p q ω β) :=
  pfiwbm_mono T hT hn hp hq hω_pos hcomp fun ⟨i, _, _, hi0, _⟩ ↦ absurd hi0 (hν_pos i).ne'

/-- Unconditional monotonicity of `pfiwbm` for $n = 2$ inputs. -/
theorem pfiwbm_mono_fin_two (T : TNorm) (hT : T.IsStrict) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {ω : Fin 2 → ℝ} (hω_pos : ∀ i, 0 < ω i) {α β : Fin 2 → PFN}
    (hcomp : ∀ i, (α i).compLE (β i)) :
    (pfiwbm T hT p q ω α).wuLE (pfiwbm T hT p q ω β) := by
  refine pfiwbm_mono T hT le_rfl hp hq hω_pos hcomp ?_
  rintro ⟨i, j, hij, hi0, hj0⟩ k
  have hk0 : (α k).ν = 0 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  linarith [hk0 ▸ (PFN.compLE_iff.mp (hcomp k)).2.2, (β k).ν_nonneg]

/-- Unconditional monotonicity of `pfiwbm` on intuitionistic fuzzy inputs
($\eta_{\alpha_i} = \eta_{\beta_i} = 0$). -/
theorem pfiwbm_mono_of_eta_zero (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    {α β : Fin n → PFN} (hηα : ∀ i, (α i).η = 0) (hηβ : ∀ i, (β i).η = 0)
    (hcomp : ∀ i, (α i).compLE (β i)) :
    (pfiwbm T hT p q ω α).wuLE (pfiwbm T hT p q ω β) := by
  rw [pfiwbm_eq_weightedOffDiagBM T hT hn, pfiwbm_eq_weightedOffDiagBM T hT hn]
  refine weightedOffDiagBM_mono_of_eta_zero T hT hp hq (fun _ _ _ ↦ inv_denom_pos' hn)
    (fun i ↦ pfnSmul_η_zero hT (hω_pos i) (hηα i))
    (fun i ↦ pfnSmul_η_zero hT (hω_pos i) (hηβ i))
    fun i ↦ PFN.compLE_iff.mpr ⟨pfnSmul_μ_mono hT (hω_pos i) (PFN.compLE_iff.mp (hcomp i)).1, ?_,
      pfnSmul_ν_mono hT (hω_pos i) (PFN.compLE_iff.mp (hcomp i)).2.2⟩
  rw [pfnSmul_η_zero hT (hω_pos i) (hηα i), pfnSmul_η_zero hT (hω_pos i) (hηβ i)]

/-- Explicit counterexample refuting unguarded componentwise monotonicity of `pfiwbm` at $n = 3$
for every strict triangular norm $T$ and every $p, q > 0$: taking uniform weights
$\omega_i = \frac{1}{3}$ and rescaled inputs $\alpha_i = 3 \cdot \alpha_{0,i}$,
$\beta_i = 3 \cdot \beta_{0,i}$ where
$\alpha_0 = (\langle \tfrac14, \tfrac14, 0 \rangle, \langle \tfrac14, \tfrac14, 0 \rangle,
\langle \tfrac14, 0, \tfrac12 \rangle)$ and
$\beta_0 = (\langle \tfrac14, \tfrac14, 0 \rangle, \langle \tfrac14, \tfrac14, 0 \rangle,
\langle \tfrac14, 0, \tfrac14 \rangle)$ yields $\alpha_i \le_{\mathrm{comp}} \beta_i$ yet
$\mathrm{PFIWBM}_T^{p,q}(\beta) \prec_{\mathrm{W}} \mathrm{PFIWBM}_T^{p,q}(\alpha)$. -/
theorem pfiwbm_mono_counterexample (T : TNorm) (hT : T.IsStrict) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ (ω : Fin 3 → ℝ) (α β : Fin 3 → PFN),
      (∀ i, 0 < ω i) ∧ (∑ i, ω i = 1) ∧
      (∀ i, (α i).compLE (β i)) ∧
      (pfiwbm T hT p q ω β).wuLT (pfiwbm T hT p q ω α) ∧
      ¬ (pfiwbm T hT p q ω α).wuLE (pfiwbm T hT p q ω β) := by
  let ω : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  let c₀ : PFN := ⟨1 / 4, 1 / 4, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let cα : PFN := ⟨1 / 4, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let cβ : PFN := ⟨1 / 4, 0, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let α₀ : Fin 3 → PFN := fun i ↦ if i = 2 then cα else c₀
  let β₀ : Fin 3 → PFN := fun i ↦ if i = 2 then cβ else c₀
  let α : Fin 3 → PFN := fun i ↦ pfnSmul T hT 3 (α₀ i)
  let β : Fin 3 → PFN := fun i ↦ pfnSmul T hT 3 (β₀ i)
  refine ⟨ω, α, β, fun _ ↦ h13, by simp [ω, Finset.sum_const, nsmul_eq_mul], fun i ↦ ?_, ?_⟩
  · have hc0 : (α₀ i).compLE (β₀ i) := by
      fin_cases i <;> simp [α₀, β₀, PFN.compLE_iff, c₀, cα, cβ]; norm_num
    refine PFN.compLE_iff.mpr ⟨pfnSmul_μ_mono hT h3 (PFN.compLE_iff.mp hc0).1, ?_,
      pfnSmul_ν_mono hT h3 (PFN.compLE_iff.mp hc0).2.2⟩
    by_cases hi : i = 2
    · subst hi; change (pfnSmul T hT 3 (α₀ 2)).η ≤ (pfnSmul T hT 3 (β₀ 2)).η
      rw [show α₀ 2 = cα from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        show β₀ 2 = cβ from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        pfnSmul_η_zero hT h3 rfl, pfnSmul_η_zero hT h3 rfl]
    · simp [α, β, α₀, β₀, hi]
  suffices hlt : (pfiwbm T hT p q ω β).wuLT (pfiwbm T hT p q ω α) from
    ⟨hlt, PFN.not_wuLE_iff_wuLT.mpr hlt⟩
  have hcancel : ∀ f : Fin 3 → PFN,
      (fun i ↦ pfnSmul T hT (ω i) (pfnSmul T hT 3 (f i))) = f := fun f ↦ funext fun i ↦ by
    rw [pfnSmul_pfnSmul T hT h13 h3, show (3 : ℝ) * (1 / 3) = 1 by norm_num, pfnSmul_one]
  rw [pfiwbm_eq_pfibm, pfiwbm_eq_pfibm, hcancel α₀, hcancel β₀]
  have hc : 0 < (1 : ℝ) / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1)) := inv_denom_pos' (by decide)
  have hμ_in : ∀ i : Fin 3, (α₀ i).μUnit = (β₀ i).μUnit := fun i ↦
    Subtype.ext (by fin_cases i <;> simp [α₀, β₀, c₀, cα, cβ])
  have hημ_in : ∀ i : Fin 3, (α₀ i).ηAddμUnit = (β₀ i).ηAddμUnit := fun i ↦
    Subtype.ext (by fin_cases i <;> simp [α₀, β₀, c₀, cα, cβ])
  have hν_in_le : ∀ i : Fin 3, (β₀ i).νUnit ≤ (α₀ i).νUnit := fun i ↦ Subtype.coe_le_coe.mp (by
    fin_cases i <;> simp [α₀, β₀, c₀, cα, cβ]; norm_num)
  let γα := pfibmInnerGen hτ p q α₀; let γβ := pfibmInnerGen hτ p q β₀
  have hγμ_eq : γα.μUnit = γβ.μUnit :=
    Subtype.ext (by simp only [PFN.coe_μUnit, γα, γβ, pfibmInnerGen_μ, hμ_in])
  have hγν_zero : ∀ f : Fin 3 → PFN, (f 0).νUnit = 0 → (f 1).νUnit = 0 →
      (pfibmInnerGen hτ p q f).νUnit = 0 := fun f hf0 hf1 ↦ Subtype.ext <| by
    rw [PFN.coe_νUnit, Set.Icc.coe_zero, pfibmInnerGen_ν]
    have htop : (∑ x ∈ offDiagPairs 3, τ (dualStrictGenInv hτ
        (ENNReal.ofReal p * dualStrictGen τ (f x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (f x.2).νUnit))) = ⊤ := top_le_iff.mp <|
      le_trans (by simp [hf0, hf1, dualStrictGen_zero hτ, dualStrictGenInv_zero hτ, hτ.map_zero])
        (Finset.single_le_sum (f := fun x : Fin 3 × Fin 3 ↦ τ (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (f x.1).νUnit +
            ENNReal.ofReal q * dualStrictGen τ (f x.2).νUnit)))
          (fun _ _ ↦ bot_le) (mk_mem_offDiagPairs.mpr (by decide : (0 : Fin 3) ≠ 1)))
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', strictGenInv_top hτ,
      Set.Icc.coe_zero]
  have hν0 : (α₀ 0).νUnit = 0 ∧ (β₀ 0).νUnit = 0 :=
    ⟨Subtype.ext (by simp [α₀, c₀]), Subtype.ext (by simp [β₀, c₀])⟩
  have hγν_unit : γα.νUnit = 0 ∧ γβ.νUnit = 0 :=
    ⟨hγν_zero α₀ hν0.1 (Subtype.ext (by simp [α₀, c₀])),
      hγν_zero β₀ hν0.2 (Subtype.ext (by simp [β₀, c₀]))⟩
  have hpair_pos_β : ∀ x ∈ offDiagPairs 3, 0 < pairOtimesEtaAddNuUnit hτ p q (β₀ x.1) (β₀ x.2) := by
    rintro ⟨i, j⟩ _
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero, coe_pairOtimesEtaAddNuUnit]
    have hle_diff := Subtype.coe_le_coe.mpr (pairStrictGenInv_mono' hτ p q
      (β₀ i).μUnit_le_ηAddμUnit (β₀ j).μUnit_le_ηAddμUnit)
    have hν_nn := (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (β₀ i).νUnit +
      ENNReal.ofReal q * dualStrictGen τ (β₀ j).νUnit)).2.1
    by_cases h2 : i = 2 ∨ j = 2
    · have hν_pos : (0 : ℝ) < (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (β₀ i).νUnit +
            ENNReal.ofReal q * dualStrictGen τ (β₀ j).νUnit) : ℝ) := by
        rw [← Set.Icc.coe_zero, Subtype.coe_lt_coe, pos_iff_ne_zero]; intro heq
        have hz := (dualStrictGenInv_strictMono hτ).injective
          (heq.trans (dualStrictGenInv_zero hτ).symm)
        rw [add_eq_zero, mul_eq_zero, mul_eq_zero, dualStrictGen_eq_zero_iff hτ,
          dualStrictGen_eq_zero_iff hτ] at hz
        have hν2 : (β₀ 2).νUnit ≠ 0 := fun h ↦ by
          have := congrArg Subtype.val h; simp [β₀, cβ] at this
        rcases h2 with rfl | rfl
        · exact hν2 (hz.1.resolve_left (ENNReal.ofReal_pos.mpr hp).ne')
        · exact hν2 (hz.2.resolve_left (ENNReal.ofReal_pos.mpr hq).ne')
      linarith
    · push Not at h2
      have hi_lt : (β₀ i).μUnit < (β₀ i).ηAddμUnit :=
        Subtype.coe_lt_coe.mp (by rw [PFN.coe_μUnit, PFN.coe_ηAddμUnit]; simp [β₀, h2.1, c₀])
      have hf : ENNReal.ofReal q * τ (β₀ j).μUnit ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hτ.lt_top_of_pos (Subtype.coe_lt_coe.mp (by simp [β₀, h2.2, c₀])))).ne
      linarith [Subtype.coe_lt_coe.mpr ((strictGenInv_strictAnti hτ) (lt_of_le_of_lt
        (add_le_add_right (mul_le_mul_right (hτ.strictAnti.antitone (β₀ j).μUnit_le_ηAddμUnit) _) _)
        (ENNReal.add_lt_add_right hf (ofReal_mul_lt' hp (hτ.strictAnti hi_lt)))))]
  have hpair_le : ∀ x ∈ offDiagPairs 3,
      τ (pairOtimesEtaAddNuUnit hτ p q (α₀ x.1) (α₀ x.2)) ≤
        τ (pairOtimesEtaAddNuUnit hτ p q (β₀ x.1) (β₀ x.2)) := fun x _ ↦ hτ.strictAnti.antitone
    (Subtype.coe_le_coe.mp (by
      rw [coe_pairOtimesEtaAddNuUnit, coe_pairOtimesEtaAddNuUnit, hμ_in x.1, hμ_in x.2,
        hημ_in x.1, hημ_in x.2]
      have hm := (dualStrictGen_strictMono hτ).monotone
      linarith [Subtype.coe_le_coe.mpr ((dualStrictGenInv_strictMono hτ).monotone (add_le_add
        (mul_le_mul_right (hm (hν_in_le x.1)) (ENNReal.ofReal p))
        (mul_le_mul_right (hm (hν_in_le x.2)) (ENNReal.ofReal q))))]))
  have hpair_lt02 : τ (pairOtimesEtaAddNuUnit hτ p q (α₀ 0) (α₀ 2)) <
      τ (pairOtimesEtaAddNuUnit hτ p q (β₀ 0) (β₀ 2)) := hτ.strictAnti (Subtype.coe_lt_coe.mp (by
    rw [coe_pairOtimesEtaAddNuUnit, coe_pairOtimesEtaAddNuUnit, hμ_in 0, hμ_in 2, hημ_in 0,
      hημ_in 2, hν0.1, hν0.2, dualStrictGen_zero hτ, mul_zero, zero_add, zero_add]
    have hν2 : (β₀ 2).νUnit < (α₀ 2).νUnit :=
      Subtype.coe_lt_coe.mp (by simp [α₀, β₀, cα, cβ]; norm_num)
    linarith [Subtype.coe_lt_coe.mpr ((dualStrictGenScale_strictMono' hτ hq) hν2)]))
  have hsum_lt : (∑ x ∈ offDiagPairs 3, τ (pairOtimesEtaAddNuUnit hτ p q (α₀ x.1) (α₀ x.2))) <
      ∑ x ∈ offDiagPairs 3, τ (pairOtimesEtaAddNuUnit hτ p q (β₀ x.1) (β₀ x.2)) := by
    have hS_lt := lt_of_le_of_lt (Finset.sum_le_sum hpair_le)
      (ENNReal.sum_lt_top.mpr fun x hx ↦ hτ.lt_top_of_pos (hpair_pos_β x hx))
    have hx02 : ((0 : Fin 3), (2 : Fin 3)) ∈ offDiagPairs 3 := mk_mem_offDiagPairs.mpr (by decide)
    have hfin := (lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset (Finset.erase_subset ((0 : Fin 3), (2 : Fin 3)) _)) hS_lt).ne
    rw [← Finset.add_sum_erase (offDiagPairs 3) _ hx02,
      ← Finset.add_sum_erase (offDiagPairs 3) _ hx02]
    exact lt_of_lt_of_le (ENNReal.add_lt_add_right hfin hpair_lt02) (add_le_add_right
      (Finset.sum_le_sum fun x hx ↦ hpair_le x (Finset.mem_of_mem_erase hx)) _)
  have hγη_lt : γβ.η < γα.η := by
    have hαν0 : γα.ν = 0 := by simpa [PFN.coe_νUnit] using congrArg Subtype.val hγν_unit.1
    have hβν0 : γβ.ν = 0 := by simpa [PFN.coe_νUnit] using congrArg Subtype.val hγν_unit.2
    linarith [Subtype.coe_lt_coe.mpr ((strictGenInv_strictAnti hτ) (ofReal_mul_lt' hc hsum_lt)),
      pfibmInnerGen_η hτ p q α₀, pfibmInnerGen_η hτ p q β₀,
      pfibmInnerGen_ν hτ p q α₀, pfibmInnerGen_ν hτ p q β₀]
  have hAμ_eq : (pfibm T hT p q α₀).μ = (pfibm T hT p q β₀).μ := by
    rw [pfibm_μ_eq hT hτ hg (by decide) hp hq α₀, pfibm_μ_eq hT hτ hg (by decide) hp hq β₀, hγμ_eq]
  have hAν_eq : (pfibm T hT p q α₀).ν = 0 ∧ (pfibm T hT p q β₀).ν = 0 := by
    rw [pfibm_ν_eq hT hτ hg (by decide) hp hq α₀, pfibm_ν_eq hT hτ hg (by decide) hp hq β₀,
      hγν_unit.1, hγν_unit.2, dualStrictGen_zero hτ, mul_zero, dualStrictGenInv_zero hτ]
    exact ⟨rfl, rfl⟩
  have hBη_lt : (pfibm T hT p q β₀).η < (pfibm T hT p q α₀).η := by
    have hμ' : γα.μ = γβ.μ := by simpa [PFN.coe_μUnit] using congrArg Subtype.val hγμ_eq
    have hγημ_lt : γβ.ηAddμUnit < γα.ηAddμUnit :=
      Subtype.coe_lt_coe.mp (by rw [PFN.coe_ηAddμUnit, PFN.coe_ηAddμUnit]; linarith)
    rw [pfibm_η_eq hT hτ hg (by decide) hp hq α₀, pfibm_η_eq hT hτ hg (by decide) hp hq β₀, hγμ_eq]
    linarith [Subtype.coe_lt_coe.mpr
      ((strictGenScale_strictMono' hτ (one_div_pos.mpr (add_pos hp hq))) hγημ_lt)]
  rw [PFN.wuLT_iff]; right
  refine ⟨by simp [PFN.score_apply, hAμ_eq, hAν_eq.1, hAν_eq.2],
    Or.inr ⟨by simp [PFN.acc₁_apply, hAμ_eq, hAν_eq.1, hAν_eq.2], ?_⟩⟩
  simp only [PFN.acc₂_apply, hAμ_eq, hAν_eq.1, hAν_eq.2]; linarith

/-! ### Idempotency, non-idempotency, and boundedness -/

/-- Idempotency of `pfinwbm`: when $n \ge 2$, $p, q > 0$, $\omega$ is a positive weight vector
summing to $1$, and all inputs equal $\alpha$, we have
$\mathrm{PFINWBM}_T^{p,q}(\alpha, \dots, \alpha) = \alpha$. -/
theorem pfinwbm_idempotent (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : PFN) :
    pfinwbm T hT p q ω (fun _ ↦ α) = α := by
  rw [pfinwbm_eq_weightedOffDiagBM]
  exact weightedOffDiagBM_idempotent T hT hn hp hq
    (fun i j _ ↦ normPairWeight_pos hn hω_pos hω_sum i j)
    (sum_normPairWeight_eq_one hn hω_pos hω_sum) α

/-- Explicit counterexample showing that `pfiwbm` is not idempotent: choosing
$\alpha = \langle \frac{1}{3}, \frac{1}{3}, \frac{1}{3} \rangle$,
$\omega = (\frac{1}{3}, \frac{2}{3})^{\mathrm{T}}$, $p = q = 1$, and $T = T_{\mathrm{P}}$
gives $\mathrm{PFIWBM}_{T_{\mathrm{P}}}^{1,1}(\alpha, \alpha) \ne \alpha$. -/
theorem pfiwbm_not_idempotent :
    ∃ (α : PFN) (ω : Fin 2 → ℝ),
      α.μ = 1 / 3 ∧ α.η = 1 / 3 ∧ α.ν = 1 / 3 ∧
      ω 0 = 1 / 3 ∧ ω 1 = 2 / 3 ∧
      (∀ i, 0 < ω i) ∧ (∑ i, ω i = 1) ∧
      pfiwbm TNorm.product isStrict_product 1 1 ω (fun _ ↦ α) ≠ α := by
  let α : PFN := ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  have hω0 : ω 0 = 1 / 3 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hω1 : ω 1 = 2 / 3 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  refine ⟨α, ω, rfl, rfl, rfl, hω0, hω1, fun i ↦ by fin_cases i <;> simp [ω],
    by simp [Fin.sum_univ_two, ω]; norm_num, ?_⟩
  have hτ := isStrictGenerator_productGenerator; have hg := isAdditiveGenerator_product
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hsmul_lt : ∀ w : ℝ, 0 < w → w < 1 →
      (pfnSmul TNorm.product isStrict_product w α).μ < 1 / 3 := fun w hw hw1 ↦ by
    have hs_pos : (0 : unitInterval) < σ α.μUnit :=
      Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_zero, unitInterval.coe_symm_eq]; norm_num [α])
    have hs_lt1 : σ α.μUnit < 1 :=
      Subtype.coe_lt_coe.mp (by rw [Set.Icc.coe_one, unitInterval.coe_symm_eq]; norm_num [α])
    have hmul : ENNReal.ofReal w * dualStrictGen productGenerator α.μUnit <
        dualStrictGen productGenerator α.μUnit := by
      have hw_lt : ENNReal.ofReal w < 1 :=
        ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hw1
      have h := ENNReal.mul_lt_mul_right (hτ.pos_of_lt_one hs_lt1).ne'
        (hτ.lt_top_of_pos hs_pos).ne hw_lt
      rw [dualStrictGen_def, mul_comm]; rwa [mul_one] at h
    have hlt := Subtype.coe_lt_coe.mpr ((dualStrictGenInv_strictMono hτ) hmul)
    rw [dualStrictGenInv_apply hτ, PFN.coe_μUnit, ← pfnSmul_μ_eq isStrict_product hτ hg hw α] at hlt
    simpa [α] using hlt
  let x := pfnSmul TNorm.product isStrict_product (1 / 3) α
  let y := pfnSmul TNorm.product isStrict_product (2 / 3) α
  let P := pfnOtimes TNorm.product x y
  have hPμ_lt : P.μ < 1 / 9 := by
    rw [pfnOtimes_μ, TNorm.coe_product, PFN.coe_μUnit, PFN.coe_μUnit]
    nlinarith [hsmul_lt (1 / 3) (by norm_num) (by norm_num),
      hsmul_lt (2 / 3) (by norm_num) (by norm_num), x.μ_nonneg, y.μ_nonneg]
  intro heq; have hμeq := congrArg PFN.μ heq
  rw [pfiwbm_apply, pfnBigOplus_offDiagPairs_two, hω0, hω1, pfnPow_one, pfnPow_one,
    show pfnOtimes TNorm.product y x = P from pfnOtimes_comm TNorm.product y x,
    show pfnOplus TNorm.product P P = pfnSmul TNorm.product isStrict_product 2 P by
      simpa [pfnSmul_one, one_add_one_eq_two] using
        pfnOplus_pfnSmul_add TNorm.product isStrict_product zero_lt_one zero_lt_one P,
    show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    show (1 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 / 2 by norm_num,
    pfnSmul_pfnSmul TNorm.product isStrict_product h12 zero_lt_two,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, pfnSmul_one,
    pfnPow_μ_eq isStrict_product hτ hg h12] at hμeq
  let u13 : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  have hτ_lt := hτ.strictAnti (Subtype.coe_lt_coe.mp (by
    rw [PFN.coe_μUnit, TNorm.coe_product]; norm_num [u13]; exact hPμ_lt) :
    P.μUnit < TNorm.product u13 u13)
  rw [(TNorm.isAdditiveGenerator_iff.mp hg).2.2.2.2, ← strictGenInv_eq_unitPseudoInverse hτ,
    apply_strictGenInv hτ, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at hτ_lt
  have hhalf_lt := ofReal_mul_lt' h12 hτ_lt
  rw [← mul_assoc, ← ENNReal.ofReal_mul h12.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.ofReal_one, one_mul] at hhalf_lt
  have hfin := Subtype.coe_lt_coe.mpr ((strictGenInv_strictAnti hτ) hhalf_lt)
  rw [strictGenInv_apply_gen hτ] at hfin
  linarith [show (u13 : ℝ) = 1 / 3 from rfl, show α.μ = 1 / 3 from rfl]

/-- Unconditional boundedness of `pfinwbm` in the Wu linear order between `pfnLowerBound` and
`pfnUpperBound` for $n \ge 2$, $p, q > 0$, and positive weights summing to $1$. -/
theorem pfinwbm_bounded (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {ω : Fin n → ℝ} (hω_pos : ∀ i, 0 < ω i)
    (hω_sum : ∑ i, ω i = 1) (α : Fin n → PFN) :
    (pfnLowerBound (Nat.zero_lt_of_lt hn) α).wuLE (pfinwbm T hT p q ω α) ∧
    (pfinwbm T hT p q ω α).wuLE (pfnUpperBound (Nat.zero_lt_of_lt hn) α) := by
  rw [pfinwbm_eq_weightedOffDiagBM]
  exact weightedOffDiagBM_bounded T hT hn hp hq
    (fun i j _ ↦ normPairWeight_pos hn hω_pos hω_sum i j)
    (sum_normPairWeight_eq_one hn hω_pos hω_sum) α

end Papers.arxiv_2301_01192

end
