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

public import Papers.arxiv_2301_01192.WeightedEngine

import Mathlib.Tactic.FinCases

/-!
# Picture Fuzzy Interactional Bonferroni Mean (PFIBM) Operator

This module develops the picture fuzzy interactional Bonferroni mean (PFIBM) operator induced by a
strict triangular norm, establishing its closed-form additive-generator representation,
intuitionistic fuzzy specialization, sharp repaired monotonicity with an explicit counterexample to
unguarded monotonicity, idempotency, boundedness, and permutation/parameter symmetry. All results
are proved under standard Lean axioms.

## Main declarations

- `pfibm`, `pfibm_def`, `pfibm_apply`, `pfibm_eq_weightedOffDiagBM`: the PFIBM operator and its
  identification with uniform-weight `weightedOffDiagBM`.
- `pfibmInner`, `pfibmInnerGen`, `pfibmInner_eq_pfibmInnerGen`, `pfibm_μ_eq`, `pfibm_η_eq`,
  `pfibm_ν_eq`, `pfibm_η_add_μ_eq`, `pfibm_formula`: intermediate aggregated PFN, closure, and
  additive-generator formula.
- `pfibm_eta_zero`, `pfibm_formula_of_eta_zero`, `pfibm_intuitionistic_properties`: reduction of
  PFIBM to intuitionistic fuzzy numbers when all neutral degrees vanish.
- `pfibm_μ_mono`, `pfibm_ν_anti`, `pfibm_mono`, `pfibm_mono_of_nu_pos`, `pfibm_mono_fin_two`,
  `pfibm_mono_of_eta_zero`, `pfibm_mono_counterexample_strict`, `pfibm_mono_counterexample`:
  sharp repaired monotonicity, sufficient regimes (`ν > 0`, `n = 2`, `η = 0`), and explicit
  counterexample at `n = 3`.
- `pfibm_idempotent`, `pfibm_bounded`, `pfibm_comm`, `pfibm_symm_pq`: idempotency, boundedness,
  permutation commutativity, and parameter symmetry.

## Source correspondence

From `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`):

- Section 4:
  - Definition 4.1 (`\label{PFIBM-Def}`, L500–510): `pfibm`.
  - Theorem 4.1 (`\label{PFIBM-Formula-Thm}`, eq. (11), L512–542): `pfibmInnerGen`,
    `pfibm_formula`, `pfibm_μ_eq`, `pfibm_η_eq`, `pfibm_ν_eq`.
  - Remark 2 (`\label{eq-T-formula}`, L637–651): `pfibm_eta_zero`, `pfibm_formula_of_eta_zero`.
  - Theorem 4.2 (`\label{PFIBM-Monotonicity-Thm}`, L918–1109): `pfibm_mono`,
    `pfibm_mono_of_nu_pos`, `pfibm_mono_fin_two`, `pfibm_mono_of_eta_zero`,
    `pfibm_mono_counterexample`.
  - Theorem 4.3 (`\label{PFIBM-Idempotency-Thm}`, L1111–1134): `pfibm_idempotent`.
  - Theorem 4.4 (`\label{PFIBM-Boundedness-Thm}`, L1137–1208): `pfibm_bounded`.
  - Theorem 4.5 (`\label{PFIBM-Commutativity-Thm}`, L1210–1221): `pfibm_comm`, `pfibm_symm_pq`.
  - Remark 3 (L1223–1228): `pfibm_intuitionistic_properties`.

## Formalization Notes

- Definition 4.1 and Theorems 4.1–4.4 leave $n \ge 2$ implicit to avoid
  division by zero in $\frac{1}{n(n-1)}$; Definition 4.1 also uses scalar multiplication and power
  operations defined for strict t-norms (`T.IsStrict`).
- Theorem 4.2 as literally stated fails for $n \ge 3$ when at
  least two inputs have $\nu_{\alpha_i} = 0$ and a third input strictly decreases $\nu$
  (`pfibm_mono_counterexample`). The sharp repair (`pfibm_mono`) adds the boundary condition
  $(\exists i \ne j, \nu_{\alpha_i} = \nu_{\alpha_j} = 0) \to \forall k, \nu_{\alpha_k} =
  \nu_{\beta_k}$, which holds automatically when $\forall i, \nu_{\alpha_i} > 0$, when $n = 2$, or
  when $\forall i, \eta_{\alpha_i} = \eta_{\beta_i} = 0$.
-/

public section

namespace Papers.arxiv_2301_01192

open PictureFuzzy TNorm
open scoped unitInterval ENNReal

/-! ### Private local arithmetic and generator helpers -/

private lemma denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  nlinarith

private lemma inv_denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
  one_div_pos.mpr (denom_pos hn)

private lemma νUnit_le_iff' {α β : PFN} : α.νUnit ≤ β.νUnit ↔ α.ν ≤ β.ν := by
  rw [← Subtype.coe_le_coe, PFN.coe_νUnit, PFN.coe_νUnit]

private lemma νUnit_lt_iff' {α β : PFN} : α.νUnit < β.νUnit ↔ α.ν < β.ν := by
  rw [← Subtype.coe_lt_coe, PFN.coe_νUnit, PFN.coe_νUnit]

private lemma ηAddμUnit_lt_iff' {α β : PFN} :
    α.ηAddμUnit < β.ηAddμUnit ↔ α.η + α.μ < β.η + β.μ := by
  rw [← Subtype.coe_lt_coe, PFN.coe_ηAddμUnit, PFN.coe_ηAddμUnit]

private lemma μUnit_lt_ηAddμUnit_iff' {α : PFN} : α.μUnit < α.ηAddμUnit ↔ α.μ < α.η + α.μ := by
  rw [← Subtype.coe_lt_coe, PFN.coe_μUnit, PFN.coe_ηAddμUnit]

private lemma μUnit_pos_iff' {α : PFN} : (0 : unitInterval) < α.μUnit ↔ 0 < α.μ := by
  rw [← Subtype.coe_lt_coe, PFN.coe_μUnit, Set.Icc.coe_zero]

private lemma νUnit_eq_zero_iff' {α : PFN} : α.νUnit = 0 ↔ α.ν = 0 := by
  rw [Subtype.ext_iff, PFN.coe_νUnit, Set.Icc.coe_zero]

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

private lemma pairDualStrictGenInv_mono' {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) {x₁ y₁ x₂ y₂ : unitInterval} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x₁ +
        ENNReal.ofReal q * dualStrictGen τ x₂) ≤
      dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ y₁ +
        ENNReal.ofReal q * dualStrictGen τ y₂) :=
  (dualStrictGenInv_strictMono hτ).monotone (add_le_add
    (mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone h₁) _)
    (mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone h₂) _))

private lemma sum_lt_sum_of_single_lt' {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℝ≥0∞} (hle : ∀ i ∈ s, f i ≤ g i) {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : f i₀ < g i₀)
    (hfin : ∑ i ∈ s.erase i₀, f i ≠ ⊤) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  rw [← Finset.add_sum_erase s f hi₀, ← Finset.add_sum_erase s g hi₀]
  have hrest : ∑ i ∈ s.erase i₀, f i ≤ ∑ i ∈ s.erase i₀, g i :=
    Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)
  exact lt_of_lt_of_le (ENNReal.add_lt_add_right hfin hlt) (add_le_add_right hrest (g i₀))

/-! ### Picture fuzzy interactional Bonferroni mean (PFIBM) operator -/

/-- The picture fuzzy interactional Bonferroni mean (PFIBM) operator
$\mathrm{PFIBM}_T^{p,q}(\alpha_1, \dots, \alpha_n) =
\bigl[\frac{1}{n(n-1)} \bigoplus_{i \ne j} (\alpha_i^p \otimes_T \alpha_j^q)\bigr]^{1/(p+q)}$. -/
noncomputable def pfibm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (α : Fin n → PFN) : PFN :=
  pfnPow T hT (1 / (p + q))
    (pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
      (pfnBigOplus T (offDiagPairs n)
        (fun x ↦ pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))))

/-- Definitional unfolding of `pfibm`. -/
lemma pfibm_def (T : TNorm) (hT : T.IsStrict) {n : ℕ} :
    pfibm (n := n) T hT = fun p q α ↦
      pfnPow T hT (1 / (p + q))
        (pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
          (pfnBigOplus T (offDiagPairs n)
            (fun x ↦ pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))) := by
  rfl

/-- Evaluation formula for `pfibm`. -/
lemma pfibm_apply (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ) (α : Fin n → PFN) :
    pfibm T hT p q α =
      pfnPow T hT (1 / (p + q))
        (pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
          (pfnBigOplus T (offDiagPairs n)
            (fun x ↦ pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))) := by
  rfl

/-- For $n \ge 2$, `pfibm` coincides with `weightedOffDiagBM` with uniform off-diagonal weights
$\frac{1}{n(n-1)}$. -/
theorem pfibm_eq_weightedOffDiagBM (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    (p q : ℝ) (α : Fin n → PFN) :
    pfibm T hT p q α =
      weightedOffDiagBM T hT p q (fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1))) α := by
  rw [pfibm_apply, weightedOffDiagBM_apply, pfnSmul_pfnBigOplus T hT (inv_denom_pos hn)]

/-- The intermediate scaled off-diagonal sum
$\gamma = \frac{1}{n(n-1)} \bigoplus_{i \ne j} (\alpha_i^p \otimes_T \alpha_j^q)$ inside `pfibm`. -/
noncomputable def pfibmInner (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (α : Fin n → PFN) : PFN :=
  pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
    (pfnBigOplus T (offDiagPairs n)
      (fun x ↦ pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))

/-- Definitional unfolding of `pfibmInner`. -/
lemma pfibmInner_def (T : TNorm) (hT : T.IsStrict) {n : ℕ} :
    pfibmInner (n := n) T hT = fun p q α ↦
      pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
        (pfnBigOplus T (offDiagPairs n)
          (fun x ↦ pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))) := by
  rfl

/-- Evaluation formula for `pfibmInner`. -/
@[simp] lemma pfibmInner_apply (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (α : Fin n → PFN) :
    pfibmInner T hT p q α =
      pfnSmul T hT (1 / ((n : ℝ) * ((n : ℝ) - 1)))
        (pfnBigOplus T (offDiagPairs n)
          (fun x ↦ pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))) := by
  rfl

/-- Factorization of `pfibm` as the $\frac{1}{p+q}$-power of `pfibmInner`. -/
lemma pfibm_eq_pfnPow_pfibmInner (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (α : Fin n → PFN) :
    pfibm T hT p q α = pfnPow T hT (1 / (p + q)) (pfibmInner T hT p q α) := by
  rfl

private lemma pfibmInnerGen_bounds {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (α : Fin n → PFN) :
    let c := ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1)))
    let Sμ := ∑ x ∈ offDiagPairs n, dualStrictGen τ (strictGenInv hτ
      (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))
    let Sην := ∑ x ∈ offDiagPairs n, τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))
    let Sν := ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
      (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))
    0 ≤ (strictGenInv hτ (c * Sην) : ℝ) - (strictGenInv hτ (c * Sν) : ℝ) ∧
    (dualStrictGenInv hτ (c * Sμ) : ℝ) +
      ((strictGenInv hτ (c * Sην) : ℝ) - (strictGenInv hτ (c * Sν) : ℝ)) +
      (strictGenInv hτ (c * Sν) : ℝ) ≤ 1 := by
  intro c Sμ Sην Sν
  have hSην_le_Sν : Sην ≤ Sν := by
    refine Finset.sum_le_sum fun x _ ↦ hτ.strictAnti.antitone ?_
    rw [← Subtype.coe_le_coe, coe_pairOtimesEtaAddNuUnit]
    have hinv : (strictGenInv hτ (ENNReal.ofReal p * τ (α x.1).μUnit +
          ENNReal.ofReal q * τ (α x.2).μUnit) : ℝ) ≤
        (strictGenInv hτ (ENNReal.ofReal p * τ (α x.1).ηAddμUnit +
          ENNReal.ofReal q * τ (α x.2).ηAddμUnit) : ℝ) :=
      pairStrictGenInv_mono' hτ p q (α x.1).μUnit_le_ηAddμUnit (α x.2).μUnit_le_ηAddμUnit
    linarith
  have hSμ_le_Sην : Sμ ≤ Sην := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [dualStrictGen_def]
    refine hτ.strictAnti.antitone ?_
    rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq, coe_pairOtimesEtaAddNuUnit]
    have hle : ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit ≤
        ENNReal.ofReal p * τ (α x.1).ηAddμUnit + ENNReal.ofReal q * τ (α x.2).ηAddμUnit := by
      rw [dualStrictGen_def, dualStrictGen_def]
      exact add_le_add
        (mul_le_mul_right (hτ.strictAnti.antitone (α x.1).ηAddμUnit_le_symm_νUnit) _)
        (mul_le_mul_right (hτ.strictAnti.antitone (α x.2).ηAddμUnit_le_symm_νUnit) _)
    have hinv : (strictGenInv hτ (ENNReal.ofReal p * τ (α x.1).ηAddμUnit +
          ENNReal.ofReal q * τ (α x.2).ηAddμUnit) : ℝ) ≤
        1 - (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit) : ℝ) := by
      rw [dualStrictGenInv_def, unitInterval.coe_symm_eq, sub_sub_cancel]
      exact (strictGenInv_strictAnti hτ).antitone hle
    linarith
  have h1 : (strictGenInv hτ (c * Sν) : ℝ) ≤ (strictGenInv hτ (c * Sην) : ℝ) :=
    (strictGenInv_strictAnti hτ).antitone (mul_le_mul_right hSην_le_Sν c)
  have h2 : (strictGenInv hτ (c * Sην) : ℝ) ≤ 1 - (dualStrictGenInv hτ (c * Sμ) : ℝ) := by
    rw [dualStrictGenInv_def, unitInterval.coe_symm_eq, sub_sub_cancel]
    exact (strictGenInv_strictAnti hτ).antitone (mul_le_mul_right hSμ_le_Sην c)
  exact ⟨by linarith, by linarith⟩

/-- Explicit additive-generator form $\langle \mu, \eta, \nu \rangle$ of the intermediate PFN
$\gamma = \frac{1}{n(n-1)} \bigoplus_{i \ne j} (\alpha_i^p \otimes_T \alpha_j^q)$ for any strict
generator $\tau$. -/
noncomputable def pfibmInnerGen {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (α : Fin n → PFN) : PFN where
  μ := (dualStrictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ x ∈ offDiagPairs n, dualStrictGen τ (strictGenInv hτ
      (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))) : ℝ)
  η := (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ∑ x ∈ offDiagPairs n, τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) : ℝ) -
    (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
        (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ)
  ν := (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
      (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ)
  μ_nonneg := (dualStrictGenInv hτ _).2.1
  η_nonneg := (pfibmInnerGen_bounds hτ p q α).1
  ν_nonneg := (strictGenInv hτ _).2.1
  sum_le_one := (pfibmInnerGen_bounds hτ p q α).2

/-- Positive membership degree of `pfibmInnerGen`. -/
@[simp] lemma pfibmInnerGen_μ {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (α : Fin n → PFN) :
    (pfibmInnerGen hτ p q α).μ =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, dualStrictGen τ (strictGenInv hτ
          (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))) : ℝ) := by
  rfl

/-- Neutral membership degree of `pfibmInnerGen`. -/
@[simp] lemma pfibmInnerGen_η {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (α : Fin n → PFN) :
    (pfibmInnerGen hτ p q α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ x ∈ offDiagPairs n, τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
            (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
              ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ) := by
  rfl

/-- Negative membership degree of `pfibmInnerGen`. -/
@[simp] lemma pfibmInnerGen_ν {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (p q : ℝ) (α : Fin n → PFN) :
    (pfibmInnerGen hτ p q α).ν =
      (strictGenInv hτ (ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, τ (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
            ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ) := by
  rfl

/-- Identification of `pfibmInner` with `pfibmInnerGen` for any strict additive generator $\tau$
when $n \ge 2$ and $p, q > 0$. -/
theorem pfibmInner_eq_pfibmInnerGen {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    pfibmInner T hT p q α = pfibmInnerGen hτ p q α := by
  have hw : ∀ i j : Fin n, i ≠ j → 0 < (1 / ((n : ℝ) * ((n : ℝ) - 1))) :=
    fun _ _ _ ↦ inv_denom_pos hn
  have heq : pfibmInner T hT p q α =
      weightedOffDiagSum T hT p q (fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1))) α := by
    rw [pfibmInner_apply, weightedOffDiagSum_apply, pfnSmul_pfnBigOplus T hT (inv_denom_pos hn)]
  obtain ⟨hμ, hν, hην⟩ := weightedOffDiagSum_generator_formula hT hτ hg hp hq hw α
  rw [heq]
  ext
  · rw [← PFN.coe_μUnit, hμ, pfibmInnerGen_μ, Finset.mul_sum]
  · have hν' : (weightedOffDiagSum T hT p q (fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1))) α).ν =
        (pfibmInnerGen hτ p q α).ν := by
      rw [← PFN.coe_νUnit, hν, pfibmInnerGen_ν, Finset.mul_sum]
    have hην' : (weightedOffDiagSum T hT p q (fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1))) α).η +
        (weightedOffDiagSum T hT p q (fun _ _ ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1))) α).ν =
        (pfibmInnerGen hτ p q α).η + (pfibmInnerGen hτ p q α).ν := by
      rw [← PFN.coe_ηAddνUnit, hην, pfibmInnerGen_η, pfibmInnerGen_ν, sub_add_cancel,
        Finset.mul_sum]
    linarith
  · rw [← PFN.coe_νUnit, hν, pfibmInnerGen_ν, Finset.mul_sum]

/-- Positive membership degree of `pfibm` via any strict additive generator $\tau$. -/
theorem pfibm_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    (pfibm T hT p q α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfibmInnerGen hτ p q α).μUnit) : ℝ) := by
  rw [pfibm_eq_pfnPow_pfibmInner, pfibmInner_eq_pfibmInnerGen hT hτ hg hn hp hq,
    pfnPow_μ_eq hT hτ hg (one_div_pos.mpr (add_pos hp hq))]

/-- Neutral membership degree of `pfibm` via any strict additive generator $\tau$. -/
theorem pfibm_η_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    (pfibm T hT p q α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfibmInnerGen hτ p q α).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfibmInnerGen hτ p q α).μUnit) : ℝ) := by
  rw [pfibm_eq_pfnPow_pfibmInner, pfibmInner_eq_pfibmInnerGen hT hτ hg hn hp hq,
    pfnPow_η_eq hT hτ hg (one_div_pos.mpr (add_pos hp hq))]

/-- Negative membership degree of `pfibm` via any strict additive generator $\tau$. -/
theorem pfibm_ν_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    (pfibm T hT p q α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfibmInnerGen hτ p q α).νUnit) : ℝ) := by
  rw [pfibm_eq_pfnPow_pfibmInner, pfibmInner_eq_pfibmInnerGen hT hτ hg hn hp hq,
    pfnPow_ν_eq hT hτ hg (one_div_pos.mpr (add_pos hp hq))]

/-- Sum of neutral and positive membership degrees of `pfibm` via any strict additive generator. -/
theorem pfibm_η_add_μ_eq {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    (pfibm T hT p q α).η + (pfibm T hT p q α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfibmInnerGen hτ p q α).ηAddμUnit) : ℝ) := by
  rw [pfibm_η_eq hT hτ hg hn hp hq, pfibm_μ_eq hT hτ hg hn hp hq, sub_add_cancel]

/-- Closure and closed-form additive-generator representation of `pfibm`: for $n \ge 2$, $p, q > 0$,
and any strict additive generator $\tau$ of $T$, `pfibm T hT p q α` satisfies the PFN bounds and
has coordinates given by $\tau$, $\tau^{-1}$, $\zeta$, and $\zeta^{-1}$ applied to
$\gamma = \mathrm{pfibmInnerGen}\ \tau\ p\ q\ \alpha$. -/
theorem pfibm_formula {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    0 ≤ (pfibm T hT p q α).μ ∧
    0 ≤ (pfibm T hT p q α).η ∧
    0 ≤ (pfibm T hT p q α).ν ∧
    (pfibm T hT p q α).μ + (pfibm T hT p q α).η + (pfibm T hT p q α).ν ≤ 1 ∧
    (pfibm T hT p q α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfibmInnerGen hτ p q α).μUnit) : ℝ) ∧
    (pfibm T hT p q α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfibmInnerGen hτ p q α).ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
          τ (pfibmInnerGen hτ p q α).μUnit) : ℝ) ∧
    (pfibm T hT p q α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfibmInnerGen hτ p q α).νUnit) : ℝ) :=
  ⟨(pfibm T hT p q α).μ_nonneg, (pfibm T hT p q α).η_nonneg, (pfibm T hT p q α).ν_nonneg,
    (pfibm T hT p q α).sum_le_one, pfibm_μ_eq hT hτ hg hn hp hq α,
    pfibm_η_eq hT hτ hg hn hp hq α, pfibm_ν_eq hT hτ hg hn hp hq α⟩

/-! ### Intuitionistic fuzzy reduction (`η = 0`) -/

/-- When every input PFN has vanishing neutral degree ($\eta_{\alpha_i} = 0$), `pfibm` also has
vanishing neutral degree. -/
theorem pfibm_eta_zero (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN} (hη : ∀ i, (α i).η = 0) :
    (pfibm T hT p q α).η = 0 := by
  rw [pfibm_eq_weightedOffDiagBM T hT hn]
  exact weightedOffDiagBM_η_zero T hT hp hq (fun _ _ _ ↦ inv_denom_pos hn) hη

/-- Closed-form intuitionistic fuzzy reduction of `pfibm` when $\eta_{\alpha_i} = 0$ for all $i$. -/
theorem pfibm_formula_of_eta_zero {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN} (hη : ∀ i, (α i).η = 0) :
    (pfibm T hT p q α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        τ (pfibmInnerGen hτ p q α).μUnit) : ℝ) ∧
    (pfibm T hT p q α).η = 0 ∧
    (pfibm T hT p q α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) *
        dualStrictGen τ (pfibmInnerGen hτ p q α).νUnit) : ℝ) :=
  ⟨pfibm_μ_eq hT hτ hg hn hp hq α, pfibm_eta_zero T hT hn hp hq hη,
    pfibm_ν_eq hT hτ hg hn hp hq α⟩

/-! ### Monotonicity and explicit counterexample -/

/-- Unconditional monotonicity of the positive membership coordinate of `pfibm`. -/
theorem pfibm_μ_mono (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α β : Fin n → PFN} (hμ : ∀ i, (α i).μ ≤ (β i).μ) :
    (pfibm T hT p q α).μ ≤ (pfibm T hT p q β).μ := by
  rw [pfibm_eq_weightedOffDiagBM T hT hn, pfibm_eq_weightedOffDiagBM T hT hn]
  exact weightedOffDiagBM_μ_mono T hT hp hq (fun _ _ _ ↦ inv_denom_pos hn) hμ

/-- Unconditional antitonicity of the negative membership coordinate of `pfibm`. -/
theorem pfibm_ν_anti (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α β : Fin n → PFN} (hν : ∀ i, (β i).ν ≤ (α i).ν) :
    (pfibm T hT p q β).ν ≤ (pfibm T hT p q α).ν := by
  rw [pfibm_eq_weightedOffDiagBM T hT hn, pfibm_eq_weightedOffDiagBM T hT hn]
  exact weightedOffDiagBM_ν_anti T hT hp hq (fun _ _ _ ↦ inv_denom_pos hn) hν

/-- Sharp repaired monotonicity theorem for `pfibm` in the Wu linear order under componentwise
dominance and the minimal $\nu = 0$ boundary condition. -/
theorem pfibm_mono (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α β : Fin n → PFN}
    (hcomp : ∀ i, (α i).compLE (β i))
    (hν : (∃ i j, i ≠ j ∧ (α i).ν = 0 ∧ (α j).ν = 0) → ∀ k, (α k).ν = (β k).ν) :
    (pfibm T hT p q α).wuLE (pfibm T hT p q β) := by
  rw [pfibm_eq_weightedOffDiagBM T hT hn, pfibm_eq_weightedOffDiagBM T hT hn]
  exact weightedOffDiagBM_mono T hT hp hq (fun _ _ _ ↦ inv_denom_pos hn) hcomp hν

/-- Monotonicity of `pfibm` holds without extra boundary conditions whenever all lower negative
degrees are strictly positive ($\nu_{\alpha_i} > 0$). -/
theorem pfibm_mono_of_nu_pos (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α β : Fin n → PFN}
    (hcomp : ∀ i, (α i).compLE (β i)) (hν_pos : ∀ i, 0 < (α i).ν) :
    (pfibm T hT p q α).wuLE (pfibm T hT p q β) :=
  pfibm_mono T hT hn hp hq hcomp fun ⟨i, _, _, hi0, _⟩ ↦ absurd hi0 (hν_pos i).ne'

/-- Unconditional monotonicity of `pfibm` for $n = 2$ inputs. -/
theorem pfibm_mono_fin_two (T : TNorm) (hT : T.IsStrict) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {α β : Fin 2 → PFN} (hcomp : ∀ i, (α i).compLE (β i)) :
    (pfibm T hT p q α).wuLE (pfibm T hT p q β) := by
  refine pfibm_mono T hT le_rfl hp hq hcomp ?_
  rintro ⟨i, j, hij, hi0, hj0⟩ k
  have hk0 : (α k).ν = 0 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  linarith [hk0 ▸ (PFN.compLE_iff.mp (hcomp k)).2.2, (β k).ν_nonneg]

/-- Unconditional monotonicity of `pfibm` on intuitionistic fuzzy inputs
($\eta_{\alpha_i} = \eta_{\beta_i} = 0$). -/
theorem pfibm_mono_of_eta_zero (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α β : Fin n → PFN}
    (hηα : ∀ i, (α i).η = 0) (hηβ : ∀ i, (β i).η = 0) (hcomp : ∀ i, (α i).compLE (β i)) :
    (pfibm T hT p q α).wuLE (pfibm T hT p q β) := by
  rw [pfibm_eq_weightedOffDiagBM T hT hn, pfibm_eq_weightedOffDiagBM T hT hn]
  exact weightedOffDiagBM_mono_of_eta_zero T hT hp hq (fun _ _ _ ↦ inv_denom_pos hn) hηα hηβ hcomp

private noncomputable def cexPFN₀ : PFN where
  μ := 1 / 4; η := 1 / 4; ν := 0
  μ_nonneg := by norm_num
  η_nonneg := by norm_num
  ν_nonneg := by norm_num
  sum_le_one := by norm_num

private noncomputable def cexPFNα : PFN where
  μ := 1 / 4; η := 1 / 4; ν := 1 / 2
  μ_nonneg := by norm_num
  η_nonneg := by norm_num
  ν_nonneg := by norm_num
  sum_le_one := by norm_num

private noncomputable def cexPFNβ : PFN where
  μ := 1 / 4; η := 1 / 4; ν := 1 / 4
  μ_nonneg := by norm_num
  η_nonneg := by norm_num
  ν_nonneg := by norm_num
  sum_le_one := by norm_num

/-- Explicit counterexample showing that unguarded componentwise monotonicity of `pfibm` fails at
$n = 3$ for every strict triangular norm $T$ and every $p, q > 0$: taking
$\alpha = (\langle \tfrac14, \tfrac14, 0 \rangle, \langle \tfrac14, \tfrac14, 0 \rangle,
\langle \tfrac14, \tfrac14, \tfrac12 \rangle)$ and
$\beta = (\langle \tfrac14, \tfrac14, 0 \rangle, \langle \tfrac14, \tfrac14, 0 \rangle,
\langle \tfrac14, \tfrac14, \tfrac14 \rangle)$ gives $\alpha_i \le_{\mathrm{comp}} \beta_i$ for all
$i$, yet $\mathrm{PFIBM}_T^{p,q}(\beta) \prec_{\mathrm{W}} \mathrm{PFIBM}_T^{p,q}(\alpha)$. -/
theorem pfibm_mono_counterexample_strict (T : TNorm) (hT : T.IsStrict) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ α β : Fin 3 → PFN,
      (∀ i, (α i).compLE (β i)) ∧
      (pfibm T hT p q β).wuLT (pfibm T hT p q α) ∧
      ¬ (pfibm T hT p q α).wuLE (pfibm T hT p q β) := by
  let α : Fin 3 → PFN := fun i ↦ if i = 2 then cexPFNα else cexPFN₀
  let β : Fin 3 → PFN := fun i ↦ if i = 2 then cexPFNβ else cexPFN₀
  refine ⟨α, β, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [α, β, PFN.compLE_iff, cexPFN₀, cexPFNα, cexPFNβ]
    norm_num
  suffices hlt : (pfibm T hT p q β).wuLT (pfibm T hT p q α) from
    ⟨hlt, PFN.not_wuLE_iff_wuLT.mpr hlt⟩
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hn3 : 2 ≤ 3 := by decide
  have hc : 0 < (1 : ℝ) / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1)) := inv_denom_pos hn3
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  have hμ_in : ∀ i : Fin 3, (α i).μUnit = (β i).μUnit := fun i ↦ by
    apply Subtype.ext; fin_cases i <;> simp [α, β, cexPFN₀, cexPFNα, cexPFNβ]
  have hημ_in : ∀ i : Fin 3, (α i).ηAddμUnit = (β i).ηAddμUnit := fun i ↦ by
    apply Subtype.ext; fin_cases i <;> simp [α, β, cexPFN₀, cexPFNα, cexPFNβ]
  have hν_in_le : ∀ i : Fin 3, (β i).νUnit ≤ (α i).νUnit := fun i ↦ by
    rw [νUnit_le_iff']
    fin_cases i <;> simp [α, β, cexPFN₀, cexPFNα, cexPFNβ]
    norm_num
  let γα := pfibmInnerGen hτ p q α
  let γβ := pfibmInnerGen hτ p q β
  have hγμ_eq : γα.μUnit = γβ.μUnit := by
    apply Subtype.ext; simp only [PFN.coe_μUnit, γα, γβ, pfibmInnerGen_μ, hμ_in]
  have hx01 : ((0 : Fin 3), (1 : Fin 3)) ∈ offDiagPairs 3 := mk_mem_offDiagPairs.mpr (by decide)
  have hν0_α : (α 0).νUnit = 0 ∧ (α 1).νUnit = 0 :=
    ⟨νUnit_eq_zero_iff'.mpr (by simp [α, cexPFN₀]), νUnit_eq_zero_iff'.mpr (by simp [α, cexPFN₀])⟩
  have hν0_β : (β 0).νUnit = 0 ∧ (β 1).νUnit = 0 :=
    ⟨νUnit_eq_zero_iff'.mpr (by simp [β, cexPFN₀]), νUnit_eq_zero_iff'.mpr (by simp [β, cexPFN₀])⟩
  have hSν_top : ∀ f : Fin 3 → PFN, (f 0).νUnit = 0 → (f 1).νUnit = 0 →
      (∑ x ∈ offDiagPairs 3, τ (dualStrictGenInv hτ
        (ENNReal.ofReal p * dualStrictGen τ (f x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (f x.2).νUnit))) = ⊤ := by
    intro f hf0 hf1
    let g : Fin 3 × Fin 3 → ℝ≥0∞ := fun x ↦ τ (dualStrictGenInv hτ
      (ENNReal.ofReal p * dualStrictGen τ (f x.1).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (f x.2).νUnit))
    rw [← top_le_iff]
    calc (⊤ : ℝ≥0∞) = g (0, 1) := by
            simp only [g, hf0, hf1, dualStrictGen_zero hτ, mul_zero, add_zero,
              dualStrictGenInv_zero hτ, hτ.map_zero]
      _ ≤ ∑ x ∈ offDiagPairs 3, g x := Finset.single_le_sum (fun _ _ ↦ bot_le) hx01
  have hc0 : ENNReal.ofReal (1 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc).ne'
  have hγν_α0 : γα.ν = 0 := by
    change (pfibmInnerGen hτ p q α).ν = 0
    rw [pfibmInnerGen_ν, hSν_top α hν0_α.1 hν0_α.2, ENNReal.mul_top hc0, strictGenInv_top hτ,
      Set.Icc.coe_zero]
  have hγν_β0 : γβ.ν = 0 := by
    change (pfibmInnerGen hτ p q β).ν = 0
    rw [pfibmInnerGen_ν, hSν_top β hν0_β.1 hν0_β.2, ENNReal.mul_top hc0, strictGenInv_top hτ,
      Set.Icc.coe_zero]
  have hγν_unit : γα.νUnit = 0 ∧ γβ.νUnit = 0 :=
    ⟨νUnit_eq_zero_iff'.mpr hγν_α0, νUnit_eq_zero_iff'.mpr hγν_β0⟩
  have hpair_pos_β : ∀ x ∈ offDiagPairs 3, 0 < pairOtimesEtaAddNuUnit hτ p q (β x.1) (β x.2) := by
    rintro ⟨i, j⟩ _
    rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero, coe_pairOtimesEtaAddNuUnit]
    have hμ_pos2 : (0 : unitInterval) < (β j).μUnit := by
      rw [μUnit_pos_iff']; fin_cases j <;> simp [β, cexPFN₀, cexPFNβ]
    have hlt1 : (β i).μUnit < (β i).ηAddμUnit := by
      rw [μUnit_lt_ηAddμUnit_iff']; fin_cases i <;> simp [β, cexPFN₀, cexPFNβ]
    have hlt2 : (β j).μUnit < (β j).ηAddμUnit := by
      rw [μUnit_lt_ηAddμUnit_iff']; fin_cases j <;> simp [β, cexPFN₀, cexPFNβ]
    have hfin2 : ENNReal.ofReal q * τ (β j).μUnit ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hτ.lt_top_of_pos hμ_pos2)).ne
    have h1_lt := ofReal_mul_lt' hp (hτ.strictAnti hlt1)
    have h2_le : ENNReal.ofReal q * τ (β j).ηAddμUnit ≤ ENNReal.ofReal q * τ (β j).μUnit :=
      mul_le_mul_right (hτ.strictAnti.antitone hlt2.le) _
    have hsum_lt := lt_of_le_of_lt (add_le_add_right h2_le _) (ENNReal.add_lt_add_right hfin2 h1_lt)
    have hinv_lt : (strictGenInv hτ (ENNReal.ofReal p * τ (β i).μUnit +
          ENNReal.ofReal q * τ (β j).μUnit) : ℝ) <
        (strictGenInv hτ (ENNReal.ofReal p * τ (β i).ηAddμUnit +
          ENNReal.ofReal q * τ (β j).ηAddμUnit) : ℝ) :=
      (strictGenInv_strictAnti hτ) hsum_lt
    have hν_nn := (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (β i).νUnit +
      ENNReal.ofReal q * dualStrictGen τ (β j).νUnit)).2.1
    linarith
  have hSην_β_lt_top :
      (∑ x ∈ offDiagPairs 3, τ (pairOtimesEtaAddNuUnit hτ p q (β x.1) (β x.2))) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun x hx ↦ hτ.lt_top_of_pos (hpair_pos_β x hx)
  have hpair_le : ∀ x ∈ offDiagPairs 3,
      τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2)) ≤
        τ (pairOtimesEtaAddNuUnit hτ p q (β x.1) (β x.2)) := by
    intro x _
    refine hτ.strictAnti.antitone ?_
    rw [← Subtype.coe_le_coe, coe_pairOtimesEtaAddNuUnit, coe_pairOtimesEtaAddNuUnit,
      hμ_in x.1, hμ_in x.2, hημ_in x.1, hημ_in x.2]
    have hν_pair : (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (β x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (β x.2).νUnit) : ℝ) ≤
        (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit) : ℝ) :=
      pairDualStrictGenInv_mono' hτ p q (hν_in_le x.1) (hν_in_le x.2)
    linarith
  have hSην_α_lt_top :
      (∑ x ∈ offDiagPairs 3, τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) < ⊤ :=
    lt_of_le_of_lt (Finset.sum_le_sum hpair_le) hSην_β_lt_top
  have hx02 : ((0 : Fin 3), (2 : Fin 3)) ∈ offDiagPairs 3 := mk_mem_offDiagPairs.mpr (by decide)
  have hpair_lt02 : τ (pairOtimesEtaAddNuUnit hτ p q (α 0) (α 2)) <
      τ (pairOtimesEtaAddNuUnit hτ p q (β 0) (β 2)) := by
    refine hτ.strictAnti ?_
    rw [← Subtype.coe_lt_coe, coe_pairOtimesEtaAddNuUnit, coe_pairOtimesEtaAddNuUnit,
      hμ_in 0, hμ_in 2, hημ_in 0, hημ_in 2, hν0_α.1, hν0_β.1, dualStrictGen_zero hτ,
      mul_zero, zero_add, zero_add]
    have hν2_lt : (β 2).νUnit < (α 2).νUnit := by
      rw [νUnit_lt_iff']; simp [α, β, cexPFNα, cexPFNβ]; norm_num
    have hinv_lt : (dualStrictGenInv hτ (ENNReal.ofReal q * dualStrictGen τ (β 2).νUnit) : ℝ) <
        (dualStrictGenInv hτ (ENNReal.ofReal q * dualStrictGen τ (α 2).νUnit) : ℝ) :=
      (dualStrictGenScale_strictMono' hτ hq) hν2_lt
    linarith
  have herase_fin :
      (∑ x ∈ (offDiagPairs 3).erase (0, 2),
        τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) ≠ ⊤ :=
    (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) hSην_α_lt_top).ne
  have hmul_lt := ofReal_mul_lt' hc (sum_lt_sum_of_single_lt' hpair_le hx02 hpair_lt02 herase_fin)
  have hγη_lt : γβ.η < γα.η := by
    have hinv_lt : (strictGenInv hτ (ENNReal.ofReal (1 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1))) *
          ∑ x ∈ offDiagPairs 3, τ (pairOtimesEtaAddNuUnit hτ p q (β x.1) (β x.2))) : ℝ) <
        (strictGenInv hτ (ENNReal.ofReal (1 / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1))) *
          ∑ x ∈ offDiagPairs 3, τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) : ℝ) :=
      (strictGenInv_strictAnti hτ) hmul_lt
    have hαη := pfibmInnerGen_η hτ p q α
    have hβη := pfibmInnerGen_η hτ p q β
    have hαν := pfibmInnerGen_ν hτ p q α
    have hβν := pfibmInnerGen_ν hτ p q β
    linarith
  have hAμ_eq : (pfibm T hT p q α).μ = (pfibm T hT p q β).μ := by
    rw [pfibm_μ_eq hT hτ hg hn3 hp hq α, pfibm_μ_eq hT hτ hg hn3 hp hq β, hγμ_eq]
  have hAν_eq : (pfibm T hT p q α).ν = 0 ∧ (pfibm T hT p q β).ν = 0 := by
    rw [pfibm_ν_eq hT hτ hg hn3 hp hq α, pfibm_ν_eq hT hτ hg hn3 hp hq β,
      hγν_unit.1, hγν_unit.2, dualStrictGen_zero hτ, mul_zero, dualStrictGenInv_zero hτ,
      Set.Icc.coe_zero]
    exact ⟨rfl, rfl⟩
  have hγημ_lt : γβ.ηAddμUnit < γα.ηAddμUnit := by
    rw [ηAddμUnit_lt_iff']
    have hμ' : γα.μ = γβ.μ := by
      have := congrArg Subtype.val hγμ_eq
      rwa [PFN.coe_μUnit, PFN.coe_μUnit] at this
    linarith
  have hBη_lt : (pfibm T hT p q β).η < (pfibm T hT p q α).η := by
    rw [pfibm_η_eq hT hτ hg hn3 hp hq α, pfibm_η_eq hT hτ hg hn3 hp hq β, hγμ_eq]
    have hscale_lt : (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γβ.ηAddμUnit) : ℝ) <
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γα.ηAddμUnit) : ℝ) :=
      (strictGenScale_strictMono' hτ hpq) hγημ_lt
    linarith
  rw [PFN.wuLT_iff]
  right
  refine ⟨by simp [PFN.score_apply, hAμ_eq, hAν_eq.1, hAν_eq.2],
    Or.inr ⟨by simp [PFN.acc₁_apply, hAμ_eq, hAν_eq.1, hAν_eq.2], ?_⟩⟩
  simp only [PFN.acc₂_apply, hAμ_eq, hAν_eq.1, hAν_eq.2]
  linarith

/-- Explicit counterexample refuting unguarded componentwise monotonicity of `pfibm` at $n = 3$,
$p = q = 1$, and $T = T_{\mathrm{P}}$ (`TNorm.product`). -/
theorem pfibm_mono_counterexample :
    ∃ α β : Fin 3 → PFN,
      (∀ i, (α i).compLE (β i)) ∧
      (pfibm TNorm.product isStrict_product 1 1 β).wuLT
        (pfibm TNorm.product isStrict_product 1 1 α) ∧
      ¬ (pfibm TNorm.product isStrict_product 1 1 α).wuLE
        (pfibm TNorm.product isStrict_product 1 1 β) :=
  pfibm_mono_counterexample_strict TNorm.product isStrict_product zero_lt_one zero_lt_one

/-! ### Idempotency, boundedness, and commutativity -/

/-- Idempotency of `pfibm`: when all inputs equal $\alpha$ and $n \ge 2$, $p, q > 0$,
$\mathrm{PFIBM}_T^{p,q}(\alpha, \dots, \alpha) = \alpha$. -/
theorem pfibm_idempotent (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : PFN) :
    pfibm T hT p q (fun _ : Fin n ↦ α) = α := by
  have hpq : 0 < p + q := add_pos hp hq
  have hpq_inv : 0 < 1 / (p + q) := one_div_pos.mpr hpq
  have hd : 0 < (n : ℝ) * ((n : ℝ) - 1) := denom_pos hn
  have hd_inv : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := inv_denom_pos hn
  rw [pfibm_apply]
  simp_rw [pfnOtimes_pfnPow_add T hT hp hq α]
  rw [pfnBigOplus_const T hT (offDiagPairs_nonempty hn),
    cast_card_offDiagPairs (by omega : 1 ≤ n),
    pfnSmul_pfnSmul T hT hd_inv hd, mul_one_div_cancel hd.ne', pfnSmul_one,
    pfnPow_pfnPow T hT hpq_inv hpq, mul_one_div_cancel hpq.ne', pfnPow_one]

/-- Unconditional boundedness of `pfibm` in the Wu linear order between `pfnLowerBound` and
`pfnUpperBound` for $n \ge 2$ and $p, q > 0$. -/
theorem pfibm_bounded (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (α : Fin n → PFN) :
    (pfnLowerBound (Nat.zero_lt_of_lt hn) α).wuLE (pfibm T hT p q α) ∧
    (pfibm T hT p q α).wuLE (pfnUpperBound (Nat.zero_lt_of_lt hn) α) := by
  rw [pfibm_eq_weightedOffDiagBM T hT hn]
  refine weightedOffDiagBM_bounded T hT hn hp hq (fun _ _ _ ↦ inv_denom_pos hn) ?_ α
  rw [Finset.sum_const, nsmul_eq_mul, cast_card_offDiagPairs (by omega : 1 ≤ n),
    mul_one_div_cancel (denom_pos hn).ne']

/-- Commutativity (permutation invariance) of `pfibm`: permuting the inputs by any
$\pi \in S_n$ leaves `pfibm` unchanged. -/
theorem pfibm_comm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ) (α : Fin n → PFN)
    (π : Equiv.Perm (Fin n)) :
    pfibm T hT p q (α ∘ π) = pfibm T hT p q α := by
  rw [pfibm_apply, pfibm_apply]
  congr 2
  refine pfnBigOplus_bijective T _ _
    (fun x _ ↦ (π x.1, π x.2))
    (fun x hx ↦ mem_offDiagPairs.mpr fun h ↦ mem_offDiagPairs.mp hx (π.injective h))
    (fun a₁ _ a₂ _ h ↦ Prod.ext (π.injective (Prod.mk.inj h).1) (π.injective (Prod.mk.inj h).2))
    (fun b hb ↦ ⟨(π.symm b.1, π.symm b.2),
      mem_offDiagPairs.mpr fun h ↦ mem_offDiagPairs.mp hb (π.symm.injective h),
      Prod.ext (π.apply_symm_apply b.1) (π.apply_symm_apply b.2)⟩)
    (fun _ _ ↦ rfl)

/-- Parameter symmetry of `pfibm` under exchanging $p$ and $q$:
$\mathrm{PFIBM}_T^{p,q}(\alpha) = \mathrm{PFIBM}_T^{q,p}(\alpha)$. -/
theorem pfibm_symm_pq (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ) (α : Fin n → PFN) :
    pfibm T hT p q α = pfibm T hT q p α := by
  rw [pfibm_apply, pfibm_apply, add_comm p q]
  congr 2
  refine pfnBigOplus_bijective T _ _
    (fun x _ ↦ (x.2, x.1))
    (fun x hx ↦ mem_offDiagPairs.mpr (Ne.symm (mem_offDiagPairs.mp hx)))
    (fun a₁ _ a₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun b hb ↦ ⟨(b.2, b.1), mem_offDiagPairs.mpr (Ne.symm (mem_offDiagPairs.mp hb)), rfl⟩)
    (fun _ _ ↦ pfnOtimes_comm T _ _)

/-- Summary of intuitionistic fuzzy specialization properties of `pfibm` when all neutral degrees
vanish: intuitionistic closure, unconditional monotonicity, idempotency, and commutativity. -/
theorem pfibm_intuitionistic_properties (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∀ α : Fin n → PFN, (∀ i, (α i).IsIntuitionistic) → (pfibm T hT p q α).IsIntuitionistic) ∧
    (∀ α β : Fin n → PFN, (∀ i, (α i).IsIntuitionistic) → (∀ i, (β i).IsIntuitionistic) →
      (∀ i, (α i).compLE (β i)) → (pfibm T hT p q α).wuLE (pfibm T hT p q β)) ∧
    (∀ α : PFN, pfibm T hT p q (fun _ : Fin n ↦ α) = α) ∧
    (∀ (α : Fin n → PFN) (π : Equiv.Perm (Fin n)), pfibm T hT p q (α ∘ π) = pfibm T hT p q α) := by
  refine ⟨fun α hα ↦ ?_, fun α β hα hβ hcomp ↦ ?_, pfibm_idempotent T hT hn hp hq,
    pfibm_comm T hT p q⟩
  · rw [PFN.isIntuitionistic_iff]
    exact pfibm_eta_zero T hT hn hp hq fun i ↦ PFN.isIntuitionistic_iff.mp (hα i)
  · exact pfibm_mono_of_eta_zero T hT hn hp hq
      (fun i ↦ PFN.isIntuitionistic_iff.mp (hα i))
      (fun i ↦ PFN.isIntuitionistic_iff.mp (hβ i)) hcomp

end Papers.arxiv_2301_01192

end
