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

public import Papers.arxiv_2301_01192.BasicOperations

import Mathlib.Data.Finset.Prod

/-!
# Unified Weighted Off-Diagonal Picture Fuzzy Bonferroni Engine

This module provides the shared ordered off-diagonal index-pair API, pairwise product-of-powers
additive-generator formulas, extreme coordinatewise picture fuzzy bounds (`pfnLowerBound`,
`pfnUpperBound`), and the unified weighted off-diagonal Bonferroni aggregation engine
(`weightedOffDiagSum`, `weightedOffDiagBM`) used across the PFIBM, PFIWBM, and PFINWBM operators.
All results are proved under standard Lean axioms.

## Main declarations

- `offDiagPairs`, `mem_offDiagPairs`, `mk_mem_offDiagPairs`, `card_offDiagPairs`,
  `offDiagPairs_nonempty`, `cast_card_offDiagPairs`, `offDiagPairs_sum_eq`: ordered off-diagonal
  index pairs on `Fin n` and their cardinality $n(n - 1)$.
- `pairOtimesEtaAddNuUnit`, `coe_pairOtimesEtaAddNuUnit`, `pfnOtimes_pfnPow_formula`: additive-
  generator coordinates of $\alpha_1^p \otimes_T \alpha_2^q$.
- `weightedOffDiagSum`, `weightedOffDiagBM`, `weightedOffDiagSum_generator_formula`,
  `weightedOffDiagBM_formula`: general weighted off-diagonal Bonferroni aggregation and its
  additive-generator representation.
- `weightedOffDiagBM_μ_mono`, `weightedOffDiagBM_ν_anti`, `weightedOffDiagBM_η_zero`,
  `weightedOffDiagBM_mono_of_eta_zero`, `weightedOffDiagBM_mono_of_coord`,
  `weightedOffDiagBM_mono`, `weightedOffDiagBM_idempotent`, `weightedOffDiagBM_comm`: general
  monotonicity, intuitionistic reduction, idempotency, and co-permutation invariance.
- `pfnLowerBound`, `pfnLowerBound_compLE`, `pfnUpperBound`, `pfnUpperBound_acc₂`,
  `weightedOffDiagBM_bounded`: extreme coordinatewise PFN bounds and unconditional boundedness of
  normalized weighted off-diagonal Bonferroni means.

## Source correspondence

Supports Sections 4 and 5 of `TFS-2022-0362R1.tex`
(`arXiv:2301.01192v1`), unifying the additive-generator formulas, monotonicity, idempotency,
boundedness, and commutativity proofs for Theorems 4.1–4.5 and 5.1–5.6.

## Formalization Notes

- Theorems 4.2 and 5.4 as
  literally stated fail for $n \ge 3$ when at least two inputs have $\nu_{\alpha_i} = 0$ and a
  third input strictly decreases $\nu$; `weightedOffDiagBM_mono` captures the sharp repaired
  monotonicity condition.
-/

public section

namespace Papers.arxiv_2301_01192

open PictureFuzzy TNorm
open scoped unitInterval ENNReal

/-! ### Ordered off-diagonal index pairs -/

/-- The finite set of ordered off-diagonal index pairs
$\{(i, j) \in \{0, \dots, n - 1\}^2 \mid i \ne j\}$. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2)

/-- Definitional unfolding of `offDiagPairs`. -/
lemma offDiagPairs_def (n : ℕ) :
    offDiagPairs n = Finset.univ.filter (fun x : Fin n × Fin n ↦ x.1 ≠ x.2) := by
  rfl

/-- Membership characterization for `offDiagPairs`. -/
@[simp] lemma mem_offDiagPairs {n : ℕ} {x : Fin n × Fin n} :
    x ∈ offDiagPairs n ↔ x.1 ≠ x.2 := by
  simp [offDiagPairs]

/-- Pair membership characterization for `offDiagPairs`. -/
lemma mk_mem_offDiagPairs {n : ℕ} {i j : Fin n} :
    (i, j) ∈ offDiagPairs n ↔ i ≠ j := by
  simp [offDiagPairs]

private lemma offDiagPairs_eq_univ_offDiag (n : ℕ) :
    offDiagPairs n = (Finset.univ : Finset (Fin n)).offDiag := by
  ext ⟨i, j⟩
  simp [offDiagPairs, Finset.mem_offDiag]

/-- The number of ordered off-diagonal pairs on `Fin n` is $n(n - 1)$. -/
theorem card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n * (n - 1) := by
  rw [offDiagPairs_eq_univ_offDiag, Finset.offDiag_card, Finset.card_fin, Nat.mul_sub_one]

/-- For $n \ge 2$, `offDiagPairs n` is nonempty. -/
theorem offDiagPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (offDiagPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [Fin.ext_iff]

/-- Real-cast cardinality of `offDiagPairs n` for $n \ge 1$. -/
theorem cast_card_offDiagPairs {n : ℕ} (hn : 1 ≤ n) :
    ((offDiagPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [card_offDiagPairs, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

/-- Rewriting a sum over `offDiagPairs n` as an iterated sum over $i$ and $j \ne i$. -/
theorem offDiagPairs_sum_eq {β : Type*} [AddCommMonoid β] (n : ℕ) (f : Fin n → Fin n → β) :
    (∑ x ∈ offDiagPairs n, f x.1 x.2) = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
  rw [offDiagPairs, ← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [ne_comm]

/-! ### Private unit-interval, generator, and order helpers -/

private lemma μUnit_le_iff {α β : PFN} : α.μUnit ≤ β.μUnit ↔ α.μ ≤ β.μ := by
  rw [← Subtype.coe_le_coe, PFN.coe_μUnit, PFN.coe_μUnit]

private lemma νUnit_le_iff {α β : PFN} : α.νUnit ≤ β.νUnit ↔ α.ν ≤ β.ν := by
  rw [← Subtype.coe_le_coe, PFN.coe_νUnit, PFN.coe_νUnit]

private lemma νUnit_lt_iff {α β : PFN} : α.νUnit < β.νUnit ↔ α.ν < β.ν := by
  rw [← Subtype.coe_lt_coe, PFN.coe_νUnit, PFN.coe_νUnit]

private lemma νUnit_eq_iff {α β : PFN} : α.νUnit = β.νUnit ↔ α.ν = β.ν := by
  rw [Subtype.ext_iff, PFN.coe_νUnit, PFN.coe_νUnit]

private lemma ηAddμUnit_le_iff {α β : PFN} : α.ηAddμUnit ≤ β.ηAddμUnit ↔ α.η + α.μ ≤ β.η + β.μ := by
  rw [← Subtype.coe_le_coe, PFN.coe_ηAddμUnit, PFN.coe_ηAddμUnit]

private lemma μUnit_lt_one_iff {α : PFN} : α.μUnit < 1 ↔ α.μ < 1 := by
  rw [← Subtype.coe_lt_coe, PFN.coe_μUnit, Set.Icc.coe_one]

private lemma νUnit_lt_one_iff {α : PFN} : α.νUnit < 1 ↔ α.ν < 1 := by
  rw [← Subtype.coe_lt_coe, PFN.coe_νUnit, Set.Icc.coe_one]

private lemma νUnit_eq_zero_iff {α : PFN} : α.νUnit = 0 ↔ α.ν = 0 := by
  rw [Subtype.ext_iff, PFN.coe_νUnit, Set.Icc.coe_zero]

private lemma ofReal_mul_lt {c : ℝ} (hc : 0 < c) {x y : ℝ≥0∞} (hxy : x < y) :
    ENNReal.ofReal c * x < ENNReal.ofReal c * y := by
  rw [mul_comm (ENNReal.ofReal c), mul_comm (ENNReal.ofReal c)]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top hxy

private lemma tNorm_eq_strictGenInv' {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (x y : unitInterval) :
    T x y = strictGenInv hτ (τ x + τ y) := by
  rw [(TNorm.isAdditiveGenerator_iff.mp hg).2.2.2.2, ← strictGenInv_eq_unitPseudoInverse hτ]

private lemma toSNorm_eq_dualStrictGenInv' {T : TNorm} {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) (x y : unitInterval) :
    T.toSNorm x y = dualStrictGenInv hτ (dualStrictGen τ x + dualStrictGen τ y) := by
  rw [T.toSNorm_apply, dualStrictGenInv_def, dualStrictGen_def, dualStrictGen_def,
    tNorm_eq_strictGenInv' hτ hg]

private lemma strictGenScale_strictMono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x : unitInterval ↦ strictGenInv hτ (ENNReal.ofReal lam * τ x)) := fun _ _ hxy ↦
  (strictGenInv_strictAnti hτ) (ofReal_mul_lt hlam (hτ.strictAnti hxy))

private lemma dualStrictGenScale_strictMono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (fun x : unitInterval ↦
      dualStrictGenInv hτ (ENNReal.ofReal lam * dualStrictGen τ x)) := fun _ _ hxy ↦
  (dualStrictGenInv_strictMono hτ) (ofReal_mul_lt hlam ((dualStrictGen_strictMono hτ) hxy))

private lemma pairStrictGenInv_mono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) {x₁ y₁ x₂ y₂ : unitInterval} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    strictGenInv hτ (ENNReal.ofReal p * τ x₁ + ENNReal.ofReal q * τ x₂) ≤
      strictGenInv hτ (ENNReal.ofReal p * τ y₁ + ENNReal.ofReal q * τ y₂) :=
  (strictGenInv_strictAnti hτ).antitone (add_le_add
    (mul_le_mul_right (hτ.strictAnti.antitone h₁) _)
    (mul_le_mul_right (hτ.strictAnti.antitone h₂) _))

private lemma pairDualStrictGenInv_mono {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) {x₁ y₁ x₂ y₂ : unitInterval} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x₁ +
        ENNReal.ofReal q * dualStrictGen τ x₂) ≤
      dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ y₁ +
        ENNReal.ofReal q * dualStrictGen τ y₂) :=
  (dualStrictGenInv_strictMono hτ).monotone (add_le_add
    (mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone h₁) _)
    (mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone h₂) _))

private lemma dualStrictGenInv_eq_zero_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {y : ℝ≥0∞} : dualStrictGenInv hτ y = 0 ↔ y = 0 :=
  ⟨fun h ↦ (dualStrictGenInv_strictMono hτ).injective (h.trans (dualStrictGenInv_zero hτ).symm),
    fun h ↦ h ▸ dualStrictGenInv_zero hτ⟩

private lemma dualStrictGenInv_lt_one_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {y : ℝ≥0∞} : dualStrictGenInv hτ y < 1 ↔ y < ⊤ :=
  ⟨fun h ↦ lt_top_iff_ne_top.mpr fun hy ↦ h.ne (hy ▸ dualStrictGenInv_top hτ),
    fun h ↦ dualStrictGenInv_top hτ ▸ (dualStrictGenInv_strictMono hτ) h⟩

private lemma pfn_eq_zero_of_ν_eq_one {α : PFN} (hν : α.ν = 1) : α = PFN.zero := by
  have hμ := α.μ_nonneg; have hη := α.η_nonneg; have hsum := α.sum_le_one
  ext <;> simp [PFN.zero_μ, PFN.zero_η, PFN.zero_ν] <;> linarith

private lemma pfn_eq_one_of_μ_eq_one {α : PFN} (hμ : α.μ = 1) : α = PFN.one := by
  have hη := α.η_nonneg; have hν := α.ν_nonneg; have hsum := α.sum_le_one
  ext <;> simp [PFN.one_μ, PFN.one_η, PFN.one_ν] <;> linarith

private lemma wuLE_of_eq_μ_eq_ν_le_η {α β : PFN} (hμ : α.μ = β.μ) (hν : α.ν = β.ν)
    (hη : α.η ≤ β.η) : α.wuLE β := by
  rcases hη.lt_or_eq with hlt | heq
  · rw [PFN.wuLE_iff]; left; rw [PFN.wuLT_iff]; right
    refine ⟨by simp [PFN.score_apply, hμ, hν], Or.inr ⟨by simp [PFN.acc₁_apply, hμ, hν], ?_⟩⟩
    simp only [PFN.acc₂_apply, hμ, hν]; linarith
  · rw [PFN.wuLE_iff]; right; ext <;> assumption

private lemma sum_lt_sum_of_single_lt {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℝ≥0∞} (hle : ∀ i ∈ s, f i ≤ g i) {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : f i₀ < g i₀)
    (hfin : ∑ i ∈ s.erase i₀, f i ≠ ⊤) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  rw [← Finset.add_sum_erase s f hi₀, ← Finset.add_sum_erase s g hi₀]
  have hrest : ∑ i ∈ s.erase i₀, f i ≤ ∑ i ∈ s.erase i₀, g i :=
    Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)
  exact lt_of_lt_of_le (ENNReal.add_lt_add_right hfin hlt) (add_le_add_right hrest (g i₀))

/-! ### Pairwise product-of-powers generator formulas -/

private lemma pair_ηAddν_bounds {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) (α₁ α₂ : PFN) :
    0 ≤ (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
          ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
          ENNReal.ofReal q * τ α₂.μUnit) : ℝ) +
        (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
          ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) ∧
    (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
          ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
          ENNReal.ofReal q * τ α₂.μUnit) : ℝ) +
        (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
          ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) ≤ 1 := by
  have hinv₁ : (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
        ENNReal.ofReal q * τ α₂.μUnit) : ℝ) ≤
      (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) :=
    pairStrictGenInv_mono hτ p q α₁.μUnit_le_ηAddμUnit α₂.μUnit_le_ηAddμUnit
  have hle₂ : ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit ≤
      ENNReal.ofReal p * τ α₁.ηAddμUnit + ENNReal.ofReal q * τ α₂.ηAddμUnit := by
    rw [dualStrictGen_def, dualStrictGen_def]
    exact add_le_add (mul_le_mul_right (hτ.strictAnti.antitone α₁.ηAddμUnit_le_symm_νUnit) _)
      (mul_le_mul_right (hτ.strictAnti.antitone α₂.ηAddμUnit_le_symm_νUnit) _)
  have hinv₂ : (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) ≤
      1 - (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) := by
    rw [dualStrictGenInv_def, unitInterval.coe_symm_eq, sub_sub_cancel]
    exact (strictGenInv_strictAnti hτ).antitone hle₂
  have hμ_nn := (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
    ENNReal.ofReal q * τ α₂.μUnit)).2.1
  have hν_nn := (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
    ENNReal.ofReal q * dualStrictGen τ α₂.νUnit)).2.1
  exact ⟨by linarith, by linarith⟩

/-- The unit-interval neutral-plus-negative argument
$\tau^{-1}(p\tau(\eta_1 + \mu_1) + q\tau(\eta_2 + \mu_2)) -
\tau^{-1}(p\tau(\mu_1) + q\tau(\mu_2)) + \zeta^{-1}(p\zeta(\nu_1) + q\zeta(\nu_2))$
of the pairwise interactional product $\alpha_1^p \otimes_T \alpha_2^q$. -/
noncomputable def pairOtimesEtaAddNuUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) (α₁ α₂ : PFN) : unitInterval :=
  ⟨(strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) -
      (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
        ENNReal.ofReal q * τ α₂.μUnit) : ℝ) +
      (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ),
    pair_ηAddν_bounds hτ p q α₁ α₂⟩

/-- Coercion of `pairOtimesEtaAddNuUnit` to `ℝ`. -/
@[simp] lemma coe_pairOtimesEtaAddNuUnit {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    (p q : ℝ) (α₁ α₂ : PFN) :
    (pairOtimesEtaAddNuUnit hτ p q α₁ α₂ : ℝ) =
      (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
          ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
          ENNReal.ofReal q * τ α₂.μUnit) : ℝ) +
        (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
          ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) := by
  rfl

/-- Additive-generator coordinate formulas for $\alpha_1^{p_T} \otimes_T \alpha_2^{q_T}$ when
$p, q > 0$. -/
theorem pfnOtimes_pfnPow_formula {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (α₁ α₂ : PFN) :
    (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).μUnit =
      strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit + ENNReal.ofReal q * τ α₂.μUnit) ∧
    (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).ηAddμUnit =
      strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit + ENNReal.ofReal q * τ α₂.ηAddμUnit) ∧
    (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).νUnit =
      dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) ∧
    (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).ηAddνUnit =
      pairOtimesEtaAddNuUnit hτ p q α₁ α₂ := by
  have hμ : (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).μUnit =
      strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit + ENNReal.ofReal q * τ α₂.μUnit) := by
    rw [pfnOtimes_μUnit, pfnPow_μUnit_eq hT hτ hg hp, pfnPow_μUnit_eq hT hτ hg hq,
      tNorm_eq_strictGenInv' hτ hg, apply_strictGenInv hτ, apply_strictGenInv hτ]
  have hημ : (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).ηAddμUnit =
      strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit + ENNReal.ofReal q * τ α₂.ηAddμUnit) := by
    rw [pfnOtimes_ηAddμUnit, pfnPow_ηAddμUnit_eq hT hτ hg hp, pfnPow_ηAddμUnit_eq hT hτ hg hq,
      tNorm_eq_strictGenInv' hτ hg, apply_strictGenInv hτ, apply_strictGenInv hτ]
  have hν : (pfnOtimes T (pfnPow T hT p α₁) (pfnPow T hT q α₂)).νUnit =
      dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) := by
    rw [pfnOtimes_νUnit, pfnPow_νUnit_eq hT hτ hg hp, pfnPow_νUnit_eq hT hτ hg hq,
      toSNorm_eq_dualStrictGenInv' hτ hg, apply_dualStrictGenInv hτ, apply_dualStrictGenInv hτ]
  refine ⟨hμ, hημ, hν, Subtype.ext ?_⟩
  rw [PFN.coe_ηAddνUnit, coe_pairOtimesEtaAddNuUnit]
  have hμ' := congrArg Subtype.val hμ
  have hημ' := congrArg Subtype.val hημ
  have hν' := congrArg Subtype.val hν
  rw [PFN.coe_μUnit] at hμ'
  rw [PFN.coe_ηAddμUnit] at hημ'
  rw [PFN.coe_νUnit] at hν'
  linarith

/-! ### Unified weighted off-diagonal Bonferroni aggregation engine -/

/-- The inner weighted off-diagonal PFN sum
$\bigoplus_{i \ne j} w_{ij} \cdot (\alpha_i^p \otimes_T \alpha_j^q)$. -/
noncomputable def weightedOffDiagSum (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (w : Fin n → Fin n → ℝ) (α : Fin n → PFN) : PFN :=
  pfnBigOplus T (offDiagPairs n) (fun x ↦
    pfnSmul T hT (w x.1 x.2) (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))

/-- Definitional unfolding of `weightedOffDiagSum`. -/
lemma weightedOffDiagSum_def (T : TNorm) (hT : T.IsStrict) {n : ℕ} :
    weightedOffDiagSum (n := n) T hT = fun p q w α ↦
      pfnBigOplus T (offDiagPairs n) (fun x ↦
        pfnSmul T hT (w x.1 x.2)
          (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))) := by
  rfl

/-- Evaluation formula for `weightedOffDiagSum`. -/
@[simp] lemma weightedOffDiagSum_apply (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (w : Fin n → Fin n → ℝ) (α : Fin n → PFN) :
    weightedOffDiagSum T hT p q w α =
      pfnBigOplus T (offDiagPairs n) (fun x ↦
        pfnSmul T hT (w x.1 x.2)
          (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))) := by
  rfl

/-- General weighted off-diagonal Bonferroni mean operator
$\bigl(\bigoplus_{i \ne j} w_{ij} \cdot (\alpha_i^p \otimes_T \alpha_j^q)\bigr)^{1/(p+q)}$. -/
noncomputable def weightedOffDiagBM (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (w : Fin n → Fin n → ℝ) (α : Fin n → PFN) : PFN :=
  pfnPow T hT (1 / (p + q)) (pfnBigOplus T (offDiagPairs n) (fun x ↦
    pfnSmul T hT (w x.1 x.2) (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2)))))

/-- Definitional unfolding of `weightedOffDiagBM`. -/
lemma weightedOffDiagBM_def (T : TNorm) (hT : T.IsStrict) {n : ℕ} :
    weightedOffDiagBM (n := n) T hT = fun p q w α ↦
      pfnPow T hT (1 / (p + q)) (pfnBigOplus T (offDiagPairs n) (fun x ↦
        pfnSmul T hT (w x.1 x.2)
          (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))) := by
  rfl

/-- Evaluation formula for `weightedOffDiagBM`. -/
lemma weightedOffDiagBM_apply (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (w : Fin n → Fin n → ℝ) (α : Fin n → PFN) :
    weightedOffDiagBM T hT p q w α =
      pfnPow T hT (1 / (p + q)) (pfnBigOplus T (offDiagPairs n) (fun x ↦
        pfnSmul T hT (w x.1 x.2)
          (pfnOtimes T (pfnPow T hT p (α x.1)) (pfnPow T hT q (α x.2))))) := by
  rfl

/-- Factorization of `weightedOffDiagBM` as the $\frac{1}{p+q}$-power of `weightedOffDiagSum`. -/
lemma weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum (T : TNorm) (hT : T.IsStrict) {n : ℕ}
    (p q : ℝ) (w : Fin n → Fin n → ℝ) (α : Fin n → PFN) :
    weightedOffDiagBM T hT p q w α =
      pfnPow T hT (1 / (p + q)) (weightedOffDiagSum T hT p q w α) := by
  rfl

/-- Additive-generator representation of the unit-interval coordinates of `weightedOffDiagSum` for
$p, q > 0$ and positive off-diagonal weights. -/
theorem weightedOffDiagSum_generator_formula {T : TNorm} (hT : T.IsStrict)
    {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ)
    {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i ≠ j → 0 < w i j) (α : Fin n → PFN) :
    (weightedOffDiagSum T hT p q w α).μUnit =
      dualStrictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
        dualStrictGen τ (strictGenInv hτ
          (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))) ∧
    (weightedOffDiagSum T hT p q w α).νUnit =
      strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
        τ (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
            ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) ∧
    (weightedOffDiagSum T hT p q w α).ηAddνUnit =
      strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
        τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedOffDiagSum_apply, pfnBigOplus_μUnit_generator hτ hg]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [pfnSmul_μUnit_eq hT hτ hg (hw x.1 x.2 (mem_offDiagPairs.mp hx)),
      apply_dualStrictGenInv hτ, (pfnOtimes_pfnPow_formula hT hτ hg hp hq (α x.1) (α x.2)).1]
  · rw [weightedOffDiagSum_apply, pfnBigOplus_νUnit_generator hτ hg]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [pfnSmul_νUnit_eq hT hτ hg (hw x.1 x.2 (mem_offDiagPairs.mp hx)),
      apply_strictGenInv hτ, (pfnOtimes_pfnPow_formula hT hτ hg hp hq (α x.1) (α x.2)).2.2.1]
  · rw [weightedOffDiagSum_apply, pfnBigOplus_ηAddνUnit_generator hτ hg]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [pfnSmul_ηAddνUnit_eq hT hτ hg (hw x.1 x.2 (mem_offDiagPairs.mp hx)),
      apply_strictGenInv hτ, (pfnOtimes_pfnPow_formula hT hτ hg hp hq (α x.1) (α x.2)).2.2.2]

/-- Additive-generator coordinate formula for `weightedOffDiagBM` via its intermediate aggregated
PFN `γ = weightedOffDiagSum T hT p q w α`. -/
theorem weightedOffDiagBM_formula {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i ≠ j → 0 < w i j)
    (α : Fin n → PFN) :
    let γ := weightedOffDiagSum T hT p q w α
    (weightedOffDiagBM T hT p q w α).μ =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γ.μUnit) : ℝ) ∧
    (weightedOffDiagBM T hT p q w α).η =
      (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γ.ηAddμUnit) : ℝ) -
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γ.μUnit) : ℝ) ∧
    (weightedOffDiagBM T hT p q w α).ν =
      (dualStrictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * dualStrictGen τ γ.νUnit) : ℝ) ∧
    γ.μ = (dualStrictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
      dualStrictGen τ (strictGenInv hτ
        (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))) : ℝ) ∧
    γ.η = (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
      τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) : ℝ) -
      (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
        τ (dualStrictGenInv hτ
          (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
            ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ) ∧
    γ.ν = (strictGenInv hτ (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
      τ (dualStrictGenInv hτ
        (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))) : ℝ) := by
  intro γ
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  obtain ⟨hγμ, hγν, hγην⟩ := weightedOffDiagSum_generator_formula hT hτ hg hp hq hw α
  have hγμ' := congrArg Subtype.val hγμ; rw [PFN.coe_μUnit] at hγμ'
  have hγν' := congrArg Subtype.val hγν; rw [PFN.coe_νUnit] at hγν'
  have hγην' := congrArg Subtype.val hγην; rw [PFN.coe_ηAddνUnit] at hγην'
  exact ⟨pfnPow_μ_eq hT hτ hg hpq γ, pfnPow_η_eq hT hτ hg hpq γ, pfnPow_ν_eq hT hτ hg hpq γ,
    hγμ', by linarith, hγν'⟩

/-- Unconditional monotonicity of the positive membership coordinate of `weightedOffDiagBM` under
componentwise order on positive memberships. -/
theorem weightedOffDiagBM_μ_mono (T : TNorm) (hT : T.IsStrict) {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i ≠ j → 0 < w i j)
    {α β : Fin n → PFN} (hμ : ∀ i, (α i).μ ≤ (β i).μ) :
    (weightedOffDiagBM T hT p q w α).μ ≤ (weightedOffDiagBM T hT p q w β).μ := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  rw [weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    pfnPow_μ_eq hT hτ hg hpq, pfnPow_μ_eq hT hτ hg hpq]
  refine (strictGenScale_strictMono hτ hpq).monotone ?_
  rw [(weightedOffDiagSum_generator_formula hT hτ hg hp hq hw α).1,
    (weightedOffDiagSum_generator_formula hT hτ hg hp hq hw β).1]
  refine (dualStrictGenInv_strictMono hτ).monotone (Finset.sum_le_sum fun x _ ↦ ?_)
  exact mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone
    (pairStrictGenInv_mono hτ p q (μUnit_le_iff.mpr (hμ x.1)) (μUnit_le_iff.mpr (hμ x.2)))) _

/-- Unconditional antitonicity of the negative membership coordinate of `weightedOffDiagBM` under
reverse componentwise order on negative memberships. -/
theorem weightedOffDiagBM_ν_anti (T : TNorm) (hT : T.IsStrict) {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i ≠ j → 0 < w i j)
    {α β : Fin n → PFN} (hν : ∀ i, (β i).ν ≤ (α i).ν) :
    (weightedOffDiagBM T hT p q w β).ν ≤ (weightedOffDiagBM T hT p q w α).ν := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  rw [weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
    pfnPow_ν_eq hT hτ hg hpq, pfnPow_ν_eq hT hτ hg hpq]
  refine (dualStrictGenScale_strictMono hτ hpq).monotone ?_
  rw [(weightedOffDiagSum_generator_formula hT hτ hg hp hq hw α).2.1,
    (weightedOffDiagSum_generator_formula hT hτ hg hp hq hw β).2.1]
  refine (strictGenInv_strictAnti hτ).antitone (Finset.sum_le_sum fun x _ ↦ ?_)
  exact mul_le_mul_right (hτ.strictAnti.antitone
    (pairDualStrictGenInv_mono hτ p q (νUnit_le_iff.mpr (hν x.1)) (νUnit_le_iff.mpr (hν x.2)))) _

/-- If all inputs have vanishing neutral membership ($\eta_i = 0$), then `weightedOffDiagBM` also
has vanishing neutral membership. -/
theorem weightedOffDiagBM_η_zero (T : TNorm) (hT : T.IsStrict) {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i ≠ j → 0 < w i j)
    {α : Fin n → PFN} (hη : ∀ i, (α i).η = 0) :
    (weightedOffDiagBM T hT p q w α).η = 0 := by
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  let γ := weightedOffDiagSum T hT p q w α
  obtain ⟨_, hγν, hγην⟩ := weightedOffDiagSum_generator_formula hT hτ hg hp hq hw α
  have hpair : ∀ x ∈ offDiagPairs n,
      pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2) =
        dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
          ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit) := by
    intro x _
    have h1 : (α x.1).ηAddμUnit = (α x.1).μUnit :=
      Subtype.ext (by simp [PFN.coe_ηAddμUnit, hη x.1])
    have h2 : (α x.2).ηAddμUnit = (α x.2).μUnit :=
      Subtype.ext (by simp [PFN.coe_ηAddμUnit, hη x.2])
    ext; simp [h1, h2]
  have hγη0 : γ.η = 0 := by
    have hν' := congrArg Subtype.val hγν; rw [PFN.coe_νUnit] at hν'
    have hην' := congrArg Subtype.val hγην; rw [PFN.coe_ηAddνUnit] at hην'
    have hsum_eq : (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
          τ (pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2))) =
        ∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) *
          τ (dualStrictGenInv hτ
            (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
              ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit)) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hpair x hx]
    rw [hsum_eq] at hην'
    linarith
  have hγ_unit : γ.ηAddμUnit = γ.μUnit :=
    Subtype.ext (by rw [PFN.coe_ηAddμUnit, PFN.coe_μUnit, hγη0, zero_add])
  rw [weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum, pfnPow_η_eq hT hτ hg hpq γ,
    hγ_unit, sub_self]

/-- Unconditional monotonicity of `weightedOffDiagBM` on intuitionistic fuzzy inputs
($\eta_{\alpha_i} = \eta_{\beta_i} = 0$). -/
theorem weightedOffDiagBM_mono_of_eta_zero (T : TNorm) (hT : T.IsStrict) {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ} (hw : ∀ i j, i ≠ j → 0 < w i j)
    {α β : Fin n → PFN} (hηα : ∀ i, (α i).η = 0) (hηβ : ∀ i, (β i).η = 0)
    (hcomp : ∀ i, (α i).compLE (β i)) :
    (weightedOffDiagBM T hT p q w α).wuLE (weightedOffDiagBM T hT p q w β) := by
  refine PFN.wuLE_of_μ_le_ν_ge_of_eq
    (weightedOffDiagBM_μ_mono T hT hp hq hw fun i ↦ (PFN.compLE_iff.mp (hcomp i)).1)
    (weightedOffDiagBM_ν_anti T hT hp hq hw fun i ↦ (PFN.compLE_iff.mp (hcomp i)).2.2) ?_
  rw [weightedOffDiagBM_η_zero T hT hp hq hw hηα, weightedOffDiagBM_η_zero T hT hp hq hw hηβ]

/-- General coordinatewise monotonicity criterion for `weightedOffDiagBM` in the Wu linear order:
neutral-degree dominance is required only when all negative degrees coincide, and the boundary
condition excludes the $\nu = 0$ absorption degeneracy. -/
theorem weightedOffDiagBM_mono_of_coord (T : TNorm) (hT : T.IsStrict) {n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i ≠ j → 0 < w i j) {α β : Fin n → PFN}
    (hμ : ∀ i, (α i).μ ≤ (β i).μ)
    (hν_le : ∀ i, (β i).ν ≤ (α i).ν)
    (hη_of_ν_eq : (∀ k, (α k).ν = (β k).ν) → ∀ i, (α i).η ≤ (β i).η)
    (hν_zero : (∃ i j, i ≠ j ∧ (α i).ν = 0 ∧ (α j).ν = 0) → ∀ k, (α k).ν = (β k).ν) :
    (weightedOffDiagBM T hT p q w α).wuLE (weightedOffDiagBM T hT p q w β) := by
  let A := weightedOffDiagBM T hT p q w α
  let B := weightedOffDiagBM T hT p q w β
  have hAμ : A.μ ≤ B.μ := weightedOffDiagBM_μ_mono T hT hp hq hw hμ
  have hBν : B.ν ≤ A.ν := weightedOffDiagBM_ν_anti T hT hp hq hw hν_le
  have hscore_le : A.score ≤ B.score := by rw [PFN.score_apply, PFN.score_apply]; linarith
  rcases hscore_le.lt_or_eq with hscore_lt | hscore_eq
  · exact PFN.wuLE_of_score_lt hscore_lt
  have hμ_eq : A.μ = B.μ := by rw [PFN.score_apply, PFN.score_apply] at hscore_eq; linarith
  have hν_eq : A.ν = B.ν := by rw [PFN.score_apply, PFN.score_apply] at hscore_eq; linarith
  obtain ⟨τ, hτ, hg⟩ := hT.exists_isStrictGenerator
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  let γα := weightedOffDiagSum T hT p q w α
  let γβ := weightedOffDiagSum T hT p q w β
  have hγα_μ : γα.μUnit = γβ.μUnit := by
    apply (strictGenScale_strictMono hτ hpq).injective
    apply Subtype.ext
    rw [← pfnPow_μ_eq hT hτ hg hpq γα, ← pfnPow_μ_eq hT hτ hg hpq γβ]
    exact hμ_eq
  have hγα_ν : γα.νUnit = γβ.νUnit := by
    apply (dualStrictGenScale_strictMono hτ hpq).injective
    apply Subtype.ext
    rw [← pfnPow_ν_eq hT hτ hg hpq γα, ← pfnPow_ν_eq hT hτ hg hpq γβ]
    exact hν_eq
  suffices hγ_η : γα.η ≤ γβ.η by
    refine wuLE_of_eq_μ_eq_ν_le_η hμ_eq hν_eq ?_
    rw [weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
      weightedOffDiagBM_eq_pfnPow_weightedOffDiagSum,
      pfnPow_η_eq hT hτ hg hpq γα, pfnPow_η_eq hT hτ hg hpq γβ, hγα_μ]
    have hμ' : γα.μ = γβ.μ := by
      have := congrArg Subtype.val hγα_μ
      rwa [PFN.coe_μUnit, PFN.coe_μUnit] at this
    have hημ_le : γα.ηAddμUnit ≤ γβ.ηAddμUnit := ηAddμUnit_le_iff.mpr (by linarith)
    have hscale_le : (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γα.ηAddμUnit) : ℝ) ≤
        (strictGenInv hτ (ENNReal.ofReal (1 / (p + q)) * τ γβ.ηAddμUnit) : ℝ) :=
      (strictGenScale_strictMono hτ hpq).monotone hημ_le
    linarith
  rcases (γβ.ν_le_one).eq_or_lt with hγβ_ν1 | hγβ_ν_lt1
  · have hγα_ν1 : γα.ν = 1 := (νUnit_eq_iff.mp hγα_ν).trans hγβ_ν1
    rw [pfn_eq_zero_of_ν_eq_one hγα_ν1, pfn_eq_zero_of_ν_eq_one hγβ_ν1]
  rcases (γβ.μ_le_one).eq_or_lt with hγβ_μ1 | hγβ_μ_lt1
  · have hγα_μ1 : γα.μ = 1 := by
      have := congrArg Subtype.val hγα_μ
      rw [PFN.coe_μUnit, PFN.coe_μUnit, hγβ_μ1] at this
      exact this
    rw [pfn_eq_one_of_μ_eq_one hγα_μ1, pfn_eq_one_of_μ_eq_one hγβ_μ1]
  obtain ⟨hγα_μf, hγα_νf, hγα_ηνf⟩ := weightedOffDiagSum_generator_formula hT hτ hg hp hq hw α
  obtain ⟨hγβ_μf, hγβ_νf, hγβ_ηνf⟩ := weightedOffDiagSum_generator_formula hT hτ hg hp hq hw β
  have hν_all_eq : ∀ k, (α k).ν = (β k).ν := by
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨i₀, hi₀_ne⟩ := hnot_all
    have hi₀_lt : (β i₀).νUnit < (α i₀).νUnit :=
      νUnit_lt_iff.mpr (lt_of_le_of_ne (hν_le i₀) (Ne.symm hi₀_ne))
    by_cases htwo_zero : ∃ i j, i ≠ j ∧ (α i).ν = 0 ∧ (α j).ν = 0
    · exact hi₀_ne (hν_zero htwo_zero i₀)
    push Not at htwo_zero
    let νPair : (Fin n → PFN) → Fin n × Fin n → unitInterval := fun f x ↦
      dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (f x.1).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (f x.2).νUnit)
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have hSα_lt_top : (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) * τ (νPair α x)) < ⊤ := by
      refine ENNReal.sum_lt_top.mpr fun x hx ↦ ?_
      have hne : x.1 ≠ x.2 := mem_offDiagPairs.mp hx
      have hpos_or : (α x.1).ν ≠ 0 ∨ (α x.2).ν ≠ 0 := by
        by_contra hboth; push Not at hboth; exact htwo_zero x.1 x.2 hne hboth.1 hboth.2
      have hpos_pair : 0 < νPair α x := by
        rw [pos_iff_ne_zero, Ne, dualStrictGenInv_eq_zero_iff hτ, add_eq_zero,
          mul_eq_zero, mul_eq_zero, dualStrictGen_eq_zero_iff hτ, dualStrictGen_eq_zero_iff hτ,
          νUnit_eq_zero_iff, νUnit_eq_zero_iff]
        rcases hpos_or with h1 | h2
        · exact fun h ↦ h1 (h.1.resolve_left hp0)
        · exact fun h ↦ h2 (h.2.resolve_left hq0)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hτ.lt_top_of_pos hpos_pair)
    have hSβ_pos : 0 < ∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) * τ (νPair β x) := by
      refine (strictGenInv_lt_one_iff hτ).mp ?_
      rw [← hγβ_νf]
      exact νUnit_lt_one_iff.mpr hγβ_ν_lt1
    obtain ⟨y, hy_mem, hy_pos⟩ := Finset.sum_pos_iff.mp hSβ_pos
    have hy_ne : y.1 ≠ y.2 := mem_offDiagPairs.mp hy_mem
    have hτy_pos : τ (νPair β y) ≠ 0 := right_ne_zero_of_mul hy_pos.ne'
    have hνy_lt1 : νPair β y < 1 :=
      lt_of_le_of_ne (unitInterval.le_one _) fun h1 ↦ hτy_pos ((hτ.eq_zero_iff).mpr h1)
    have hy_sum_lt_top : ENNReal.ofReal p * dualStrictGen τ (β y.1).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (β y.2).νUnit < ⊤ :=
      (dualStrictGenInv_lt_one_iff hτ).mp hνy_lt1
    have hy1_lt_top : dualStrictGen τ (β y.1).νUnit ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.mul_top hp0, top_add] at hy_sum_lt_top; exact lt_irrefl _ hy_sum_lt_top
    have hy2_lt_top : dualStrictGen τ (β y.2).νUnit ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.mul_top hq0, add_top] at hy_sum_lt_top; exact lt_irrefl _ hy_sum_lt_top
    obtain ⟨j₀, hj₀_ne, hj₀_lt_top⟩ : ∃ j₀ : Fin n, i₀ ≠ j₀ ∧
        dualStrictGen τ (β j₀).νUnit ≠ ⊤ := by
      by_cases hi1 : i₀ = y.1
      · exact ⟨y.2, hi1 ▸ hy_ne, hy2_lt_top⟩
      · exact ⟨y.1, hi1, hy1_lt_top⟩
    have hx₀_mem : (i₀, j₀) ∈ offDiagPairs n := mk_mem_offDiagPairs.mpr hj₀_ne
    have hterm_le : ∀ x ∈ offDiagPairs n,
        ENNReal.ofReal (w x.1 x.2) * τ (νPair α x) ≤
          ENNReal.ofReal (w x.1 x.2) * τ (νPair β x) := fun x _ ↦
      mul_le_mul_right (hτ.strictAnti.antitone (pairDualStrictGenInv_mono hτ p q
        (νUnit_le_iff.mpr (hν_le x.1)) (νUnit_le_iff.mpr (hν_le x.2)))) _
    have hterm_lt : ENNReal.ofReal (w i₀ j₀) * τ (νPair α (i₀, j₀)) <
        ENNReal.ofReal (w i₀ j₀) * τ (νPair β (i₀, j₀)) := by
      refine ofReal_mul_lt (hw i₀ j₀ hj₀_ne) (hτ.strictAnti ((dualStrictGenInv_strictMono hτ) ?_))
      have h1_lt := ofReal_mul_lt hp ((dualStrictGen_strictMono hτ) hi₀_lt)
      have h2_fin : ENNReal.ofReal q * dualStrictGen τ (β j₀).νUnit ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj₀_lt_top.lt_top).ne
      have h2_le : ENNReal.ofReal q * dualStrictGen τ (β j₀).νUnit ≤
          ENNReal.ofReal q * dualStrictGen τ (α j₀).νUnit :=
        mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone (νUnit_le_iff.mpr (hν_le j₀))) _
      exact lt_of_lt_of_le (ENNReal.add_lt_add_right h2_fin h1_lt) (add_le_add_right h2_le _)
    have herase_fin :
        (∑ x ∈ (offDiagPairs n).erase (i₀, j₀), ENNReal.ofReal (w x.1 x.2) * τ (νPair α x)) ≠ ⊤ :=
      (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) hSα_lt_top).ne
    have hν_strict : γβ.νUnit < γα.νUnit := by
      change (weightedOffDiagSum T hT p q w β).νUnit < (weightedOffDiagSum T hT p q w α).νUnit
      rw [hγα_νf, hγβ_νf]
      exact (strictGenInv_strictAnti hτ)
        (sum_lt_sum_of_single_lt hterm_le hx₀_mem hterm_lt herase_fin)
    exact (hγα_ν ▸ hν_strict).false
  let μPair : (Fin n → PFN) → Fin n × Fin n → unitInterval := fun f x ↦
    strictGenInv hτ (ENNReal.ofReal p * τ (f x.1).μUnit + ENNReal.ofReal q * τ (f x.2).μUnit)
  have hμPair_eq : ∀ x ∈ offDiagPairs n, μPair α x = μPair β x := by
    have hMβ_lt_top :
        (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) * dualStrictGen τ (μPair β x)) < ⊤ := by
      refine (dualStrictGenInv_lt_one_iff hτ).mp ?_
      rw [← hγβ_μf]
      exact μUnit_lt_one_iff.mpr hγβ_μ_lt1
    have hterm_le : ∀ x ∈ offDiagPairs n,
        ENNReal.ofReal (w x.1 x.2) * dualStrictGen τ (μPair α x) ≤
          ENNReal.ofReal (w x.1 x.2) * dualStrictGen τ (μPair β x) := fun x _ ↦
      mul_le_mul_right ((dualStrictGen_strictMono hτ).monotone (pairStrictGenInv_mono hτ p q
        (μUnit_le_iff.mpr (hμ x.1)) (μUnit_le_iff.mpr (hμ x.2)))) _
    have hMα_lt_top :
        (∑ x ∈ offDiagPairs n, ENNReal.ofReal (w x.1 x.2) * dualStrictGen τ (μPair α x)) < ⊤ :=
      lt_of_le_of_lt (Finset.sum_le_sum hterm_le) hMβ_lt_top
    intro x₀ hx₀
    by_contra hx₀_ne
    have hx₀_lt : μPair α x₀ < μPair β x₀ := lt_of_le_of_ne
      (pairStrictGenInv_mono hτ p q (μUnit_le_iff.mpr (hμ x₀.1)) (μUnit_le_iff.mpr (hμ x₀.2)))
      hx₀_ne
    have hterm_lt : ENNReal.ofReal (w x₀.1 x₀.2) * dualStrictGen τ (μPair α x₀) <
        ENNReal.ofReal (w x₀.1 x₀.2) * dualStrictGen τ (μPair β x₀) :=
      ofReal_mul_lt (hw x₀.1 x₀.2 (mem_offDiagPairs.mp hx₀)) ((dualStrictGen_strictMono hτ) hx₀_lt)
    have herase_fin :
        (∑ x ∈ (offDiagPairs n).erase x₀,
          ENNReal.ofReal (w x.1 x.2) * dualStrictGen τ (μPair α x)) ≠ ⊤ :=
      (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) hMα_lt_top).ne
    have hμ_strict : γα.μUnit < γβ.μUnit := by
      change (weightedOffDiagSum T hT p q w α).μUnit < (weightedOffDiagSum T hT p q w β).μUnit
      rw [hγα_μf, hγβ_μf]
      exact (dualStrictGenInv_strictMono hτ)
        (sum_lt_sum_of_single_lt hterm_le hx₀ hterm_lt herase_fin)
    exact (hγα_μ ▸ hμ_strict).false
  have hη_le : ∀ i, (α i).η ≤ (β i).η := hη_of_ν_eq hν_all_eq
  have hpair_le : ∀ x ∈ offDiagPairs n,
      pairOtimesEtaAddNuUnit hτ p q (α x.1) (α x.2) ≤
        pairOtimesEtaAddNuUnit hτ p q (β x.1) (β x.2) := by
    intro x hx
    rw [← Subtype.coe_le_coe, coe_pairOtimesEtaAddNuUnit, coe_pairOtimesEtaAddNuUnit]
    have hμ_pair := congrArg Subtype.val (hμPair_eq x hx)
    have hν1 : (α x.1).νUnit = (β x.1).νUnit := νUnit_eq_iff.mpr (hν_all_eq x.1)
    have hν2 : (α x.2).νUnit = (β x.2).νUnit := νUnit_eq_iff.mpr (hν_all_eq x.2)
    have hημ1 : (α x.1).ηAddμUnit ≤ (β x.1).ηAddμUnit :=
      ηAddμUnit_le_iff.mpr (by linarith [hη_le x.1, hμ x.1])
    have hημ2 : (α x.2).ηAddμUnit ≤ (β x.2).ηAddμUnit :=
      ηAddμUnit_le_iff.mpr (by linarith [hη_le x.2, hμ x.2])
    have hημ_pair : (strictGenInv hτ (ENNReal.ofReal p * τ (α x.1).ηAddμUnit +
          ENNReal.ofReal q * τ (α x.2).ηAddμUnit) : ℝ) ≤
        (strictGenInv hτ (ENNReal.ofReal p * τ (β x.1).ηAddμUnit +
          ENNReal.ofReal q * τ (β x.2).ηAddμUnit) : ℝ) :=
      pairStrictGenInv_mono hτ p q hημ1 hημ2
    rw [hν1, hν2, hμ_pair]
    linarith
  have hην_le : γα.ηAddνUnit ≤ γβ.ηAddνUnit := by
    change (weightedOffDiagSum T hT p q w α).ηAddνUnit ≤
      (weightedOffDiagSum T hT p q w β).ηAddνUnit
    rw [hγα_ηνf, hγβ_ηνf]
    exact (strictGenInv_strictAnti hτ).antitone
      (Finset.sum_le_sum fun x hx ↦ mul_le_mul_right (hτ.strictAnti.antitone (hpair_le x hx)) _)
  have hην_real : γα.η + γα.ν ≤ γβ.η + γβ.ν := by
    rwa [← Subtype.coe_le_coe, PFN.coe_ηAddνUnit, PFN.coe_ηAddνUnit] at hην_le
  have hν_real : γα.ν = γβ.ν := νUnit_eq_iff.mp hγα_ν
  linarith

/-- Sharp monotonicity theorem for `weightedOffDiagBM` under componentwise dominance
`(α i).compLE (β i)` and the minimal $\nu = 0$ boundary condition. -/
theorem weightedOffDiagBM_mono (T : TNorm) (hT : T.IsStrict) {n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i ≠ j → 0 < w i j) {α β : Fin n → PFN}
    (hcomp : ∀ i, (α i).compLE (β i))
    (hν : (∃ i j, i ≠ j ∧ (α i).ν = 0 ∧ (α j).ν = 0) → ∀ k, (α k).ν = (β k).ν) :
    (weightedOffDiagBM T hT p q w α).wuLE (weightedOffDiagBM T hT p q w β) :=
  weightedOffDiagBM_mono_of_coord T hT hp hq hw
    (fun i ↦ (PFN.compLE_iff.mp (hcomp i)).1)
    (fun i ↦ (PFN.compLE_iff.mp (hcomp i)).2.2)
    (fun _ i ↦ (PFN.compLE_iff.mp (hcomp i)).2.1)
    hν

/-- Idempotency of `weightedOffDiagBM` when the positive off-diagonal weights sum to $1$. -/
theorem weightedOffDiagBM_idempotent (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i ≠ j → 0 < w i j) (hsum : (∑ x ∈ offDiagPairs n, w x.1 x.2) = 1) (α : PFN) :
    weightedOffDiagBM T hT p q w (fun _ ↦ α) = α := by
  have hpq : 0 < p + q := add_pos hp hq
  have hpq_inv : 0 < 1 / (p + q) := one_div_pos.mpr hpq
  rw [weightedOffDiagBM_apply]
  simp_rw [pfnOtimes_pfnPow_add T hT hp hq α]
  rw [pfnBigOplus_pfnSmul_const T hT (offDiagPairs_nonempty hn)
      (fun x hx ↦ hw x.1 x.2 (mem_offDiagPairs.mp hx)),
    hsum, pfnSmul_one, pfnPow_pfnPow T hT hpq_inv hpq, mul_one_div_cancel hpq.ne', pfnPow_one]

/-- Permutation invariance of `weightedOffDiagBM` when weights and inputs are co-permuted by
$\pi \in S_n$. -/
theorem weightedOffDiagBM_comm (T : TNorm) (hT : T.IsStrict) {n : ℕ} (p q : ℝ)
    (w : Fin n → Fin n → ℝ) (α : Fin n → PFN) (π : Equiv.Perm (Fin n)) :
    weightedOffDiagBM T hT p q (fun i j ↦ w (π i) (π j)) (α ∘ π) =
      weightedOffDiagBM T hT p q w α := by
  rw [weightedOffDiagBM_apply, weightedOffDiagBM_apply]
  congr 1
  refine pfnBigOplus_bijective T _ _
    (fun x _ ↦ (π x.1, π x.2))
    (fun x hx ↦ mem_offDiagPairs.mpr fun h ↦ mem_offDiagPairs.mp hx (π.injective h))
    (fun a₁ _ a₂ _ h ↦ Prod.ext (π.injective (Prod.mk.inj h).1) (π.injective (Prod.mk.inj h).2))
    (fun b hb ↦ ⟨(π.symm b.1, π.symm b.2),
      mem_offDiagPairs.mpr fun h ↦ mem_offDiagPairs.mp hb (π.symm.injective h),
      Prod.ext (π.apply_symm_apply b.1) (π.apply_symm_apply b.2)⟩)
    (fun _ _ ↦ rfl)

/-! ### Extreme coordinatewise PFN bounds and general boundedness -/

private lemma pfnLowerBound_bounds {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    0 ≤ Finset.univ.inf' hne (fun i ↦ (α i).μ) ∧
    0 ≤ Finset.univ.inf' hne (fun i ↦ (α i).η) ∧
    0 ≤ Finset.univ.sup' hne (fun i ↦ (α i).ν) ∧
    Finset.univ.inf' hne (fun i ↦ (α i).μ) + Finset.univ.inf' hne (fun i ↦ (α i).η) +
      Finset.univ.sup' hne (fun i ↦ (α i).ν) ≤ 1 := by
  intro hne
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ (α i).ν)
  refine ⟨Finset.le_inf' hne _ fun i _ ↦ (α i).μ_nonneg,
    Finset.le_inf' hne _ fun i _ ↦ (α i).η_nonneg,
    le_trans (α ⟨0, hn⟩).ν_nonneg (Finset.le_sup' (f := fun i ↦ (α i).ν) (Finset.mem_univ _)), ?_⟩
  have hμ := Finset.inf'_le (f := fun i ↦ (α i).μ) hi₀
  have hη := Finset.inf'_le (f := fun i ↦ (α i).η) hi₀
  linarith [(α i₀).sum_le_one]

/-- The lower extreme picture fuzzy number
$\alpha^- = \langle \min_i \mu_{\alpha_i}, \min_i \eta_{\alpha_i}, \max_i \nu_{\alpha_i} \rangle$
associated with a nonempty tuple of PFNs. -/
noncomputable def pfnLowerBound {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) : PFN where
  μ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).μ)
  η := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).η)
  ν := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).ν)
  μ_nonneg := (pfnLowerBound_bounds hn α).1
  η_nonneg := (pfnLowerBound_bounds hn α).2.1
  ν_nonneg := (pfnLowerBound_bounds hn α).2.2.1
  sum_le_one := (pfnLowerBound_bounds hn α).2.2.2

/-- Positive membership degree of `pfnLowerBound`. -/
@[simp] lemma pfnLowerBound_μ {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnLowerBound hn α).μ =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).μ) := by
  rfl

/-- Neutral membership degree of `pfnLowerBound`. -/
@[simp] lemma pfnLowerBound_η {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnLowerBound hn α).η =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).η) := by
  rfl

/-- Negative membership degree of `pfnLowerBound`. -/
@[simp] lemma pfnLowerBound_ν {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnLowerBound hn α).ν =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).ν) := by
  rfl

/-- `pfnLowerBound hn α` componentwise minorizes every input `α i`. -/
theorem pfnLowerBound_compLE {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) (i : Fin n) :
    (pfnLowerBound hn α).compLE (α i) :=
  PFN.compLE_iff.mpr ⟨Finset.inf'_le (f := fun j ↦ (α j).μ) (Finset.mem_univ i),
    Finset.inf'_le (f := fun j ↦ (α j).η) (Finset.mem_univ i),
    Finset.le_sup' (f := fun j ↦ (α j).ν) (Finset.mem_univ i)⟩

private lemma pfnUpperBound_bounds {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    0 ≤ Finset.univ.sup' hne (fun i ↦ (α i).μ) ∧
    0 ≤ 1 - (Finset.univ.sup' hne (fun i ↦ (α i).μ) +
      Finset.univ.inf' hne (fun i ↦ (α i).ν)) ∧
    0 ≤ Finset.univ.inf' hne (fun i ↦ (α i).ν) ∧
    Finset.univ.sup' hne (fun i ↦ (α i).μ) +
      (1 - (Finset.univ.sup' hne (fun i ↦ (α i).μ) +
        Finset.univ.inf' hne (fun i ↦ (α i).ν))) +
      Finset.univ.inf' hne (fun i ↦ (α i).ν) ≤ 1 := by
  intro hne
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ (α i).μ)
  have hν := Finset.inf'_le (f := fun i ↦ (α i).ν) hi₀
  refine ⟨le_trans (α ⟨0, hn⟩).μ_nonneg (Finset.le_sup' (f := fun i ↦ (α i).μ) (Finset.mem_univ _)),
    ?_, Finset.le_inf' hne _ fun i _ ↦ (α i).ν_nonneg, by linarith⟩
  linarith [(α i₀).η_nonneg, (α i₀).sum_le_one]

/-- The upper extreme picture fuzzy number
$\alpha^+ = \langle \max_i \mu_{\alpha_i}, 1 - (\max_i \mu_{\alpha_i} + \min_i \nu_{\alpha_i}),
\min_i \nu_{\alpha_i} \rangle$ associated with a nonempty tuple of PFNs. -/
noncomputable def pfnUpperBound {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) : PFN where
  μ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).μ)
  η := 1 - (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).μ) +
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).ν))
  ν := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).ν)
  μ_nonneg := (pfnUpperBound_bounds hn α).1
  η_nonneg := (pfnUpperBound_bounds hn α).2.1
  ν_nonneg := (pfnUpperBound_bounds hn α).2.2.1
  sum_le_one := (pfnUpperBound_bounds hn α).2.2.2

/-- Positive membership degree of `pfnUpperBound`. -/
@[simp] lemma pfnUpperBound_μ {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnUpperBound hn α).μ =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).μ) := by
  rfl

/-- Neutral membership degree of `pfnUpperBound`. -/
@[simp] lemma pfnUpperBound_η {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnUpperBound hn α).η =
      1 - (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).μ) +
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).ν)) := by
  rfl

/-- Negative membership degree of `pfnUpperBound`. -/
@[simp] lemma pfnUpperBound_ν {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnUpperBound hn α).ν =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (α i).ν) := by
  rfl

/-- The second accuracy function of `pfnUpperBound` equals $1$. -/
lemma pfnUpperBound_acc₂ {n : ℕ} (hn : 0 < n) (α : Fin n → PFN) :
    (pfnUpperBound hn α).acc₂ = 1 := by
  rw [PFN.acc₂_apply, pfnUpperBound_μ, pfnUpperBound_η, pfnUpperBound_ν]; ring

/-- General unconditional boundedness of `weightedOffDiagBM` when positive off-diagonal weights sum
to $1$. -/
theorem weightedOffDiagBM_bounded (T : TNorm) (hT : T.IsStrict) {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, i ≠ j → 0 < w i j) (hsum : (∑ x ∈ offDiagPairs n, w x.1 x.2) = 1)
    (α : Fin n → PFN) :
    (pfnLowerBound (Nat.zero_lt_of_lt hn) α).wuLE (weightedOffDiagBM T hT p q w α) ∧
    (weightedOffDiagBM T hT p q w α).wuLE (pfnUpperBound (Nat.zero_lt_of_lt hn) α) := by
  let hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  constructor
  · rw [← weightedOffDiagBM_idempotent T hT hn hp hq hw hsum (pfnLowerBound hn₀ α)]
    refine weightedOffDiagBM_mono T hT hp hq hw (fun i ↦ pfnLowerBound_compLE hn₀ α i) ?_
    rintro ⟨_, _, _, hi0, _⟩ k
    have hsup0 : (pfnLowerBound hn₀ α).ν = 0 := hi0
    have hk_le : (α k).ν ≤ 0 := by
      have := Finset.le_sup' (s := Finset.univ) (f := fun j ↦ (α j).ν) (Finset.mem_univ k)
      linarith [pfnLowerBound_ν hn₀ α, hsup0]
    linarith [(α k).ν_nonneg]
  · let A := weightedOffDiagBM T hT p q w α
    let U := pfnUpperBound hn₀ α
    have hAμ : A.μ ≤ U.μ := by
      have h1 : A.μ ≤ (weightedOffDiagBM T hT p q w (fun _ ↦ U)).μ :=
        weightedOffDiagBM_μ_mono T hT hp hq hw fun i ↦
          Finset.le_sup' (f := fun j ↦ (α j).μ) (Finset.mem_univ i)
      rwa [weightedOffDiagBM_idempotent T hT hn hp hq hw hsum U] at h1
    have hUν : U.ν ≤ A.ν := by
      have h1 : (weightedOffDiagBM T hT p q w (fun _ ↦ U)).ν ≤ A.ν :=
        weightedOffDiagBM_ν_anti T hT hp hq hw fun i ↦
          Finset.inf'_le (f := fun j ↦ (α j).ν) (Finset.mem_univ i)
      rwa [weightedOffDiagBM_idempotent T hT hn hp hq hw hsum U] at h1
    have hscore_le : A.score ≤ U.score := by rw [PFN.score_apply, PFN.score_apply]; linarith
    rcases hscore_le.lt_or_eq with hscore_lt | hscore_eq
    · exact PFN.wuLE_of_score_lt hscore_lt
    have hμ_eq : A.μ = U.μ := by rw [PFN.score_apply, PFN.score_apply] at hscore_eq; linarith
    have hν_eq : A.ν = U.ν := by rw [PFN.score_apply, PFN.score_apply] at hscore_eq; linarith
    have hacc₁_eq : A.acc₁ = U.acc₁ := by simp [PFN.acc₁_apply, hμ_eq, hν_eq]
    have hacc₂_le : A.acc₂ ≤ U.acc₂ := by
      rw [pfnUpperBound_acc₂ hn₀ α, PFN.acc₂_apply]; exact A.sum_le_one
    rcases hacc₂_le.lt_or_eq with hacc₂_lt | hacc₂_eq
    · rw [PFN.wuLE_iff]; left; rw [PFN.wuLT_iff]
      exact Or.inr ⟨hscore_eq, Or.inr ⟨hacc₁_eq, hacc₂_lt⟩⟩
    · rw [PFN.wuLE_iff]
      exact Or.inr (PFN.ext_of_score_acc hscore_eq hacc₁_eq hacc₂_eq)

end Papers.arxiv_2301_01192

end
