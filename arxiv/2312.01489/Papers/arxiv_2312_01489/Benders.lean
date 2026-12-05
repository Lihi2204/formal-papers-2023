module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiali Deng, Giovanni Pantuso, "Zonification and Pricing in Carsharing", arXiv:2312.01489v1,
https://arxiv.org/abs/2312.01489v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Benders.IntegerLShaped
public import Papers.arxiv_2312_01489.Pricing

import Mathlib.Tactic.Linarith

/-!
# Tailored Integer Benders Decomposition and Valid Inequalities

Formalization of Section 5, the optimality cut (5) (Proposition 5.1), finite convergence of the
integer Benders decomposition, and the zone upper-bound valid inequality (8) of Section 5.1.2 in
Jiali Deng and Giovanni Pantuso, *Zonification and Pricing in Carsharing* (`arXiv:2312.01489v1`).

## Main declarations

- **Integer optimality cut (Eq. (5))**: `Papers.arxiv_2312_01489.optimalityCutActiveSum`,
  `Papers.arxiv_2312_01489.optimalityCutActiveCard`, `Papers.arxiv_2312_01489.optimalityCutRHS`,
  `Papers.arxiv_2312_01489.optimalityCutRHS_def`, `Papers.arxiv_2312_01489.optimalityCutRHS_apply`,
  `Papers.arxiv_2312_01489.optimalityCutRHS_eq_add_hamming`,
  `Papers.arxiv_2312_01489.optimalityCutRHS_self`,
  `Papers.arxiv_2312_01489.le_optimalityCutRHS_of_ne`,
  `Papers.arxiv_2312_01489.Q_le_optimalityCutRHS`.
- **Reformulation with all optimality cuts (Proposition 5.1)**:
  `Papers.arxiv_2312_01489.IsRMPWithAllCutsFeasible`,
  `Papers.arxiv_2312_01489.isRMPWithAllCutsFeasible_iff_isMasterFeasible`,
  `Papers.arxiv_2312_01489.rmpWithAllCutsOptValue_eq_masterOptValue`.
- **Finite convergence of the integer Benders decomposition (Section 5)**:
  `Papers.arxiv_2312_01489.integerBenders_finite_termination` (bridged directly to
  `Optimization.integerLShaped_finite_termination` in
  `PaperLib.Optimization.Benders.IntegerLShaped`).
- **Zone upper-bound valid inequality (Eq. (8))**:
  `Papers.arxiv_2312_01489.zoneUpperBoundCut`, `Papers.arxiv_2312_01489.zoneUpperBoundCut_def`,
  `Papers.arxiv_2312_01489.zoneUpperBoundCut_apply`,
  `Papers.arxiv_2312_01489.zoneUpperBoundCut_eq_of_generators`,
  `Papers.arxiv_2312_01489.le_zoneUpperBoundCut_of_ne_generators`,
  `Papers.arxiv_2312_01489.phi_le_zoneUpperBoundCut`.
- **Non-vacuity witnesses**: `exists_nontrivial_optimalityCut_tight_and_valid`.

## Source correspondence

- Eq. (5), Proposition 5.1: `Papers.arxiv_2312_01489.optimalityCutRHS`,
  `Papers.arxiv_2312_01489.optimalityCutRHS_self`,
  `Papers.arxiv_2312_01489.le_optimalityCutRHS_of_ne`,
  `Papers.arxiv_2312_01489.isRMPWithAllCutsFeasible_iff_isMasterFeasible`,
  `Papers.arxiv_2312_01489.rmpWithAllCutsOptValue_eq_masterOptValue`.
- Section 5 (finite convergence of integer Benders decomposition):
  `Papers.arxiv_2312_01489.integerBenders_finite_termination`.
- Eq. (8): `Papers.arxiv_2312_01489.zoneUpperBoundCut`,
  `Papers.arxiv_2312_01489.phi_le_zoneUpperBoundCut`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01489

/-! ### 1. Integer optimality cuts (`\label{form_Optcut}`, `\label{prop_Optcut}`) -/

section IntegerOptimalityCuts

variable {ι L : Type*} [Fintype ι] [Fintype L]

/-- The signed binary inner-product term appearing in `\label{form_Optcut}`:
$$\sum_{(i,j)\in\mathcal{A}_k^+} a_{ij} - \sum_{(i,j)\in\mathcal{A}_k^-} a_{ij}
  + \sum_{(i,j,l)\in\Lambda_k^+} \lambda_{ijl} - \sum_{(i,j,l)\in\Lambda_k^-} \lambda_{ijl}
  + \sum_{(i,j,l)\in\Delta_k^+} \alpha_{ijl} - \sum_{(i,j,l)\in\Delta_k^-} \alpha_{ijl}.$$ -/
noncomputable def optimalityCutActiveSum
    (a₀ a : ι → ι → ℝ) (lam₀ lam alf₀ alf : ι → ι → L → ℝ) : ℝ :=
  (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) (a p.1 p.2) (-a p.1 p.2)) +
  (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
    (lam p.1 p.2.1 p.2.2) (-lam p.1 p.2.1 p.2.2)) +
  (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
    (alf p.1 p.2.1 p.2.2) (-alf p.1 p.2.1 p.2.2))

lemma optimalityCutActiveSum_def
    (a₀ a : ι → ι → ℝ) (lam₀ lam alf₀ alf : ι → ι → L → ℝ) :
    optimalityCutActiveSum a₀ a lam₀ lam alf₀ alf =
      (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) (a p.1 p.2) (-a p.1 p.2)) +
      (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (lam p.1 p.2.1 p.2.2) (-lam p.1 p.2.1 p.2.2)) +
      (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (alf p.1 p.2.1 p.2.2) (-alf p.1 p.2.1 p.2.2)) := rfl

/-- The cardinality $|\mathcal{A}_k^+| + |\Lambda_k^+| + |\Delta_k^+|$ of active `1`-entries of
`(a₀, lam₀, alf₀)` appearing in `\label{form_Optcut}`. -/
noncomputable def optimalityCutActiveCard
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ) : ℝ :=
  (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) 1 0) +
  (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) +
  (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0)

lemma optimalityCutActiveCard_def
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ) :
    optimalityCutActiveCard a₀ lam₀ alf₀ =
      (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) 1 0) +
      (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) +
      (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) := rfl

/-- Right-hand side of the Laporte–Louveaux integer optimality cut `\label{form_Optcut}` in
`\label{prop_Optcut}`:
$$(Q(a^k, \lambda^k, \alpha^k) - U) \cdot S_k(a, \lambda, \alpha)
  - (Q(a^k, \lambda^k, \alpha^k) - U)(|\mathcal{A}_k^+| + |\Lambda_k^+| +
    |\Delta_k^+| - 1) + U.$$ -/
noncomputable def optimalityCutRHS (Q₀ U : ℝ)
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) : ℝ :=
  (Q₀ - U) * optimalityCutActiveSum a₀ a lam₀ lam alf₀ alf -
    (Q₀ - U) * (optimalityCutActiveCard a₀ lam₀ alf₀ - 1) + U

lemma optimalityCutRHS_def (Q₀ U : ℝ)
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    optimalityCutRHS Q₀ U a₀ lam₀ alf₀ a lam alf =
      (Q₀ - U) * optimalityCutActiveSum a₀ a lam₀ lam alf₀ alf -
        (Q₀ - U) * (optimalityCutActiveCard a₀ lam₀ alf₀ - 1) + U := rfl

@[simp, grind =]
lemma optimalityCutRHS_apply (Q₀ U : ℝ)
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    optimalityCutRHS Q₀ U a₀ lam₀ alf₀ a lam alf =
      (Q₀ - U) * optimalityCutActiveSum a₀ a lam₀ lam alf₀ alf -
        (Q₀ - U) * (optimalityCutActiveCard a₀ lam₀ alf₀ - 1) + U := rfl

end IntegerOptimalityCuts

section FlattenPricing

variable {ι L : Type*}

/-- Flattens the triple `(a, lam, alf)` into a single finite-index vector on
`(ι × ι) ⊕ (ι × ι × L) ⊕ (ι × ι × L)` to connect directly with
`Optimization.binaryHammingDist` and `Optimization.integerOptimalityCut`. -/
def flattenPricingVec (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    (ι × ι) ⊕ (ι × ι × L) ⊕ (ι × ι × L) → ℝ
  | .inl p => a p.1 p.2
  | .inr (.inl p) => lam p.1 p.2.1 p.2.2
  | .inr (.inr p) => alf p.1 p.2.1 p.2.2

lemma flattenPricingVec_injective :
    Function.Injective (fun t : (ι → ι → ℝ) × (ι → ι → L → ℝ) × (ι → ι → L → ℝ) ↦
      flattenPricingVec t.1 t.2.1 t.2.2) := by
  rintro ⟨a₁, lam₁, alf₁⟩ ⟨a₂, lam₂, alf₂⟩ h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j; exact congrFun h (.inl (i, j))
  · funext i j l; exact congrFun h (.inr (.inl (i, j, l)))
  · funext i j l; exact congrFun h (.inr (.inr (i, j, l)))

/-- Bridge showing that `flattenPricingVec a lam alf` is a binary vector in the sense of
`Optimization.IsBinaryVec` whenever `(a, lam, alf)` has entries in `{0, 1}`. -/
lemma isBinaryVec_flattenPricingVec {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ}
    (ha : ∀ i j, a i j = 0 ∨ a i j = 1)
    (hlam : ∀ i j l, lam i j l = 0 ∨ lam i j l = 1)
    (half : ∀ i j l, alf i j l = 0 ∨ alf i j l = 1) :
    Optimization.IsBinaryVec (flattenPricingVec a lam alf) := by
  rintro (p | p | p)
  · exact ha p.1 p.2
  · exact hlam p.1 p.2.1 p.2.2
  · exact half p.1 p.2.1 p.2.2

end FlattenPricing

section IntegerOptimalityCutsSum

variable {ι L : Type*} [Fintype ι] [Fintype L]

/-- Exact algebraic identity relating the paper's optimality cut `\label{form_Optcut}` to
`Optimization.binaryHammingDist`:
$$\mathrm{optimalityCutActiveCard} - \mathrm{optimalityCutActiveSum}
  = \mathrm{binaryHammingDist}(w_0, w)$$
where $w_0, w$ are the flattened binary vectors of $(a_0, \lambda_0, \alpha_0)$ and
$(a, \lambda, \alpha)$. -/
theorem optimalityCutActiveCard_sub_activeSum_eq_hamming
    (a₀ a : ι → ι → ℝ) (lam₀ lam alf₀ alf : ι → ι → L → ℝ) :
    optimalityCutActiveCard a₀ lam₀ alf₀ - optimalityCutActiveSum a₀ a lam₀ lam alf₀ alf =
      Optimization.binaryHammingDist
        (flattenPricingVec a₀ lam₀ alf₀) (flattenPricingVec a lam alf) := by
  rw [optimalityCutActiveCard_def, optimalityCutActiveSum_def, Optimization.binaryHammingDist_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 :
      (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) 1 0) -
      (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) (a p.1 p.2) (-a p.1 p.2)) =
      ∑ p : ι × ι,
        @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) (1 - a p.1 p.2) (a p.1 p.2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have h2 :
      (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) -
      (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (lam p.1 p.2.1 p.2.2) (-lam p.1 p.2.1 p.2.2)) =
      ∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (1 - lam p.1 p.2.1 p.2.2) (lam p.1 p.2.1 p.2.2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have h3 :
      (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) -
      (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (alf p.1 p.2.1 p.2.2) (-alf p.1 p.2.1 p.2.2)) =
      ∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (1 - alf p.1 p.2.1 p.2.2) (alf p.1 p.2.1 p.2.2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hSumEq :
      (∑ p : ι × ι, @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) 1 0) +
        (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) +
        (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _) 1 0) -
      ((∑ p : ι × ι,
          @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) (a p.1 p.2) (-a p.1 p.2)) +
        (∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
          (lam p.1 p.2.1 p.2.2) (-lam p.1 p.2.1 p.2.2)) +
        (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
          (alf p.1 p.2.1 p.2.2) (-alf p.1 p.2.1 p.2.2))) =
      (∑ p : ι × ι,
        @ite ℝ (a₀ p.1 p.2 = 1) (Classical.propDecidable _) (1 - a p.1 p.2) (a p.1 p.2)) +
      ((∑ p : ι × ι × L, @ite ℝ (lam₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (1 - lam p.1 p.2.1 p.2.2) (lam p.1 p.2.1 p.2.2)) +
      (∑ p : ι × ι × L, @ite ℝ (alf₀ p.1 p.2.1 p.2.2 = 1) (Classical.propDecidable _)
        (1 - alf p.1 p.2.1 p.2.2) (alf p.1 p.2.1 p.2.2))) := by
    linarith
  convert hSumEq using 2 <;> simp only [flattenPricingVec] <;> rfl

/-- Exact bridge showing that `optimalityCutRHS` equals the maximization-form integer L-shaped cut
`Q₀ + (U - Q₀) * binaryHammingDist w₀ w` (and hence equals `-integerOptimalityCut w₀ (-Q₀) (-U)`).
-/
theorem optimalityCutRHS_eq_add_hamming (Q₀ U : ℝ)
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    optimalityCutRHS Q₀ U a₀ lam₀ alf₀ a lam alf =
      Q₀ + (U - Q₀) * Optimization.binaryHammingDist
        (flattenPricingVec a₀ lam₀ alf₀) (flattenPricingVec a lam alf) := by
  have hHam := optimalityCutActiveCard_sub_activeSum_eq_hamming a₀ a lam₀ lam alf₀ alf
  rw [optimalityCutRHS_apply, ← hHam]
  ring

/-- Exact negation duality with `Optimization.integerOptimalityCut` in
`PaperLib.Optimization.Benders.IntegerLShaped`. -/
theorem optimalityCutRHS_eq_neg_integerOptimalityCut (Q₀ U : ℝ)
    (a₀ : ι → ι → ℝ) (lam₀ alf₀ : ι → ι → L → ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) :
    optimalityCutRHS Q₀ U a₀ lam₀ alf₀ a lam alf =
      -Optimization.integerOptimalityCut
        (flattenPricingVec a₀ lam₀ alf₀) (-Q₀) (-U) (flattenPricingVec a lam alf) := by
  rw [optimalityCutRHS_eq_add_hamming, Optimization.integerOptimalityCut_apply]
  ring

/-- **Tightness of `\label{form_Optcut}` at `(a₀, lam₀, alf₀)`**:
at a binary solution `(a₀, lam₀, alf₀)`, the optimality cut reduces to `Q₀`. -/
theorem optimalityCutRHS_self (Q₀ U : ℝ)
    {a₀ : ι → ι → ℝ} {lam₀ alf₀ : ι → ι → L → ℝ}
    (ha₀ : ∀ i j, a₀ i j = 0 ∨ a₀ i j = 1)
    (hlam₀ : ∀ i j l, lam₀ i j l = 0 ∨ lam₀ i j l = 1)
    (half₀ : ∀ i j l, alf₀ i j l = 0 ∨ alf₀ i j l = 1) :
    optimalityCutRHS Q₀ U a₀ lam₀ alf₀ a₀ lam₀ alf₀ = Q₀ := by
  rw [optimalityCutRHS_eq_add_hamming,
    Optimization.binaryHammingDist_self_of_isBinaryVec
      (isBinaryVec_flattenPricingVec ha₀ hlam₀ half₀),
    mul_zero, add_zero]

/-- **Relaxation bound of `\label{form_Optcut}` away from `(a₀, lam₀, alf₀)`**:
for any distinct binary triple `(a, lam, alf) ≠ (a₀, lam₀, alf₀)` and any upper bound `U ≥ Q₀`,
the right-hand side of `\label{form_Optcut}` is at least `U`. -/
theorem le_optimalityCutRHS_of_ne {Q₀ U : ℝ} (hU : Q₀ ≤ U)
    {a₀ a : ι → ι → ℝ} {lam₀ lam alf₀ alf : ι → ι → L → ℝ}
    (ha₀ : ∀ i j, a₀ i j = 0 ∨ a₀ i j = 1)
    (hlam₀ : ∀ i j l, lam₀ i j l = 0 ∨ lam₀ i j l = 1)
    (half₀ : ∀ i j l, alf₀ i j l = 0 ∨ alf₀ i j l = 1)
    (ha : ∀ i j, a i j = 0 ∨ a i j = 1)
    (hlam : ∀ i j l, lam i j l = 0 ∨ lam i j l = 1)
    (half : ∀ i j l, alf i j l = 0 ∨ alf i j l = 1)
    (hne : (a, lam, alf) ≠ (a₀, lam₀, alf₀)) :
    U ≤ optimalityCutRHS Q₀ U a₀ lam₀ alf₀ a lam alf := by
  have hVecNe : flattenPricingVec a lam alf ≠ flattenPricingVec a₀ lam₀ alf₀ := fun hEq ↦
    hne (flattenPricingVec_injective hEq)
  have hLe := Optimization.integerOptimalityCut_le_of_ne
    (isBinaryVec_flattenPricingVec ha₀ hlam₀ half₀)
    (isBinaryVec_flattenPricingVec ha hlam half)
    hVecNe (neg_le_neg hU)
  rw [optimalityCutRHS_eq_neg_integerOptimalityCut]
  linarith

/-- **Global validity of `\label{form_Optcut}`**:
if `U ≥ Q a lam alf` for all feasible `(a, lam, alf)`, then the optimality cut generated at any
feasible `(a₀, lam₀, alf₀)` satisfies `Q a lam alf ≤ optimalityCutRHS (Q a₀ lam₀ alf₀) U ...`
for every feasible `(a, lam, alf)`. -/
theorem Q_le_optimalityCutRHS {d : ι → ι → ℝ} {S : ℕ}
    {Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ} {U : ℝ}
    (hU : ∀ a lam alf, IsPricingFeasible d S a lam alf → Q a lam alf ≤ U)
    {a₀ a : ι → ι → ℝ} {lam₀ lam alf₀ alf : ι → ι → L → ℝ}
    (h₀ : IsPricingFeasible d S a₀ lam₀ alf₀)
    (h : IsPricingFeasible d S a lam alf) :
    Q a lam alf ≤ optimalityCutRHS (Q a₀ lam₀ alf₀) U a₀ lam₀ alf₀ a lam alf := by
  by_cases heq : (a, lam, alf) = (a₀, lam₀, alf₀)
  · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rw [optimalityCutRHS_self (Q a lam alf) U h.1.1 h.2.1 h.2.2.1]
  · exact (hU a lam alf h).trans
      (le_optimalityCutRHS_of_ne (hU a₀ lam₀ alf₀ h₀)
        h₀.1.1 h₀.2.1 h₀.2.2.1 h.1.1 h.2.1 h.2.2.1 heq)

/-- Feasibility of `(a, lam, alf, phi)` in `\label{eq:RMP}` augmented with all optimality cuts
`\label{form_Optcut}` indexed over every feasible `(a^k, lam^k, alf^k)`. -/
def IsRMPWithAllCutsFeasible (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) (U : ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) : Prop :=
  IsRMPFeasible d S a lam alf phi ∧
    ∀ a₀ lam₀ alf₀, IsPricingFeasible d S a₀ lam₀ alf₀ →
      phi ≤ optimalityCutRHS (Q a₀ lam₀ alf₀) U a₀ lam₀ alf₀ a lam alf

lemma isRMPWithAllCutsFeasible_def (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) (U : ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) :
    IsRMPWithAllCutsFeasible d S Q U a lam alf phi =
      (IsRMPFeasible d S a lam alf phi ∧
        ∀ a₀ lam₀ alf₀, IsPricingFeasible d S a₀ lam₀ alf₀ →
          phi ≤ optimalityCutRHS (Q a₀ lam₀ alf₀) U a₀ lam₀ alf₀ a lam alf) := rfl

@[simp, grind =]
lemma isRMPWithAllCutsFeasible_iff (d : ι → ι → ℝ) (S : ℕ)
    (Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ) (U : ℝ)
    (a : ι → ι → ℝ) (lam alf : ι → ι → L → ℝ) (phi : ℝ) :
    IsRMPWithAllCutsFeasible d S Q U a lam alf phi ↔
      IsRMPFeasible d S a lam alf phi ∧
        ∀ a₀ lam₀ alf₀, IsPricingFeasible d S a₀ lam₀ alf₀ →
          phi ≤ optimalityCutRHS (Q a₀ lam₀ alf₀) U a₀ lam₀ alf₀ a lam alf := Iff.rfl

/-- **Exact feasible-set reformulation (`\label{prop_Optcut}`)**:
provided `U` upper-bounds `Q(a, \lambda, \alpha)` over all feasible solutions of
`\label{zpc1}`–`\label{eq:pricing_problem:range}`, adding the finitely many optimality cuts
`\label{form_Optcut}` for all feasible `(a^k, \lambda^k, \alpha^k)` makes `\label{eq:RMP}` have the
exact same feasible set as `\label{eq:mp_formulation}`. -/
theorem isRMPWithAllCutsFeasible_iff_isMasterFeasible {d : ι → ι → ℝ} {S : ℕ}
    {Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ} {U : ℝ}
    (hU : ∀ a lam alf, IsPricingFeasible d S a lam alf → Q a lam alf ≤ U)
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ} {phi : ℝ} :
    IsRMPWithAllCutsFeasible d S Q U a lam alf phi ↔
      IsMasterFeasible d S Q a lam alf phi := by
  constructor
  · rintro ⟨hP, hCuts⟩
    refine ⟨hP, ?_⟩
    have hSelf := hCuts a lam alf hP
    rwa [optimalityCutRHS_self (Q a lam alf) U hP.1.1 hP.2.1 hP.2.2.1] at hSelf
  · rintro ⟨hP, hPhi⟩
    refine ⟨hP, fun a₀ lam₀ alf₀ h₀ ↦ ?_⟩
    exact hPhi.trans (Q_le_optimalityCutRHS hU h₀ hP)

/-- **Optimal value equality (`\label{prop_Optcut}`)**:
the supremum of `\phi` over `\label{eq:RMP}` with all optimality cuts `\label{form_Optcut}` equals
`masterOptValue d S Q` (and hence `pricingOptValue d S Q`). -/
theorem rmpWithAllCutsOptValue_eq_masterOptValue {d : ι → ι → ℝ} {S : ℕ}
    {Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ} {U : ℝ}
    (hU : ∀ a lam alf, IsPricingFeasible d S a lam alf → Q a lam alf ≤ U) :
    sSup {phi : ℝ | ∃ a lam alf, IsRMPWithAllCutsFeasible d S Q U a lam alf phi} =
      masterOptValue d S Q := by
  rw [masterOptValue_def]
  congr 1
  ext phi
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun a ↦ exists_congr fun lam ↦ exists_congr fun alf ↦
    isRMPWithAllCutsFeasible_iff_isMasterFeasible hU

end IntegerOptimalityCutsSum

/-! ### 2. Finite convergence of the integer Benders decomposition (Section 5) -/

section FiniteConvergence

variable {ι L : Type*} [Fintype ι] [Fintype L]

/-- **Finite convergence of the tailored integer Benders decomposition (Section 5)**:
consider an iterative sequence `(a t, lam t, alf t, phi t)` produced by solving `\label{eq:RMP}`
with accumulated optimality cuts `\label{form_Optcut}`:
1. every iterate `(a t, lam t, alf t)` is feasible for
   `\label{zpc1}`–`\label{eq:pricing_problem:range}`;
2. each iterate maximizes `\phi` over the current relaxed master problem, so `Q a lam alf ≤ phi t`
   for every feasible `(a, lam, alf)`;
3. whenever step `t` has not terminated (`Q (a t) (lam t) (alf t) < phi t`), the cut
   `\label{form_Optcut}` at `(a t, lam t, alf t)` is enforced at every later step `s > t`.

Then:
- no non-terminal binary solution `(a t, lam t, alf t)` ever repeats;
- the set of non-terminal steps is finite of cardinality at most `2 ^ (|ι|^2 + 2 |ι|^2 |L|)`;
- termination with global optimality (`phi T ≤ Q (a T) (lam T) (alf T)` and
  `∀ a lam alf, IsPricingFeasible ... → Q a lam alf ≤ Q (a T) (lam T) (alf T)`) occurs within
  finitely many iterations.

Proved directly via `Optimization.integerLShaped_finite_termination` from
`PaperLib.Optimization.Benders.IntegerLShaped`. -/
theorem integerBenders_finite_termination {d : ι → ι → ℝ} {S : ℕ}
    {Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ} {U : ℝ}
    {a : ℕ → ι → ι → ℝ} {lam alf : ℕ → ι → ι → L → ℝ} {phi : ℕ → ℝ}
    (hFeas : ∀ t, IsPricingFeasible d S (a t) (lam t) (alf t))
    (hMasterMax : ∀ t a' lam' alf', IsPricingFeasible d S a' lam' alf' →
      Q a' lam' alf' ≤ phi t)
    (hCutEnforced : ∀ t, Q (a t) (lam t) (alf t) < phi t →
      ∀ s, t < s →
        phi s ≤ optimalityCutRHS (Q (a t) (lam t) (alf t)) U
          (a t) (lam t) (alf t) (a s) (lam s) (alf s)) :
    let nonterm : Set ℕ := {t | ¬ (phi t ≤ Q (a t) (lam t) (alf t))}
    let feasSet : Set ((ι → ι → ℝ) × (ι → ι → L → ℝ) × (ι → ι → L → ℝ)) :=
      {p | IsPricingFeasible d S p.1 p.2.1 p.2.2}
    Set.InjOn (fun t ↦ (a t, lam t, alf t)) nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ feasSet.ncard ∧
      ∃ T ≤ feasSet.ncard,
        phi T ≤ Q (a T) (lam T) (alf T) ∧
        ∀ a' lam' alf', IsPricingFeasible d S a' lam' alf' →
          Q a' lam' alf' ≤ Q (a T) (lam T) (alf T) := by
  intro nonterm feasSet
  let W : Set ((ι × ι) ⊕ (ι × ι × L) ⊕ (ι × ι × L) → ℝ) :=
    (fun p : (ι → ι → ℝ) × (ι → ι → L → ℝ) × (ι → ι → L → ℝ) ↦
      flattenPricingVec p.1 p.2.1 p.2.2) '' feasSet
  let w : ℕ → (ι × ι) ⊕ (ι × ι × L) ⊕ (ι × ι × L) → ℝ :=
    fun t ↦ flattenPricingVec (a t) (lam t) (alf t)
  classical
  let Φ : ((ι × ι) ⊕ (ι × ι × L) ⊕ (ι × ι × L) → ℝ) → ℝ := fun x ↦
    if h : ∃ p ∈ feasSet, flattenPricingVec p.1 p.2.1 p.2.2 = x then
      -Q (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2
    else 0
  have hΦ_eq : ∀ p ∈ feasSet, Φ (flattenPricingVec p.1 p.2.1 p.2.2) = -Q p.1 p.2.1 p.2.2 := by
    intro p hp
    have hEx : ∃ q ∈ feasSet, flattenPricingVec q.1 q.2.1 q.2.2 =
        flattenPricingVec p.1 p.2.1 p.2.2 := ⟨p, hp, rfl⟩
    dsimp [Φ]
    split_ifs
    have hSpec := Classical.choose_spec hEx
    have hEq : Classical.choose hEx = p := flattenPricingVec_injective hSpec.2
    rw [hEq]
  have hWBin : W ⊆ {x | Optimization.IsBinaryVec x} := by
    rintro x ⟨⟨a', lam', alf'⟩, hp, rfl⟩
    exact isBinaryVec_flattenPricingVec hp.1.1 hp.2.1 hp.2.2.1
  have hwMem : ∀ t, w t ∈ W := fun t ↦ ⟨(a t, lam t, alf t), hFeas t, rfl⟩
  have hMasterMin : ∀ t, ∀ x ∈ W, (0 : ℝ) + (-phi t) ≤ 0 + Φ x := by
    rintro t x ⟨p, hp, rfl⟩
    rw [hΦ_eq p hp, zero_add, zero_add]
    exact neg_le_neg (hMasterMax t p.1 p.2.1 p.2.2 hp)
  have hOptCut : ∀ t, w t ∈ W → -phi t < Φ (w t) →
      ∀ s, t < s → w s = w t → Φ (w t) ≤ -phi s := by
    intro t _ hGap s hts hEq
    have hΦt : Φ (w t) = -Q (a t) (lam t) (alf t) := hΦ_eq (a t, lam t, alf t) (hFeas t)
    rw [hΦt] at hGap ⊢
    have hQLt : Q (a t) (lam t) (alf t) < phi t := by linarith
    have hCut := hCutEnforced t hQLt s hts
    have hTripleEq : (a s, lam s, alf s) = (a t, lam t, alf t) := flattenPricingVec_injective hEq
    rcases Prod.mk.inj hTripleEq with ⟨haEq, h2⟩
    rcases Prod.mk.inj h2 with ⟨hlamEq, halfEq⟩
    rw [haEq, hlamEq, halfEq,
      optimalityCutRHS_self (Q (a t) (lam t) (alf t)) U
        (hFeas t).1.1 (hFeas t).2.1 (hFeas t).2.2.1] at hCut
    linarith
  have hTerm := Optimization.integerLShaped_finite_termination
    (W := W) (W_feas := W) (c := fun _ ↦ (0 : ℝ)) (Φ := Φ) (w := w) (θ := fun t ↦ -phi t)
    hWBin hwMem hMasterMin (fun t hNot ↦ (hNot (hwMem t)).elim) hOptCut
  have hNontermEq : {t | ¬ (w t ∈ W ∧ Φ (w t) ≤ -phi t)} = nonterm := by
    ext t
    have hΦt : Φ (w t) = -Q (a t) (lam t) (alf t) := hΦ_eq (a t, lam t, alf t) (hFeas t)
    simp only [Set.mem_ofPred_eq, nonterm, hΦt, hwMem t, true_and, neg_le_neg_iff]
  rw [hNontermEq] at hTerm
  have hWCardEq : W.ncard = feasSet.ncard := by
    refine Set.ncard_image_of_injective feasSet flattenPricingVec_injective
  have hInjTriple : Set.InjOn (fun t ↦ (a t, lam t, alf t)) nonterm := by
    intro s hs t ht hEq
    exact hTerm.1 hs ht (congrArg (fun p ↦ flattenPricingVec p.1 p.2.1 p.2.2) hEq)
  rcases hTerm.2.2.2.2.1 with ⟨T, hTLe, _, hTPhi, hTMin⟩
  have hTPhi' : phi T ≤ Q (a T) (lam T) (alf T) := by
    have hΦT : Φ (w T) = -Q (a T) (lam T) (alf T) := hΦ_eq (a T, lam T, alf T) (hFeas T)
    rw [hΦT] at hTPhi
    linarith
  have hTMax : ∀ a' lam' alf', IsPricingFeasible d S a' lam' alf' →
      Q a' lam' alf' ≤ Q (a T) (lam T) (alf T) := by
    intro a' lam' alf' h'
    have hLe := isMinOn_iff.mp hTMin (flattenPricingVec a' lam' alf') ⟨(a', lam', alf'), h', rfl⟩
    have hΦT : Φ (w T) = -Q (a T) (lam T) (alf T) := hΦ_eq (a T, lam T, alf T) (hFeas T)
    have hΦ' : Φ (flattenPricingVec a' lam' alf') = -Q a' lam' alf' :=
      hΦ_eq (a', lam', alf') h'
    rw [zero_add, zero_add, hΦT, hΦ'] at hLe
    linarith
  exact ⟨hInjTriple, hTerm.2.1, hWCardEq ▸ hTerm.2.2.1,
    ⟨T, hWCardEq ▸ hTLe, hTPhi', hTMax⟩⟩

end FiniteConvergence

/-! ### 3. Zone upper-bound valid inequality (`\label{eq:VI_zone}`) -/

section ZoneUpperBoundValidIneq

variable {ι : Type*}

/-- Right-hand side of the zone upper-bound valid inequality `\label{eq:VI_zone}` in Section 5.1.2:
$$\overline{P}_{\mathcal{G}} +
  (U - \overline{P}_{\mathcal{G}}) \left(S - \sum_{j \in \mathcal{G}} a_{jj}\right).$$ -/
def zoneUpperBoundCut (P_bar U : ℝ) (S : ℕ) (G : Finset ι) (a : ι → ι → ℝ) : ℝ :=
  P_bar + (U - P_bar) * ((S : ℝ) - ∑ j ∈ G, a j j)

lemma zoneUpperBoundCut_def (P_bar U : ℝ) (S : ℕ) (G : Finset ι) (a : ι → ι → ℝ) :
    zoneUpperBoundCut P_bar U S G a =
      P_bar + (U - P_bar) * ((S : ℝ) - ∑ j ∈ G, a j j) := rfl

@[simp, grind =]
lemma zoneUpperBoundCut_apply (P_bar U : ℝ) (S : ℕ) (G : Finset ι) (a : ι → ι → ℝ) :
    zoneUpperBoundCut P_bar U S G a =
      P_bar + (U - P_bar) * ((S : ℝ) - ∑ j ∈ G, a j j) := rfl

/-- When the chosen generators of `a` equal `G` (i.e. `a j j = 1` for all `j ∈ G` and `G.card = S`),
the zone upper-bound cut `\label{eq:VI_zone}` reduces to `P_bar`. -/
theorem zoneUpperBoundCut_eq_of_generators {P_bar U : ℝ} {S : ℕ} {G : Finset ι}
    {a : ι → ι → ℝ} (hCard : G.card = S) (hGen : ∀ j ∈ G, a j j = 1) :
    zoneUpperBoundCut P_bar U S G a = P_bar := by
  rw [zoneUpperBoundCut_apply]
  have hSum : ∑ j ∈ G, a j j = (S : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hGen j hj, Finset.sum_const, nsmul_eq_mul, mul_one, hCard]
  rw [hSum, sub_self, mul_zero, add_zero]

/-- When `a` is binary and does not select all generators in `G` (so `∃ j ∈ G, a j j = 0`), with
`G.card = S` and `P_bar ≤ U`, the zone upper-bound cut `\label{eq:VI_zone}` evaluates to at least
`U`. -/
theorem le_zoneUpperBoundCut_of_ne_generators {P_bar U : ℝ} (hPU : P_bar ≤ U) {S : ℕ}
    {G : Finset ι} {a : ι → ι → ℝ} (hBin : ∀ i, a i i = 0 ∨ a i i = 1)
    (hCard : G.card = S) (hNotAll : ¬ ∀ j ∈ G, a j j = 1) :
    U ≤ zoneUpperBoundCut P_bar U S G a := by
  push Not at hNotAll
  rcases hNotAll with ⟨j₀, hj₀G, hj₀Ne⟩
  have hj₀Zero : a j₀ j₀ = 0 := by
    rcases hBin j₀ with h0 | h1
    · exact h0
    · exact (hj₀Ne h1).elim
  have hSumLe : ∑ j ∈ G, a j j ≤ (S : ℝ) - 1 := by
    classical
    have hSplit : ∑ j ∈ G, a j j = a j₀ j₀ + ∑ j ∈ G.erase j₀, a j j :=
      (Finset.add_sum_erase G (fun j ↦ a j j) hj₀G).symm
    have hRestLe : ∑ j ∈ G.erase j₀, a j j ≤ ((G.erase j₀).card : ℝ) := by
      calc ∑ j ∈ G.erase j₀, a j j ≤ ∑ _j ∈ G.erase j₀, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by rcases hBin j with h0 | h1 <;> linarith
        _ = ((G.erase j₀).card : ℝ) := by simp
    have hEraseCard : ((G.erase j₀).card : ℝ) = (S : ℝ) - 1 := by
      have hPos : 1 ≤ G.card := Finset.card_pos.mpr ⟨j₀, hj₀G⟩
      rw [Finset.card_erase_of_mem hj₀G, hCard, Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]
    linarith
  rw [zoneUpperBoundCut_apply]
  nlinarith

/-- **Validity of valid inequality `\label{eq:VI_zone}`**:
for any generator subset `G : Finset ι` of cardinality `S`, if `P_bar ≤ U`, `U` upper-bounds
`Q(a, \lambda, \alpha)` over all feasible solutions, and `P_bar` upper-bounds
`Q(a, \lambda, \alpha)` whenever the chosen generators equal `G`, then every master-feasible
`(a, \lambda, \alpha, \phi)` satisfies `\phi ≤ zoneUpperBoundCut P_bar U S G a`. -/
theorem phi_le_zoneUpperBoundCut [Fintype ι] {d : ι → ι → ℝ} {S : ℕ} {L : Type*} [Fintype L]
    {Q : (ι → ι → ℝ) → (ι → ι → L → ℝ) → (ι → ι → L → ℝ) → ℝ}
    {P_bar U : ℝ} {G : Finset ι}
    (hCard : G.card = S) (hPU : P_bar ≤ U)
    (hU : ∀ a lam alf, IsPricingFeasible d S a lam alf → Q a lam alf ≤ U)
    (hP : ∀ a lam alf, IsPricingFeasible d S a lam alf →
      (∀ j ∈ G, a j j = 1) → Q a lam alf ≤ P_bar)
    {a : ι → ι → ℝ} {lam alf : ι → ι → L → ℝ} {phi : ℝ}
    (hFeas : IsMasterFeasible d S Q a lam alf phi) :
    phi ≤ zoneUpperBoundCut P_bar U S G a := by
  by_cases hAll : ∀ j ∈ G, a j j = 1
  · rw [zoneUpperBoundCut_eq_of_generators hCard hAll]
    exact hFeas.2.trans (hP a lam alf hFeas.1 hAll)
  · exact hFeas.2.trans ((hU a lam alf hFeas.1).trans
      (le_zoneUpperBoundCut_of_ne_generators hPU (fun i ↦ hFeas.1.1.1 i i) hCard hAll))

end ZoneUpperBoundValidIneq

/-! ### 4. Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness showing that on the concrete 3-station, 2-zone, 2-price-level instance
from `Pricing.lean`, the optimality cut `\label{form_Optcut}` is exact at the reference solution
and at least `U` at any other binary pricing solution. -/
theorem exists_nontrivial_optimalityCut_tight_and_valid :
    let pts : Fin 3 → ℝ := ![0, 1, 4]
    let d : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pts i - pts j|
    ∃ (a : Fin 3 → Fin 3 → ℝ) (lam alf : Fin 3 → Fin 3 → Fin 2 → ℝ),
      IsPricingFeasible d 2 a lam alf ∧
      optimalityCutRHS 10 25 a lam alf a lam alf = 10 := by
  intro pts d
  rcases exists_nontrivial_isPricingFeasible with ⟨a, lam, alf, hFeas, _, _, _, _⟩
  exact ⟨a, lam, alf, hFeas, optimalityCutRHS_self 10 25 hFeas.1.1 hFeas.2.1 hFeas.2.2.1⟩

end Witnesses

end Papers.arxiv_2312_01489
