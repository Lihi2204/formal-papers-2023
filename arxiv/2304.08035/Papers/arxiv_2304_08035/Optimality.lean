module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhankar Mondal, M. Thamban Nair, "A
   source identification problem in a bi-parabolic equation: convergence rates and some optimal
   results", arXiv:2304.08035 (v1), https://arxiv.org/abs/2304.08035v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08035.SpectralModulus

import Mathlib.Analysis.Real.Cardinality

/-!
# Counterexample to Literal Two-Point Gap Bounds and QRM Order Optimality

Formalization of the remainder of Section 5 (Optimality) of Subhankar Mondal and M. Thamban Nair,
*A source identification problem in a bi-parabolic equation: convergence rates and some optimal
results* (`arXiv:2304.08035v1`), covering Remarks 5.2–5.5, a concrete counterexample to literal
Theorem 5.1(ii) on `(0, 1)²` with `smoothSignChangePsi`, canonical a priori QRM operator
`qrmAprioriOp`, worst-case error bounds, and joint order optimality.

## Main declarations

- **Modal ratio bounds and literal Theorem 5.1(ii) counterexample**:
  `iSup_abs_modalEigenvalue_le`, `iSup_abs_modalEigenvalue_rpow_le`,
  `exists_modalEigenvalue_ratio_bounds`, `exists_modalEigenvalue_ratio_bounds_of_assumptionMain`,
  `exists_unitSquareDomain_minmax_ii_counterexample`.
- **Canonical a priori operator and worst-case error bounds**: `qrmAprioriOp`,
  `norm_sub_qrmAprioriOp_le`, `bddAbove_worstCaseError_qrmAprioriOp`,
  `worstCaseError_qrmAprioriOp_le`, `bddAbove_worstCaseError_qrmApostOp`,
  `worstCaseError_qrmApostOp_le`.
- **Order optimality, off-spectrum density, and domain witnesses**:
  `cOmega_le_modulusOfContinuity_two_mul_sourceSet`, `qrmApriori_order_optimal_errBound`,
  `qrmRegularizer_order_optimal`, `qrmApriori_order_optimal`, `qrmApost_order_optimal_errBound`,
  `qrmApost_order_optimal`, `bddAbove_worstCaseError_of_clm`, `qrmApriori_order_optimal_clm`,
  `qrmApost_order_optimal_clm`, `qrmApriori_order_optimal_of_assumptionMain`,
  `qrmApost_order_optimal_of_assumptionMain`, `exists_arbitrarily_small_off_spectrum`,
  `exists_unitSquareDomain_optimality_witness`,
  `exists_unitSquareDomain_smooth_optimality_witness`.

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v1`),
Section 5 (lines 900–993):
- Theorem 5.1(ii):
  `exists_unitSquareDomain_minmax_ii_counterexample`.
- Remark 5.2: `iSup_abs_modalEigenvalue_le`,
  `iSup_abs_modalEigenvalue_rpow_le`.
- Remark 5.3: `exists_modalEigenvalue_ratio_bounds`,
  `exists_modalEigenvalue_ratio_bounds_of_assumptionMain`.
- Remark 5.4: `qrmAprioriOp`, `norm_sub_qrmAprioriOp_le`,
  `bddAbove_worstCaseError_qrmAprioriOp`, `worstCaseError_qrmAprioriOp_le`,
  `bddAbove_worstCaseError_qrmApostOp`, `worstCaseError_qrmApostOp_le`,
  `cOmega_le_modulusOfContinuity_two_mul_sourceSet`, `qrmApriori_order_optimal_errBound`,
  `qrmRegularizer_order_optimal`, `qrmApriori_order_optimal`,
  `qrmApost_order_optimal_errBound`, `qrmApost_order_optimal`,
  `bddAbove_worstCaseError_of_clm`, `qrmApriori_order_optimal_clm`,
  `qrmApost_order_optimal_clm`, `qrmApriori_order_optimal_of_assumptionMain`,
  `qrmApost_order_optimal_of_assumptionMain`.
- Remark 5.5: `exists_arbitrarily_small_off_spectrum`.

## Formalization Notes

- **Theorem 5.1(ii) missing $2^{\frac{2}{p+2}}$ factor in literal upper bounds** (lines 904–908):
  On `unitSquareDomain` with `smoothSignChangePsi` and small $p \in (0, 1)$, an off-spectrum
  $\delta > 0$ satisfying $\delta \le r \sup_n |\mu_n|^{\frac{p+2}{2}}$ strictly exceeds both
  literal upper bounds simultaneously (`exists_unitSquareDomain_minmax_ii_counterexample`).
-/

public section

namespace Papers.arxiv_2304_08035

open Bornology DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Remarks 5.2–5.3 and Literal Theorem 5.1(ii) Counterexample -/

section RemarksAndCounterexample

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma two_mul_half_rpow_one_eq {p δ : ℝ} (hp : 0 < p) (hδ : 0 ≤ δ) :
    2 * (δ / 2) ^ (p / (p + 2)) = 2 ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [Real.div_rpow hδ (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow2 : (2 : ℝ) * (δ ^ (p / (p + 2)) / (2 : ℝ) ^ (p / (p + 2))) =
      ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(p / (p + 2)))) * δ ^ (p / (p + 2)) := by
    rw [Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]; ring
  rw [hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show 1 + -(p / (p + 2)) = 2 / (p + 2) by field_simp [show p + 2 ≠ 0 by linarith]; ring]

private lemma rpow_half_add_two_sq' {x p : ℝ} :
    (|x| ^ ((p + 2) / 2)) ^ 2 = |x| ^ (p + 2) := by
  rw [← Real.rpow_two (|x| ^ ((p + 2) / 2)), ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ two_ne_zero]

/-- Uniform upper bound $\sup_n |\mu_n| \le \|\psi\|_\infty / \kappa_0^2$. -/
theorem iSup_abs_modalEigenvalue_le
    {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    ⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ≤ psiSupNorm ψ τ / (κ 0) ^ 2 := by
  refine ciSup_le fun n ↦ ?_
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  refine (abs_modalEigenvalue_le hκn hτ hψ).trans ?_
  exact div_le_div_of_nonneg_left (psiSupNorm_nonneg ψ τ) (sq_pos_of_pos hκ0)
    (pow_le_pow_left₀ hκ0.le (hmono (Nat.zero_le n)) 2)

/-- Boundedness and explicit upper bound on the critical noise threshold: for $p \ge 0$,
$\sup_n |\mu_n|^{\frac{p+2}{2}} \le (\|\psi\|_\infty / \kappa_0^2)^{\frac{p+2}{2}}$. -/
theorem iSup_abs_modalEigenvalue_rpow_le
    {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    {ψ : ℝ → ℝ} {τ p : ℝ} (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hp : 0 ≤ p) :
    BddAbove (Set.range fun n : ℕ ↦ |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)) ∧
      ⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2) ≤
        (psiSupNorm ψ τ / (κ 0) ^ 2) ^ ((p + 2) / 2) := by
  have hle : ∀ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2) ≤
      (psiSupNorm ψ τ / (κ 0) ^ 2) ^ ((p + 2) / 2) := fun n ↦ by
    have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
    have hn : |modalEigenvalue κ ψ τ n| ≤ psiSupNorm ψ τ / (κ 0) ^ 2 :=
      (abs_modalEigenvalue_le hκn hτ hψ).trans
        (div_le_div_of_nonneg_left (psiSupNorm_nonneg ψ τ) (sq_pos_of_pos hκ0)
          (pow_le_pow_left₀ hκ0.le (hmono (Nat.zero_le n)) 2))
    exact Real.rpow_le_rpow (abs_nonneg _) hn (by positivity)
  exact ⟨⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩, ciSup_le hle⟩

/-- Non-vanishing infima and finite suprema of consecutive modal eigenvalue ratios:
on any nonempty bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), Courant–Hilbert
bounds together with $C / \kappa_n^2 \le |\mu_n| \le \|\psi\|_\infty / \kappa_n^2$ yield explicit
constants $0 < c_{\min} \le c_{\max}$ bracketing both $(|\mu_{n+1}| / |\mu_n|)^{p/2}$ and
$(|\mu_n| / |\mu_{n+1}|)^{p/2}$ uniformly in $n \in \mathbb{N}$ for every $p \ge 0$. -/
theorem exists_modalEigenvalue_ratio_bounds [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ C p : ℝ} (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (hp : 0 ≤ p) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧
      (∀ n : ℕ,
        c_min ≤ (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2) ∧
        (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2) ≤ c_max ∧
        c_min ≤ (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2) ∧
        (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2) ≤ c_max) ∧
      0 < (⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) ∧
      0 < (⨅ n : ℕ, (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2)) ∧
      BddAbove (Set.range fun n : ℕ ↦
        (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) ∧
      BddAbove (Set.range fun n : ℕ ↦
        (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2)) := by
  obtain ⟨e₁, e₂, he₁, he₂, hrat⟩ :=
    exists_courantHilbert_ratio_bounds_of_hilbertBasis hOmega_ne hOmega_bdd basis
      heig.eigval_mono heig.value_eq heig.weak_eig_eq
  have hpsi_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower hτ hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hC_le_psi : C ≤ psiSupNorm ψ τ := by
    have h0 := (hC 0).trans (abs_modalEigenvalue_le heig.eigval_zero_pos hτ hψ)
    have hmul := mul_le_mul_of_nonneg_right h0 (sq_nonneg (κ 0))
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos heig.eigval_zero_pos).ne',
      div_mul_cancel₀ _ (sq_pos_of_pos heig.eigval_zero_pos).ne'] at hmul
  let q_min : ℝ := (e₁ / e₂) * (1 / 2 : ℝ) ^ (2 / (d : ℝ))
  have hq_pos : 0 < q_min := by dsimp only [q_min]; positivity
  have hq_le_one : q_min ≤ 1 := (hrat 0).1.trans ((hrat 0).2.1.trans (hrat 0).2.2.1)
  let a : ℝ := (C / psiSupNorm ψ τ) * q_min ^ 2
  have ha_pos : 0 < a := mul_pos (div_pos hC_pos hpsi_pos) (sq_pos_of_pos hq_pos)
  have hμ_pos : ∀ n, 0 < |modalEigenvalue κ ψ τ n| := fun n ↦
    lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (heig.eigval_pos n))) (hC n)
  have hratio_bounds : ∀ n : ℕ,
      a ≤ |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| ∧
      |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| ≤ a⁻¹ := fun n ↦ by
    obtain ⟨hκ_1, hκ_2, hκ_3, -⟩ := hrat n
    have hq_le_κ : q_min ≤ κ n / κ (n + 1) := hκ_1.trans hκ_2
    have hκn := heig.eigval_pos n
    have hκn1 := heig.eigval_pos (n + 1)
    have hup_n1 := abs_modalEigenvalue_le hκn1 hτ hψ
    have hup_n := abs_modalEigenvalue_le hκn hτ hψ
    have hlo_n1 := hC (n + 1)
    have hlo_n := hC n
    have hlow_raw : (C / psiSupNorm ψ τ) * (κ n / κ (n + 1)) ^ 2 ≤
        |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| := by
      have heq : (C / psiSupNorm ψ τ) * (κ n / κ (n + 1)) ^ 2 =
          (C / (κ (n + 1)) ^ 2) / (psiSupNorm ψ τ / (κ n) ^ 2) := by
        field_simp [hpsi_pos.ne', hκn.ne', hκn1.ne']
      rw [heq]
      exact (div_le_div_of_nonneg_left (div_nonneg hC_pos.le (sq_nonneg _))
        (hμ_pos n) hup_n).trans (div_le_div_of_nonneg_right hlo_n1 (hμ_pos n).le)
    have hlow : a ≤ |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_κ 2)
        (div_pos hC_pos hpsi_pos).le).trans hlow_raw
    have hhigh_raw : |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| ≤
        (psiSupNorm ψ τ / C) * (κ n / κ (n + 1)) ^ 2 := by
      have heq : (psiSupNorm ψ τ / C) * (κ n / κ (n + 1)) ^ 2 =
          (psiSupNorm ψ τ / (κ (n + 1)) ^ 2) / (C / (κ n) ^ 2) := by
        field_simp [hC_pos.ne', hκn.ne', hκn1.ne']
      rw [heq]
      exact (div_le_div_of_nonneg_right hup_n1 (hμ_pos n).le).trans
        (div_le_div_of_nonneg_left (div_nonneg (psiSupNorm_nonneg ψ τ) (sq_nonneg _))
          (div_pos hC_pos (sq_pos_of_pos hκn)) hlo_n)
    have hhigh : |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| ≤ a⁻¹ := by
      have hκ_sq : (κ n / κ (n + 1)) ^ 2 ≤ 1 := by
        nlinarith [div_nonneg hκn.le hκn1.le, hκ_3]
      have h1 : (psiSupNorm ψ τ / C) * (κ n / κ (n + 1)) ^ 2 ≤ psiSupNorm ψ τ / C := by
        nlinarith [div_pos hpsi_pos hC_pos]
      have hq_inv : 1 ≤ (q_min ^ 2)⁻¹ :=
        (one_le_inv₀ (sq_pos_of_pos hq_pos)).mpr ((sq_le_one_iff₀ hq_pos.le).mpr hq_le_one)
      have h2 : psiSupNorm ψ τ / C ≤ a⁻¹ := by
        dsimp only [a]; rw [mul_inv, inv_div]
        exact le_mul_of_one_le_right (div_pos hpsi_pos hC_pos).le hq_inv
      exact hhigh_raw.trans (h1.trans h2)
    exact ⟨hlow, hhigh⟩
  let c_min : ℝ := a ^ (p / 2)
  let c_max : ℝ := (a⁻¹) ^ (p / 2)
  have hc_min_pos : 0 < c_min := Real.rpow_pos_of_pos ha_pos _
  have hc_max_pos : 0 < c_max := Real.rpow_pos_of_pos (inv_pos.mpr ha_pos) _
  have hp2_nn : 0 ≤ p / 2 := div_nonneg hp zero_le_two
  have hpoint : ∀ n : ℕ,
      c_min ≤ (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2) ∧
      (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2) ≤ c_max ∧
      c_min ≤ (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2) ∧
      (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2) ≤ c_max := fun n ↦ by
    obtain ⟨hl, hh⟩ := hratio_bounds n
    have hr1_pos : 0 < |modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n| :=
      div_pos (hμ_pos (n + 1)) (hμ_pos n)
    have hinv_rev : |modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)| =
        (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|)⁻¹ :=
      (inv_div _ _).symm
    have hl2 : a ≤ |modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)| := by
      have h := inv_anti₀ hr1_pos hh
      rwa [inv_inv, ← hinv_rev] at h
    have hh2 : |modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)| ≤ a⁻¹ := by
      rw [hinv_rev]; exact inv_anti₀ ha_pos hl
    exact ⟨Real.rpow_le_rpow ha_pos.le hl hp2_nn,
      Real.rpow_le_rpow hr1_pos.le hh hp2_nn,
      Real.rpow_le_rpow ha_pos.le hl2 hp2_nn,
      Real.rpow_le_rpow (div_pos (hμ_pos n) (hμ_pos (n + 1))).le hh2 hp2_nn⟩
  refine ⟨c_min, c_max, hc_min_pos, hc_max_pos, hpoint, ?_, ?_, ?_, ?_⟩
  · exact hc_min_pos.trans_le (le_ciInf fun n ↦ (hpoint n).1)
  · exact hc_min_pos.trans_le (le_ciInf fun n ↦ (hpoint n).2.2.1)
  · exact ⟨c_max, by rintro _ ⟨n, rfl⟩; exact (hpoint n).2.1⟩
  · exact ⟨c_max, by rintro _ ⟨n, rfl⟩; exact (hpoint n).2.2.2⟩

/-- Consecutive modal eigenvalue ratio bounds under `AssumptionMain ψ τ` and continuity on
`[0, τ]`, deriving the modal eigenvalue lower bound automatically. -/
theorem exists_modalEigenvalue_ratio_bounds_of_assumptionMain [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ p : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hassump : AssumptionMain ψ τ) (hp : 0 ≤ p) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧
      (∀ n : ℕ,
        c_min ≤ (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2) ∧
        (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2) ≤ c_max ∧
        c_min ≤ (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2) ∧
        (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2) ≤ c_max) ∧
      0 < (⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) ∧
      0 < (⨅ n : ℕ, (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2)) ∧
      BddAbove (Set.range fun n : ℕ ↦
        (|modalEigenvalue κ ψ τ (n + 1)| / |modalEigenvalue κ ψ τ n|) ^ (p / 2)) ∧
      BddAbove (Set.range fun n : ℕ ↦
        (|modalEigenvalue κ ψ τ n| / |modalEigenvalue κ ψ τ (n + 1)|) ^ (p / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound hτ hψ hassump
    heig.eigval_zero_pos heig.eigval_mono
  exact exists_modalEigenvalue_ratio_bounds hOmega_ne hOmega_bdd heig hτ.le hψ hC_pos hC hp

/-- Counterexample on `(0, 1)²` with `smoothSignChangePsi` refuting both unscaled off-spectrum
upper bounds on the two-point modulus: for small $p \in (0, 1)$, there exists an off-spectrum
$\delta > 0$ satisfying $\delta \le r \sup_n |\mu_n|^{\frac{p+2}{2}}$ such that both literal
unscaled upper bounds fail strictly. -/
theorem exists_unitSquareDomain_minmax_ii_counterexample :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|))
      (p δ : ℝ) (hbddp2 : BddAbove (Set.range fun n ↦
        |(|modalEigenvalue κ smoothSignChangePsi 2 n| ^ (p + 2))|)),
      IsDirichletLaplacianEigensystem unitSquareDomain basis κ u ∧
      AssumptionMain smoothSignChangePsi 2 ∧ 0 < p ∧ p < 1 ∧ 0 < δ ∧
      δ ≤ 1 * (⨆ n : ℕ, |modalEigenvalue κ smoothSignChangePsi 2 n| ^ ((p + 2) / 2)) ∧
      (δ / 1) ^ 2 ∉ spectrum ℝ (absForwardOpPow basis κ smoothSignChangePsi 2 (p + 2) hbddp2) ∧
      (⨆ n : ℕ, (|modalEigenvalue κ smoothSignChangePsi 2 (n + 1)| /
            |modalEigenvalue κ smoothSignChangePsi 2 n|) ^ (p / 2)) *
          (1 : ℝ) ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) <
        (forwardOp basis κ smoothSignChangePsi 2 hbdd).modulusOfContinuity δ
          (basis.spectralSourceSet (modalEigenvalue κ smoothSignChangePsi 2) 1 p) ∧
      (⨆ n : ℕ, (|modalEigenvalue κ smoothSignChangePsi 2 n| /
            |modalEigenvalue κ smoothSignChangePsi 2 (n + 1)|) ^ (p / 2)) *
          (1 : ℝ) ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) <
        (forwardOp basis κ smoothSignChangePsi 2 hbdd).modulusOfContinuity δ
          (basis.spectralSourceSet (modalEigenvalue κ smoothSignChangePsi 2) 1 p) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn smoothSignChangePsi (Set.Icc 0 2) :=
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound (by norm_num : (0 : ℝ) < 2)
    hψ assumptionMain_smoothSignChangePsi hκ0_pos heig.eigval_mono
  let μ := modalEigenvalue κ smoothSignChangePsi 2
  have hμne : ∀ n, μ n ≠ 0 := fun n ↦
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (heig.eigval_pos n))) (hC n))
  rcases exists_modalEigenvalue_ratio_bounds
      nonempty_unitSquareDomain isBounded_unitSquareDomain heig (by norm_num : (0 : ℝ) ≤ 2) hψ
      hC_pos hC (p := 2) zero_le_two with ⟨_, c₂, _, hc₂_pos, hrat2, _⟩
  let B : ℝ := max 2 c₂
  have hB2 : 2 ≤ B := le_max_left 2 c₂
  have hc₂B : c₂ ≤ B := le_max_right 2 c₂
  have hrat_B : ∀ n : ℕ, |μ (n + 1)| / |μ n| ≤ B ∧ |μ n| / |μ (n + 1)| ≤ B := fun n ↦ by
    have hn := hrat2 n
    have h1 : |μ (n + 1)| / |μ n| ≤ c₂ := by
      simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using hn.2.1
    have h2 : |μ n| / |μ (n + 1)| ≤ c₂ := by
      simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using hn.2.2.2
    exact ⟨h1.trans hc₂B, h2.trans hc₂B⟩
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  let p : ℝ := min (1 / 2 : ℝ) (2 * Real.log (5 / 4) / Real.log B)
  have hp_pos : 0 < p := lt_min (by norm_num) (div_pos (mul_pos two_pos hlog54_pos) hlogB_pos)
  have hp_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_lt1 : p < 1 := hp_half.trans_lt (by norm_num)
  have hp_log : p ≤ 2 * Real.log (5 / 4) / Real.log B := min_le_right _ _
  have hB_rpow_le : B ^ (p / 2) ≤ 5 / 4 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have hexp : p / 2 * Real.log B ≤ Real.log (5 / 4) := by
      have hmul := mul_le_mul_of_nonneg_right hp_log hlogB_pos.le
      rw [div_mul_cancel₀ _ hlogB_pos.ne'] at hmul
      linarith
    calc Real.exp (Real.log B * (p / 2)) = Real.exp (p / 2 * Real.log B) := by rw [mul_comm]
      _ ≤ Real.exp (Real.log (5 / 4)) := Real.exp_le_exp.mpr hexp
      _ = 5 / 4 := Real.exp_log (by norm_num)
  have hsup_le_1 : ⨆ n : ℕ, (|μ (n + 1)| / |μ n|) ^ (p / 2) ≤ 5 / 4 :=
    ciSup_le fun n ↦ (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (abs_nonneg _))
      (hrat_B n).1 (div_nonneg hp_pos.le zero_le_two)).trans hB_rpow_le
  have hsup_le_2 : ⨆ n : ℕ, (|μ n| / |μ (n + 1)|) ^ (p / 2) ≤ 5 / 4 :=
    ciSup_le fun n ↦ (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (abs_nonneg _))
      (hrat_B n).2 (div_nonneg hp_pos.le zero_le_two)).trans hB_rpow_le
  have hμtend : Tendsto μ atTop (𝓝 0) := tendsto_modalEigenvalue_zero heig.eigval_tendsto
    (by norm_num : (0 : ℝ) ≤ 2) hψ
  have hμ₀_pos : 0 < |μ 0| := abs_pos.mpr (hμne 0)
  have htend_half : Tendsto (fun n ↦ |μ n| ^ ((p + 2) / 2)) atTop (𝓝 0) :=
    (by simpa only [abs_zero] using hμtend.abs :
      Tendsto (fun n ↦ |μ n|) atTop (𝓝 0)).rpow_const_nhds_zero (by positivity : 0 < (p + 2) / 2)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend_half ((1 / 4 : ℝ) * |μ 0| ^ ((p + 2) / 2))
    (by positivity)
  have hk_bd : |μ k| ^ ((p + 2) / 2) < (1 / 4 : ℝ) * |μ 0| ^ ((p + 2) / 2) := by
    have hdist := hk k le_rfl
    rwa [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hdist
  let δstar : ℝ := 2 * |μ k| ^ ((p + 2) / 2)
  have hδstar_pos : 0 < δstar :=
    mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hμne k)) _)
  have hIoo_uncountable : ¬ (Set.Ioo δstar ((6 / 5 : ℝ) * δstar)).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff, not_le]; linarith
  have hnot_sub : ¬ Set.Ioo δstar ((6 / 5 : ℝ) * δstar) ⊆
      Set.range (fun n : ℕ ↦ |μ n| ^ ((p + 2) / 2)) :=
    fun hsub ↦ hIoo_uncountable ((Set.countable_range _).mono hsub)
  obtain ⟨δ, hδ_mem, hδ_notin⟩ := Set.not_subset.mp hnot_sub
  have hδ_pos : 0 < δ := hδstar_pos.trans hδ_mem.1
  have hδ_le_sup : δ ≤ 1 * (⨆ n : ℕ, |μ n| ^ ((p + 2) / 2)) := by
    have hbdd_sup := (iSup_abs_modalEigenvalue_rpow_le hκ0_pos heig.eigval_mono
      (by norm_num : (0 : ℝ) ≤ 2) hψ hp_pos.le).1
    have h0_le : |μ 0| ^ ((p + 2) / 2) ≤ ⨆ n : ℕ, |μ n| ^ ((p + 2) / 2) :=
      le_ciSup hbdd_sup 0
    have h1 : δ < (6 / 5 : ℝ) * δstar := hδ_mem.2
    have h2 : (6 / 5 : ℝ) * δstar < |μ 0| ^ ((p + 2) / 2) := by
      dsimp only [δstar]; linarith
    linarith [h1.trans h2]
  have hbddp2 := bddAbove_abs_rpow_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2)
    hψ (by positivity : 0 ≤ p + 2)
  have hnot_spec : (δ / 1) ^ 2 ∉
      spectrum ℝ (absForwardOpPow basis κ smoothSignChangePsi 2 (p + 2) hbddp2) := by
    rw [absForwardOpPow_def, basis.sq_div_mem_spectrum_diagonalCLM_rpow_iff hμtend hp_pos hbddp2
      (div_ne_zero hδ_pos.ne' one_ne_zero)]
    rintro ⟨n, hn⟩
    rw [div_one, ← rpow_half_add_two_sq'] at hn
    have hpos_n : 0 ≤ |μ n| ^ ((p + 2) / 2) := Real.rpow_nonneg (abs_nonneg _) _
    have heq : |μ n| ^ ((p + 2) / 2) = δ := (sq_eq_sq₀ hpos_n hδ_pos.le).mp hn
    exact hδ_notin ⟨n, heq⟩
  let T := forwardOp basis κ smoothSignChangePsi 2 hbdd
  let g : L2Space unitSquareDomain := (1 * |μ k| ^ (p / 2)) • basis k
  have hg_mem : g ∈ basis.spectralSourceSet μ 1 p := by
    rw [HilbertBasis.spectralSourceSet_eq_range basis hμne]
    refine ⟨(1 : ℝ) • basis k, by simp [basis.orthonormal.1 k], fun n ↦ ?_⟩
    classical
    simp only [g, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_self,
      lp.single_apply, Pi.single_apply]
    by_cases hn : n = k <;> simp [hn, mul_comm]
  have hTg_norm : ‖T g - T (-g)‖ ≤ δ := by
    have hTg_eq : T g = (|μ k| ^ (p / 2) * μ k) • basis k := by
      dsimp only [T, g]
      rw [map_smul, forwardOp_basis, one_mul, smul_smul]
    have hnorm_Tg : ‖T g‖ = |μ k| ^ ((p + 2) / 2) := by
      have hμk_pos : 0 < |μ k| := abs_pos.mpr (hμne k)
      rw [hTg_eq, norm_smul, basis.orthonormal.1 k, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hμk_pos.le _)]
      nth_rw 2 [← Real.rpow_one |μ k|]
      rw [← Real.rpow_add hμk_pos, show p / 2 + 1 = (p + 2) / 2 by ring]
    rw [show T g - T (-g) = (2 : ℝ) • T g by rw [map_neg, sub_neg_eq_add, two_smul],
      norm_smul, Real.norm_of_nonneg zero_le_two, hnorm_Tg]
    exact hδ_mem.1.le
  have hdiff_eq : ‖g - (-g)‖ = 2 ^ (2 / (p + 2)) * δstar ^ (p / (p + 2)) := by
    have hμk_pos : 0 < |μ k| := abs_pos.mpr (hμne k)
    have hnorm_g : ‖g‖ = |μ k| ^ (p / 2) := by
      dsimp only [g]
      rw [one_mul, norm_smul, basis.orthonormal.1 k, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hμk_pos.le _)]
    rw [show g - (-g) = (2 : ℝ) • g by rw [sub_neg_eq_add, two_smul], norm_smul,
      Real.norm_of_nonneg zero_le_two, hnorm_g]
    have hμk_eq : |μ k| ^ (p / 2) = (δstar / 2) ^ (p / (p + 2)) := by
      rw [show δstar / 2 = |μ k| ^ ((p + 2) / 2) by dsimp only [δstar]; ring,
        ← Real.rpow_mul hμk_pos.le,
        show (p + 2) / 2 * (p / (p + 2)) = p / 2 by
          field_simp [show p + 2 ≠ 0 by linarith]]
    rw [hμk_eq]
    exact two_mul_half_rpow_one_eq hp_pos hδstar_pos.le
  have hp2 : 0 < p + 2 := by linarith
  have hconst_lt : (5 / 4 : ℝ) * δ ^ (p / (p + 2)) <
      2 ^ (2 / (p + 2)) * δstar ^ (p / (p + 2)) := by
    have hpow_strict : ((5 / 4 : ℝ) * δ ^ (p / (p + 2))) ^ (p + 2) <
        (2 ^ (2 / (p + 2)) * δstar ^ (p / (p + 2))) ^ (p + 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hδstar_pos.le _),
        ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hδstar_pos.le,
        ← Real.rpow_mul zero_le_two,
        show p / (p + 2) * (p + 2) = p by field_simp [hp2.ne'],
        show 2 / (p + 2) * (p + 2) = 2 by field_simp [hp2.ne']]
      have h54_pow : (5 / 4 : ℝ) ^ (p + 2) ≤ (5 / 4 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h56_pow : (5 / 6 : ℝ) ^ (1 : ℝ) ≤ (5 / 6 : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_lt1.le
      have hδ_rel : (5 / 6 : ℝ) * δ < δstar := by linarith [hδ_mem.2]
      have hδ_pow : ((5 / 6 : ℝ) * δ) ^ p ≤ δstar ^ p :=
        Real.rpow_le_rpow (by positivity) hδ_rel.le hp_pos.le
      rw [Real.mul_rpow (by norm_num) hδ_pos.le] at hδ_pow
      have hnum : (5 / 4 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ (2 : ℝ) * (5 / 6 : ℝ) ^ (1 : ℝ) := by
        norm_num
      have hmid : (5 / 4 : ℝ) ^ (p + 2) * δ ^ p <
          (2 : ℝ) ^ (2 : ℝ) * ((5 / 6 : ℝ) ^ (1 : ℝ) * δ ^ p) := by
        have h1 : (5 / 4 : ℝ) ^ (p + 2) < (2 : ℝ) ^ (2 : ℝ) * (5 / 6 : ℝ) ^ (1 : ℝ) :=
          h54_pow.trans_lt hnum
        exact (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hδ_pos p)).trans_eq
          (mul_assoc _ _ _)
      have htail : (2 : ℝ) ^ (2 : ℝ) * ((5 / 6 : ℝ) ^ (1 : ℝ) * δ ^ p) ≤
          (2 : ℝ) ^ (2 : ℝ) * δstar ^ p := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        exact (mul_le_mul_of_nonneg_right h56_pow (Real.rpow_nonneg hδ_pos.le _)).trans hδ_pow
      exact hmid.trans_le htail
    have hlhs_nn : 0 ≤ (5 / 4 : ℝ) * δ ^ (p / (p + 2)) := by positivity
    have hrhs_nn : 0 ≤ 2 ^ (2 / (p + 2)) * δstar ^ (p / (p + 2)) := by positivity
    exact (Real.rpow_lt_rpow_iff hlhs_nn hrhs_nn hp2).mp hpow_strict
  have hbdd_mod := T.bddAbove_modulusOfContinuity δ
    (basis.bddAbove_norm_spectralSourceSet hμne hμtend 1 p hp_pos.le)
  have hmod_ge : 2 ^ (2 / (p + 2)) * δstar ^ (p / (p + 2)) ≤
      T.modulusOfContinuity δ (basis.spectralSourceSet μ 1 p) :=
    hdiff_eq ▸ T.le_modulusOfContinuity δ hbdd_mod hg_mem
      (basis.neg_mem_spectralSourceSet μ 1 p hg_mem) hTg_norm
  refine ⟨basis, κ, u, hbdd, p, δ, hbddp2, heig, assumptionMain_smoothSignChangePsi,
    hp_pos, hp_lt1, hδ_pos, hδ_le_sup, hnot_spec, ?_, ?_⟩
  · have hmul : (⨆ n : ℕ, (|μ (n + 1)| / |μ n|) ^ (p / 2)) *
        (1 : ℝ) ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ (5 / 4 : ℝ) * δ ^ (p / (p + 2)) := by
      rw [Real.one_rpow, mul_one]
      exact mul_le_mul_of_nonneg_right hsup_le_1 (Real.rpow_nonneg hδ_pos.le _)
    exact hmul.trans_lt (hconst_lt.trans_le hmod_ge)
  · have hmul : (⨆ n : ℕ, (|μ n| / |μ (n + 1)|) ^ (p / 2)) *
        (1 : ℝ) ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ (5 / 4 : ℝ) * δ ^ (p / (p + 2)) := by
      rw [Real.one_rpow, mul_one]
      exact mul_le_mul_of_nonneg_right hsup_le_2 (Real.rpow_nonneg hδ_pos.le _)
    exact hmul.trans_lt (hconst_lt.trans_le hmod_ge)

end RemarksAndCounterexample

/-! ### 2. Canonical A Priori Operator, Remarks 5.4–5.5, and Joint Domain Witness -/

section OrderOptimality

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Canonical a priori QRM reconstruction operator
$R_{\mathrm{apri}} = \mathbb{T}_{\alpha}^{-1}$ with $\alpha = (\delta / \varrho)^{\frac{b}{p+2}}$.
-/
noncomputable def qrmAprioriOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b δ ϱ p C : ℝ) (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    L2Space Ω →L[ℝ] L2Space Ω :=
  qrmRegularizer basis κ hκ ψ τ b ((δ / ϱ) ^ (b / (p + 2))) C hb
    (Real.rpow_pos_of_pos (div_pos hδ hϱ) _) hC_pos hC

/-- Definitional expansion of `qrmAprioriOp`. -/
theorem qrmAprioriOp_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b δ ϱ p C : ℝ) (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    qrmAprioriOp basis κ hκ ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC =
      qrmRegularizer basis κ hκ ψ τ b ((δ / ϱ) ^ (b / (p + 2))) C hb
        (Real.rpow_pos_of_pos (div_pos hδ hϱ) _) hC_pos hC := by
  unfold qrmAprioriOp; rfl

/-- Reconstruction error bound for `qrmAprioriOp` when $0 < p < b$. -/
theorem norm_sub_qrmAprioriOp_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C : ℝ}
    (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hnoise : ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ) :
    ‖qrmAprioriOp basis κ hκ ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC hNoisy - f‖ ≤
      ((p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹) *
        ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [norm_sub_rev, qrmAprioriOp_def]
  exact qrm_err_est_apriori_lt_exact basis hκ hb
    (Real.rpow_pos_of_pos (div_pos hδ hϱ) _) hδ hϱ hp hpb hC_pos hC rfl hf rfl hnoise

/-- Boundedness of the worst-case error set of `qrmAprioriOp` on $S_{\varrho, p}$ when
$0 < p < b$. -/
theorem bddAbove_worstCaseError_qrmAprioriOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C : ℝ}
    (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ ∧
      r = ‖qrmAprioriOp basis κ hκ ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC hNoisy - f‖} := by
  refine ⟨((p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹) *
      ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)), ?_⟩
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  exact norm_sub_qrmAprioriOp_le basis hκ hb hδ hϱ hp hpb hC_pos hC hf hnoise

/-- Worst-case error bound for `qrmAprioriOp` on $S_{\varrho, p}$ when $0 < p < b$. -/
theorem worstCaseError_qrmAprioriOp_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C : ℝ}
    (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    (forwardOp basis κ ψ τ hbdd).worstCaseError
        (qrmAprioriOp basis κ hκ ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC)
        δ (sourceSet basis κ ϱ p) ≤
      ((p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹) *
        ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [ContinuousLinearMap.worstCaseError_def]
  refine Real.sSup_le ?_ (by have hbp : 0 < b - p := sub_pos.mpr hpb; positivity)
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  exact norm_sub_qrmAprioriOp_le basis hκ hb hδ hϱ hp hpb hC_pos hC hf hnoise

/-- Boundedness of the worst-case error set of `qrmApostOp` on $S_{\varrho, p}$ when
$b > 2$, $0 < p < b - 2$, and $\xi > 1$. -/
theorem bddAbove_worstCaseError_qrmApostOp [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ ∧
      r = ‖qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC
        (by linarith) hNoisy - f‖} := by
  let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
    (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
  refine ⟨C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)), ?_⟩
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  exact norm_sub_qrmApostOp_le heig hτ hψ hb hδ hϱ hp hp_lt hξ hC_pos hC hf hnoise

/-- Worst-case error bound for `qrmApostOp` on $S_{\varrho, p}$ when $b > 2$, $0 < p < b - 2$,
and $\xi > 1$. -/
theorem worstCaseError_qrmApostOp_le [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
      (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    (forwardOp basis κ ψ τ hbdd).worstCaseError
        (qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith))
        δ (sourceSet basis κ ϱ p) ≤
      C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  intro hbdd C_6
  rw [ContinuousLinearMap.worstCaseError_def]
  have hpsi_nn := psiSupNorm_nonneg ψ τ
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  refine Real.sSup_le ?_ (by dsimp only [C_6]; positivity)
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  exact norm_sub_qrmApostOp_le heig hτ hψ hb hδ hϱ hp hp_lt hξ hC_pos hC hf hnoise

/-- Modulus of continuity lower bound on $S_{\varrho, p}$:
for $0 < \delta \le \|\psi\|_\infty^{-p/2} \varrho \sup_n |\mu_n|^{\frac{p+2}{2}}$, setting
$C_\omega = \left(\inf_n \frac{|\mu_{n+1}|^{p/2}}{|\mu_n|^{p/2}}\right) 2^{\frac{p}{p+2}}
\|\psi\|_\infty^{-\frac{p}{p+2}} > 0$, we have
$C_\omega \varrho^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}} \le \omega(2\delta, S_{\varrho, p})$. -/
theorem cOmega_le_modulusOfContinuity_two_mul_sourceSet [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ δ ϱ p C : ℝ}
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p)
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_ω ∧
      C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
        (forwardOp basis κ ψ τ hbdd).modulusOfContinuity (2 * δ) (sourceSet basis κ ϱ p) := by
  intro c_inf C_ω
  have hpsi_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower hτ hψ heig.eigval_zero_pos hC_pos (hC 0)
  obtain ⟨-, -, -, -, -, hc_inf_pos, -⟩ := exists_modalEigenvalue_ratio_bounds hOmega_ne
    hOmega_bdd heig hτ hψ hC_pos hC hp.le
  have hc_inf_pos' : 0 < c_inf := hc_inf_pos
  have hCω_pos : 0 < C_ω := by dsimp only [C_ω]; positivity
  refine ⟨hCω_pos, ?_⟩
  let r₂ : ℝ := (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ
  have hr₂ : 0 < r₂ := mul_pos (Real.rpow_pos_of_pos hpsi_pos _) hϱ
  have hμne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0 := fun n ↦
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (heig.eigval_pos n))) (hC n))
  have hμtend := tendsto_modalEigenvalue_zero heig.eigval_tendsto hτ hψ
  have hmod := basis.modulusOfContinuity_two_mul_spectralSourceSet_two_sided_iInf hμne hμtend
    (forwardOp_basis basis κ ψ τ hbdd) hr₂ hp hδ hδle
  have hmono_set := modulusOfContinuity_spectralSourceSet_mono_set_sourceSet basis heig.eigval_pos
    heig.eigval_mono (δ := 2 * δ) (ϱ := ϱ) hτ hψ hp.le hC_pos hC hbdd
  have hr₂_pow : r₂ ^ (2 / (p + 2)) =
      (psiSupNorm ψ τ) ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) := by
    dsimp only [r₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hpsi_pos.le _) hϱ.le, ← Real.rpow_mul hpsi_pos.le,
      show -(p / 2) * (2 / (p + 2)) = -(p / (p + 2)) by
        field_simp [show p + 2 ≠ 0 by linarith]]
  have h2_le : (2 : ℝ) ^ (p / (p + 2)) ≤ 2 := by
    calc (2 : ℝ) ^ (p / (p + 2))
        ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one (by linarith)).mpr (by linarith))
      _ = 2 := Real.rpow_one 2
  have hlow_cmp : C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
      2 * c_inf * r₂ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
    have hrew : 2 * c_inf * r₂ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) =
        (c_inf * (2 : ℝ) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))) *
          ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
      rw [hr₂_pow]; ring
    rw [hrew]
    dsimp only [C_ω]
    gcongr
  exact hlow_cmp.trans (hmod.1.trans hmono_set)

/-- Error-bound order optimality of the a priori QRM regularizer: for any $0 < p < b$, $b \ge 2$,
asymptotic scaling $0 < c_1 \le c_2$, and any reconstruction method
$R : L^2(\Omega) \to L^2(\Omega)$ achieving uniform error bound $B$ on $S_{\varrho, p}$ at noise
level $0 < \delta \le \|\psi\|_\infty^{-p/2} \varrho \sup_n |\mu_n|^{\frac{p+2}{2}}$,
the QRM regularizer with $c_1 (\delta / \varrho)^{\frac{b}{p+2}} \le \alpha \le
c_2 (\delta / \varrho)^{\frac{b}{p+2}}$ satisfies
$\|f_\alpha^\delta - f\|_{L^2(\Omega)} \le \frac{2 C_1}{C_\omega} B$. -/
theorem qrmApriori_order_optimal_errBound [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b α δ ϱ p C c₁ c₂ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hα_low : c₁ * (δ / ϱ) ^ (b / (p + 2)) ≤ α)
    (hα_high : α ≤ c₂ * (δ / ϱ) ^ (b / (p + 2)))
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω → L2Space Ω) (B : ℝ)
    (hB : ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ →
      ‖R hNoisy - f‖ ≤ B) :
    let C_1 : ℝ := (p / b) * ((b - p) / p) ^ ((b - p) / b) * c₂ ^ (p / b) + C⁻¹ * c₁ ^ (-(2 / b))
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_1 ∧ 0 < C_ω ∧
      ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
        ‖forwardOp basis κ ψ τ
          (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ →
        ‖qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy - f‖ ≤
          (2 * C_1 / C_ω) * B := by
  intro C_1 c_inf C_ω
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
  obtain ⟨hCω_pos, hmod⟩ := cOmega_le_modulusOfContinuity_two_mul_sourceSet hOmega_ne hOmega_bdd
    heig hτ.le hψ hC_pos hC hδ hϱ hp hδle hbdd
  have hhalf := half_modulusOfContinuity_two_mul_sourceSet_le_of_errBound basis κ ψ τ hbdd R
    hδ.le hϱ.le hB
  have hlowB : C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ 2 * B := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hbp : 0 < b - p := sub_pos.mpr hpb
  have hC1_pos : 0 < C_1 := by dsimp only [C_1]; positivity
  refine ⟨hC1_pos, hCω_pos, fun f hf hNoisy hnoise ↦ ?_⟩
  have hqrm := (qrm_err_est_apriori_lt basis heig.eigval_pos hb hα hδ hϱ hp hpb hC_pos hC
    hc₁ hc₁₂ hα_low hα_high hf rfl hnoise).2
  rw [norm_sub_rev] at hqrm
  have hscale : C_1 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ (2 * C_1 / C_ω) * B := by
    have hmul := mul_le_mul_of_nonneg_left hlowB (div_pos hC1_pos hCω_pos).le
    have hrew : (C_1 / C_ω) * (C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) =
        C_1 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
      calc (C_1 / C_ω) * (C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)))
          = ((C_1 / C_ω) * C_ω) * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by ring
        _ = C_1 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
            rw [div_mul_cancel₀ _ hCω_pos.ne']
    exact hrew ▸ hmul.trans_eq (by ring)
  exact hqrm.trans hscale

/-- Worst-case order optimality of the a priori QRM regularizer: for any $0 < p < b$, $b \ge 2$,
asymptotic scaling $c_1 (\delta / \varrho)^{b/(p+2)} \le \alpha \le
c_2 (\delta / \varrho)^{b/(p+2)}$, $0 < \delta \le \|\psi\|_\infty^{-p/2} \varrho
\sup_n |\mu_n|^{\frac{p+2}{2}}$, and any reconstruction method $R$ with bounded error set on
$S_{\varrho, p}$, $\triangle(\mathbb{T}_\alpha^{-1}, \delta, S_{\varrho, p}) \le
\frac{2 C_1}{C_\omega} \triangle(R, \delta, S_{\varrho, p})$. -/
theorem qrmRegularizer_order_optimal [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b α δ ϱ p C c₁ c₂ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hα_low : c₁ * (δ / ϱ) ^ (b / (p + 2)) ≤ α)
    (hα_high : α ≤ c₂ * (δ / ϱ) ^ (b / (p + 2)))
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω → L2Space Ω)
    (hbddR : BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ ∧
      r = ‖R hNoisy - f‖}) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_1 : ℝ := (p / b) * ((b - p) / p) ^ ((b - p) / b) * c₂ ^ (p / b) + C⁻¹ * c₁ ^ (-(2 / b))
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_1 ∧ 0 < C_ω ∧
      (forwardOp basis κ ψ τ hbdd).worstCaseError
          (qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC)
          δ (sourceSet basis κ ϱ p) ≤
        (2 * C_1 / C_ω) *
          (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) := by
  intro hbdd C_1 c_inf C_ω
  have hB : ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ →
      ‖R hNoisy - f‖ ≤
        (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) :=
    fun f hf hNoisy hnoise ↦ (forwardOp basis κ ψ τ hbdd).le_worstCaseError R δ hbddR hf hnoise
  obtain ⟨hC1_pos, hCω_pos, hpt⟩ := qrmApriori_order_optimal_errBound hOmega_ne hOmega_bdd heig
    hτ hψ hb hα hδ hϱ hp hpb hC_pos hC hc₁ hc₁₂ hα_low hα_high hδle R
    ((forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p)) hB
  refine ⟨hC1_pos, hCω_pos, ?_⟩
  have hwr_nn := (forwardOp basis κ ψ τ hbdd).worstCaseError_nonneg R δ (sourceSet basis κ ϱ p)
  rw [ContinuousLinearMap.worstCaseError_def]
  refine Real.sSup_le ?_ (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC1_pos.le) hCω_pos.le)
    hwr_nn)
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  exact hpt f hf hNoisy hnoise

/-- Worst-case order optimality of the canonical a priori QRM operator `qrmAprioriOp` with
$\alpha = (\delta / \varrho)^{b/(p+2)}$ against any competitor $R$ with bounded error set on
$S_{\varrho, p}$: $\triangle(QRM_{\mathrm{apri}}, \delta, S_{\varrho, p}) \le
\frac{2 C_1}{C_\omega} \triangle(R, \delta, S_{\varrho, p})$ for $0 < p < b$, $b \ge 2$, and
$0 < \delta \le \|\psi\|_\infty^{-p/2} \varrho \sup_n |\mu_n|^{\frac{p+2}{2}}$. -/
theorem qrmApriori_order_optimal [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω → L2Space Ω)
    (hbddR : BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ ∧
      r = ‖R hNoisy - f‖}) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_1 : ℝ := (p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_1 ∧ 0 < C_ω ∧
      (forwardOp basis κ ψ τ hbdd).worstCaseError
          (qrmAprioriOp basis κ heig.eigval_pos ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC)
          δ (sourceSet basis κ ϱ p) ≤
        (2 * C_1 / C_ω) *
          (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) := by
  intro hbdd C_1 c_inf C_ω
  let α : ℝ := (δ / ϱ) ^ (b / (p + 2))
  have hα : 0 < α := Real.rpow_pos_of_pos (div_pos hδ hϱ) _
  have hres := qrmRegularizer_order_optimal hOmega_ne hOmega_bdd heig hτ hψ hb hα hδ hϱ hp hpb
    hC_pos hC zero_lt_one le_rfl (by rw [one_mul]) (by rw [one_mul]) hδle R hbddR
  rw [qrmAprioriOp_def]
  simpa only [Real.one_rpow, mul_one] using hres

/-- Error-bound order optimality of the a posteriori Morozov QRM operator `qrmApostOp`: for
$b > 2$, $0 < p < b - 2$, $\xi > 1$, $0 < \delta \le \|\psi\|_\infty^{-p/2} \varrho
\sup_n |\mu_n|^{\frac{p+2}{2}}$, and any reconstruction method $R : L^2(\Omega) \to L^2(\Omega)$
with uniform error bound $B$ on $S_{\varrho, p}$,
$\|R_{\mathrm{apost}}(h^\delta) - f\|_{L^2(\Omega)} \le \frac{2 C_6}{C_\omega} B$. -/
theorem qrmApost_order_optimal_errBound [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω → L2Space Ω) (B : ℝ)
    (hB : ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ →
      ‖R hNoisy - f‖ ≤ B) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
      (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_6 ∧ 0 < C_ω ∧
      ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
        ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ →
        ‖qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith)
            hNoisy - f‖ ≤
          (2 * C_6 / C_ω) * B := by
  intro hbdd C_6 c_inf C_ω
  obtain ⟨hCω_pos, hmod⟩ := cOmega_le_modulusOfContinuity_two_mul_sourceSet hOmega_ne hOmega_bdd
    heig hτ.le hψ hC_pos hC hδ hϱ hp hδle hbdd
  have hhalf := half_modulusOfContinuity_two_mul_sourceSet_le_of_errBound basis κ ψ τ hbdd R
    hδ.le hϱ.le hB
  have hlowB : C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ 2 * B := by linarith
  have hpsi_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower hτ.le hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  have hC6_pos : 0 < C_6 := by dsimp only [C_6]; positivity
  refine ⟨hC6_pos, hCω_pos, fun f hf hNoisy hnoise ↦ ?_⟩
  have hqrm := norm_sub_qrmApostOp_le heig hτ hψ hb hδ hϱ hp hp_lt hξ hC_pos hC hf hnoise
  have hscale : C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ (2 * C_6 / C_ω) * B := by
    have hmul := mul_le_mul_of_nonneg_left hlowB (div_pos hC6_pos hCω_pos).le
    have hrew : (C_6 / C_ω) * (C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) =
        C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
      calc (C_6 / C_ω) * (C_ω * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)))
          = ((C_6 / C_ω) * C_ω) * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by ring
        _ = C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
            rw [div_mul_cancel₀ _ hCω_pos.ne']
    exact hrew ▸ hmul.trans_eq (by ring)
  exact hqrm.trans hscale

/-- Worst-case order optimality of the a posteriori Morozov QRM operator `qrmApostOp`: for
$b > 2$, $0 < p < b - 2$, $\xi > 1$, $0 < \delta \le \|\psi\|_\infty^{-p/2} \varrho
\sup_n |\mu_n|^{\frac{p+2}{2}}$, and any reconstruction method $R : L^2(\Omega) \to L^2(\Omega)$
with bounded error set on $S_{\varrho, p}$,
$\triangle(QRM_{\mathrm{apost}}, \delta, S_{\varrho, p}) \le
\frac{2 C_6}{C_\omega} \triangle(R, \delta, S_{\varrho, p})$. -/
theorem qrmApost_order_optimal [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω → L2Space Ω)
    (hbddR : BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ ∧
      r = ‖R hNoisy - f‖}) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
      (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_6 ∧ 0 < C_ω ∧
      (forwardOp basis κ ψ τ hbdd).worstCaseError
          (qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith))
          δ (sourceSet basis κ ϱ p) ≤
        (2 * C_6 / C_ω) *
          (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) := by
  intro hbdd C_6 c_inf C_ω
  have hB : ∀ f ∈ sourceSet basis κ ϱ p, ∀ hNoisy : L2Space Ω,
      ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ →
      ‖R hNoisy - f‖ ≤
        (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) :=
    fun f hf hNoisy hnoise ↦ (forwardOp basis κ ψ τ hbdd).le_worstCaseError R δ hbddR hf hnoise
  obtain ⟨hC6_pos, hCω_pos, hpt⟩ := qrmApost_order_optimal_errBound hOmega_ne hOmega_bdd heig
    hτ hψ hb hδ hϱ hp hp_lt hξ hC_pos hC hδle R
    ((forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p)) hB
  refine ⟨hC6_pos, hCω_pos, ?_⟩
  have hwr_nn := (forwardOp basis κ ψ τ hbdd).worstCaseError_nonneg R δ (sourceSet basis κ ϱ p)
  rw [ContinuousLinearMap.worstCaseError_def]
  refine Real.sSup_le ?_ (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC6_pos.le) hCω_pos.le)
    hwr_nn)
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  exact hpt f hf hNoisy hnoise

/-- Automatic boundedness of the worst-case error set on $S_{\varrho, p}$ ($p \ge 0$) for any
bounded linear reconstruction operator $R : L^2(\Omega) \to_L L^2(\Omega)$. -/
theorem bddAbove_worstCaseError_of_clm
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ0 : 0 < κ 0) (hmono : Monotone κ)
    (ϱ δ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (T R : L2Space Ω →L[ℝ] L2Space Ω) :
    BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
      ‖T f - hNoisy‖ ≤ δ ∧ r = ‖R hNoisy - f‖} := by
  obtain ⟨K, hK⟩ := bddAbove_norm_sourceSet basis hκ0 hmono ϱ hp
  let K₀ : ℝ := max 0 K
  let δ₀ : ℝ := max 0 δ
  refine ⟨‖R‖ * (‖T‖ * K₀ + δ₀) + K₀, ?_⟩
  rintro _ ⟨f, hf, hNoisy, hnoise, rfl⟩
  have hf_le : ‖f‖ ≤ K₀ := (hK f hf).trans (le_max_right 0 K)
  have hTf_le : ‖T f‖ ≤ ‖T‖ * K₀ :=
    (T.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf_le (norm_nonneg T))
  have hh_le : ‖hNoisy‖ ≤ ‖T‖ * K₀ + δ₀ := by
    have hsub : hNoisy = T f - (T f - hNoisy) := by abel
    rw [hsub]
    exact (norm_sub_le (T f) (T f - hNoisy)).trans
      (add_le_add hTf_le (hnoise.trans (le_max_right 0 δ)))
  have hRh_le : ‖R hNoisy‖ ≤ ‖R‖ * (‖T‖ * K₀ + δ₀) :=
    (R.le_opNorm hNoisy).trans (mul_le_mul_of_nonneg_left hh_le (norm_nonneg R))
  exact (norm_sub_le (R hNoisy) f).trans (add_le_add hRh_le hf_le)

/-- Worst-case order optimality of `qrmAprioriOp` against any bounded linear reconstruction
operator $R : L^2(\Omega) \to_L L^2(\Omega)$ on $S_{\varrho, p}$. -/
theorem qrmApriori_order_optimal_clm [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω →L[ℝ] L2Space Ω) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_1 : ℝ := (p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹
    let C_ω : ℝ := (⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)) * (2 : ℝ) ^ (p / (p + 2)) *
      (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_1 ∧ 0 < C_ω ∧
      (forwardOp basis κ ψ τ hbdd).worstCaseError
          (qrmAprioriOp basis κ heig.eigval_pos ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC)
          δ (sourceSet basis κ ϱ p) ≤
        (2 * C_1 / C_ω) *
          (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) :=
  qrmApriori_order_optimal hOmega_ne hOmega_bdd heig hτ hψ hb hδ hϱ hp hpb hC_pos hC hδle R
    (bddAbove_worstCaseError_of_clm basis heig.eigval_zero_pos heig.eigval_mono ϱ δ hp.le _ R)

/-- Worst-case order optimality of `qrmApostOp` against any bounded linear reconstruction
operator $R : L^2(\Omega) \to_L L^2(\Omega)$ on $S_{\varrho, p}$. -/
theorem qrmApost_order_optimal_clm [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hδle : δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
      (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)))
    (R : L2Space Ω →L[ℝ] L2Space Ω) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
      (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    let C_ω : ℝ := (⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)) * (2 : ℝ) ^ (p / (p + 2)) *
      (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    0 < C_6 ∧ 0 < C_ω ∧
      (forwardOp basis κ ψ τ hbdd).worstCaseError
          (qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith))
          δ (sourceSet basis κ ϱ p) ≤
        (2 * C_6 / C_ω) *
          (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p) :=
  qrmApost_order_optimal hOmega_ne hOmega_bdd heig hτ hψ hb hδ hϱ hp hp_lt hξ hC_pos hC hδle R
    (bddAbove_worstCaseError_of_clm basis heig.eigval_zero_pos heig.eigval_mono ϱ δ hp.le _ R)

/-- Uniform worst-case order optimality of `qrmAprioriOp` under `AssumptionMain ψ τ`, deriving a
single modal eigenvalue lower-bound constant `C > 0` (and hence fixed constants `C_1, C_ω > 0`
independent of `δ` and `ϱ`) valid across all `0 < δ ≤ δ₀`, `ϱ > 0`, and arbitrary (possibly
nonlinear) reconstruction maps `R : L2Space Ω → L2Space Ω` as well as bounded linear operators. -/
theorem qrmApriori_order_optimal_of_assumptionMain [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hassump : AssumptionMain ψ τ)
    (hb : 2 ≤ b) (hp : 0 < p) (hpb : p < b) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    ∃ (C : ℝ) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|),
      let C_1 : ℝ := (p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹
      0 < C_1 ∧ 0 < C_ω ∧
        ∀ {δ ϱ : ℝ} (hδ : 0 < δ) (hϱ : 0 < ϱ),
          δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
            (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)) →
          (∀ (R : L2Space Ω → L2Space Ω),
            BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
              ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ ∧ r = ‖R hNoisy - f‖} →
            (forwardOp basis κ ψ τ hbdd).worstCaseError
                (qrmAprioriOp basis κ heig.eigval_pos ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC)
                δ (sourceSet basis κ ϱ p) ≤
              (2 * C_1 / C_ω) *
                (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p)) ∧
          (∀ (R : L2Space Ω →L[ℝ] L2Space Ω),
            (forwardOp basis κ ψ τ hbdd).worstCaseError
                (qrmAprioriOp basis κ heig.eigval_pos ψ τ b δ ϱ p C hb hδ hϱ hC_pos hC)
                δ (sourceSet basis κ ϱ p) ≤
              (2 * C_1 / C_ω) *
                (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p)) := by
  intro hbdd c_inf C_ω
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound hτ hψ hassump
    heig.eigval_zero_pos heig.eigval_mono
  have hbp : 0 < b - p := sub_pos.mpr hpb
  have hC1_pos : 0 < (p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹ := by positivity
  obtain ⟨-, -, -, -, -, hc_inf_pos, -⟩ := exists_modalEigenvalue_ratio_bounds hOmega_ne hOmega_bdd
    heig hτ.le hψ hC_pos hC hp.le
  have hpsi_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower hτ.le hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hCω_pos : 0 < C_ω := by dsimp only [C_ω]; positivity
  refine ⟨C, hC_pos, hC, hC1_pos, hCω_pos, fun {δ ϱ} hδ hϱ hδle ↦ ⟨fun R hbddR ↦ ?_, fun R ↦ ?_⟩⟩
  · exact (qrmApriori_order_optimal hOmega_ne hOmega_bdd heig hτ hψ hb hδ hϱ hp hpb
      hC_pos hC hδle R hbddR).2.2
  · exact (qrmApriori_order_optimal_clm hOmega_ne hOmega_bdd heig hτ hψ hb hδ hϱ hp hpb
      hC_pos hC hδle R).2.2

/-- Uniform worst-case order optimality of `qrmApostOp` under `AssumptionMain ψ τ`, deriving a
single modal eigenvalue lower-bound constant `C > 0` (and hence fixed constants `C_6, C_ω > 0`
independent of `δ` and `ϱ`) valid across all `0 < δ ≤ δ₀`, `ϱ > 0`, and arbitrary (possibly
nonlinear) reconstruction maps `R : L2Space Ω → L2Space Ω` as well as bounded linear operators. -/
theorem qrmApost_order_optimal_of_assumptionMain [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hassump : AssumptionMain ψ τ)
    (hb : 2 < b) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    let c_inf : ℝ := ⨅ n : ℕ, (|modalEigenvalue κ ψ τ (n + 1)| /
      |modalEigenvalue κ ψ τ n|) ^ (p / 2)
    let C_ω : ℝ := c_inf * (2 : ℝ) ^ (p / (p + 2)) * (psiSupNorm ψ τ) ^ (-(p / (p + 2)))
    ∃ (C : ℝ) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|),
      let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
        (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
      0 < C_6 ∧ 0 < C_ω ∧
        ∀ {δ ϱ : ℝ} (hδ : 0 < δ), 0 < ϱ →
          δ ≤ (psiSupNorm ψ τ) ^ (-(p / 2)) * ϱ *
            (⨆ n : ℕ, |modalEigenvalue κ ψ τ n| ^ ((p + 2) / 2)) →
          (∀ (R : L2Space Ω → L2Space Ω),
            BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ p, ∃ hNoisy : L2Space Ω,
              ‖forwardOp basis κ ψ τ hbdd f - hNoisy‖ ≤ δ ∧ r = ‖R hNoisy - f‖} →
            (forwardOp basis κ ψ τ hbdd).worstCaseError
                (qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith))
                δ (sourceSet basis κ ϱ p) ≤
              (2 * C_6 / C_ω) *
                (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p)) ∧
          (∀ (R : L2Space Ω →L[ℝ] L2Space Ω),
            (forwardOp basis κ ψ τ hbdd).worstCaseError
                (qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith))
                δ (sourceSet basis κ ϱ p) ≤
              (2 * C_6 / C_ω) *
                (forwardOp basis κ ψ τ hbdd).worstCaseError R δ (sourceSet basis κ ϱ p)) := by
  intro hbdd c_inf C_ω
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound hτ hψ hassump
    heig.eigval_zero_pos heig.eigval_mono
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  have hpsi_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower hτ.le hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hC6_pos : 0 < ((ξ + 2) / C) ^ (p / (p + 2)) +
      (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C := by positivity
  obtain ⟨-, -, -, -, -, hc_inf_pos, -⟩ := exists_modalEigenvalue_ratio_bounds hOmega_ne hOmega_bdd
    heig hτ.le hψ hC_pos hC hp.le
  have hCω_pos : 0 < C_ω := by dsimp only [C_ω]; positivity
  refine ⟨C, hC_pos, hC, hC6_pos, hCω_pos, fun {δ ϱ} hδ hϱ hδle ↦ ⟨fun R hbddR ↦ ?_, fun R ↦ ?_⟩⟩
  · exact (qrmApost_order_optimal hOmega_ne hOmega_bdd heig hτ hψ hb hδ hϱ hp hp_lt hξ
      hC_pos hC hδle R hbddR).2.2
  · exact (qrmApost_order_optimal_clm hOmega_ne hOmega_bdd heig hτ hψ hb hδ hϱ hp hp_lt hξ
      hC_pos hC hδle R).2.2

/-- Off-spectrum density: for any $\varepsilon > 0$, $r > 0$, $p > 0$, there exists
$\delta \in (0, \varepsilon)$ arbitrarily small such that both
$\frac{\delta^2}{r^2}$ and $\frac{(\delta/2)^2}{r^2}$ lie outside
$\mathbf{spec}(|\mathbb{T}|^{p+2})$, demonstrating that spectral-membership arguments alone do not
cover all small $\delta > 0$. -/
theorem exists_arbitrarily_small_off_spectrum
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ r p ε : ℝ}
    (hκ : Tendsto κ atTop atTop) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hr : 0 < r) (hp : 0 < p) (hε : 0 < ε)
    (hbddp2 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ ψ τ n| ^ (p + 2))|)) :
    ∃ δ ∈ Set.Ioo 0 ε,
      (δ / r) ^ 2 ∉ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2) ∧
      ((δ / 2) / r) ^ 2 ∉ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2) := by
  let μ := modalEigenvalue κ ψ τ
  have hμtend := tendsto_modalEigenvalue_zero hκ hτ hψ
  let S₁ : Set ℝ := Set.range fun n : ℕ ↦ r * |μ n| ^ ((p + 2) / 2)
  let S₂ : Set ℝ := Set.range fun n : ℕ ↦ 2 * r * |μ n| ^ ((p + 2) / 2)
  have hIoo_uncountable : ¬ (Set.Ioo (0 : ℝ) ε).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff, not_le]; exact hε
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) ε ⊆ S₁ ∪ S₂ :=
    fun hsub ↦ hIoo_uncountable (((Set.countable_range _).union (Set.countable_range _)).mono hsub)
  obtain ⟨δ, hδ_mem, hδ_notin⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_union, not_or] at hδ_notin
  have hδ_pos : 0 < δ := hδ_mem.1
  have hspec_iff : ∀ t : ℝ, 0 < t →
      ((t / r) ^ 2 ∉ spectrum ℝ (absForwardOpPow basis κ ψ τ (p + 2) hbddp2) ↔
        ∀ n : ℕ, t ≠ r * |μ n| ^ ((p + 2) / 2)) := fun t ht ↦ by
    rw [absForwardOpPow_def, basis.sq_div_mem_spectrum_diagonalCLM_rpow_iff hμtend hp hbddp2
      (div_ne_zero ht.ne' hr.ne'), not_exists]
    constructor
    · intro hne n heq
      apply hne n
      rw [heq, mul_div_cancel_left₀ _ hr.ne', rpow_half_add_two_sq']
    · intro hne n heq
      apply hne n
      have hsq : (t / r) ^ 2 = (|μ n| ^ ((p + 2) / 2)) ^ 2 := by
        rw [rpow_half_add_two_sq', heq]
      have heq_div : t / r = |μ n| ^ ((p + 2) / 2) :=
        (sq_eq_sq₀ (div_pos ht hr).le (Real.rpow_nonneg (abs_nonneg _) _)).mp hsq
      exact ((div_eq_iff hr.ne').mp heq_div).trans (mul_comm _ _)
  refine ⟨δ, hδ_mem, (hspec_iff δ hδ_pos).mpr fun n heq ↦ hδ_notin.1 ⟨n, heq.symm⟩,
    (hspec_iff (δ / 2) (half_pos hδ_pos)).mpr fun n heq ↦ hδ_notin.2 ⟨n, by linarith⟩⟩

/-- Concrete joint non-vacuity witness on `unitSquareDomain = (0, 1)²` inhabiting source-set
inclusions $M_{r_2, p} \subseteq S_{\varrho, p} \subseteq M_{r_1, p}$, positive lower bound
$C_\omega > 0$, off-spectrum noise level $\delta \in (0, \delta_0]$, and simultaneous worst-case
order optimality of both `qrmAprioriOp` and `qrmApostOp` ($b = 4, p = 1$) against an arbitrary
reconstruction method $R$. -/
theorem exists_unitSquareDomain_optimality_witness :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ examplePsi Real.pi n|))
      (hbdd3 : BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ examplePsi Real.pi n| ^ (3 : ℝ))|))
      (C : ℝ) (hC_pos : 0 < C)
      (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ examplePsi Real.pi n|)
      (δ : ℝ) (hδ : 0 < δ),
      let μ := modalEigenvalue κ examplePsi Real.pi
      let ϱ : ℝ := κ 0
      let r₁ : ℝ := C ^ (-(1 / 2 : ℝ)) * ϱ
      let r₂ : ℝ := (psiSupNorm examplePsi Real.pi) ^ (-(1 / 2 : ℝ)) * ϱ
      let C_1 : ℝ := (1 / 4 : ℝ) * ((4 - 1) / (1 : ℝ)) ^ ((4 - 1) / (4 : ℝ)) + C⁻¹
      let C_6 : ℝ := ((3 / 2 + 2) / C) ^ (1 / (1 + 2 : ℝ)) +
        (psiSupNorm examplePsi Real.pi / (3 / 2 - 1 : ℝ)) ^ (2 / (1 + 2 : ℝ)) / C
      let c_inf : ℝ := ⨅ n : ℕ, (|μ (n + 1)| / |μ n|) ^ (1 / 2 : ℝ)
      let C_ω : ℝ := c_inf * (2 : ℝ) ^ (1 / (1 + 2 : ℝ)) *
        (psiSupNorm examplePsi Real.pi) ^ (-(1 / (1 + 2 : ℝ)))
      0 < c_inf ∧ 0 < C_ω ∧
      δ ≤ (1 / 2 : ℝ) * r₂ * (⨆ n : ℕ, |μ n| ^ ((1 + 2 : ℝ) / 2)) ∧
      ((δ / 2) / r₂) ^ 2 ∉ spectrum ℝ (absForwardOpPow basis κ examplePsi Real.pi 3 hbdd3) ∧
      basis.spectralSourceSet μ r₂ 1 ⊆ sourceSet basis κ ϱ 1 ∧
      sourceSet basis κ ϱ 1 ⊆ basis.spectralSourceSet μ r₁ 1 ∧
      (∀ (R : L2Space unitSquareDomain → L2Space unitSquareDomain),
        BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ 1, ∃ hNoisy : L2Space unitSquareDomain,
          ‖forwardOp basis κ examplePsi Real.pi hbdd f - hNoisy‖ ≤ δ ∧
          r = ‖R hNoisy - f‖} →
        (forwardOp basis κ examplePsi Real.pi hbdd).worstCaseError
            (qrmAprioriOp basis κ heig.eigval_pos examplePsi Real.pi 4 δ ϱ 1 C
              (by norm_num) hδ (heig.eigval_zero_pos) hC_pos hC)
            δ (sourceSet basis κ ϱ 1) ≤
          (2 * C_1 / C_ω) *
            (forwardOp basis κ examplePsi Real.pi hbdd).worstCaseError R δ
              (sourceSet basis κ ϱ 1) ∧
        (forwardOp basis κ examplePsi Real.pi hbdd).worstCaseError
            (qrmApostOp basis κ heig.eigval_pos examplePsi Real.pi 4 δ C (3 / 2)
              (by norm_num) hδ hC_pos hC (by norm_num))
            δ (sourceSet basis κ ϱ 1) ≤
          (2 * C_6 / C_ω) *
            (forwardOp basis κ examplePsi Real.pi hbdd).worstCaseError R δ
              (sourceSet basis κ ϱ 1)) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn examplePsi (Set.Icc 0 Real.pi) := continuous_examplePsi.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto Real.pi_pos.le hψ
  have hbdd3 := bddAbove_abs_rpow_modalEigenvalue heig.eigval_tendsto Real.pi_pos.le hψ
    (by norm_num : (0 : ℝ) ≤ 3)
  have hbdd12 :
      BddAbove (Set.range fun n ↦ |(|modalEigenvalue κ examplePsi Real.pi n| ^ (1 + 2 : ℝ))|) := by
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using hbdd3
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound_of_piecewise Real.pi_pos hψ
    piecewiseAssumptionMain_examplePsi hκ0_pos heig.eigval_mono
  have hpsi_pos : 0 < psiSupNorm examplePsi Real.pi :=
    psiSupNorm_pos_of_lower Real.pi_pos.le hψ hκ0_pos hC_pos (hC 0)
  let r₂ : ℝ := (psiSupNorm examplePsi Real.pi) ^ (-(1 / 2 : ℝ)) * κ 0
  have hr₂_pos : 0 < r₂ := mul_pos (Real.rpow_pos_of_pos hpsi_pos _) hκ0_pos
  have hμ₀_pos : 0 < |modalEigenvalue κ examplePsi Real.pi 0| :=
    abs_pos.mpr (modalEigenvalue_ne_zero_of_piecewise Real.pi_pos hψ
      piecewiseAssumptionMain_examplePsi hκ0_pos heig.eigval_mono 0)
  have hsup_pos : 0 < ⨆ n : ℕ, |modalEigenvalue κ examplePsi Real.pi n| ^ ((1 + 2 : ℝ) / 2) := by
    have hbdd_sup := (iSup_abs_modalEigenvalue_rpow_le hκ0_pos heig.eigval_mono Real.pi_pos.le
      hψ zero_le_one).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hμ₀_pos _) (le_ciSup hbdd_sup 0)
  let ε : ℝ :=
    (1 / 2 : ℝ) * r₂ * ⨆ n : ℕ, |modalEigenvalue κ examplePsi Real.pi n| ^ ((1 + 2 : ℝ) / 2)
  have hε_pos : 0 < ε := mul_pos (mul_pos (by norm_num) hr₂_pos) hsup_pos
  obtain ⟨δ, hδ_mem, -, hnot_spec⟩ := exists_arbitrarily_small_off_spectrum basis
    heig.eigval_tendsto Real.pi_pos.le hψ hr₂_pos one_pos hε_pos hbdd12
  rw [absForwardOpPow_eq_of_eq basis κ examplePsi Real.pi
    (show (1 : ℝ) + 2 = 3 by norm_num) hbdd12 hbdd3] at hnot_spec
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_le₂ :
      δ ≤ r₂ * ⨆ n : ℕ, |modalEigenvalue κ examplePsi Real.pi n| ^ ((1 + 2 : ℝ) / 2) := by
    have h1 : δ < ε := hδ_mem.2
    have h2 : ε ≤ r₂ * ⨆ n : ℕ, |modalEigenvalue κ examplePsi Real.pi n| ^ ((1 + 2 : ℝ) / 2) := by
      dsimp only [ε]; nlinarith [mul_pos hr₂_pos hsup_pos]
    exact h1.le.trans h2
  obtain ⟨-, -, -, -, -, hc_inf_pos, -⟩ := exists_modalEigenvalue_ratio_bounds
    nonempty_unitSquareDomain isBounded_unitSquareDomain heig Real.pi_pos.le hψ
    hC_pos hC (p := 1) zero_le_one
  obtain ⟨hCω_pos, -⟩ := cOmega_le_modulusOfContinuity_two_mul_sourceSet
    nonempty_unitSquareDomain isBounded_unitSquareDomain heig Real.pi_pos.le hψ
    hC_pos hC hδ_pos hκ0_pos one_pos hδ_le₂ hbdd
  refine ⟨basis, κ, u, heig, hbdd, hbdd3, C, hC_pos, hC, δ, hδ_pos, hc_inf_pos, hCω_pos,
    hδ_mem.2.le, hnot_spec,
    spectralSourceSet_subset_sourceSet basis heig.eigval_pos Real.pi_pos.le hψ zero_le_one
      hC_pos hC,
    sourceSet_subset_spectralSourceSet basis heig.eigval_pos Real.pi_pos.le hψ zero_le_one
      hC_pos hC,
    fun R hbddR ↦ ⟨?_, ?_⟩⟩
  · exact (qrmApriori_order_optimal nonempty_unitSquareDomain isBounded_unitSquareDomain heig
      Real.pi_pos hψ (by norm_num : (2 : ℝ) ≤ 4) hδ_pos hκ0_pos one_pos (by norm_num)
      hC_pos hC hδ_le₂ R hbddR).2.2
  · exact (qrmApost_order_optimal nonempty_unitSquareDomain isBounded_unitSquareDomain heig
      Real.pi_pos hψ (by norm_num : (2 : ℝ) < 4) hδ_pos hκ0_pos one_pos (by norm_num)
      (by norm_num : (1 : ℝ) < 3 / 2) hC_pos hC hδ_le₂ R hbddR).2.2

/-- Smooth $C^\infty$ joint non-vacuity witness on `unitSquareDomain = (0, 1)²` with
`smoothSignChangePsi` on `[0, 2]` satisfying literal `AssumptionMain`, simultaneously inhabiting
both `qrmApriori_order_optimal_of_assumptionMain` and
`qrmApost_order_optimal_of_assumptionMain` ($b = 4, p = 1, \xi = 3 / 2$) uniformly over all
$0 < \delta \le \delta_0$, $\varrho > 0$, and arbitrary (possibly nonlinear) reconstruction maps
$R : L^2((0, 1)^2) \to L^2((0, 1)^2)$. -/
theorem exists_unitSquareDomain_smooth_optimality_witness :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|))
      (C : ℝ) (hC_pos : 0 < C)
      (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ smoothSignChangePsi 2 n|),
      let μ := modalEigenvalue κ smoothSignChangePsi 2
      let C_1 : ℝ := (1 / 4 : ℝ) * ((4 - 1) / (1 : ℝ)) ^ ((4 - 1) / (4 : ℝ)) + C⁻¹
      let C_6 : ℝ := ((3 / 2 + 2) / C) ^ (1 / (1 + 2 : ℝ)) +
        (psiSupNorm smoothSignChangePsi 2 / (3 / 2 - 1 : ℝ)) ^ (2 / (1 + 2 : ℝ)) / C
      let c_inf : ℝ := ⨅ n : ℕ, (|μ (n + 1)| / |μ n|) ^ (1 / 2 : ℝ)
      let C_ω : ℝ := c_inf * (2 : ℝ) ^ (1 / (1 + 2 : ℝ)) *
        (psiSupNorm smoothSignChangePsi 2) ^ (-(1 / (1 + 2 : ℝ)))
      AssumptionMain smoothSignChangePsi 2 ∧ 0 < C_1 ∧ 0 < C_6 ∧ 0 < C_ω ∧
      (0 < (psiSupNorm smoothSignChangePsi 2) ^ (-(1 / 2 : ℝ)) * κ 0 *
        (⨆ n : ℕ, |μ n| ^ ((1 + 2 : ℝ) / 2))) ∧
      ∀ {δ ϱ : ℝ} (hδ : 0 < δ) (hϱ : 0 < ϱ),
        δ ≤ (psiSupNorm smoothSignChangePsi 2) ^ (-(1 / 2 : ℝ)) * ϱ *
          (⨆ n : ℕ, |μ n| ^ ((1 + 2 : ℝ) / 2)) →
        ∀ (R : L2Space unitSquareDomain → L2Space unitSquareDomain),
          BddAbove {r : ℝ | ∃ f ∈ sourceSet basis κ ϱ 1, ∃ hNoisy : L2Space unitSquareDomain,
            ‖forwardOp basis κ smoothSignChangePsi 2 hbdd f - hNoisy‖ ≤ δ ∧
            r = ‖R hNoisy - f‖} →
          (forwardOp basis κ smoothSignChangePsi 2 hbdd).worstCaseError
              (qrmAprioriOp basis κ heig.eigval_pos smoothSignChangePsi 2 4 δ ϱ 1 C
                (by norm_num) hδ hϱ hC_pos hC)
              δ (sourceSet basis κ ϱ 1) ≤
            (2 * C_1 / C_ω) *
              (forwardOp basis κ smoothSignChangePsi 2 hbdd).worstCaseError R δ
                (sourceSet basis κ ϱ 1) ∧
          (forwardOp basis κ smoothSignChangePsi 2 hbdd).worstCaseError
              (qrmApostOp basis κ heig.eigval_pos smoothSignChangePsi 2 4 δ C (3 / 2)
                (by norm_num) hδ hC_pos hC (by norm_num))
              δ (sourceSet basis κ ϱ 1) ≤
            (2 * C_6 / C_ω) *
              (forwardOp basis κ smoothSignChangePsi 2 hbdd).worstCaseError R δ
                (sourceSet basis κ ϱ 1) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn smoothSignChangePsi (Set.Icc 0 2) :=
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound (by norm_num : (0 : ℝ) < 2) hψ
    assumptionMain_smoothSignChangePsi hκ0_pos heig.eigval_mono
  have hpsi_pos : 0 < psiSupNorm smoothSignChangePsi 2 :=
    psiSupNorm_pos_of_lower (by norm_num : (0 : ℝ) ≤ 2) hψ hκ0_pos hC_pos (hC 0)
  have hμ₀_pos : 0 < |modalEigenvalue κ smoothSignChangePsi 2 0| :=
    lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκ0_pos)) (hC 0)
  have hsup_pos : 0 < ⨆ n : ℕ, |modalEigenvalue κ smoothSignChangePsi 2 n| ^ ((1 + 2 : ℝ) / 2) := by
    have hbdd_sup := (iSup_abs_modalEigenvalue_rpow_le hκ0_pos heig.eigval_mono
      (by norm_num : (0 : ℝ) ≤ 2) hψ zero_le_one).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hμ₀_pos _) (le_ciSup hbdd_sup 0)
  have hδ₀_pos : 0 < (psiSupNorm smoothSignChangePsi 2) ^ (-(1 / 2 : ℝ)) * κ 0 *
      (⨆ n : ℕ, |modalEigenvalue κ smoothSignChangePsi 2 n| ^ ((1 + 2 : ℝ) / 2)) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hpsi_pos _) hκ0_pos) hsup_pos
  obtain ⟨hC1_pos, hCω_pos, -⟩ := qrmApriori_order_optimal_clm nonempty_unitSquareDomain
    isBounded_unitSquareDomain heig (by norm_num : (0 : ℝ) < 2) hψ (by norm_num : (2 : ℝ) ≤ 4)
    hδ₀_pos hκ0_pos one_pos (by norm_num) hC_pos hC le_rfl 0
  obtain ⟨hC6_pos, -, -⟩ := qrmApost_order_optimal_clm nonempty_unitSquareDomain
    isBounded_unitSquareDomain heig (by norm_num : (0 : ℝ) < 2) hψ (by norm_num : (2 : ℝ) < 4)
    hδ₀_pos hκ0_pos one_pos (by norm_num) (by norm_num : (1 : ℝ) < 3 / 2) hC_pos hC le_rfl 0
  refine ⟨basis, κ, u, heig, hbdd, C, hC_pos, hC, assumptionMain_smoothSignChangePsi,
    hC1_pos, hC6_pos, hCω_pos, hδ₀_pos, fun {δ ϱ} hδ hϱ hδle R hbddR ↦ ⟨?_, ?_⟩⟩
  · exact (qrmApriori_order_optimal nonempty_unitSquareDomain isBounded_unitSquareDomain heig
      (by norm_num : (0 : ℝ) < 2) hψ (by norm_num : (2 : ℝ) ≤ 4) hδ hϱ one_pos
      (by norm_num) hC_pos hC hδle R hbddR).2.2
  · exact (qrmApost_order_optimal nonempty_unitSquareDomain isBounded_unitSquareDomain heig
      (by norm_num : (0 : ℝ) < 2) hψ (by norm_num : (2 : ℝ) < 4) hδ hϱ one_pos
      (by norm_num) (by norm_num : (1 : ℝ) < 3 / 2) hC_pos hC hδle R hbddR).2.2

end OrderOptimality

end Papers.arxiv_2304_08035
