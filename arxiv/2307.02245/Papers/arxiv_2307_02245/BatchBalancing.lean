module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v4), https://arxiv.org/abs/2307.02245v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02245.OkoLoss

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Error Re-weighting and Batch-Balancing Equivalence

Formalizes Appendix B of Muttenthaler et al., *Set Learning for Accurate
and Calibrated Models* (`arXiv:2307.02245v4`):

1. Vanilla cross-entropy risk and general empirical risk.
2. Class-frequency re-weighted empirical risk.
3. Batch-balancing sampling distribution `μ̃_n`.
4. Equivalence in expectation between error re-weighting and batch-balancing (Appendix B.3
   Proposition).

## Main declarations

- `Papers.arxiv_2307_02245.empiricalClassProb`: empirical class frequency
  `μ_{n, Y}(c) = n_c / n`.
- `Papers.arxiv_2307_02245.batchBalancedIndexPMF`: single-draw batch-balanced index distribution
  `μ̃_n`.
- `Papers.arxiv_2307_02245.vanillaBatchRisk`, `Papers.arxiv_2307_02245.reweightedBatchRisk`,
  `Papers.arxiv_2307_02245.reweightedScaledBatchRisk`,
  `Papers.arxiv_2307_02245.vanillaCrossEntropyLoss`.
- `Papers.arxiv_2307_02245.exists_pos_expected_reweighted_eq_batchBalanced` and
  `Papers.arxiv_2307_02245.exists_pos_expected_reweightedScaled_eq_batchBalanced`: Appendix B.3
  Proposition.

## Source correspondence

- Appendix B, Equations `(4)` and `(5)`, Algorithm 2, and Proposition in
  Appendix B.3 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset PaperLib

namespace Papers.arxiv_2307_02245

section BatchBalancing

/-- Standard single-example cross-entropy loss `-e_yᵀ log(softmax(logits))`. -/
def vanillaCrossEntropyLoss {C : ℕ} (y : Fin C) (logits : Fin C → ℝ) : ℝ :=
  -Real.log (Finset.univ.softmax logits y)

/-- Definitional unfolding of `vanillaCrossEntropyLoss`. -/
lemma vanillaCrossEntropyLoss_def {C : ℕ} (y : Fin C) (logits : Fin C → ℝ) :
    vanillaCrossEntropyLoss y logits = -Real.log (Finset.univ.softmax logits y) := rfl

/-- Empirical class probability `μ_{n, Y}(c) = n_c / n` on a finite dataset `y : ι → Fin C`. -/
def empiricalClassProb {ι : Type*} [Fintype ι] {C : ℕ} (y : ι → Fin C) (c : Fin C) : ℝ :=
  ((classIndices y c).card : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `empiricalClassProb`. -/
lemma empiricalClassProb_def {ι : Type*} [Fintype ι] {C : ℕ} (y : ι → Fin C) (c : Fin C) :
    empiricalClassProb y c = ((classIndices y c).card : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Batch-balanced single-sample index distribution `μ̃_n` (Algorithm 2): choose a class
`c ~ Uniform(Fin C)` uniformly, then sample an index `i ~ Uniform(classIndices y c)`. -/
def batchBalancedIndexPMF {ι : Type*} [Fintype ι] {C : ℕ}
    (hC : 0 < C) (y : ι → Fin C) (hy : ∀ c : Fin C, (classIndices y c).Nonempty) : PMF ι :=
  let _ : NeZero C := ⟨hC.ne'⟩
  (PMF.uniformFintype (Fin C)).bind fun c ↦ PMF.uniformOfFinset (classIndices y c) (hy c)

/-- Definitional unfolding of `batchBalancedIndexPMF`. -/
lemma batchBalancedIndexPMF_def {ι : Type*} [Fintype ι] {C : ℕ}
    (hC : 0 < C) (y : ι → Fin C) (hy : ∀ c : Fin C, (classIndices y c).Nonempty) :
    batchBalancedIndexPMF hC y hy =
      let _ : NeZero C := ⟨hC.ne'⟩
      (PMF.uniformFintype (Fin C)).bind fun c ↦ PMF.uniformOfFinset (classIndices y c) (hy c) := rfl

/-- Pointwise mass `(batchBalancedIndexPMF hC y hy i).toReal` equals
`(C : ℝ)⁻¹ * ((classIndices y (y i)).card : ℝ)⁻¹`. -/
theorem toReal_batchBalancedIndexPMF_apply {ι : Type*} [Fintype ι] {C : ℕ}
    (hC : 0 < C) (y : ι → Fin C) (hy : ∀ c : Fin C, (classIndices y c).Nonempty) (i : ι) :
    (batchBalancedIndexPMF hC y hy i).toReal =
      (C : ℝ)⁻¹ * ((classIndices y (y i)).card : ℝ)⁻¹ := by
  let _ : NeZero C := ⟨hC.ne'⟩
  rw [batchBalancedIndexPMF_def, PMF.bind_apply, tsum_fintype]
  have hsingle : ∀ c : Fin C,
      (PMF.uniformFintype (Fin C) c * PMF.uniformOfFinset (classIndices y c) (hy c) i) =
        if c = y i then (C : ℝ≥0∞)⁻¹ * ((classIndices y (y i)).card : ℝ≥0∞)⁻¹ else 0 := fun c ↦ by
    by_cases hcy : c = y i
    · subst hcy
      simp [PMF.uniformFintype_apply, PMF.apply_uniformOfFinset]
    · have hnot : i ∉ classIndices y c := by simp [Ne.symm hcy]
      simp [PMF.apply_uniformOfFinset, hnot, hcy]
  have hsum : (∑ c : Fin C,
      PMF.uniformFintype (Fin C) c * PMF.uniformOfFinset (classIndices y c) (hy c) i) =
      (C : ℝ≥0∞)⁻¹ * ((classIndices y (y i)).card : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_congr rfl fun c _ ↦ hsingle c, Finset.sum_ite_eq']
    simp
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Vanilla empirical risk on a mini-batch of indices `idxs : Fin B → ι`. -/
def vanillaBatchRisk {ι X : Type*} {C B : ℕ}
    (x : ι → X) (y : ι → Fin C) (loss : Fin C → (Fin C → ℝ) → ℝ)
    (f : X → Fin C → ℝ) (idxs : Fin B → ι) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, loss (y (idxs b)) (f (x (idxs b)))

/-- Definitional unfolding of `vanillaBatchRisk`. -/
lemma vanillaBatchRisk_def {ι X : Type*} {C B : ℕ}
    (x : ι → X) (y : ι → Fin C) (loss : Fin C → (Fin C → ℝ) → ℝ)
    (f : X → Fin C → ℝ) (idxs : Fin B → ι) :
    vanillaBatchRisk x y loss f idxs =
      (B : ℝ)⁻¹ * ∑ b : Fin B, loss (y (idxs b)) (f (x (idxs b))) := rfl

/-- Error-reweighted empirical risk on a mini-batch `idxs : Fin B → ι`
(, unscaled `1 / μ_{n, Y}(Y)` form). -/
def reweightedBatchRisk {ι X : Type*} [Fintype ι] {C B : ℕ}
    (x : ι → X) (y : ι → Fin C) (loss : Fin C → (Fin C → ℝ) → ℝ)
    (f : X → Fin C → ℝ) (idxs : Fin B → ι) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B,
    loss (y (idxs b)) (f (x (idxs b))) / empiricalClassProb y (y (idxs b))

/-- Definitional unfolding of `reweightedBatchRisk`. -/
lemma reweightedBatchRisk_def {ι X : Type*} [Fintype ι] {C B : ℕ}
    (x : ι → X) (y : ι → Fin C) (loss : Fin C → (Fin C → ℝ) → ℝ)
    (f : X → Fin C → ℝ) (idxs : Fin B → ι) :
    reweightedBatchRisk x y loss f idxs =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        loss (y (idxs b)) (f (x (idxs b))) / empiricalClassProb y (y (idxs b)) := rfl

/-- Scaled error-reweighted empirical risk on a mini-batch `idxs : Fin B → ι`
(, `a / n_{y_i}` form). -/
def reweightedScaledBatchRisk {ι X : Type*} [Fintype ι] {C B : ℕ}
    (a : ℝ) (x : ι → X) (y : ι → Fin C) (loss : Fin C → (Fin C → ℝ) → ℝ)
    (f : X → Fin C → ℝ) (idxs : Fin B → ι) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B,
    (a / ((classIndices y (y (idxs b))).card : ℝ)) * loss (y (idxs b)) (f (x (idxs b)))

/-- Definitional unfolding of `reweightedScaledBatchRisk`. -/
lemma reweightedScaledBatchRisk_def {ι X : Type*} [Fintype ι] {C B : ℕ}
    (a : ℝ) (x : ι → X) (y : ι → Fin C) (loss : Fin C → (Fin C → ℝ) → ℝ)
    (f : X → Fin C → ℝ) (idxs : Fin B → ι) :
    reweightedScaledBatchRisk a x y loss f idxs =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        (a / ((classIndices y (y (idxs b))).card : ℝ)) * loss (y (idxs b)) (f (x (idxs b))) := rfl

private lemma sum_pmfPi_coord {α : Type*} [Fintype α] :
    ∀ {B : ℕ} (p : PMF α) (b : Fin B) (g : α → ℝ),
      ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * g (s b) =
        ∑ a : α, (p a).toReal * g a
  | 0, _, b, _ => Fin.elim0 b
  | B + 1, p, b, g => by
    have hsum1 : ∑ a : α, (p a).toReal = 1 := PMF.sum_toReal_eq_one p
    have hsumPi : ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal = 1 :=
      PMF.sum_toReal_eq_one (PMF.pi (fun _ : Fin B ↦ p))
    let e : α × (Fin B → α) ≃ (Fin (B + 1) → α) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun s ↦ (s 0, Fin.tail s)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun s ↦ Fin.cons_self_tail s }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit : ∀ (a₀ : α) (s : Fin B → α),
        (PMF.pi (fun _ : Fin (B + 1) ↦ p) (e (a₀, s))).toReal =
          (p a₀).toReal * (PMF.pi (fun _ : Fin B ↦ p) s).toReal := fun a₀ s ↦ by
      change (PMF.pi (fun _ : Fin (B + 1) ↦ p) (Fin.cons a₀ s)).toReal = _
      rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]
      simp [ENNReal.toReal_mul]
    simp_rw [hsplit]
    refine Fin.cases ?_ ?_ b
    · have h0 : ∀ (a₀ : α) (s : Fin B → α), e (a₀, s) 0 = a₀ := fun _ _ ↦ rfl
      simp_rw [h0]
      have hfac : ∀ a₀ : α,
          ∑ s : Fin B → α, (p a₀).toReal * (PMF.pi (fun _ : Fin B ↦ p) s).toReal * g a₀ =
            (p a₀).toReal * g a₀ * ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal :=
          fun a₀ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [hfac, hsumPi, mul_one]
    · intro j
      have hj : ∀ (a₀ : α) (s : Fin B → α), e (a₀, s) j.succ = s j := fun _ _ ↦ rfl
      simp_rw [hj]
      have hfac : ∀ a₀ : α,
          ∑ s : Fin B → α, (p a₀).toReal * (PMF.pi (fun _ : Fin B ↦ p) s).toReal * g (s j) =
            (p a₀).toReal * ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * g (s j) :=
          fun a₀ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul, hsum1, one_mul, sum_pmfPi_coord p j g]

private lemma sum_pmfPi_avg {α : Type*} [Fintype α] {B : ℕ} (hB : 0 < B)
    (p : PMF α) (g : α → ℝ) :
    ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * ((B : ℝ)⁻¹ * ∑ b : Fin B, g (s b)) =
      ∑ a : α, (p a).toReal * g a := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have h1 :
      ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * ((B : ℝ)⁻¹ * ∑ b : Fin B, g (s b)) =
        (B : ℝ)⁻¹ * ∑ b : Fin B,
          ∑ s : Fin B → α, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * g (s b) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h1]
  simp_rw [sum_pmfPi_coord p _ g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hBne, one_mul]

/-- Expected vanilla batch risk under `B` i.i.d. draws from a sample distribution `p : PMF ι`. -/
def expectedBatchLoss {ι : Type*} [Fintype ι] {B : ℕ}
    (p : PMF ι) (risk : (Fin B → ι) → ℝ) : ℝ :=
  ∑ s : Fin B → ι, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * risk s

/-- Definitional unfolding of `expectedBatchLoss`. -/
lemma expectedBatchLoss_def {ι : Type*} [Fintype ι] {B : ℕ}
    (p : PMF ι) (risk : (Fin B → ι) → ℝ) :
    expectedBatchLoss p risk =
      ∑ s : Fin B → ι, (PMF.pi (fun _ : Fin B ↦ p) s).toReal * risk s := rfl

/-- Appendix B.3 Proposition: for any nonempty finite dataset
in which every class `c : Fin C` appears at least once, any batch size `B ≥ 1`, and any loss `loss`,
there exists `λ > 0` (`λ = C⁻¹`) such that
`λ * 𝔼_{B ~ μ_n^B}[L_reweighted(B, f)] = 𝔼_{B' ~ μ̃_n^B}[L_vanilla(B', f)]` for all `f`. -/
theorem exists_pos_expected_reweighted_eq_batchBalanced {ι X : Type*} [Fintype ι] [Nonempty ι]
    {C B : ℕ} (hC : 0 < C) (hB : 0 < B)
    (x : ι → X) (y : ι → Fin C) (hy : ∀ c : Fin C, (classIndices y c).Nonempty)
    (loss : Fin C → (Fin C → ℝ) → ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ f : X → Fin C → ℝ,
      lam * expectedBatchLoss (B := B) (PMF.uniformFintype ι)
          (reweightedBatchRisk (B := B) x y loss f) =
        expectedBatchLoss (B := B) (batchBalancedIndexPMF hC y hy)
          (vanillaBatchRisk (B := B) x y loss f) := by
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hC), fun f ↦ ?_⟩
  rw [expectedBatchLoss_def, expectedBatchLoss_def]
  simp_rw [reweightedBatchRisk_def, vanillaBatchRisk_def]
  rw [sum_pmfPi_avg hB (PMF.uniformFintype ι)
      (fun i ↦ loss (y i) (f (x i)) / empiricalClassProb y (y i)),
    sum_pmfPi_avg hB (batchBalancedIndexPMF hC y hy)
      (fun i ↦ loss (y i) (f (x i)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_batchBalancedIndexPMF_apply hC y hy i, empiricalClassProb_def]
  field_simp [hn]

/-- Appendix B.3 Proposition, `a / n_{y_i}` scaled form from
: for `a > 0`, `λ = n / (a * C) > 0` equates the expected re-weighted
batch risk to the expected batch-balanced vanilla risk. -/
theorem exists_pos_expected_reweightedScaled_eq_batchBalanced {ι X : Type*} [Fintype ι] [Nonempty ι]
    {C B : ℕ} (hC : 0 < C) (hB : 0 < B) {a : ℝ} (ha : 0 < a)
    (x : ι → X) (y : ι → Fin C) (hy : ∀ c : Fin C, (classIndices y c).Nonempty)
    (loss : Fin C → (Fin C → ℝ) → ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ f : X → Fin C → ℝ,
      lam * expectedBatchLoss (B := B) (PMF.uniformFintype ι)
          (reweightedScaledBatchRisk (B := B) a x y loss f) =
        expectedBatchLoss (B := B) (batchBalancedIndexPMF hC y hy)
          (vanillaBatchRisk (B := B) x y loss f) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  refine ⟨(Fintype.card ι : ℝ) / (a * C), div_pos hn_pos (mul_pos ha hC_pos), fun f ↦ ?_⟩
  rw [expectedBatchLoss_def, expectedBatchLoss_def]
  simp_rw [reweightedScaledBatchRisk_def, vanillaBatchRisk_def]
  rw [sum_pmfPi_avg hB (PMF.uniformFintype ι)
      (fun i ↦ (a / ((classIndices y (y i)).card : ℝ)) * loss (y i) (f (x i))),
    sum_pmfPi_avg hB (batchBalancedIndexPMF hC y hy)
      (fun i ↦ loss (y i) (f (x i)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    toReal_batchBalancedIndexPMF_apply hC y hy i]
  field_simp [hn_pos.ne', ha.ne', hC_pos.ne']

end BatchBalancing

end Papers.arxiv_2307_02245
