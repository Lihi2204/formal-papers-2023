module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabin Kumar Sahu, Vishesh Kumar,
   "Dynamical Representation of Frames in Tensor Product of Hardy Spaces", arXiv:2308.11330v1,
   https://arxiv.org/abs/2308.11330v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BlochCarleson.CarlesonSeparation
public import PaperLib.Analysis.Complex.BlochCarleson.ShapiroShields
public import PaperLib.Analysis.SeipSamplingInterpolation.TensorFrame

import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Tensor Carleson Conditions and Weighted Hardy Interpolation

For sequences `lam, gam : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1`, this module develops the completed
tensor Hardy space `HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`, its monomial orthonormal
basis and coefficient unitary equivalence, disproofs of the literal scalar-product Carleson
definitions and ratio conditions in Section 3.1 of `arxiv-2308.11330`, and the sharp repaired
factorwise bidisc Carleson theory (`IsTensorCarlesonSeq`) characterizing factorized
$H^\infty(\mathbb{D})$ interpolation, Riesz sequences of tensor-product normalized Szegő kernels,
bounded surjectivity of `tensorWeightedEvalCLM`, and Hayman–Newman exponential radial separation.

## Main declarations

- Completed tensor Hardy space & coefficient unitary (`Papers.arxiv_2308_11330`):
  `hardyTensorBasis`, `hardyTensorBasis_def`, `hardyTensorBasis_apply`,
  `inner_tmul_hardySpace_eq_tsum_mul`, `hardyTensorLpTwoEquiv`, `hardyTensorLpTwoEquiv_def`,
  `hardyTensorLpTwoEquiv_tmul`, `hardyTensorLpTwoEquiv_tmul_hardyBasis`,
  `not_injective_literal_theta_basis`.
- Literal vs. repaired tensor Carleson conditions (`Papers.arxiv_2308_11330`):
  `IsScalarProductCarlesonSeq`, `IsRowPuncturedScalarCarlesonSeq`,
  `not_isScalarProductCarlesonSeq`, `not_isRowPuncturedScalarCarlesonSeq`,
  `IsTensorCarlesonSeq`, `isTensorCarlesonSeq_iff_exists_prod_tprod_ge`.
- Tensor weighted evaluation & interpolation equivalences (`Papers.arxiv_2308_11330`):
  `pureTensorWeightedEval`, `tensorWeightedEvalCLM`, `tensorWeightedEvalCLM_tmul`,
  `surjective_tensorWeightedEvalCLM`, `not_literal_theorem3_iff`,
  `isTensorCarlesonSeq_iff_factorized_hInfty_interpolation`,
  `isTensorCarlesonSeq_iff_isRieszSequence_tmul_reproducingKernel`,
  `isTensorCarlesonSeq_iff_exists_surjective_tensorWeightedEvalCLM`,
  `IsTensorCarlesonSeq.summable_one_sub_norm_sq_mul`,
  `IsTensorCarlesonSeq.tendsto_norm_atTop_one`.
- Exponential radial separation & errata disproofs (`Papers.arxiv_2308_11330`):
  `exists_injective_disjoint_not_injective_mul`, `not_exists_literal_product_ratio_le`,
  `exists_pos_strictMono_isTensorCarlesonSeq_not_literal_ratio`, `injective_prod_of_injective`,
  `isTensorCarlesonSeq_of_one_sub_norm_succ_div_le`,
  `isTensorCarlesonSeq_of_one_sub_norm_succ_div_le_same`,
  `isTensorCarlesonSeq_ofReal_iff_exists_one_sub_succ_div_le`,
  `not_isTensorCarlesonSeq_dyadic_harmonicRadialSeq`.

## Source correspondence

From `main.tex` (Section 3.1, lines 219–334):

- `main.tex:222-237`: `hardyTensorBasis`, `inner_tmul_hardySpace_eq_tsum_mul`,
  `hardyTensorLpTwoEquiv`, `hardyTensorLpTwoEquiv_tmul`, `hardyTensorLpTwoEquiv_tmul_hardyBasis`,
  `not_injective_literal_theta_basis`.
- `main.tex:239-247, 260, 301` (Definition 3.1, Eq. (1)): `IsScalarProductCarlesonSeq`,
  `IsRowPuncturedScalarCarlesonSeq`, `not_isScalarProductCarlesonSeq`,
  `not_isRowPuncturedScalarCarlesonSeq`, `IsTensorCarlesonSeq`,
  `isTensorCarlesonSeq_iff_exists_prod_tprod_ge`.
- `main.tex:249-261` (Eq. (2) and Theorem 3): `pureTensorWeightedEval`, `tensorWeightedEvalCLM`,
  `surjective_tensorWeightedEvalCLM`, `not_literal_theorem3_iff`,
  `isTensorCarlesonSeq_iff_factorized_hInfty_interpolation`,
  `isTensorCarlesonSeq_iff_isRieszSequence_tmul_reproducingKernel`,
  `isTensorCarlesonSeq_iff_exists_surjective_tensorWeightedEvalCLM`.
- `main.tex:263-313` (Theorem 4 and Eq. (3)): `exists_injective_disjoint_not_injective_mul`,
  `not_exists_literal_product_ratio_le`,
  `exists_pos_strictMono_isTensorCarlesonSeq_not_literal_ratio`, `injective_prod_of_injective`,
  `isTensorCarlesonSeq_of_one_sub_norm_succ_div_le`,
  `isTensorCarlesonSeq_of_one_sub_norm_succ_div_le_same`,
  `isTensorCarlesonSeq_ofReal_iff_exists_one_sub_succ_div_le`,
  `not_isTensorCarlesonSeq_dyadic_harmonicRadialSeq`.
- `main.tex:325-332` (commented-out corollary):
  `IsTensorCarlesonSeq.summable_one_sub_norm_sq_mul`,
  `IsTensorCarlesonSeq.tendsto_norm_atTop_one`.
-/

public noncomputable section

open Filter Metric Set Topology ContinuousLinearMap
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2308_11330

/-! ### 1. Completed Tensor Hardy Space and Coefficient Unitary Equivalence -/

section TensorHardySpace

/-- Canonical `(ℕ × ℕ)`-indexed orthonormal Hilbert basis `{z^n ⊗ w^m}_{n, m ∈ ℕ}` of the
completed tensor Hardy space `HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`. -/
def hardyTensorBasis :
    HilbertBasis (ℕ × ℕ) ℂ (HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace) :=
  TauCeti.hardyBasis.tmul TauCeti.hardyBasis

/-- Definitional equation for `hardyTensorBasis`. -/
theorem hardyTensorBasis_def :
    hardyTensorBasis = TauCeti.hardyBasis.tmul TauCeti.hardyBasis := by rfl

@[simp, grind =] theorem hardyTensorBasis_apply (p : ℕ × ℕ) :
    hardyTensorBasis p =
      HilbertTensor.tmul ℂ (TauCeti.hardyBasis p.1) (TauCeti.hardyBasis p.2) := by
  rw [hardyTensorBasis_def, HilbertBasis.tmul_apply]

/-- Taylor/Fourier coefficient expansion of the inner product of two pure tensors in
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace` as the product of the two `ℕ`-indexed
coefficient `tsum`s (with Mathlib's conjugate-linear-left inner product convention). -/
theorem inner_tmul_hardySpace_eq_tsum_mul (f₁ g₁ f₂ g₂ : TauCeti.HardySpace) :
    ⟪HilbertTensor.tmul ℂ f₁ g₁, HilbertTensor.tmul ℂ f₂ g₂⟫_ℂ =
      (∑' n : ℕ, conj (TauCeti.hardyBasis.repr f₁ n : ℂ) * TauCeti.hardyBasis.repr f₂ n) *
        (∑' m : ℕ, conj (TauCeti.hardyBasis.repr g₁ m : ℂ) * TauCeti.hardyBasis.repr g₂ m) := by
  rw [HilbertTensor.inner_tmul, ← TauCeti.hardyBasis.repr.inner_map_map f₁ f₂,
    ← TauCeti.hardyBasis.repr.inner_map_map g₁ g₂, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply]
  congr 1 <;> exact tsum_congr fun _ ↦ mul_comm _ _

/-- Unitary equivalence `θ` from the completed tensor Hardy space
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace` onto
`HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)` induced by the Taylor/Fourier
coefficient representation `TauCeti.hardyBasis.repr` on each factor. -/
def hardyTensorLpTwoEquiv :
    HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertTensor.congrIsometry TauCeti.hardyBasis.repr TauCeti.hardyBasis.repr

/-- Definitional equation for `hardyTensorLpTwoEquiv`. -/
theorem hardyTensorLpTwoEquiv_def :
    hardyTensorLpTwoEquiv =
      HilbertTensor.congrIsometry TauCeti.hardyBasis.repr TauCeti.hardyBasis.repr := by rfl

@[simp, grind =] theorem hardyTensorLpTwoEquiv_tmul (f g : TauCeti.HardySpace) :
    hardyTensorLpTwoEquiv (HilbertTensor.tmul ℂ f g) =
      HilbertTensor.tmul ℂ (TauCeti.hardyBasis.repr f) (TauCeti.hardyBasis.repr g) := by
  rw [hardyTensorLpTwoEquiv_def, HilbertTensor.congrIsometry_tmul]

/-- Action of `hardyTensorLpTwoEquiv` on pure-tensor monomial basis elements, sending
`z^n ⊗ w^m` to `δ_n ⊗ σ_m` (`lp.single 2 n 1 ⊗ lp.single 2 m 1`). -/
@[grind =] theorem hardyTensorLpTwoEquiv_tmul_hardyBasis (n m : ℕ) :
    hardyTensorLpTwoEquiv (HilbertTensor.tmul ℂ (TauCeti.hardyBasis n) (TauCeti.hardyBasis m)) =
      HilbertTensor.tmul ℂ (lp.single 2 n 1) (lp.single 2 m 1) := by
  rw [hardyTensorLpTwoEquiv_tmul, HilbertBasis.repr_self, HilbertBasis.repr_self]

/-- Disproof of the literal basis formula `(n, m) ↦ δ_n ⊗ σ_n`: repeating the first index `p.1` in
both tensor slots is not injective on `ℕ × ℕ`, hence cannot extend to a unitary equivalence. -/
theorem not_injective_literal_theta_basis :
    ¬ Function.Injective (fun p : ℕ × ℕ ↦
      HilbertTensor.tmul ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 p.1 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 p.1 (1 : ℂ))) := by
  intro hinj
  have heq : (0, 0) = (0, 1) := hinj rfl
  exact absurd (congrArg Prod.snd heq) zero_ne_one

end TensorHardySpace

/-! ### 2. Literal vs. Repaired Tensor Carleson Conditions -/

section TensorCarlesonCondition

/-- Literal scalar-product Carleson condition on `lam, gam : ℕ → ℂ`, requiring `lam` and `gam` to
lie in `Metric.ball (0 : ℂ) 1` and the pointwise product family `p ↦ lam p.1 * gam p.2` to be
uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq`). Shown in
`not_isScalarProductCarlesonSeq` to be false for all sequences `lam, gam`. -/
def IsScalarProductCarlesonSeq (lam gam : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧ (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
    Complex.IsUniformlySeparatedSeq (fun p : ℕ × ℕ ↦ lam p.1 * gam p.2)

/-- Definitional equation for `IsScalarProductCarlesonSeq`. -/
theorem isScalarProductCarlesonSeq_def (lam gam : ℕ → ℂ) :
    IsScalarProductCarlesonSeq lam gam = ((∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧
      (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
      Complex.IsUniformlySeparatedSeq (fun p : ℕ × ℕ ↦ lam p.1 * gam p.2)) := by rfl

@[simp, grind =] theorem isScalarProductCarlesonSeq_iff {lam gam : ℕ → ℂ} :
    IsScalarProductCarlesonSeq lam gam ↔ (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧
      (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
      Complex.IsUniformlySeparatedSeq (fun p : ℕ × ℕ ↦ lam p.1 * gam p.2) := by rfl

/-- Literal row-punctured (`l ≠ m`) scalar-product Carleson condition on `lam, gam : ℕ → ℂ`. Shown
in `not_isRowPuncturedScalarCarlesonSeq` to be false for all sequences `lam, gam`. -/
def IsRowPuncturedScalarCarlesonSeq (lam gam : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧ (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ,
      (Multipliable fun p : {p : ℕ × ℕ // p.2 ≠ m} ↦
        TauCeti.pseudoHyperbolicExpr (lam p.1.1 * gam p.1.2) (lam n * gam m)) ∧
      δ ≤ ∏' p : {p : ℕ × ℕ // p.2 ≠ m},
        TauCeti.pseudoHyperbolicExpr (lam p.1.1 * gam p.1.2) (lam n * gam m)

/-- Definitional equation for `IsRowPuncturedScalarCarlesonSeq`. -/
theorem isRowPuncturedScalarCarlesonSeq_def (lam gam : ℕ → ℂ) :
    IsRowPuncturedScalarCarlesonSeq lam gam =
      ((∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧ (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ,
          (Multipliable fun p : {p : ℕ × ℕ // p.2 ≠ m} ↦
            TauCeti.pseudoHyperbolicExpr (lam p.1.1 * gam p.1.2) (lam n * gam m)) ∧
          δ ≤ ∏' p : {p : ℕ × ℕ // p.2 ≠ m},
            TauCeti.pseudoHyperbolicExpr (lam p.1.1 * gam p.1.2) (lam n * gam m)) := by rfl

@[simp, grind =] theorem isRowPuncturedScalarCarlesonSeq_iff {lam gam : ℕ → ℂ} :
    IsRowPuncturedScalarCarlesonSeq lam gam ↔
      (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧ (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ,
          (Multipliable fun p : {p : ℕ × ℕ // p.2 ≠ m} ↦
            TauCeti.pseudoHyperbolicExpr (lam p.1.1 * gam p.1.2) (lam n * gam m)) ∧
          δ ≤ ∏' p : {p : ℕ × ℕ // p.2 ≠ m},
            TauCeti.pseudoHyperbolicExpr (lam p.1.1 * gam p.1.2) (lam n * gam m) := by rfl

private lemma not_pos_le_tprod_of_embedding_le_lt_one {α : Type*} {f : α → ℝ} {δ q : ℝ}
    (hf0 : ∀ a : α, 0 ≤ f a) (hf1 : ∀ a : α, f a ≤ 1) (hq1 : q < 1) (e : ℕ ↪ α)
    (hfe : ∀ l : ℕ, f (e l) ≤ q) (hδ : 0 < δ) (hm : Multipliable f) (hle : δ ≤ ∏' a : α, f a) :
    False := by
  have hq0 : 0 ≤ q := (hf0 (e 0)).trans (hfe 0)
  have hpow : ∀ N : ℕ, δ ≤ q ^ N := fun N ↦ by
    let s : Finset α := (Finset.range N).map e
    have htprod_le : (∏' a : α, f a) ≤ ∏ a ∈ s, f a :=
      le_of_tendsto hm.hasProd <| by
        filter_upwards [Filter.eventually_ge_atTop s] with t hst
        exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
          (fun a _ ↦ hf0 a) (fun a _ _ ↦ hf1 a)
    calc δ ≤ ∏' a : α, f a := hle
      _ ≤ ∏ a ∈ s, f a := htprod_le
      _ = ∏ l ∈ Finset.range N, f (e l) := Finset.prod_map (Finset.range N) e f
      _ ≤ ∏ _l ∈ Finset.range N, q :=
          Finset.prod_le_prod₀ (fun l _ ↦ hf0 (e l)) (fun l _ ↦ hfe l)
      _ = q ^ N := by simp
  have hδ_le_zero : δ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) (Eventually.of_forall hpow)
  linarith

private lemma exists_lt_one_pseudoHyperbolicExpr_mul_le {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) :
    ∃ q : ℝ, q < 1 ∧ ∀ l : ℕ,
      TauCeti.pseudoHyperbolicExpr (lam 0 * gam (l + 1)) (lam 0 * gam 0) ≤ q := by
  have ha0 : ‖lam 0‖ < 1 := mem_ball_zero_iff.mp (hlam 0)
  have hg0 : ‖gam 0‖ < 1 := mem_ball_zero_iff.mp (hgam 0)
  have hw0 : ‖lam 0 * gam 0‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg (lam 0), norm_nonneg (gam 0)]
  have hdef_a : 0 < 1 - ‖lam 0‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha0
  have hdef_w : 0 < 1 - ‖lam 0 * gam 0‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw0
  let η : ℝ := (1 - ‖lam 0‖ ^ 2) * (1 - ‖lam 0 * gam 0‖ ^ 2) / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  refine ⟨1 - η / 2, by linarith, fun l ↦ ?_⟩
  have hgl : ‖gam (l + 1)‖ < 1 := mem_ball_zero_iff.mp (hgam (l + 1))
  have hzl_le : ‖lam 0 * gam (l + 1)‖ ≤ ‖lam 0‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg (lam 0)) hgl.le
  have hzl : ‖lam 0 * gam (l + 1)‖ < 1 := hzl_le.trans_lt ha0
  set r : ℝ := TauCeti.pseudoHyperbolicExpr (lam 0 * gam (l + 1)) (lam 0 * gam 0)
  have hr_lt : r < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hzl hw0
  have hr_nn : 0 ≤ r := TauCeti.pseudoHyperbolicExpr_nonneg _ _
  have hden_pos : 0 < ‖1 - conj (lam 0 * gam 0) * (lam 0 * gam (l + 1))‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hzl.le hw0
  have hden_le : ‖1 - conj (lam 0 * gam 0) * (lam 0 * gam (l + 1))‖ ≤ 2 :=
    (norm_sub_le 1 _).trans <| by
      rw [norm_one, norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (lam 0 * gam (l + 1))]
  have hsq_eq := TauCeti.one_sub_pseudoHyperbolicExpr_sq hzl hw0
  have hnum_ge : (1 - ‖lam 0‖ ^ 2) * (1 - ‖lam 0 * gam 0‖ ^ 2) ≤
      (1 - ‖lam 0 * gam (l + 1)‖ ^ 2) * (1 - ‖lam 0 * gam 0‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (lam 0 * gam (l + 1))]) hdef_w.le
  have hsq_ge : η ≤ 1 - r ^ 2 := by
    rw [hsq_eq]; dsimp [η]
    exact (div_le_div_of_nonneg_right hnum_ge (by norm_num)).trans <|
      div_le_div_of_nonneg_left
        (mul_nonneg (by nlinarith [norm_nonneg (lam 0 * gam (l + 1))]) hdef_w.le)
        (pow_pos hden_pos 2) (by nlinarith)
  nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]

/-- Disproof of the literal scalar-product Carleson condition: no pair of sequences
`lam, gam : ℕ → ℂ` satisfies `IsScalarProductCarlesonSeq lam gam`. -/
theorem not_isScalarProductCarlesonSeq (lam gam : ℕ → ℂ) :
    ¬ IsScalarProductCarlesonSeq lam gam := by
  rintro ⟨hlam, hgam, hsep⟩
  obtain ⟨hprod_ball, δ, hδ, hprod⟩ := Complex.isUniformlySeparatedSeq_iff.mp hsep
  obtain ⟨hm, hle⟩ := hprod (0, 0)
  obtain ⟨q, hq1, hq_le⟩ := exists_lt_one_pseudoHyperbolicExpr_mul_le hlam hgam
  let e : ℕ ↪ {p : ℕ × ℕ // p ≠ (0, 0)} :=
    ⟨fun l ↦ ⟨(0, l + 1), fun h ↦ Nat.succ_ne_zero l (congrArg Prod.snd h)⟩,
      fun l₁ l₂ h ↦ Nat.succ.inj (congrArg (fun x ↦ x.1.2) h)⟩
  exact not_pos_le_tprod_of_embedding_le_lt_one
    (fun p ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
    (fun p ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
      (hprod_ball p.1) (hprod_ball (0, 0))).le)
    hq1 e hq_le hδ hm hle

/-- Disproof of the literal row-punctured (`l ≠ m`) scalar-product Carleson condition: no pair of
sequences `lam, gam : ℕ → ℂ` satisfies `IsRowPuncturedScalarCarlesonSeq lam gam`. -/
theorem not_isRowPuncturedScalarCarlesonSeq (lam gam : ℕ → ℂ) :
    ¬ IsRowPuncturedScalarCarlesonSeq lam gam := by
  rintro ⟨hlam, hgam, δ, hδ, hprod⟩
  obtain ⟨hm, hle⟩ := hprod 0 0
  obtain ⟨q, hq1, hq_le⟩ := exists_lt_one_pseudoHyperbolicExpr_mul_le hlam hgam
  let e : ℕ ↪ {p : ℕ × ℕ // p.2 ≠ 0} :=
    ⟨fun l ↦ ⟨(0, l + 1), Nat.succ_ne_zero l⟩,
      fun l₁ l₂ h ↦ Nat.succ.inj (congrArg (fun x ↦ x.1.2) h)⟩
  have hprod_ball : ∀ k l : ℕ, lam k * gam l ∈ ball (0 : ℂ) 1 := fun k l ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    have hk : ‖lam k‖ < 1 := mem_ball_zero_iff.mp (hlam k)
    have hl : ‖gam l‖ < 1 := mem_ball_zero_iff.mp (hgam l)
    nlinarith [norm_nonneg (lam k), norm_nonneg (gam l)]
  exact not_pos_le_tprod_of_embedding_le_lt_one
    (fun p ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
    (fun p ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
      (hprod_ball p.1.1 p.1.2) (hprod_ball 0 0)).le)
    hq1 e hq_le hδ hm hle

/-- Repaired factorwise (bidisc) Carleson condition on `lam, gam : ℕ → ℂ`, requiring both `lam` and
`gam` to be uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq`). -/
@[expose] def IsTensorCarlesonSeq (lam gam : ℕ → ℂ) : Prop :=
  Complex.IsUniformlySeparatedSeq lam ∧ Complex.IsUniformlySeparatedSeq gam

/-- Definitional equation for `IsTensorCarlesonSeq`. -/
theorem isTensorCarlesonSeq_def (lam gam : ℕ → ℂ) :
    IsTensorCarlesonSeq lam gam =
      (Complex.IsUniformlySeparatedSeq lam ∧ Complex.IsUniformlySeparatedSeq gam) := by rfl

@[simp, grind =] theorem isTensorCarlesonSeq_iff {lam gam : ℕ → ℂ} :
    IsTensorCarlesonSeq lam gam ↔
      Complex.IsUniformlySeparatedSeq lam ∧ Complex.IsUniformlySeparatedSeq gam := by rfl

/-- Left disc-membership projection from `IsTensorCarlesonSeq`. -/
theorem IsTensorCarlesonSeq.mem_ball_left {lam gam : ℕ → ℂ} (h : IsTensorCarlesonSeq lam gam)
    (k : ℕ) : lam k ∈ ball (0 : ℂ) 1 :=
  (Complex.isUniformlySeparatedSeq_iff.mp h.1).1 k

/-- Right disc-membership projection from `IsTensorCarlesonSeq`. -/
theorem IsTensorCarlesonSeq.mem_ball_right {lam gam : ℕ → ℂ} (h : IsTensorCarlesonSeq lam gam)
    (l : ℕ) : gam l ∈ ball (0 : ℂ) 1 :=
  (Complex.isUniformlySeparatedSeq_iff.mp h.2).1 l

/-- Symmetry of `IsTensorCarlesonSeq` under swapping the two factor sequences. -/
theorem IsTensorCarlesonSeq.symm {lam gam : ℕ → ℂ} (h : IsTensorCarlesonSeq lam gam) :
    IsTensorCarlesonSeq gam lam :=
  ⟨h.2, h.1⟩

private lemma tprod_nonneg_and_le_one {α : Type*} {f : α → ℝ} (hm : Multipliable f)
    (hf0 : ∀ a : α, 0 ≤ f a) (hf1 : ∀ a : α, f a ≤ 1) :
    0 ≤ (∏' a : α, f a) ∧ (∏' a : α, f a) ≤ 1 :=
  ⟨ge_of_tendsto hm.hasProd (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun a _ ↦ hf0 a),
    le_of_tendsto hm.hasProd (Eventually.of_forall fun _ ↦
      Finset.prod_le_one₀ (fun a _ ↦ hf0 a) (fun a _ ↦ hf1 a))⟩

/-- Equivalence of `IsTensorCarlesonSeq lam gam` with the existence of a uniform lower bound
`δ > 0` on the product of punctured single-variable pseudo-hyperbolic infinite products across all
`(n, m) : ℕ × ℕ`. -/
theorem isTensorCarlesonSeq_iff_exists_prod_tprod_ge {lam gam : ℕ → ℂ} :
    IsTensorCarlesonSeq lam gam ↔
      (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧
      (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ,
        (Multipliable fun k : {k : ℕ // k ≠ n} ↦ TauCeti.pseudoHyperbolicExpr (lam k.1) (lam n)) ∧
        (Multipliable fun l : {l : ℕ // l ≠ m} ↦ TauCeti.pseudoHyperbolicExpr (gam l.1) (gam m)) ∧
        δ ≤ (∏' k : {k : ℕ // k ≠ n}, TauCeti.pseudoHyperbolicExpr (lam k.1) (lam n)) *
          (∏' l : {l : ℕ // l ≠ m}, TauCeti.pseudoHyperbolicExpr (gam l.1) (gam m)) := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hlam, hgam, δ, hδ, hprod⟩ ↦ ?_⟩
  · obtain ⟨hlam, δ₁, hδ₁, hsep₁⟩ := Complex.isUniformlySeparatedSeq_iff.mp h₁
    obtain ⟨hgam, δ₂, hδ₂, hsep₂⟩ := Complex.isUniformlySeparatedSeq_iff.mp h₂
    refine ⟨hlam, hgam, δ₁ * δ₂, mul_pos hδ₁ hδ₂, fun n m ↦ ?_⟩
    obtain ⟨hm₁, hle₁⟩ := hsep₁ n
    obtain ⟨hm₂, hle₂⟩ := hsep₂ m
    exact ⟨hm₁, hm₂, mul_le_mul hle₁ hle₂ hδ₂.le (hδ₁.le.trans hle₁)⟩
  · refine ⟨Complex.isUniformlySeparatedSeq_iff.mpr ⟨hlam, δ, hδ, fun n ↦ ?_⟩,
      Complex.isUniformlySeparatedSeq_iff.mpr ⟨hgam, δ, hδ, fun m ↦ ?_⟩⟩
    · obtain ⟨hm₁, hm₂, hle⟩ := hprod n 0
      obtain ⟨hp₁_nn, _⟩ := tprod_nonneg_and_le_one hm₁
        (fun k ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun k ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hlam k.1) (hlam n)).le)
      obtain ⟨_, hp₂_le⟩ := tprod_nonneg_and_le_one hm₂
        (fun l ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun l ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hgam l.1) (hgam 0)).le)
      exact ⟨hm₁, hle.trans (mul_le_of_le_one_right hp₁_nn hp₂_le)⟩
    · obtain ⟨hm₁, hm₂, hle⟩ := hprod 0 m
      obtain ⟨_, hp₁_le⟩ := tprod_nonneg_and_le_one hm₁
        (fun k ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun k ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hlam k.1) (hlam 0)).le)
      obtain ⟨hp₂_nn, _⟩ := tprod_nonneg_and_le_one hm₂
        (fun l ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun l ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hgam l.1) (hgam m)).le)
      exact ⟨hm₂, hle.trans (mul_le_of_le_one_left hp₂_nn hp₁_le)⟩

end TensorCarlesonCondition

/-! ### 3. Weighted Evaluation Operator and Sharp Tensor Interpolation Equivalences -/

section TensorWeightedEval

/-- Sequence-pair weighted evaluation operator `φ_Λ` on pure-tensor pairs `(f, g)` of
`TauCeti.HardySpace`, sending `(f, g)` to
`(k ↦ √(1 - ‖lam k‖ ^ 2) * f(lam k), l ↦ √(1 - ‖gam l‖ ^ 2) * g(gam l))`. -/
def pureTensorWeightedEval (lam gam : ℕ → ℂ) (f g : TauCeti.HardySpace) :
    (ℕ → ℂ) × (ℕ → ℂ) :=
  (TauCeti.HardySpace.weightedEvalSeq lam f, TauCeti.HardySpace.weightedEvalSeq gam g)

/-- Definitional equation for `pureTensorWeightedEval`. -/
theorem pureTensorWeightedEval_def (lam gam : ℕ → ℂ) :
    pureTensorWeightedEval lam gam = fun f g : TauCeti.HardySpace ↦
      (TauCeti.HardySpace.weightedEvalSeq lam f, TauCeti.HardySpace.weightedEvalSeq gam g) := by
  rfl

@[simp, grind =] theorem pureTensorWeightedEval_apply (lam gam : ℕ → ℂ)
    (f g : TauCeti.HardySpace) :
    pureTensorWeightedEval lam gam f g =
      (TauCeti.HardySpace.weightedEvalSeq lam f, TauCeti.HardySpace.weightedEvalSeq gam g) := by
  rfl

/-- Bounded `ℂ`-linear tensor weighted evaluation operator `φ_Λ` from
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace` to
`HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)` associated with a repaired tensor
Carleson pair `h : IsTensorCarlesonSeq lam gam`. -/
def tensorWeightedEvalCLM {lam gam : ℕ → ℂ} (h : IsTensorCarlesonSeq lam gam) :
    HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace →L[ℂ]
      HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertTensor.mapL (TauCeti.HardySpace.weightedEvalCLM h.1)
    (TauCeti.HardySpace.weightedEvalCLM h.2)

/-- Definitional equation for `tensorWeightedEvalCLM`. -/
theorem tensorWeightedEvalCLM_def {lam gam : ℕ → ℂ} (h : IsTensorCarlesonSeq lam gam) :
    tensorWeightedEvalCLM h =
      HilbertTensor.mapL (TauCeti.HardySpace.weightedEvalCLM h.1)
        (TauCeti.HardySpace.weightedEvalCLM h.2) := by rfl

@[simp, grind =] theorem tensorWeightedEvalCLM_tmul {lam gam : ℕ → ℂ}
    (h : IsTensorCarlesonSeq lam gam) (f g : TauCeti.HardySpace) :
    tensorWeightedEvalCLM h (HilbertTensor.tmul ℂ f g) =
      HilbertTensor.tmul ℂ (TauCeti.HardySpace.weightedEvalCLM h.1 f)
        (TauCeti.HardySpace.weightedEvalCLM h.2 g) := by
  rw [tensorWeightedEvalCLM_def, HilbertTensor.mapL_tmul]

/-- Surjectivity of `tensorWeightedEvalCLM h` onto the completed tensor product
`HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)` whenever
`h : IsTensorCarlesonSeq lam gam`. -/
theorem surjective_tensorWeightedEvalCLM {lam gam : ℕ → ℂ} (h : IsTensorCarlesonSeq lam gam) :
    Function.Surjective (tensorWeightedEvalCLM h) := fun w ↦ by
  have hlam := h.mem_ball_left; have hgam := h.mem_ball_right
  obtain ⟨_, _, hr₁⟩ :=
    (TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff hlam).mpr h.1
  obtain ⟨_, _, hr₂⟩ :=
    (TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff hgam).mpr h.2
  have hr := hr₁.tmul hr₂
  obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr
  obtain ⟨_, hmom⟩ := (InnerProductSpace.isRieszSequence_iff_bessel_and_moment hA hAB).mp hr
  obtain ⟨z, hz, _⟩ := hmom (HilbertTensor.lpTwoEquiv w)
  refine ⟨z, HilbertTensor.lpTwoEquiv.injective (lp.ext (funext fun p ↦ ?_))⟩
  have hana₁ : hr₁.isBesselFamily.analysisCLM = TauCeti.HardySpace.weightedEvalCLM h.1 := by
    ext f k; rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply,
      TauCeti.HardySpace.inner_normalize_reproducingKernel_eq_weightedEvalSeq hlam,
      TauCeti.HardySpace.weightedEvalCLM_apply]
  have hana₂ : hr₂.isBesselFamily.analysisCLM = TauCeti.HardySpace.weightedEvalCLM h.2 := by
    ext g l; rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply,
      TauCeti.HardySpace.inner_normalize_reproducingKernel_eq_weightedEvalSeq hgam,
      TauCeti.HardySpace.weightedEvalCLM_apply]
  have hcomp := hr₁.isBesselFamily.analysisCLM_tmul hr₂.isBesselFamily
  rw [hana₁, hana₂, ← tensorWeightedEvalCLM_def h] at hcomp
  have hp := congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ (x : ℕ × ℕ → ℂ) p)
    (DFunLike.congr_fun hcomp z)
  rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, hz p] at hp
  exact hp.symm

/-- **Tensor Riesz-Sequence Characterization**: for sequences `lam, gam : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1`, `IsTensorCarlesonSeq lam gam` holds if and only if the completed
pure-tensor family of unit-normalized Szegő reproducing kernels forms a Riesz sequence in
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`. -/
theorem isTensorCarlesonSeq_iff_isRieszSequence_tmul_reproducingKernel {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) :
    IsTensorCarlesonSeq lam gam ↔
      ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
          (NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨lam p.1, hlam p.1⟩))
          (NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨gam p.2, hgam p.2⟩)))
        A B := by
  let u : ℕ → TauCeti.HardySpace :=
    fun k ↦ NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
  let v : ℕ → TauCeti.HardySpace :=
    fun l ↦ NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨gam l, hgam l⟩)
  rw [InnerProductSpace.exists_isRieszSequence_tmul_iff (u := u) (v := v),
    TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff hlam,
    TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff hgam,
    isTensorCarlesonSeq_iff]

/-- **Factorized $H^\infty(\mathbb{D})$ Interpolation Characterization**: for sequences
`lam, gam : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1`, `IsTensorCarlesonSeq lam gam` holds if and only if
every pair of bounded sequences `z, w : ℕ → ℂ` admits bounded holomorphic functions `f, g` on
`Metric.ball (0 : ℂ) 1` satisfying `f (lam k) * g (gam l) = z k * w l` for all `k, l : ℕ`. -/
theorem isTensorCarlesonSeq_iff_factorized_hInfty_interpolation {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) :
    IsTensorCarlesonSeq lam gam ↔
      ∀ z w : ℕ → ℂ, (∃ B₁ : ℝ, ∀ k : ℕ, ‖z k‖ ≤ B₁) → (∃ B₂ : ℝ, ∀ l : ℕ, ‖w l‖ ≤ B₂) →
        ∃ f g : ℂ → ℂ, Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f ∧
          Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g ∧
          ∀ k l : ℕ, f (lam k) * g (gam l) = z k * w l := by
  rw [isTensorCarlesonSeq_iff, ← Complex.isHInftyInterpolatingSeq_iff_isUniformlySeparatedSeq,
    ← Complex.isHInftyInterpolatingSeq_iff_isUniformlySeparatedSeq,
    Complex.isHInftyInterpolatingSeq_iff, Complex.isHInftyInterpolatingSeq_iff]
  refine ⟨fun ⟨⟨_, hint₁⟩, ⟨_, hint₂⟩⟩ z w hz hw ↦ ?_, fun hint ↦ ⟨⟨hlam, ?_⟩, ⟨hgam, ?_⟩⟩⟩
  · obtain ⟨f, hf, hfz⟩ := hint₁ z hz
    obtain ⟨g, hg, hgw⟩ := hint₂ w hw
    exact ⟨f, g, hf, hg, fun k l ↦ by rw [hfz k, hgw l]⟩
  · intro z hz
    obtain ⟨f, g, hf, _, hfg⟩ := hint z (fun _ ↦ 1) hz ⟨1, fun _ ↦ by simp⟩
    refine ⟨(fun _ ↦ g (gam 0)) * f,
      (Complex.isBoundedHolomorphicOn_const (ball (0 : ℂ) 1) (g (gam 0))).mul hf, fun k ↦ ?_⟩
    simpa [Pi.mul_apply, mul_comm] using hfg k 0
  · intro w hw
    obtain ⟨f, g, _, hg, hfg⟩ := hint (fun _ ↦ 1) w ⟨1, fun _ ↦ by simp⟩ hw
    refine ⟨(fun _ ↦ f (lam 0)) * g,
      (Complex.isBoundedHolomorphicOn_const (ball (0 : ℂ) 1) (f (lam 0))).mul hg, fun l ↦ ?_⟩
    simpa [Pi.mul_apply] using hfg 0 l

/-- **Surjective Tensor Weighted Evaluation Characterization**: for sequences `lam, gam : ℕ → ℂ`
in `Metric.ball (0 : ℂ) 1`, `IsTensorCarlesonSeq lam gam` holds if and only if there exists a
surjective bounded linear operator `Φ` from
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace` onto
`HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)` acting as `pureTensorWeightedEval`
on all completed pure tensors `HilbertTensor.tmul ℂ f g`. -/
theorem isTensorCarlesonSeq_iff_exists_surjective_tensorWeightedEvalCLM {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) :
    IsTensorCarlesonSeq lam gam ↔
      ∃ Φ : HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace →L[ℂ]
          HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2),
        Function.Surjective Φ ∧
        ∀ f g : TauCeti.HardySpace,
          ∃ (hf : Memℓp (TauCeti.HardySpace.weightedEvalSeq lam f) 2)
            (hg : Memℓp (TauCeti.HardySpace.weightedEvalSeq gam g) 2),
            Φ (HilbertTensor.tmul ℂ f g) =
              HilbertTensor.tmul ℂ ⟨TauCeti.HardySpace.weightedEvalSeq lam f, hf⟩
                ⟨TauCeti.HardySpace.weightedEvalSeq gam g, hg⟩ := by
  refine ⟨fun h ↦ ⟨tensorWeightedEvalCLM h, surjective_tensorWeightedEvalCLM h, fun f g ↦ ?_⟩,
    fun ⟨Φ, hsurj, hΦ_tmul⟩ ↦ ?_⟩
  · let cf := TauCeti.HardySpace.weightedEvalCLM h.1 f
    let cg := TauCeti.HardySpace.weightedEvalCLM h.2 g
    have hf : Memℓp (TauCeti.HardySpace.weightedEvalSeq lam f) 2 :=
      TauCeti.HardySpace.coe_weightedEvalCLM_apply h.1 f ▸ lp.memℓp cf
    have hg : Memℓp (TauCeti.HardySpace.weightedEvalSeq gam g) 2 :=
      TauCeti.HardySpace.coe_weightedEvalCLM_apply h.2 g ▸ lp.memℓp cg
    refine ⟨hf, hg, ?_⟩
    rw [tensorWeightedEvalCLM_tmul]
    congr 1
    · exact lp.ext (TauCeti.HardySpace.coe_weightedEvalCLM_apply h.1 f)
    · exact lp.ext (TauCeti.HardySpace.coe_weightedEvalCLM_apply h.2 g)
  · let u : ℕ → TauCeti.HardySpace :=
      fun k ↦ NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)
    let v : ℕ → TauCeti.HardySpace :=
      fun l ↦ NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨gam l, hgam l⟩)
    let U : HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
        lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := HilbertTensor.lpTwoEquiv (𝕜 := ℂ) (ι₁ := ℕ) (ι₂ := ℕ)
    let Ψ : HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace →L[ℂ]
        lp (fun _ : ℕ × ℕ ↦ ℂ) 2 := U ∘L Φ
    have hΨ_surj : Function.Surjective Ψ := HilbertTensor.lpTwoEquiv.surjective.comp hsurj
    have hΨ_coord : ∀ (z : HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace) (p : ℕ × ℕ),
        (Ψ z : ℕ × ℕ → ℂ) p = ⟪HilbertTensor.tmul ℂ (u p.1) (v p.2), z⟫_ℂ := fun z p ↦ by
      have hext : (lp.evalCLM ℂ (fun _ : ℕ × ℕ ↦ ℂ) 2 p).comp Ψ =
          innerSL ℂ (HilbertTensor.tmul ℂ (u p.1) (v p.2)) :=
        HilbertTensor.hom_ext fun f g ↦ by
          obtain ⟨hf, hg, hfg⟩ := hΦ_tmul f g
          change HilbertTensor.lpTwoEquiv (Φ (HilbertTensor.tmul ℂ f g)) p = _
          rw [hfg, HilbertTensor.lpTwoEquiv_tmul, innerSL_apply_apply, HilbertTensor.inner_tmul,
            TauCeti.HardySpace.inner_normalize_reproducingKernel_eq_weightedEvalSeq hlam,
            TauCeti.HardySpace.inner_normalize_reproducingKernel_eq_weightedEvalSeq hgam]
      exact DFunLike.congr_fun hext z
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hv_bessel : InnerProductSpace.IsBesselFamily ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (u p.1) (v p.2)) (‖Ψ‖ ^ 2) := by
      refine InnerProductSpace.isBesselFamily_iff.mpr ⟨sq_nonneg ‖Ψ‖, fun z ↦ ?_⟩
      have hsum : Summable (fun p : ℕ × ℕ ↦ ‖(Ψ z : ℕ × ℕ → ℂ) p‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp (Ψ z)).summable (by rw [h2]; positivity)
      have htsum : (∑' p : ℕ × ℕ, ‖(Ψ z : ℕ × ℕ → ℂ) p‖ ^ 2) = ‖Ψ z‖ ^ 2 := by
        have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (Ψ z)
        rw [h2] at hn
        simpa [Real.rpow_two] using hn.symm
      simp_rw [hΨ_coord z] at hsum htsum
      refine ⟨hsum, htsum.trans_le ?_⟩
      calc ‖Ψ z‖ ^ 2 ≤ (‖Ψ‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Ψ.le_opNorm z) 2
        _ = ‖Ψ‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ 2
    obtain ⟨K, hK, hpre⟩ := Ψ.exists_preimage_norm_le hΨ_surj
    refine (isTensorCarlesonSeq_iff_isRieszSequence_tmul_reproducingKernel hlam hgam).mpr
      ⟨(K ^ 2)⁻¹, max (K ^ 2)⁻¹ (‖Ψ‖ ^ 2),
        (InnerProductSpace.isRieszSequence_iff_bessel_and_moment
          (inv_pos.mpr (pow_pos hK 2)) (le_max_left _ _)).mpr
          ⟨hv_bessel.mono (le_max_right _ _), fun c ↦ ?_⟩⟩
    obtain ⟨z, hz_eq, hz_norm⟩ := hpre c
    refine ⟨z, fun p ↦ ?_,
      (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2).trans_eq (by rw [inv_inv, mul_pow])⟩
    rw [← hΨ_coord z p, hz_eq]

/-- Disproof of the literal equivalence in Section 3.1: for `lam = Complex.dyadicBlaschkeSeq` and
`gam = Complex.dyadicBlaschkeSeq`, both sequences lie in `Metric.ball (0 : ℂ) 1`, factorized
$H^\infty(\mathbb{D})$ interpolation holds, and a surjective bounded tensor weighted evaluation
operator exists, while both `IsScalarProductCarlesonSeq` and `IsRowPuncturedScalarCarlesonSeq`
fail. -/
theorem not_literal_theorem3_iff :
    (∀ k : ℕ, Complex.dyadicBlaschkeSeq k ∈ ball (0 : ℂ) 1) ∧
    (∀ z w : ℕ → ℂ, (∃ B₁ : ℝ, ∀ k : ℕ, ‖z k‖ ≤ B₁) → (∃ B₂ : ℝ, ∀ l : ℕ, ‖w l‖ ≤ B₂) →
      ∃ f g : ℂ → ℂ, Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f ∧
        Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g ∧
        ∀ k l : ℕ, f (Complex.dyadicBlaschkeSeq k) * g (Complex.dyadicBlaschkeSeq l) =
          z k * w l) ∧
    (∃ Φ : HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace →L[ℂ]
        HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2),
      Function.Surjective Φ ∧
      ∀ f g : TauCeti.HardySpace,
        ∃ (hf : Memℓp (TauCeti.HardySpace.weightedEvalSeq Complex.dyadicBlaschkeSeq f) 2)
          (hg : Memℓp (TauCeti.HardySpace.weightedEvalSeq Complex.dyadicBlaschkeSeq g) 2),
          Φ (HilbertTensor.tmul ℂ f g) =
            HilbertTensor.tmul ℂ
              ⟨TauCeti.HardySpace.weightedEvalSeq Complex.dyadicBlaschkeSeq f, hf⟩
              ⟨TauCeti.HardySpace.weightedEvalSeq Complex.dyadicBlaschkeSeq g, hg⟩) ∧
    ¬ IsScalarProductCarlesonSeq Complex.dyadicBlaschkeSeq Complex.dyadicBlaschkeSeq ∧
    ¬ IsRowPuncturedScalarCarlesonSeq Complex.dyadicBlaschkeSeq Complex.dyadicBlaschkeSeq := by
  have hdyad := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq
  have hball := (Complex.isUniformlySeparatedSeq_iff.mp hdyad).1
  have htc : IsTensorCarlesonSeq Complex.dyadicBlaschkeSeq Complex.dyadicBlaschkeSeq :=
    ⟨hdyad, hdyad⟩
  exact ⟨hball, (isTensorCarlesonSeq_iff_factorized_hInfty_interpolation hball hball).mp htc,
    (isTensorCarlesonSeq_iff_exists_surjective_tensorWeightedEvalCLM hball hball).mp htc,
    not_isScalarProductCarlesonSeq _ _, not_isRowPuncturedScalarCarlesonSeq _ _⟩

private lemma summable_one_sub_norm_sq_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) :
    Summable (fun k : ℕ ↦ 1 - ‖z k‖ ^ 2) := by
  obtain ⟨hball, hsum⟩ := Complex.isBlaschkeSeq_iff.mp hz.isBlaschkeSeq
  refine (hsum.mul_left 2).of_nonneg_of_le
    (fun k ↦ by nlinarith [norm_nonneg (z k), mem_ball_zero_iff.mp (hball k)])
    (fun k ↦ by nlinarith [norm_nonneg (z k), mem_ball_zero_iff.mp (hball k)])

/-- Every `IsTensorCarlesonSeq lam gam` satisfies double defect summability
`Summable (fun p : ℕ × ℕ ↦ (1 - ‖lam p.1‖ ^ 2) * (1 - ‖gam p.2‖ ^ 2))`. -/
theorem IsTensorCarlesonSeq.summable_one_sub_norm_sq_mul {lam gam : ℕ → ℂ}
    (h : IsTensorCarlesonSeq lam gam) :
    Summable (fun p : ℕ × ℕ ↦ (1 - ‖lam p.1‖ ^ 2) * (1 - ‖gam p.2‖ ^ 2)) :=
  Summable.mul_of_nonneg (summable_one_sub_norm_sq_of_isUniformlySeparatedSeq h.1)
    (summable_one_sub_norm_sq_of_isUniformlySeparatedSeq h.2)
    (fun k ↦ sub_nonneg.mpr <| sq_le_one_iff₀ (norm_nonneg _) |>.mpr
      (mem_ball_zero_iff.mp (h.mem_ball_left k)).le)
    (fun l ↦ sub_nonneg.mpr <| sq_le_one_iff₀ (norm_nonneg _) |>.mpr
      (mem_ball_zero_iff.mp (h.mem_ball_right l)).le)

/-- Every `IsTensorCarlesonSeq lam gam` forces both moduli `‖lam k‖` and `‖gam l‖` to converge to
`1` as `k, l → ∞`. -/
theorem IsTensorCarlesonSeq.tendsto_norm_atTop_one {lam gam : ℕ → ℂ}
    (h : IsTensorCarlesonSeq lam gam) :
    Tendsto (fun k : ℕ ↦ ‖lam k‖) atTop (𝓝 1) ∧ Tendsto (fun l : ℕ ↦ ‖gam l‖) atTop (𝓝 1) :=
  ⟨by simpa using tendsto_const_nhds (x := (1 : ℝ)).sub
        (Complex.isBlaschkeSeq_iff.mp h.1.isBlaschkeSeq).2.tendsto_atTop_zero,
    by simpa using tendsto_const_nhds (x := (1 : ℝ)).sub
        (Complex.isBlaschkeSeq_iff.mp h.2.isBlaschkeSeq).2.tendsto_atTop_zero⟩

end TensorWeightedEval

/-! ### 4. Exponential Radial Separation and Errata Disproofs -/

section ExponentialRadialSeparation

/-- Disproof of scalar-product injectivity under factorwise injectivity and disjoint ranges: there
exist injective sequences `lam, gam : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` with disjoint ranges whose
pointwise product `p ↦ lam p.1 * gam p.2` is not injective on `ℕ × ℕ`. -/
theorem exists_injective_disjoint_not_injective_mul :
    ∃ lam gam : ℕ → ℂ,
      (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧
      (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
      Function.Injective lam ∧
      Function.Injective gam ∧
      Disjoint (Set.range lam) (Set.range gam) ∧
      ¬ Function.Injective (fun p : ℕ × ℕ ↦ lam p.1 * gam p.2) := by
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  let s : ℕ → ℝ
    | 0 => 2 / 3
    | l + 1 => (1 / 3 : ℝ) ^ (l + 1)
  let lam : ℕ → ℂ := fun k ↦ (r k : ℂ)
  let gam : ℕ → ℂ := fun l ↦ (s l : ℂ)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_le_half : ∀ k : ℕ, r k ≤ 1 / 2 := fun k ↦ by
    simpa [r] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.succ_pos k)
  have hs_pos : ∀ l : ℕ, 0 < s l := by rintro (_ | l) <;> [norm_num [s]; (dsimp [s]; positivity)]
  have hs_lt_one : ∀ l : ℕ, s l < 1 := by
    rintro (_ | l)
    · norm_num [s]
    · dsimp [s]; exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero l)
  have hr_anti : StrictAnti r := strictAnti_nat_of_succ_lt fun k ↦ by
    dsimp [r]; rw [pow_succ']; linarith [hr_pos k]
  have hs_anti : StrictAnti s := strictAnti_nat_of_succ_lt <| by
    rintro (_ | l)
    · norm_num [s]
    · change (1 / 3 : ℝ) ^ (l + 2) < (1 / 3 : ℝ) ^ (l + 1)
      have hp : 0 < (1 / 3 : ℝ) ^ (l + 1) := by positivity
      rw [pow_succ']; linarith
  refine ⟨lam, gam, fun k ↦ ?_, fun l ↦ ?_,
    fun _ _ h ↦ hr_anti.injective (Complex.ofReal_injective h),
    fun _ _ h ↦ hs_anti.injective (Complex.ofReal_injective h), ?_, ?_⟩
  · rw [mem_ball_zero_iff]; dsimp [lam]; rw [Complex.norm_of_nonneg (hr_pos k).le]
    linarith [hr_le_half k]
  · rw [mem_ball_zero_iff]; dsimp [gam]; rw [Complex.norm_of_nonneg (hs_pos l).le]
    exact hs_lt_one l
  · rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨l, hkl⟩
    have hrs : r k = s l := Complex.ofReal_injective hkl.symm
    cases l with
    | zero => change r k = 2 / 3 at hrs; linarith [hr_le_half k]
    | succ m =>
      change (1 / 2 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ (m + 1) at hrs
      have hreal : ((3 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        push_cast
        rw [one_div_pow, one_div_pow, one_div, one_div, inv_inj] at hrs
        exact hrs.symm
      have hnat : 3 ^ (m + 1) = 2 ^ (k + 1) := Nat.cast_inj.mp hreal
      have hodd : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n ↦ by
        induction n with | zero => rfl | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
      have heven : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
      have hmod := congrArg (· % 2) hnat
      rw [hodd (m + 1), heven] at hmod
      exact one_ne_zero hmod
  · intro hinj
    have hmul : lam 1 * gam 0 = lam 0 * gam 1 := by dsimp [lam, gam, r, s]; push_cast; ring
    have hp : ((1 : ℕ), (0 : ℕ)) = (0, 1) := hinj hmul
    exact one_ne_zero (congrArg Prod.fst hp)

/-- Disproof of the literal product-ratio condition: for any sequences `lam, gam : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1` and any `c ∈ Set.Ioo (0 : ℝ) 1`, the inequality
`(1 - ‖lam k * gam (l + 1)‖) / (1 - ‖lam k * gam l‖) ≤ c` cannot hold for all `k, l : ℕ`. -/
theorem not_exists_literal_product_ratio_le {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ¬ ∀ k l : ℕ, (1 - ‖lam k * gam (l + 1)‖) / (1 - ‖lam k * gam l‖) ≤ c := fun hle ↦ by
  have ha0 : ‖lam 0‖ < 1 := mem_ball_zero_iff.mp (hlam 0)
  have hlow : ∀ l : ℕ, 1 - ‖lam 0‖ ≤ 1 - ‖lam 0 * gam l‖ := fun l ↦ by
    rw [norm_mul]
    linarith [mul_le_of_le_one_right (norm_nonneg (lam 0)) (mem_ball_zero_iff.mp (hgam l)).le]
  have hpow : ∀ l : ℕ, 1 - ‖lam 0 * gam l‖ ≤ c ^ l * (1 - ‖lam 0 * gam 0‖) := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih =>
      have hstep : 1 - ‖lam 0 * gam (l + 1)‖ ≤ c * (1 - ‖lam 0 * gam l‖) :=
        (div_le_iff₀ ((sub_pos.mpr ha0).trans_le (hlow l))).mp (hle 0 l)
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih hc.1.le).trans_eq
        (by rw [pow_succ', mul_assoc]))
  have hlim : Tendsto (fun l : ℕ ↦ c ^ l * (1 - ‖lam 0 * gam 0‖)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const _
  linarith [ge_of_tendsto hlim (Eventually.of_forall fun l ↦ (hlow l).trans (hpow l))]

/-- Disproof of literal necessity for positive strictly increasing radial sequences: there exist
disjoint strictly increasing radial sequences `r, s : ℕ → ℝ` in `Set.Ioo (0 : ℝ) 1` satisfying
`IsTensorCarlesonSeq (fun k ↦ (r k : ℂ)) (fun l ↦ (s l : ℂ))` for which no `c ∈ Set.Ioo (0 : ℝ) 1`
satisfies `(1 - ‖(r k : ℂ) * (s (l + 1) : ℂ)‖) / (1 - ‖(r k : ℂ) * (s l : ℂ)‖) ≤ c` for all
`k, l : ℕ`. -/
theorem exists_pos_strictMono_isTensorCarlesonSeq_not_literal_ratio :
    ∃ r s : ℕ → ℝ, (∀ k : ℕ, r k ∈ Ioo (0 : ℝ) 1) ∧ (∀ l : ℕ, s l ∈ Ioo (0 : ℝ) 1) ∧
      StrictMono r ∧ StrictMono s ∧
      Disjoint (Set.range r) (Set.range s) ∧
      IsTensorCarlesonSeq (fun k : ℕ ↦ (r k : ℂ)) (fun l : ℕ ↦ (s l : ℂ)) ∧
      ¬ ∃ c ∈ Ioo (0 : ℝ) 1, ∀ k l : ℕ,
        (1 - ‖(r k : ℂ) * (s (l + 1) : ℂ)‖) / (1 - ‖(r k : ℂ) * (s l : ℂ)‖) ≤ c := by
  let r : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)
  let s : ℕ → ℝ := fun l ↦ 1 - (1 / 3 : ℝ) ^ (l + 1)
  have hr_mem : ∀ k : ℕ, r k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hpos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hlt : (1 / 2 : ℝ) ^ (k + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hs_mem : ∀ l : ℕ, s l ∈ Ioo (0 : ℝ) 1 := fun l ↦ by
    have hpos : 0 < (1 / 3 : ℝ) ^ (l + 1) := by positivity
    have hlt : (1 / 3 : ℝ) ^ (l + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero l)
    exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
    sub_lt_sub_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (k + 1))) 1
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun l ↦
    sub_lt_sub_left
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (l + 1))) 1
  have hdisj : Disjoint (Set.range r) (Set.range s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨l, hkl⟩
    have heq : (1 / 2 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ (l + 1) := by
      dsimp [r, s] at hkl; linarith
    have hreal : ((3 ^ (l + 1) : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      push_cast
      rw [one_div_pow, one_div_pow, one_div, one_div, inv_inj] at heq
      exact heq.symm
    have hnat : 3 ^ (l + 1) = 2 ^ (k + 1) := Nat.cast_inj.mp hreal
    have hodd : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hmod := congrArg (· % 2) hnat
    rw [hodd (l + 1), heven] at hmod
    exact one_ne_zero hmod
  have hr_ball : ∀ k : ℕ, ((r k : ℂ)) ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hr_mem k).1.le]
    exact (hr_mem k).2
  have hs_ball : ∀ l : ℕ, ((s l : ℂ)) ∈ ball (0 : ℂ) 1 := fun l ↦ by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (hs_mem l).1.le]
    exact (hs_mem l).2
  have hrat_r : ∀ k : ℕ, (1 - ‖(r (k + 1) : ℂ)‖) / (1 - ‖(r k : ℂ)‖) ≤ 1 / 2 := fun k ↦ by
    rw [Complex.norm_of_nonneg (hr_mem (k + 1)).1.le, Complex.norm_of_nonneg (hr_mem k).1.le]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have h1 : 1 - r (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      dsimp [r]; rw [pow_succ']; ring
    have h2 : 1 - r k = (1 / 2 : ℝ) ^ (k + 1) := by dsimp [r]; ring
    rw [h1, h2, mul_div_cancel_right₀ (1 / 2 : ℝ) hpos.ne']
  have hrat_s : ∀ l : ℕ, (1 - ‖(s (l + 1) : ℂ)‖) / (1 - ‖(s l : ℂ)‖) ≤ 1 / 3 := fun l ↦ by
    rw [Complex.norm_of_nonneg (hs_mem (l + 1)).1.le, Complex.norm_of_nonneg (hs_mem l).1.le]
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (l + 1) := by positivity
    have h1 : 1 - s (l + 1) = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (l + 1) := by
      dsimp [s]; rw [pow_succ']; ring
    have h2 : 1 - s l = (1 / 3 : ℝ) ^ (l + 1) := by dsimp [s]; ring
    rw [h1, h2, mul_div_cancel_right₀ (1 / 3 : ℝ) hpos.ne']
  have htc : IsTensorCarlesonSeq (fun k : ℕ ↦ (r k : ℂ)) (fun l : ℕ ↦ (s l : ℂ)) :=
    ⟨Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le hr_ball
        ⟨by norm_num, by norm_num⟩ hrat_r,
      Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le hs_ball
        ⟨by norm_num, by norm_num⟩ hrat_s⟩
  exact ⟨r, s, hr_mem, hs_mem, hr_mono, hs_mono, hdisj, htc, fun ⟨c, hc, hle⟩ ↦
    not_exists_literal_product_ratio_le htc.mem_ball_left htc.mem_ball_right hc hle⟩

/-- Repaired pair-injectivity: if `lam : ℕ → ℂ` and `gam : ℕ → ℂ` are injective, then the Cartesian
bidisc sequence `p ↦ (lam p.1, gam p.2)` is injective on `ℕ × ℕ` (without requiring disjoint ranges
of `lam` and `gam`). -/
theorem injective_prod_of_injective {lam gam : ℕ → ℂ}
    (hlam : Function.Injective lam) (hgam : Function.Injective gam) :
    Function.Injective (fun p : ℕ × ℕ ↦ (lam p.1, gam p.2)) :=
  fun _ _ h ↦ Prod.ext (hlam (Prod.mk.inj h).1) (hgam (Prod.mk.inj h).2)

/-- **Repaired Tensor Hayman–Newman Sufficiency**: if `lam, gam : ℕ → ℂ` lie in
`Metric.ball (0 : ℂ) 1` and satisfy factorwise exponential radial decay with constants
`c₁, c₂ ∈ Set.Ioo (0 : ℝ) 1`, then `IsTensorCarlesonSeq lam gam` holds. -/
theorem isTensorCarlesonSeq_of_one_sub_norm_succ_div_le {lam gam : ℕ → ℂ} {c₁ c₂ : ℝ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (hsep₁ : ∀ k : ℕ, (1 - ‖lam (k + 1)‖) / (1 - ‖lam k‖) ≤ c₁)
    (hsep₂ : ∀ l : ℕ, (1 - ‖gam (l + 1)‖) / (1 - ‖gam l‖) ≤ c₂) :
    IsTensorCarlesonSeq lam gam :=
  ⟨Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le hlam hc₁ hsep₁,
    Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le hgam hc₂ hsep₂⟩

/-- Single-constant specialization of `isTensorCarlesonSeq_of_one_sub_norm_succ_div_le` when both
factors satisfy exponential radial decay with the same ratio `c ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isTensorCarlesonSeq_of_one_sub_norm_succ_div_le_same {lam gam : ℕ → ℂ} {c : ℝ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hsep₁ : ∀ k : ℕ, (1 - ‖lam (k + 1)‖) / (1 - ‖lam k‖) ≤ c)
    (hsep₂ : ∀ l : ℕ, (1 - ‖gam (l + 1)‖) / (1 - ‖gam l‖) ≤ c) :
    IsTensorCarlesonSeq lam gam :=
  isTensorCarlesonSeq_of_one_sub_norm_succ_div_le hlam hgam hc hc hsep₁ hsep₂

/-- **Repaired Tensor Hayman–Newman Equivalence for Monotone Radial Sequences**: for strictly
increasing sequences `r, s : ℕ → ℝ` in `Set.Ico (0 : ℝ) 1`, the radial pair
`(k ↦ (r k : ℂ), l ↦ (s l : ℂ))` satisfies `IsTensorCarlesonSeq` if and only if there exists a
common constant `c ∈ Set.Ioo (0 : ℝ) 1` bounding both `(1 - r (k + 1)) / (1 - r k) ≤ c` and
`(1 - s (l + 1)) / (1 - s l) ≤ c` for all `k, l : ℕ`. -/
theorem isTensorCarlesonSeq_ofReal_iff_exists_one_sub_succ_div_le {r s : ℕ → ℝ}
    (hr : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1) (hs : ∀ l : ℕ, s l ∈ Ico (0 : ℝ) 1)
    (hrmono : StrictMono r) (hsmono : StrictMono s) :
    IsTensorCarlesonSeq (fun k : ℕ ↦ (r k : ℂ)) (fun l : ℕ ↦ (s l : ℂ)) ↔
      ∃ c ∈ Ioo (0 : ℝ) 1,
        (∀ k : ℕ, (1 - r (k + 1)) / (1 - r k) ≤ c) ∧
        (∀ l : ℕ, (1 - s (l + 1)) / (1 - s l) ≤ c) := by
  rw [isTensorCarlesonSeq_iff,
    Complex.isUniformlySeparatedSeq_ofReal_iff_exists_one_sub_succ_div_le hr hrmono,
    Complex.isUniformlySeparatedSeq_ofReal_iff_exists_one_sub_succ_div_le hs hsmono]
  refine ⟨fun ⟨⟨c₁, hc₁, hr_le⟩, ⟨c₂, hc₂, hs_le⟩⟩ ↦
      ⟨max c₁ c₂, ⟨hc₁.1.trans_le (le_max_left _ _), max_lt hc₁.2 hc₂.2⟩,
        fun k ↦ (hr_le k).trans (le_max_left _ _),
        fun l ↦ (hs_le l).trans (le_max_right _ _)⟩,
    fun ⟨c, hc, hr_le, hs_le⟩ ↦ ⟨⟨c, hc, hr_le⟩, ⟨c, hc, hs_le⟩⟩⟩

/-- Factorwise sharpness witness: pairing the exponentially separated `Complex.dyadicBlaschkeSeq`
in the first slot with the sub-exponential strictly increasing `Complex.harmonicRadialSeq` in the
second slot fails `IsTensorCarlesonSeq`. -/
theorem not_isTensorCarlesonSeq_dyadic_harmonicRadialSeq :
    ¬ IsTensorCarlesonSeq Complex.dyadicBlaschkeSeq
      (fun l : ℕ ↦ (Complex.harmonicRadialSeq l : ℂ)) :=
  fun h ↦ Complex.not_isUniformlySeparatedSeq_harmonicRadialSeq h.2

end ExponentialRadialSeparation

end Papers.arxiv_2308_11330
