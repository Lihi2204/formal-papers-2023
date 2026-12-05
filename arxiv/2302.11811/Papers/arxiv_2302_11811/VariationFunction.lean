module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Ordered normed spaces of
   functions of bounded variation", arXiv:2302.11811, https://arxiv.org/abs/2302.11811. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11811.BoundedVariation

/-!
# Positive and Negative Variations and the Variation Function

This module formalizes positive and negative partition variation sums, positive and negative
total variations $\mathcal{V}^+(f)$ and $\mathcal{V}^-(f)$, the variation function
$\mathcal{V}_f : [x, y] \to Y$, its positive and negative variation components
$\mathcal{V}_f^\pm$, the Jordan-type monotone decomposition of functions of bounded variation,
and two-sided variation-function inequalities under standard Lean axioms.

All results hold unconditionally over an arbitrary partially ordered domain `X`: affine
order-isomorphism preservation of least upper bounds establishes $\mathcal{V}(f) =
\mathcal{V}^+(f) + \mathcal{V}^-(f)$ in any absolutely ordered space without forming incomparable
partition unions, and unconditional subinterval superadditivity `IsBV.totalVar_restrict_add_le`
yields monotonicity of $\mathcal{V}_f$ and $\mathcal{V}_f^\pm$ on any Dedekind-complete vector
lattice `Y`.

## Main declarations

- `Papers.arxiv_2302_11811.Partition.posSum`, `Papers.arxiv_2302_11811.Partition.negSum`,
  `Papers.arxiv_2302_11811.Partition.sum_eq_posSum_add_negSum`,
  `Papers.arxiv_2302_11811.Partition.sub_endpoints_eq_posSum_sub_negSum`,
  `Papers.arxiv_2302_11811.Partition.posSum_mono`,
  `Papers.arxiv_2302_11811.Partition.negSum_mono`: positive and negative partition sums,
  orthogonal sum/difference identities, closed-form affine representations, and refinement
  monotonicity.
- `Papers.arxiv_2302_11811.posPartitionSumRange`,
  `Papers.arxiv_2302_11811.negPartitionSumRange`,
  `Papers.arxiv_2302_11811.IsPosBV`, `Papers.arxiv_2302_11811.IsNegBV`,
  `Papers.arxiv_2302_11811.posVar`, `Papers.arxiv_2302_11811.negVar`,
  `Papers.arxiv_2302_11811.BV.posVar`, `Papers.arxiv_2302_11811.BV.negVar`,
  `Papers.arxiv_2302_11811.IsBV.totalVar_eq_posVar_add_negVar`,
  `Papers.arxiv_2302_11811.BV.totalVar_eq_posVar_add_negVar`: positive and negative total
  variations and $\mathcal{V}(f) = \mathcal{V}^+(f) + \mathcal{V}^-(f)$.
- `Papers.arxiv_2302_11811.variationFun`, `Papers.arxiv_2302_11811.BV.variation`,
  `Papers.arxiv_2302_11811.IsBV.monotone_variationFun`,
  `Papers.arxiv_2302_11811.IsBV.abs_sub_leftPt_le_variationFun`,
  `Papers.arxiv_2302_11811.variationFun_eq_self_of_monotone`,
  `Papers.arxiv_2302_11811.BV.variation_variation`: the variation function $\mathcal{V}_f$, its
  monotonicity, endpoint values, pointwise domination, and idempotence.
- `Papers.arxiv_2302_11811.posVariationFun`, `Papers.arxiv_2302_11811.negVariationFun`,
  `Papers.arxiv_2302_11811.BV.posVariation`, `Papers.arxiv_2302_11811.BV.negVariation`,
  `Papers.arxiv_2302_11811.BV.variation_eq_posVariation_add_negVariation`,
  `Papers.arxiv_2302_11811.BV.eq_constBV_add_posVariation_sub_negVariation`: positive and
  negative variation functions $\mathcal{V}_f^\pm$ and Jordan decomposition.
- `Papers.arxiv_2302_11811.BV.abs_variation_sub_le_variation_add`,
  `Papers.arxiv_2302_11811.BV.abs_variation_sub_le_variation_sub`,
  `Papers.arxiv_2302_11811.BV.abs_totalVar_sub_le_totalVar_add`,
  `Papers.arxiv_2302_11811.BV.abs_totalVar_sub_le_totalVar_sub`,
  `Papers.arxiv_2302_11811.BV.abs_variation_sub_le_variation_variation_add`,
  `Papers.arxiv_2302_11811.BV.abs_variation_sub_le_variation_variation_sub`: two-sided triangle
  and reverse-triangle inequalities for $\mathcal{V}_f$ and $\mathcal{V}(f)$.

## Source correspondence

- `main.tex`, Section 4 (lines 298–396):
  - Positive/negative partition sums and variations $\mathcal{V}^\pm(f)$ (line 298).
  - Proposition 4.1 (`\label{9}`, lines 300–349): `Partition.sum_eq_posSum_add_negSum`,
    `Partition.sub_endpoints_eq_posSum_sub_negSum`, `Partition.posSum_mono`,
    `Partition.negSum_mono`, `IsBV.totalVar_eq_posVar_add_negVar`, and
    `BV.totalVar_eq_posVar_add_negVar`.
  - Definition 4.2 (lines 353–355): `variationFun` and `BV.variation`.
  - Theorem 4.3 (`\label{13}`, lines 359–384): `IsBV.monotone_variationFun`,
    `variationFun_leftPt`, `IsBV.abs_sub_leftPt_le_variationFun`,
    `variationFun_eq_self_of_monotone`, `BV.variation_eq_self_of_monotone`,
    `posVariationFun`, `negVariationFun`, `IsBV.posVariationFun_nonneg`,
    `IsBV.negVariationFun_nonneg`, `IsBV.monotone_posVariationFun`,
    `IsBV.monotone_negVariationFun`, `BV.variation_eq_posVariation_add_negVariation`, and
    `BV.eq_constBV_add_posVariation_sub_negVariation`.
  - Corollary 4.4 (`\label{14}`, lines 386–396): `BV.variation_add_ineq_chain`,
    `BV.variation_sub_ineq_chain`, `BV.abs_totalVar_sub_le_totalVar_add`,
    `BV.abs_totalVar_sub_le_totalVar_sub`, `BV.abs_variation_sub_le_variation_variation_add`,
    and `BV.abs_variation_sub_le_variation_variation_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Set

namespace Papers.arxiv_2302_11811

section PrivateHelpers

private lemma aosPosPart_zero_local {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y] :
    aosPosPart (0 : Y) = 0 := by
  rw [aosPosPart_def, abs_zero_aos, add_zero, smul_zero]

private lemma aosNegPart_zero_local {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y] :
    aosNegPart (0 : Y) = 0 := by
  rw [aosNegPart_def, abs_zero_aos, sub_self, smul_zero]

private lemma aosPosPart_neg_local {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (u : Y) : aosPosPart (-u) = aosNegPart u := by
  rw [aosPosPart_def, aosNegPart_def, abs_neg_aos, sub_eq_add_neg]

private lemma isLUB_half_add_image {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] {s : Set Y} {a c : Y}
    (hs : IsLUB s a) :
    IsLUB ((fun u ↦ (2 : ℝ)⁻¹ • (u + c)) '' s) ((2 : ℝ)⁻¹ • (a + c)) := by
  have himg : (fun u ↦ (2 : ℝ)⁻¹ • (u + c)) '' s = ((2 : ℝ)⁻¹ • ·) '' ((· + c) '' s) := by
    ext w; simp only [Set.mem_image]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ ⟨u + c, ⟨u, hu, rfl⟩, hw⟩, fun ⟨_, ⟨u, hu, rfl⟩, hw⟩ ↦ ⟨u, hu, hw⟩⟩
  rw [himg]
  exact VectorLattice.isLUB_image_smul_of_pos (by positivity)
    (VectorLattice.isLUB_image_add_right hs c)

private lemma isLUB_half_sub_image {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] {s : Set Y} {a c : Y}
    (hs : IsLUB s a) :
    IsLUB ((fun u ↦ (2 : ℝ)⁻¹ • (u - c)) '' s) ((2 : ℝ)⁻¹ • (a - c)) := by
  simpa only [sub_eq_add_neg] using isLUB_half_add_image (c := -c) hs

private lemma restrictLeft_rightPt_eq {X Y : Type*} [PartialOrder X] {x y : X} (_hxy : x ≤ y)
    (f : Set.Icc x y → Y) (z : Set.Icc x y) :
    restrictLeft z.2.1 z.2.2 f (rightPt z.2.1) = f z := by
  rw [restrictLeft_apply]; exact congrArg f (Subtype.ext (coe_rightPt z.2.1))

private lemma restrictLeft_leftPt_eq {X Y : Type*} [PartialOrder X] {x y : X} (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (z : Set.Icc x y) :
    restrictLeft z.2.1 z.2.2 f (leftPt z.2.1) = f (leftPt hxy) := by
  rw [restrictLeft_apply]
  exact congrArg f (Subtype.ext ((coe_leftPt z.2.1).trans (coe_leftPt hxy).symm))

end PrivateHelpers

/-! ### Positive and Negative Partition Sums -/

namespace Partition

section PosNegSums

variable {X : Type*} [PartialOrder X] {x y z : X}

/-- Positive partition variation sum
$\Sigma_{\mathcal{P}}^+[f] := \sum_{i=1}^{n_{\mathcal{P}}} [f(x_i) - f(x_{i-1})]^+$. -/
noncomputable def posSum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) : Y :=
  P.pairSum hxy (fun a b ↦ aosPosPart (f b - f a))

lemma posSum_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) :
    P.posSum hxy f = P.pairSum hxy (fun a b ↦ aosPosPart (f b - f a)) := rfl

/-- Negative partition variation sum
$\Sigma_{\mathcal{P}}^-[f] := \sum_{i=1}^{n_{\mathcal{P}}} [f(x_i) - f(x_{i-1})]^-$. -/
noncomputable def negSum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) : Y :=
  P.pairSum hxy (fun a b ↦ aosNegPart (f b - f a))

lemma negSum_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) :
    P.negSum hxy f = P.pairSum hxy (fun a b ↦ aosNegPart (f b - f a)) := rfl

lemma posSum_eq_zero_of_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (h : x = y) (f : Set.Icc x y → Y) (P : Partition x y) : P.posSum hxy f = 0 :=
  P.pairSum_eq_zero_of_eq hxy h _

lemma negSum_eq_zero_of_eq {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (h : x = y) (f : Set.Icc x y → Y) (P : Partition x y) : P.negSum hxy f = 0 :=
  P.pairSum_eq_zero_of_eq hxy h _

/-- Orthogonal sum decomposition $\Sigma_{\mathcal{P}}[f] = \Sigma_{\mathcal{P}}^+[f] +
\Sigma_{\mathcal{P}}^-[f]$ for every partition `P` of `[x, y]`. -/
theorem sum_eq_posSum_add_negSum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.sum hxy f = P.posSum hxy f + P.negSum hxy f := by
  rw [posSum_def, negSum_def, ← P.pairSum_add hxy, sum_def]
  simp only [aosPosPart_add_aosNegPart]

/-- Telescoping orthogonal difference identity
$f(y) - f(x) = \Sigma_{\mathcal{P}}^+[f] - \Sigma_{\mathcal{P}}^-[f]$ for every partition `P`. -/
theorem sub_endpoints_eq_posSum_sub_negSum {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    f (rightPt hxy) - f (leftPt hxy) = P.posSum hxy f - P.negSum hxy f := by
  rw [posSum_def, negSum_def, ← P.pairSum_sub hxy]
  simp only [aosPosPart_sub_aosNegPart, P.pairSum_sub_telescope hxy f]

/-- Closed-form affine identity
$\Sigma_{\mathcal{P}}^+[f] = \frac{1}{2}(\Sigma_{\mathcal{P}}[f] + (f(y) - f(x)))$. -/
theorem posSum_eq_half_sum_add_sub {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.posSum hxy f = (2 : ℝ)⁻¹ • (P.sum hxy f + (f (rightPt hxy) - f (leftPt hxy))) := by
  rw [P.sum_eq_posSum_add_negSum hxy f, P.sub_endpoints_eq_posSum_sub_negSum hxy f]
  have hEq : P.posSum hxy f + P.negSum hxy f + (P.posSum hxy f - P.negSum hxy f) =
      (2 : ℝ) • P.posSum hxy f := by rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Closed-form affine identity
$\Sigma_{\mathcal{P}}^-[f] = \frac{1}{2}(\Sigma_{\mathcal{P}}[f] - (f(y) - f(x)))$. -/
theorem negSum_eq_half_sum_sub_sub {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.negSum hxy f = (2 : ℝ)⁻¹ • (P.sum hxy f - (f (rightPt hxy) - f (leftPt hxy))) := by
  rw [P.sum_eq_posSum_add_negSum hxy f, P.sub_endpoints_eq_posSum_sub_negSum hxy f]
  have hEq : P.posSum hxy f + P.negSum hxy f - (P.posSum hxy f - P.negSum hxy f) =
      (2 : ℝ) • P.negSum hxy f := by rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Additivity of `Partition.posSum` across concatenated partitions `P₁.append P₂`. -/
theorem posSum_append {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxz : x ≤ z) (hzy : z ≤ y) (f : Set.Icc x y → Y) (P₁ : Partition x z) (P₂ : Partition z y) :
    (P₁.append P₂).posSum (hxz.trans hzy) f =
      P₁.posSum hxz (restrictLeft hxz hzy f) + P₂.posSum hzy (restrictRight hxz hzy f) :=
  Partition.pairSum_append hxz hzy _ P₁ P₂

/-- Additivity of `Partition.negSum` across concatenated partitions `P₁.append P₂`. -/
theorem negSum_append {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxz : x ≤ z) (hzy : z ≤ y) (f : Set.Icc x y → Y) (P₁ : Partition x z) (P₂ : Partition z y) :
    (P₁.append P₂).negSum (hxz.trans hzy) f =
      P₁.negSum hxz (restrictLeft hxz hzy f) + P₂.negSum hzy (restrictRight hxz hzy f) :=
  Partition.pairSum_append hxz hzy _ P₁ P₂

section AOSPosNegSums

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

/-- Every positive partition sum in an absolutely ordered space is nonnegative. -/
theorem posSum_nonneg (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    0 ≤ P.posSum hxy f :=
  P.pairSum_nonneg hxy fun _ _ _ ↦ aosPosPart_nonneg _

/-- Every negative partition sum in an absolutely ordered space is nonnegative. -/
theorem negSum_nonneg (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    0 ≤ P.negSum hxy f :=
  P.pairSum_nonneg hxy fun _ _ _ ↦ aosNegPart_nonneg _

@[simp] lemma posSum_trivial (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    (trivial hxy).posSum hxy f = aosPosPart (f (rightPt hxy) - f (leftPt hxy)) :=
  pairSum_trivial hxy fun a ↦ by rw [sub_self, aosPosPart_zero_local]

@[simp] lemma negSum_trivial (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    (trivial hxy).negSum hxy f = aosNegPart (f (rightPt hxy) - f (leftPt hxy)) :=
  pairSum_trivial hxy fun a ↦ by rw [sub_self, aosNegPart_zero_local]

@[simp] lemma posSum_const (hxy : x ≤ y) (c : Y) (P : Partition x y) :
    P.posSum hxy (fun _ ↦ c) = 0 := by simp [posSum_def, aosPosPart_zero_local]

@[simp] lemma negSum_const (hxy : x ≤ y) (c : Y) (P : Partition x y) :
    P.negSum hxy (fun _ ↦ c) = 0 := by simp [negSum_def, aosNegPart_zero_local]

@[simp] lemma posSum_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.posSum hxy (-f) = P.negSum hxy f := by
  rw [posSum_def, negSum_def]; congr 1; ext a b; simp only [Pi.neg_apply]
  have hEq : -f b - -f a = -(f b - f a) := by abel
  rw [hEq, aosPosPart_neg_local]

@[simp] lemma negSum_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.negSum hxy (-f) = P.posSum hxy f := by
  have h := P.posSum_neg hxy (-f); rw [neg_neg] at h; exact h.symm

end AOSPosNegSums

section LatticePosNegMono

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y]

/-- On a vector lattice `Y`, refining a partition $\mathcal{P}_1 \subseteq \mathcal{P}_2$ increases
$\Sigma_{\mathcal{P}}^+[f]$. -/
theorem posSum_mono (hxy : x ≤ y) (f : Set.Icc x y → Y) {P₁ P₂ : Partition x y} (hP : P₁ ≤ P₂) :
    P₁.posSum hxy f ≤ P₂.posSum hxy f := by
  rw [P₁.posSum_eq_half_sum_add_sub hxy f, P₂.posSum_eq_half_sum_add_sub hxy f]
  exact smul_le_smul_of_nonneg_left (add_le_add (Partition.sum_mono hxy f hP) le_rfl)
    (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))

/-- On a vector lattice `Y`, refining a partition $\mathcal{P}_1 \subseteq \mathcal{P}_2$ increases
$\Sigma_{\mathcal{P}}^-[f]$. -/
theorem negSum_mono (hxy : x ≤ y) (f : Set.Icc x y → Y) {P₁ P₂ : Partition x y} (hP : P₁ ≤ P₂) :
    P₁.negSum hxy f ≤ P₂.negSum hxy f := by
  rw [P₁.negSum_eq_half_sum_sub_sub hxy f, P₂.negSum_eq_half_sum_sub_sub hxy f]
  exact smul_le_smul_of_nonneg_left (sub_le_sub (Partition.sum_mono hxy f hP) le_rfl)
    (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))

end LatticePosNegMono

end PosNegSums

end Partition

/-! ### Positive and Negative Total Variations $\mathcal{V}^+(f)$ and $\mathcal{V}^-(f)$ -/

section PosNegVariations

variable {X : Type*} [PartialOrder X] {x y : X}

/-- Range $\{\Sigma_{\mathcal{P}}^+[f] \mid \mathcal{P} \text{ is a partition of } [x, y]\}$ of
all positive partition variation sums of `f`. -/
noncomputable def posPartitionSumRange {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : Set Y :=
  Set.range fun P : Partition x y ↦ P.posSum hxy f

lemma posPartitionSumRange_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) :
    posPartitionSumRange hxy f = Set.range fun P : Partition x y ↦ P.posSum hxy f := rfl

lemma posPartitionSumRange_nonempty {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : (posPartitionSumRange hxy f).Nonempty :=
  ⟨_, ⟨Partition.trivial hxy, rfl⟩⟩

/-- Range $\{\Sigma_{\mathcal{P}}^-[f] \mid \mathcal{P} \text{ is a partition of } [x, y]\}$ of
all negative partition variation sums of `f`. -/
noncomputable def negPartitionSumRange {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : Set Y :=
  Set.range fun P : Partition x y ↦ P.negSum hxy f

lemma negPartitionSumRange_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) :
    negPartitionSumRange hxy f = Set.range fun P : Partition x y ↦ P.negSum hxy f := rfl

lemma negPartitionSumRange_nonempty {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : (negPartitionSumRange hxy f).Nonempty :=
  ⟨_, ⟨Partition.trivial hxy, rfl⟩⟩

/-- Affine image expression of `posPartitionSumRange` in terms of `partitionSumRange`. -/
theorem posPartitionSumRange_eq_image {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    posPartitionSumRange hxy f =
      (fun u ↦ (2 : ℝ)⁻¹ • (u + (f (rightPt hxy) - f (leftPt hxy)))) ''
        partitionSumRange hxy f := by
  ext w
  simp only [posPartitionSumRange_def, partitionSumRange_def, Set.mem_range, Set.mem_image,
    Partition.posSum_eq_half_sum_add_sub]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P.sum hxy f, ⟨P, rfl⟩, hP⟩, fun ⟨_, ⟨P, rfl⟩, hP⟩ ↦ ⟨P, hP⟩⟩

/-- Affine image expression of `negPartitionSumRange` in terms of `partitionSumRange`. -/
theorem negPartitionSumRange_eq_image {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    negPartitionSumRange hxy f =
      (fun u ↦ (2 : ℝ)⁻¹ • (u - (f (rightPt hxy) - f (leftPt hxy)))) ''
        partitionSumRange hxy f := by
  ext w
  simp only [negPartitionSumRange_def, partitionSumRange_def, Set.mem_range, Set.mem_image,
    Partition.negSum_eq_half_sum_sub_sub]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P.sum hxy f, ⟨P, rfl⟩, hP⟩, fun ⟨_, ⟨P, rfl⟩, hP⟩ ↦ ⟨P, hP⟩⟩

/-- Predicate asserting that `posPartitionSumRange hxy f` admits a least upper bound in `Y`. -/
def IsPosBV {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : Prop :=
  ∃ v : Y, IsLUB (posPartitionSumRange hxy f) v

lemma isPosBV_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    IsPosBV hxy f = ∃ v : Y, IsLUB (posPartitionSumRange hxy f) v := rfl

@[simp, grind =]
lemma isPosBV_iff {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    {hxy : x ≤ y} {f : Set.Icc x y → Y} :
    IsPosBV hxy f ↔ ∃ v : Y, IsLUB (posPartitionSumRange hxy f) v := Iff.rfl

/-- Predicate asserting that `negPartitionSumRange hxy f` admits a least upper bound in `Y`. -/
def IsNegBV {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : Prop :=
  ∃ v : Y, IsLUB (negPartitionSumRange hxy f) v

lemma isNegBV_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    IsNegBV hxy f = ∃ v : Y, IsLUB (negPartitionSumRange hxy f) v := rfl

@[simp, grind =]
lemma isNegBV_iff {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    {hxy : x ≤ y} {f : Set.Icc x y → Y} :
    IsNegBV hxy f ↔ ∃ v : Y, IsLUB (negPartitionSumRange hxy f) v := Iff.rfl

/-- Positive variation $\mathcal{V}^+(f)$ of `f : Set.Icc x y → Y`, defined via
`VectorLattice.latticeSup` (`0` when `posPartitionSumRange hxy f` has no LUB). -/
noncomputable def posVar {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : Y :=
  VectorLattice.latticeSup (posPartitionSumRange hxy f)

lemma posVar_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    posVar hxy f = VectorLattice.latticeSup (posPartitionSumRange hxy f) := rfl

/-- Negative variation $\mathcal{V}^-(f)$ of `f : Set.Icc x y → Y`, defined via
`VectorLattice.latticeSup` (`0` when `negPartitionSumRange hxy f` has no LUB). -/
noncomputable def negVar {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : Y :=
  VectorLattice.latticeSup (negPartitionSumRange hxy f)

lemma negVar_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    negVar hxy f = VectorLattice.latticeSup (negPartitionSumRange hxy f) := rfl

section PartialOrderPosNegAPI

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y] {hxy : x ≤ y}

lemma IsPosBV.isLUB_posVar {f : Set.Icc x y → Y} (hf : IsPosBV hxy f) :
    IsLUB (posPartitionSumRange hxy f) (posVar hxy f) := VectorLattice.isLUB_latticeSup hf

lemma posVar_eq_of_isLUB {f : Set.Icc x y → Y} {v : Y}
    (hv : IsLUB (posPartitionSumRange hxy f) v) : posVar hxy f = v :=
  VectorLattice.latticeSup_eq_of_isLUB hv

lemma IsPosBV.posSum_le_posVar {f : Set.Icc x y → Y} (hf : IsPosBV hxy f) (P : Partition x y) :
    P.posSum hxy f ≤ posVar hxy f := hf.isLUB_posVar.1 ⟨P, rfl⟩

lemma IsPosBV.posVar_le {f : Set.Icc x y → Y} (hf : IsPosBV hxy f) {b : Y}
    (hb : ∀ P : Partition x y, P.posSum hxy f ≤ b) : posVar hxy f ≤ b :=
  hf.isLUB_posVar.2 (by rintro _ ⟨P, rfl⟩; exact hb P)

lemma IsNegBV.isLUB_negVar {f : Set.Icc x y → Y} (hf : IsNegBV hxy f) :
    IsLUB (negPartitionSumRange hxy f) (negVar hxy f) := VectorLattice.isLUB_latticeSup hf

lemma negVar_eq_of_isLUB {f : Set.Icc x y → Y} {v : Y}
    (hv : IsLUB (negPartitionSumRange hxy f) v) : negVar hxy f = v :=
  VectorLattice.latticeSup_eq_of_isLUB hv

lemma IsNegBV.negSum_le_negVar {f : Set.Icc x y → Y} (hf : IsNegBV hxy f) (P : Partition x y) :
    P.negSum hxy f ≤ negVar hxy f := hf.isLUB_negVar.1 ⟨P, rfl⟩

lemma IsNegBV.negVar_le {f : Set.Icc x y → Y} (hf : IsNegBV hxy f) {b : Y}
    (hb : ∀ P : Partition x y, P.negSum hxy f ≤ b) : negVar hxy f ≤ b :=
  hf.isLUB_negVar.2 (by rintro _ ⟨P, rfl⟩; exact hb P)

lemma posVar_eq_zero_of_eq (hxy : x ≤ y) (h : x = y) (f : Set.Icc x y → Y) : posVar hxy f = 0 := by
  have hs : posPartitionSumRange hxy f = {0} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨Partition.trivial hxy, (Partition.trivial hxy).posSum_eq_zero_of_eq hxy h f⟩,
     by rintro _ ⟨P, rfl⟩; exact P.posSum_eq_zero_of_eq hxy h f⟩
  exact posVar_eq_of_isLUB (hs ▸ isLUB_singleton)

lemma negVar_eq_zero_of_eq (hxy : x ≤ y) (h : x = y) (f : Set.Icc x y → Y) : negVar hxy f = 0 := by
  have hs : negPartitionSumRange hxy f = {0} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨Partition.trivial hxy, (Partition.trivial hxy).negSum_eq_zero_of_eq hxy h f⟩,
     by rintro _ ⟨P, rfl⟩; exact P.negSum_eq_zero_of_eq hxy h f⟩
  exact negVar_eq_of_isLUB (hs ▸ isLUB_singleton)

@[simp] lemma posVar_self (x : X) (f : Set.Icc x x → Y) : posVar (le_refl x) f = 0 :=
  posVar_eq_zero_of_eq (le_refl x) rfl f

@[simp] lemma negVar_self (x : X) (f : Set.Icc x x → Y) : negVar (le_refl x) f = 0 :=
  negVar_eq_zero_of_eq (le_refl x) rfl f

end PartialOrderPosNegAPI

section OrderedVectorSpaceDecomposition

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] {hxy : x ≤ y}

/-- Every function of bounded variation admits a positive variation supremum. -/
theorem IsBV.isPosBV {f : Set.Icc x y → Y} (hf : IsBV hxy f) : IsPosBV hxy f :=
  ⟨(2 : ℝ)⁻¹ • (totalVar hxy f + (f (rightPt hxy) - f (leftPt hxy))),
    posPartitionSumRange_eq_image hxy f ▸ isLUB_half_add_image hf.isLUB_totalVar⟩

/-- Every function of bounded variation admits a negative variation supremum. -/
theorem IsBV.isNegBV {f : Set.Icc x y → Y} (hf : IsBV hxy f) : IsNegBV hxy f :=
  ⟨(2 : ℝ)⁻¹ • (totalVar hxy f - (f (rightPt hxy) - f (leftPt hxy))),
    negPartitionSumRange_eq_image hxy f ▸ isLUB_half_sub_image hf.isLUB_totalVar⟩

/-- Closed-form expression
$\mathcal{V}^+(f) = \frac{1}{2}(\mathcal{V}(f) + (f(y) - f(x)))$ for any `IsBV` function. -/
theorem IsBV.posVar_eq_half {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    posVar hxy f = (2 : ℝ)⁻¹ • (totalVar hxy f + (f (rightPt hxy) - f (leftPt hxy))) :=
  posVar_eq_of_isLUB
    (posPartitionSumRange_eq_image hxy f ▸ isLUB_half_add_image hf.isLUB_totalVar)

/-- Closed-form expression
$\mathcal{V}^-(f) = \frac{1}{2}(\mathcal{V}(f) - (f(y) - f(x)))$ for any `IsBV` function. -/
theorem IsBV.negVar_eq_half {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    negVar hxy f = (2 : ℝ)⁻¹ • (totalVar hxy f - (f (rightPt hxy) - f (leftPt hxy))) :=
  negVar_eq_of_isLUB
    (negPartitionSumRange_eq_image hxy f ▸ isLUB_half_sub_image hf.isLUB_totalVar)

/-- Total-variation decomposition $\mathcal{V}(f) = \mathcal{V}^+(f) + \mathcal{V}^-(f)$ for any
function of bounded variation, holding unconditionally over any `PartialOrder X`. -/
theorem IsBV.totalVar_eq_posVar_add_negVar {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    totalVar hxy f = posVar hxy f + negVar hxy f := by
  rw [hf.posVar_eq_half, hf.negVar_eq_half, ← smul_add]
  have hEq : totalVar hxy f + (f (rightPt hxy) - f (leftPt hxy)) +
      (totalVar hxy f - (f (rightPt hxy) - f (leftPt hxy))) = (2 : ℝ) • totalVar hxy f := by
    rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Endpoint-increment decomposition $f(y) - f(x) = \mathcal{V}^+(f) - \mathcal{V}^-(f)$ for any
function of bounded variation. -/
theorem IsBV.sub_endpoints_eq_posVar_sub_negVar {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    f (rightPt hxy) - f (leftPt hxy) = posVar hxy f - negVar hxy f := by
  rw [hf.posVar_eq_half, hf.negVar_eq_half, ← smul_sub]
  have hEq : totalVar hxy f + (f (rightPt hxy) - f (leftPt hxy)) -
      (totalVar hxy f - (f (rightPt hxy) - f (leftPt hxy))) =
      (2 : ℝ) • (f (rightPt hxy) - f (leftPt hxy)) := by rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Equivalence between `IsPosBV` and `IsBV`. -/
theorem isPosBV_iff_isBV {f : Set.Icc x y → Y} : IsPosBV hxy f ↔ IsBV hxy f := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, IsBV.isPosBV⟩
  have himg : partitionSumRange hxy f =
      ((· + -(f (rightPt hxy) - f (leftPt hxy))) ''
        (((2 : ℝ) • ·) '' posPartitionSumRange hxy f)) := by
    ext w; simp only [partitionSumRange_def, posPartitionSumRange_def, Set.mem_range, Set.mem_image]
    refine ⟨fun ⟨P, hP⟩ ↦ ⟨(2 : ℝ) • P.posSum hxy f, ⟨P.posSum hxy f, ⟨P, rfl⟩, rfl⟩, ?_⟩,
      fun ⟨_, ⟨_, ⟨P, rfl⟩, rfl⟩, hP⟩ ↦ ⟨P, ?_⟩⟩
    · rw [P.posSum_eq_half_sum_add_sub hxy f, smul_inv_smul₀ (two_ne_zero' ℝ), ← hP]; abel
    · rw [P.posSum_eq_half_sum_add_sub hxy f, smul_inv_smul₀ (two_ne_zero' ℝ)] at hP
      exact (by abel : P.sum hxy f + (f (rightPt hxy) - f (leftPt hxy)) +
        -(f (rightPt hxy) - f (leftPt hxy)) = P.sum hxy f).symm.trans hP
  exact ⟨(2 : ℝ) • v + -(f (rightPt hxy) - f (leftPt hxy)),
    himg ▸ VectorLattice.isLUB_image_add_right
      (VectorLattice.isLUB_image_smul_of_pos (zero_lt_two : (0 : ℝ) < 2) hv) _⟩

/-- Equivalence between `IsNegBV` and `IsBV`. -/
theorem isNegBV_iff_isBV {f : Set.Icc x y → Y} : IsNegBV hxy f ↔ IsBV hxy f := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, IsBV.isNegBV⟩
  have himg : partitionSumRange hxy f =
      ((· + (f (rightPt hxy) - f (leftPt hxy))) ''
        (((2 : ℝ) • ·) '' negPartitionSumRange hxy f)) := by
    ext w; simp only [partitionSumRange_def, negPartitionSumRange_def, Set.mem_range, Set.mem_image]
    refine ⟨fun ⟨P, hP⟩ ↦ ⟨(2 : ℝ) • P.negSum hxy f, ⟨P.negSum hxy f, ⟨P, rfl⟩, rfl⟩, ?_⟩,
      fun ⟨_, ⟨_, ⟨P, rfl⟩, rfl⟩, hP⟩ ↦ ⟨P, ?_⟩⟩
    · rw [P.negSum_eq_half_sum_sub_sub hxy f, smul_inv_smul₀ (two_ne_zero' ℝ), ← hP]; abel
    · rw [P.negSum_eq_half_sum_sub_sub hxy f, smul_inv_smul₀ (two_ne_zero' ℝ)] at hP
      exact (by abel : P.sum hxy f - (f (rightPt hxy) - f (leftPt hxy)) +
        (f (rightPt hxy) - f (leftPt hxy)) = P.sum hxy f).symm.trans hP
  exact ⟨(2 : ℝ) • v + (f (rightPt hxy) - f (leftPt hxy)),
    himg ▸ VectorLattice.isLUB_image_add_right
      (VectorLattice.isLUB_image_smul_of_pos (zero_lt_two : (0 : ℝ) < 2) hv) _⟩

end OrderedVectorSpaceDecomposition

section AOSPosNegVar

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y] {hxy : x ≤ y}

/-- Nonnegativity of `posVar` for any `IsPosBV` function in an absolutely ordered space. -/
theorem IsPosBV.posVar_nonneg {f : Set.Icc x y → Y} (hf : IsPosBV hxy f) : 0 ≤ posVar hxy f :=
  ((Partition.trivial hxy).posSum_nonneg hxy f).trans (hf.posSum_le_posVar _)

/-- Nonnegativity of `negVar` for any `IsNegBV` function in an absolutely ordered space. -/
theorem IsNegBV.negVar_nonneg {f : Set.Icc x y → Y} (hf : IsNegBV hxy f) : 0 ≤ negVar hxy f :=
  ((Partition.trivial hxy).negSum_nonneg hxy f).trans (hf.negSum_le_negVar _)

/-- Nonnegativity of `posVar` for any `IsBV` function in an absolutely ordered space. -/
theorem IsBV.posVar_nonneg {f : Set.Icc x y → Y} (hf : IsBV hxy f) : 0 ≤ posVar hxy f :=
  hf.isPosBV.posVar_nonneg

/-- Nonnegativity of `negVar` for any `IsBV` function in an absolutely ordered space. -/
theorem IsBV.negVar_nonneg {f : Set.Icc x y → Y} (hf : IsBV hxy f) : 0 ≤ negVar hxy f :=
  hf.isNegBV.negVar_nonneg

/-- Upper bound $\mathcal{V}^+(f) \le \mathcal{V}(f)$ for any `IsBV` function. -/
theorem IsBV.posVar_le_totalVar {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    posVar hxy f ≤ totalVar hxy f := by
  rw [hf.totalVar_eq_posVar_add_negVar]; exact le_add_of_nonneg_right hf.negVar_nonneg

/-- Upper bound $\mathcal{V}^-(f) \le \mathcal{V}(f)$ for any `IsBV` function. -/
theorem IsBV.negVar_le_totalVar {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    negVar hxy f ≤ totalVar hxy f := by
  rw [hf.totalVar_eq_posVar_add_negVar]; exact le_add_of_nonneg_left hf.posVar_nonneg

@[simp] lemma posPartitionSumRange_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    posPartitionSumRange hxy (-f) = negPartitionSumRange hxy f := by
  ext w; simp [posPartitionSumRange_def, negPartitionSumRange_def]

@[simp] lemma negPartitionSumRange_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    negPartitionSumRange hxy (-f) = posPartitionSumRange hxy f := by
  ext w; simp [posPartitionSumRange_def, negPartitionSumRange_def]

@[simp] lemma posVar_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) : posVar hxy (-f) = negVar hxy f := by
  rw [posVar_def, posPartitionSumRange_neg, ← negVar_def]

@[simp] lemma negVar_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) : negVar hxy (-f) = posVar hxy f := by
  rw [negVar_def, negPartitionSumRange_neg, ← posVar_def]

@[simp] lemma posVar_const (hxy : x ≤ y) (c : Y) : posVar hxy (fun _ ↦ c) = 0 := by
  rw [(isBV_const hxy c).posVar_eq_half, totalVar_const, sub_self, add_zero, smul_zero]

@[simp] lemma negVar_const (hxy : x ≤ y) (c : Y) : negVar hxy (fun _ ↦ c) = 0 := by
  rw [(isBV_const hxy c).negVar_eq_half, totalVar_const, sub_self, sub_self, smul_zero]

/-- For a monotone function `f`, $\mathcal{V}^+(f) = f(y) - f(x)$. -/
theorem posVar_eq_sub_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f) :
    posVar hxy f = f (rightPt hxy) - f (leftPt hxy) := by
  rw [(isBV_of_monotone hf).posVar_eq_half, totalVar_eq_sub_of_monotone hf, ← two_smul ℝ,
    inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- For a monotone function `f`, $\mathcal{V}^-(f) = 0$. -/
theorem negVar_eq_zero_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f) :
    negVar hxy f = 0 := by
  rw [(isBV_of_monotone hf).negVar_eq_half, totalVar_eq_sub_of_monotone hf, sub_self, smul_zero]

/-- Positive variation $\mathcal{V}^+(f)$ of a bundled `BV` function `f`. -/
noncomputable def BV.posVar (f : BV x y hxy Y) : Y :=
  Papers.arxiv_2302_11811.posVar hxy f

lemma BV.posVar_def (f : BV x y hxy Y) : f.posVar = Papers.arxiv_2302_11811.posVar hxy f := rfl

/-- Negative variation $\mathcal{V}^-(f)$ of a bundled `BV` function `f`. -/
noncomputable def BV.negVar (f : BV x y hxy Y) : Y :=
  Papers.arxiv_2302_11811.negVar hxy f

lemma BV.negVar_def (f : BV x y hxy Y) : f.negVar = Papers.arxiv_2302_11811.negVar hxy f := rfl

lemma BV.isPosBV (f : BV x y hxy Y) : IsPosBV hxy f := f.isBV.isPosBV
lemma BV.isNegBV (f : BV x y hxy Y) : IsNegBV hxy f := f.isBV.isNegBV
lemma BV.posVar_nonneg (f : BV x y hxy Y) : 0 ≤ f.posVar := f.isBV.posVar_nonneg
lemma BV.negVar_nonneg (f : BV x y hxy Y) : 0 ≤ f.negVar := f.isBV.negVar_nonneg

/-- Closed-form expression for `BV.posVar`. -/
theorem BV.posVar_eq_half (f : BV x y hxy Y) :
    f.posVar = (2 : ℝ)⁻¹ • (f.totalVar + (f (rightPt hxy) - f (leftPt hxy))) :=
  f.isBV.posVar_eq_half

/-- Closed-form expression for `BV.negVar`. -/
theorem BV.negVar_eq_half (f : BV x y hxy Y) :
    f.negVar = (2 : ℝ)⁻¹ • (f.totalVar - (f (rightPt hxy) - f (leftPt hxy))) :=
  f.isBV.negVar_eq_half

/-- Bundled total-variation decomposition $\mathcal{V}(f) = \mathcal{V}^+(f) + \mathcal{V}^-(f)$. -/
theorem BV.totalVar_eq_posVar_add_negVar (f : BV x y hxy Y) :
    f.totalVar = f.posVar + f.negVar := f.isBV.totalVar_eq_posVar_add_negVar

/-- Bundled endpoint-increment decomposition $f(y) - f(x) = \mathcal{V}^+(f) - \mathcal{V}^-(f)$. -/
theorem BV.sub_endpoints_eq_posVar_sub_negVar (f : BV x y hxy Y) :
    f (rightPt hxy) - f (leftPt hxy) = f.posVar - f.negVar :=
  f.isBV.sub_endpoints_eq_posVar_sub_negVar

@[simp] lemma posVar_constBV (hxy : x ≤ y) (c : Y) : (constBV hxy c).posVar = 0 := posVar_const _ _
@[simp] lemma negVar_constBV (hxy : x ≤ y) (c : Y) : (constBV hxy c).negVar = 0 := negVar_const _ _

/-- Lower bound $\mathcal{V}(f) - \mathcal{V}(g) \le |\mathcal{V}(f) - \mathcal{V}(g)|$. -/
theorem BV.totalVar_sub_le_abs_totalVar_sub (f g : BV x y hxy Y) :
    f.totalVar - g.totalVar ≤ |f.totalVar - g.totalVar| :=
  self_le_abs_aos (f.totalVar - g.totalVar)

/-- Lower bound $-(\mathcal{V}(f) - \mathcal{V}(g)) \le |\mathcal{V}(f) - \mathcal{V}(g)|$. -/
theorem BV.neg_totalVar_sub_le_abs_totalVar_sub (f g : BV x y hxy Y) :
    -(f.totalVar - g.totalVar) ≤ |f.totalVar - g.totalVar| :=
  neg_le_abs_aos (f.totalVar - g.totalVar)

end AOSPosNegVar

section DedekindCompleteBundledPosNegVar

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] {hxy : x ≤ y}

@[simp] lemma BV.posVar_zero : (0 : BV x y hxy Y).posVar = 0 := posVar_const hxy 0
@[simp] lemma BV.negVar_zero : (0 : BV x y hxy Y).negVar = 0 := negVar_const hxy 0
@[simp] lemma BV.posVar_neg (f : BV x y hxy Y) : (-f).posVar = f.negVar :=
  Papers.arxiv_2302_11811.posVar_neg hxy f
@[simp] lemma BV.negVar_neg (f : BV x y hxy Y) : (-f).negVar = f.posVar :=
  Papers.arxiv_2302_11811.negVar_neg hxy f

end DedekindCompleteBundledPosNegVar

end PosNegVariations

/-! ### Variation Function $\mathcal{V}_f$ -/

section VariationFunction

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

/-- Variation function $\mathcal{V}_f : [x, y] \to Y$ defined by
$\mathcal{V}_f(z) := \mathcal{V}(f, x, z)$ for each `z ∈ Set.Icc x y`. -/
noncomputable def variationFun {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]
    (_hxy : x ≤ y) (f : Set.Icc x y → Y) (z : Set.Icc x y) : Y :=
  totalVar z.2.1 (restrictLeft z.2.1 z.2.2 f)

lemma variationFun_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (z : Set.Icc x y) :
    variationFun hxy f z = totalVar z.2.1 (restrictLeft z.2.1 z.2.2 f) := rfl

/-- The variation function vanishes at the left endpoint `x`: $\mathcal{V}_f(x) = 0$. -/
@[simp]
theorem variationFun_leftPt {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : variationFun hxy f (leftPt hxy) = 0 := by
  rw [variationFun_def]; exact totalVar_eq_zero_of_eq _ (coe_leftPt hxy).symm _

/-- At the right endpoint `y`, $\mathcal{V}_f(y) = \mathcal{V}(f, x, y)$. -/
@[simp]
theorem variationFun_rightPt {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) : variationFun hxy f (rightPt hxy) = totalVar hxy f := by
  rw [variationFun_def]
  have hrestr : restrictLeft (rightPt hxy).2.1 (rightPt hxy).2.2 f = f :=
    funext fun w ↦ by rw [restrictLeft_apply]; exact congrArg f (Subtype.ext rfl)
  rw [hrestr]; rfl

section AOSVariationFun

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]

@[simp] lemma variationFun_const (hxy : x ≤ y) (c : Y) : variationFun hxy (fun _ ↦ c) = 0 := by
  ext z; rw [Pi.zero_apply, variationFun_def]
  have hrestr : restrictLeft z.2.1 z.2.2 (fun _ : Set.Icc x y ↦ c) = fun _ ↦ c :=
    funext fun _ ↦ by rw [restrictLeft_apply]
  rw [hrestr, totalVar_const]

@[simp] lemma variationFun_zero (hxy : x ≤ y) : variationFun hxy (0 : Set.Icc x y → Y) = 0 :=
  variationFun_const hxy 0

@[simp] lemma variationFun_neg (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    variationFun hxy (-f) = variationFun hxy f := by
  ext z; rw [variationFun_def, variationFun_def]
  have hrestr : restrictLeft z.2.1 z.2.2 (-f) = -restrictLeft z.2.1 z.2.2 f :=
    funext fun _ ↦ by simp only [Pi.neg_apply, restrictLeft_apply]
  rw [hrestr, totalVar_neg]

/-- For a monotonically increasing function `f : Set.Icc x y → Y` into an absolutely ordered space
`Y`, $\mathcal{V}_f(z) = f(z) - f(x)$ for every `z ∈ Set.Icc x y`. -/
theorem variationFun_eq_sub_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f)
    (z : Set.Icc x y) : variationFun hxy f z = f z - f (leftPt hxy) := by
  have hmono : Monotone (restrictLeft z.2.1 z.2.2 f) := fun a b hab ↦ by
    rw [restrictLeft_apply, restrictLeft_apply]; exact hf (Subtype.mk_le_mk.mpr hab)
  rw [variationFun_def, totalVar_eq_sub_of_monotone hmono, restrictLeft_rightPt_eq hxy f z,
    restrictLeft_leftPt_eq hxy f z]

/-- For a monotonically increasing function `f` with `f(x) = 0`, $\mathcal{V}_f = f$. -/
theorem variationFun_eq_self_of_monotone {f : Set.Icc x y → Y} (hf : Monotone f)
    (hx : f (leftPt hxy) = 0) : variationFun hxy f = f := by
  ext z; rw [variationFun_eq_sub_of_monotone hf z, hx, sub_zero]

/-- For an antitone function `f`, $\mathcal{V}_f(z) = f(x) - f(z)$ for every `z ∈ Set.Icc x y`. -/
theorem variationFun_eq_sub_of_antitone {f : Set.Icc x y → Y} (hf : Antitone f)
    (z : Set.Icc x y) : variationFun hxy f z = f (leftPt hxy) - f z := by
  have hneg : Monotone (-f) := fun _ _ h ↦ neg_le_neg (hf h)
  rw [← congrFun (variationFun_neg hxy f) z, variationFun_eq_sub_of_monotone hneg z,
    Pi.neg_apply, Pi.neg_apply]; abel

end AOSVariationFun

section DedekindCompleteVariationFun

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Every subinterval restriction `[z₁, z₂]` (`z₁ ≤ z₂` in `Set.Icc x y`) of a `BV` function has
bounded variation. -/
theorem IsBV.subinterval {f : Set.Icc x y → Y} (hf : IsBV hxy f) {z₁ z₂ : Set.Icc x y}
    (hz : z₁ ≤ z₂) :
    IsBV (x := z₁.1) (y := z₂.1) hz
      (fun w : Set.Icc z₁.1 z₂.1 ↦ f ⟨w.1, z₁.2.1.trans w.2.1, w.2.2.trans z₂.2.2⟩) := by
  have hg : IsBV (z₁.2.1.trans hz)
      (Papers.arxiv_2302_11811.restrictLeft z₂.2.1 z₂.2.2 f) := hf.restrictLeft
  have hEq : (fun w : Set.Icc z₁.1 z₂.1 ↦ f ⟨w.1, z₁.2.1.trans w.2.1, w.2.2.trans z₂.2.2⟩) =
      Papers.arxiv_2302_11811.restrictRight z₁.2.1 hz
        (Papers.arxiv_2302_11811.restrictLeft z₂.2.1 z₂.2.2 f) :=
    funext fun _ ↦ by rw [restrictRight_apply, restrictLeft_apply]
  rw [hEq]; exact hg.restrictRight

/-- Unconditional subinterval step inequality $\mathcal{V}_f(z_1) + \mathcal{V}(f, z_1, z_2) \le
\mathcal{V}_f(z_2)$ for any `z₁ ≤ z₂` in `Set.Icc x y`. -/
theorem IsBV.variationFun_add_subinterval_le {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    {z₁ z₂ : Set.Icc x y} (hz : z₁ ≤ z₂) :
    variationFun hxy f z₁ +
        totalVar (x := z₁.1) (y := z₂.1) hz (fun w : Set.Icc z₁.1 z₂.1 ↦
          f ⟨w.1, z₁.2.1.trans w.2.1, w.2.2.trans z₂.2.2⟩) ≤
      variationFun hxy f z₂ := by
  have hg : IsBV (z₁.2.1.trans hz)
      (Papers.arxiv_2302_11811.restrictLeft z₂.2.1 z₂.2.2 f) := hf.restrictLeft
  have hstep := hg.totalVar_restrict_add_le (hxz := z₁.2.1) (hzy := (hz : z₁.1 ≤ z₂.1))
  have hL : Papers.arxiv_2302_11811.restrictLeft z₁.2.1 hz
      (Papers.arxiv_2302_11811.restrictLeft z₂.2.1 z₂.2.2 f) =
      Papers.arxiv_2302_11811.restrictLeft z₁.2.1 z₁.2.2 f :=
    funext fun _ ↦ by rw [restrictLeft_apply, restrictLeft_apply, restrictLeft_apply]
  have hR : Papers.arxiv_2302_11811.restrictRight z₁.2.1 hz
      (Papers.arxiv_2302_11811.restrictLeft z₂.2.1 z₂.2.2 f) =
      fun w : Set.Icc z₁.1 z₂.1 ↦ f ⟨w.1, z₁.2.1.trans w.2.1, w.2.2.trans z₂.2.2⟩ :=
    funext fun _ ↦ by rw [restrictRight_apply, restrictLeft_apply]
  rw [hL, hR] at hstep
  simpa only [variationFun_def] using hstep

/-- Pointwise increment bound $|f(z_2) - f(z_1)| \le \mathcal{V}_f(z_2) - \mathcal{V}_f(z_1)$ for
any `z₁ ≤ z₂` in `Set.Icc x y`. -/
theorem IsBV.abs_sub_le_variationFun_sub {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    {z₁ z₂ : Set.Icc x y} (hz : z₁ ≤ z₂) :
    |f z₂ - f z₁| ≤ variationFun hxy f z₂ - variationFun hxy f z₁ := by
  have hz' : z₁.1 ≤ z₂.1 := hz
  have hend := (hf.subinterval hz).abs_sub_endpoints_le_totalVar
  have hr : (⟨(rightPt hz').1, z₁.2.1.trans (rightPt hz').2.1,
      (rightPt hz').2.2.trans z₂.2.2⟩ : Set.Icc x y) = z₂ := Subtype.ext (coe_rightPt hz')
  have hl : (⟨(leftPt hz').1, z₁.2.1.trans (leftPt hz').2.1,
      (leftPt hz').2.2.trans z₂.2.2⟩ : Set.Icc x y) = z₁ := Subtype.ext (coe_leftPt hz')
  rw [hr, hl] at hend
  exact hend.trans (le_sub_iff_add_le'.mpr (hf.variationFun_add_subinterval_le hz))

/-- For any `f ∈ BV[x, y]`, the variation function $\mathcal{V}_f$ is monotonically increasing. -/
theorem IsBV.monotone_variationFun {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    Monotone (variationFun hxy f) :=
  fun _ _ hz ↦ (le_add_of_nonneg_right (hf.subinterval hz).totalVar_nonneg).trans
    (hf.variationFun_add_subinterval_le hz)

/-- For any `f ∈ BV[x, y]` and `z ∈ Set.Icc x y`, $0 \le \mathcal{V}_f(z)$. -/
theorem IsBV.variationFun_nonneg {f : Set.Icc x y → Y} (hf : IsBV hxy f) (z : Set.Icc x y) :
    0 ≤ variationFun hxy f z := by
  rw [variationFun_def]; exact (hf.restrictLeft (hxz := z.2.1) (hzy := z.2.2)).totalVar_nonneg

/-- For any `f ∈ BV[x, y]` and `z ∈ Set.Icc x y`, $\mathcal{V}_f(z) \le \mathcal{V}(f)$. -/
theorem IsBV.variationFun_le_totalVar {f : Set.Icc x y → Y} (hf : IsBV hxy f) (z : Set.Icc x y) :
    variationFun hxy f z ≤ totalVar hxy f := by
  rw [← variationFun_rightPt hxy f]; exact hf.monotone_variationFun (apply_le_rightPt hxy z)

/-- Pointwise domination $|f(z) - f(x)| \le \mathcal{V}_f(z)$ for every `z ∈ Set.Icc x y`. -/
theorem IsBV.abs_sub_leftPt_le_variationFun {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    (z : Set.Icc x y) : |f z - f (leftPt hxy)| ≤ variationFun hxy f z := by
  have h := hf.abs_sub_le_variationFun_sub (leftPt_le_apply hxy z)
  rwa [variationFun_leftPt, sub_zero] at h

/-- Scalar homogeneity $\mathcal{V}_{\alpha f} = |\alpha| \mathcal{V}_f$ for `f ∈ BV[x, y]`. -/
theorem IsBV.variationFun_smul {f : Set.Icc x y → Y} (hf : IsBV hxy f) (α : ℝ) :
    variationFun hxy (α • f) = _root_.abs α • variationFun hxy f := by
  ext z; rw [Pi.smul_apply, variationFun_def, variationFun_def]
  have hrestr : Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 (α • f) =
      α • Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 f :=
    funext fun _ ↦ by simp only [Pi.smul_apply, restrictLeft_apply]
  rw [hrestr, (hf.restrictLeft (hxz := z.2.1) (hzy := z.2.2)).totalVar_smul α]

/-- Bundled variation function $\mathcal{V}_f \in \mathcal{BV}[x, y]$ of `f : BV x y hxy Y`. -/
noncomputable def BV.variation (f : BV x y hxy Y) : BV x y hxy Y :=
  BV.ofMonotone hxy f.isBV.monotone_variationFun

lemma BV.variation_def (f : BV x y hxy Y) :
    f.variation = BV.ofMonotone hxy f.isBV.monotone_variationFun := rfl

@[simp] lemma BV.variation_apply (f : BV x y hxy Y) (z : Set.Icc x y) :
    f.variation z = variationFun hxy f z := rfl

lemma BV.variation_leftPt (f : BV x y hxy Y) : f.variation (leftPt hxy) = 0 :=
  variationFun_leftPt hxy f

lemma BV.variation_rightPt (f : BV x y hxy Y) : f.variation (rightPt hxy) = f.totalVar :=
  variationFun_rightPt hxy f

/-- `f.variation` is monotonically increasing on `Set.Icc x y`. -/
theorem BV.monotone_variation (f : BV x y hxy Y) : Monotone f.variation :=
  f.isBV.monotone_variationFun

/-- `f.variation` lies in the positive cone of `BV x y hxy Y`. -/
theorem BV.variation_nonneg (f : BV x y hxy Y) : 0 ≤ f.variation :=
  fun z ↦ f.isBV.variationFun_nonneg z

/-- Pointwise domination $|f(z) - f(x)| \le \mathcal{V}_f(z)$ for bundled `BV` functions. -/
theorem BV.abs_sub_leftPt_le_variation (f : BV x y hxy Y) (z : Set.Icc x y) :
    |f z - f (leftPt hxy)| ≤ f.variation z :=
  f.isBV.abs_sub_leftPt_le_variationFun z

/-- For a monotone bundled `BV` function `f`, $\mathcal{V}_f = f - f(x)$. -/
theorem BV.variation_eq_sub_of_monotone (f : BV x y hxy Y) (hf : Monotone f) :
    f.variation = f - constBV hxy (f (leftPt hxy)) := by
  ext z; simp [variationFun_eq_sub_of_monotone hf z]

/-- For a monotone bundled `BV` function `f` with `f(x) = 0`, $\mathcal{V}_f = f$. -/
theorem BV.variation_eq_self_of_monotone (f : BV x y hxy Y) (hf : Monotone f)
    (hx : f (leftPt hxy) = 0) : f.variation = f := by
  ext z; simp [variationFun_eq_sub_of_monotone hf z, hx]

/-- Idempotence of the variation operator: $\mathcal{V}_{\mathcal{V}_f} = \mathcal{V}_f$. -/
@[simp]
theorem BV.variation_variation (f : BV x y hxy Y) : f.variation.variation = f.variation :=
  f.variation.variation_eq_self_of_monotone f.monotone_variation f.variation_leftPt

/-- Total variation of $\mathcal{V}_f$ equals $\mathcal{V}(f)$. -/
@[simp]
theorem BV.totalVar_variation (f : BV x y hxy Y) : f.variation.totalVar = f.totalVar := by
  rw [← f.variation.variation_rightPt, f.variation_variation, f.variation_rightPt]

@[simp] lemma BV.variation_zero : (0 : BV x y hxy Y).variation = 0 := by ext z; simp

@[simp] lemma BV.variation_constBV (c : Y) : (constBV hxy c).variation = 0 := by
  ext z; exact congrFun (variationFun_const hxy c) z

@[simp] lemma BV.variation_neg (f : BV x y hxy Y) : (-f).variation = f.variation := by
  ext z; exact congrFun (variationFun_neg hxy f) z

/-- Scalar homogeneity $\mathcal{V}_{\alpha f} = |\alpha| \mathcal{V}_f$ on `BV x y hxy Y`. -/
theorem BV.variation_smul (α : ℝ) (f : BV x y hxy Y) :
    (α • f).variation = _root_.abs α • f.variation := by
  ext z; exact congrFun (f.isBV.variationFun_smul α) z

end DedekindCompleteVariationFun

end VariationFunction

/-! ### Positive and Negative Variation Functions $\mathcal{V}_f^\pm$ and Monotone Decomposition -/

section PosNegVariationFunctions

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

/-- Positive variation function $\mathcal{V}_f^+(z) := \frac{1}{2}(\mathcal{V}_f(z) +
(f(z) - f(x)))$. -/
noncomputable def posVariationFun {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    [Abs Y] (hxy : x ≤ y) (f : Set.Icc x y → Y) (z : Set.Icc x y) : Y :=
  (2 : ℝ)⁻¹ • (variationFun hxy f z + (f z - f (leftPt hxy)))

lemma posVariationFun_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (z : Set.Icc x y) :
    posVariationFun hxy f z = (2 : ℝ)⁻¹ • (variationFun hxy f z + (f z - f (leftPt hxy))) := rfl

/-- Negative variation function $\mathcal{V}_f^-(z) := \frac{1}{2}(\mathcal{V}_f(z) -
(f(z) - f(x)))$. -/
noncomputable def negVariationFun {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    [Abs Y] (hxy : x ≤ y) (f : Set.Icc x y → Y) (z : Set.Icc x y) : Y :=
  (2 : ℝ)⁻¹ • (variationFun hxy f z - (f z - f (leftPt hxy)))

lemma negVariationFun_def {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (z : Set.Icc x y) :
    negVariationFun hxy f z = (2 : ℝ)⁻¹ • (variationFun hxy f z - (f z - f (leftPt hxy))) := rfl

section AlgebraicPosNegVariationFun

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [Abs Y]

@[simp] lemma posVariationFun_leftPt (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    posVariationFun hxy f (leftPt hxy) = 0 := by
  rw [posVariationFun_def, variationFun_leftPt, sub_self, add_zero, smul_zero]

@[simp] lemma negVariationFun_leftPt (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    negVariationFun hxy f (leftPt hxy) = 0 := by
  rw [negVariationFun_def, variationFun_leftPt, sub_self, sub_self, smul_zero]

/-- Pointwise sum identity $\mathcal{V}_f(z) = \mathcal{V}_f^+(z) + \mathcal{V}_f^-(z)$. -/
theorem variationFun_apply_eq_posVariationFun_add_negVariationFun (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (z : Set.Icc x y) :
    variationFun hxy f z = posVariationFun hxy f z + negVariationFun hxy f z := by
  rw [posVariationFun_def, negVariationFun_def, ← smul_add]
  have hEq : variationFun hxy f z + (f z - f (leftPt hxy)) +
      (variationFun hxy f z - (f z - f (leftPt hxy))) = (2 : ℝ) • variationFun hxy f z := by
    rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Function-level decomposition $\mathcal{V}_f = \mathcal{V}_f^+ + \mathcal{V}_f^-$. -/
theorem variationFun_eq_posVariationFun_add_negVariationFun (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    variationFun hxy f = posVariationFun hxy f + negVariationFun hxy f :=
  funext (variationFun_apply_eq_posVariationFun_add_negVariationFun hxy f)

/-- Pointwise increment identity $f(z) - f(x) = \mathcal{V}_f^+(z) - \mathcal{V}_f^-(z)$. -/
theorem sub_leftPt_eq_posVariationFun_sub_negVariationFun (hxy : x ≤ y) (f : Set.Icc x y → Y)
    (z : Set.Icc x y) :
    f z - f (leftPt hxy) = posVariationFun hxy f z - negVariationFun hxy f z := by
  rw [posVariationFun_def, negVariationFun_def, ← smul_sub]
  have hEq : variationFun hxy f z + (f z - f (leftPt hxy)) -
      (variationFun hxy f z - (f z - f (leftPt hxy))) = (2 : ℝ) • (f z - f (leftPt hxy)) := by
    rw [two_smul]; abel
  rw [hEq, inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Function-level Jordan identity $f = f(x) + \mathcal{V}_f^+ - \mathcal{V}_f^-$. -/
theorem eq_const_add_posVariationFun_sub_negVariationFun (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    f = (fun _ ↦ f (leftPt hxy)) + posVariationFun hxy f - negVariationFun hxy f := by
  ext z; simp only [Pi.sub_apply, Pi.add_apply]
  have h := sub_leftPt_eq_posVariationFun_sub_negVariationFun hxy f z
  calc f z = f (leftPt hxy) + (f z - f (leftPt hxy)) := by abel
    _ = f (leftPt hxy) + (posVariationFun hxy f z - negVariationFun hxy f z) := by rw [h]
    _ = f (leftPt hxy) + posVariationFun hxy f z - negVariationFun hxy f z := by abel

end AlgebraicPosNegVariationFun

section OrderedPosNegVariationFun

variable {Y : Type*} [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y]

lemma IsBV.posVariationFun_rightPt {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    posVariationFun hxy f (rightPt hxy) = posVar hxy f := by
  rw [posVariationFun_def, variationFun_rightPt, hf.posVar_eq_half]

lemma IsBV.negVariationFun_rightPt {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    negVariationFun hxy f (rightPt hxy) = negVar hxy f := by
  rw [negVariationFun_def, variationFun_rightPt, hf.negVar_eq_half]

end OrderedPosNegVariationFun

section DedekindCompletePosNegVariationFun

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Agreement $\mathcal{V}_f^+(z) = \mathcal{V}^+(f|_{[x, z]})$ for any `IsBV` function `f`. -/
theorem IsBV.posVariationFun_eq_posVar {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    (z : Set.Icc x y) :
    posVariationFun hxy f z =
      posVar z.2.1 (Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 f) := by
  have hsub : IsBV z.2.1 (Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 f) := hf.restrictLeft
  rw [hsub.posVar_eq_half, posVariationFun_def, variationFun_def, restrictLeft_rightPt_eq hxy f z,
    restrictLeft_leftPt_eq hxy f z]

/-- Agreement $\mathcal{V}_f^-(z) = \mathcal{V}^-(f|_{[x, z]})$ for any `IsBV` function `f`. -/
theorem IsBV.negVariationFun_eq_negVar {f : Set.Icc x y → Y} (hf : IsBV hxy f)
    (z : Set.Icc x y) :
    negVariationFun hxy f z =
      negVar z.2.1 (Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 f) := by
  have hsub : IsBV z.2.1 (Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 f) := hf.restrictLeft
  rw [hsub.negVar_eq_half, negVariationFun_def, variationFun_def, restrictLeft_rightPt_eq hxy f z,
    restrictLeft_leftPt_eq hxy f z]

/-- Nonnegativity $0 \le \mathcal{V}_f^+(z)$ for every `z ∈ Set.Icc x y`. -/
theorem IsBV.posVariationFun_nonneg {f : Set.Icc x y → Y} (hf : IsBV hxy f) (z : Set.Icc x y) :
    0 ≤ posVariationFun hxy f z := by
  rw [posVariationFun_def]
  have hneg : -(f z - f (leftPt hxy)) ≤ variationFun hxy f z :=
    (neg_le_abs_aos _).trans (hf.abs_sub_leftPt_le_variationFun z)
  have hsum : 0 ≤ variationFun hxy f z + (f z - f (leftPt hxy)) := by
    simpa only [add_comm] using neg_le_iff_add_nonneg.mp hneg
  exact smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) hsum

/-- Nonnegativity $0 \le \mathcal{V}_f^-(z)$ for every `z ∈ Set.Icc x y`. -/
theorem IsBV.negVariationFun_nonneg {f : Set.Icc x y → Y} (hf : IsBV hxy f) (z : Set.Icc x y) :
    0 ≤ negVariationFun hxy f z := by
  rw [negVariationFun_def]
  have hle : f z - f (leftPt hxy) ≤ variationFun hxy f z :=
    (self_le_abs_aos _).trans (hf.abs_sub_leftPt_le_variationFun z)
  exact smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) (sub_nonneg.mpr hle)

/-- Monotonicity of the positive variation function $\mathcal{V}_f^+$ for any `f ∈ BV[x, y]`. -/
theorem IsBV.monotone_posVariationFun {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    Monotone (posVariationFun hxy f) := by
  intro z₁ z₂ hz; refine sub_nonneg.mp ?_
  have hEq : posVariationFun hxy f z₂ - posVariationFun hxy f z₁ =
      (2 : ℝ)⁻¹ • ((variationFun hxy f z₂ - variationFun hxy f z₁) + (f z₂ - f z₁)) := by
    rw [posVariationFun_def, posVariationFun_def, ← smul_sub]; congr 1; abel
  rw [hEq]
  have hneg : -(f z₂ - f z₁) ≤ variationFun hxy f z₂ - variationFun hxy f z₁ :=
    (neg_le_abs_aos _).trans (hf.abs_sub_le_variationFun_sub hz)
  have hsum : 0 ≤ (variationFun hxy f z₂ - variationFun hxy f z₁) + (f z₂ - f z₁) := by
    simpa only [add_comm] using neg_le_iff_add_nonneg.mp hneg
  exact smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) hsum

/-- Monotonicity of the negative variation function $\mathcal{V}_f^-$ for any `f ∈ BV[x, y]`. -/
theorem IsBV.monotone_negVariationFun {f : Set.Icc x y → Y} (hf : IsBV hxy f) :
    Monotone (negVariationFun hxy f) := by
  intro z₁ z₂ hz; refine sub_nonneg.mp ?_
  have hEq : negVariationFun hxy f z₂ - negVariationFun hxy f z₁ =
      (2 : ℝ)⁻¹ • ((variationFun hxy f z₂ - variationFun hxy f z₁) - (f z₂ - f z₁)) := by
    rw [negVariationFun_def, negVariationFun_def, ← smul_sub]; congr 1; abel
  rw [hEq]
  have hle : f z₂ - f z₁ ≤ variationFun hxy f z₂ - variationFun hxy f z₁ :=
    (self_le_abs_aos _).trans (hf.abs_sub_le_variationFun_sub hz)
  exact smul_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) (sub_nonneg.mpr hle)

/-- Bundled positive variation function $\mathcal{V}_f^+ \in \mathcal{BV}[x, y]$. -/
noncomputable def BV.posVariation (f : BV x y hxy Y) : BV x y hxy Y :=
  BV.ofMonotone hxy f.isBV.monotone_posVariationFun

lemma BV.posVariation_def (f : BV x y hxy Y) :
    f.posVariation = BV.ofMonotone hxy f.isBV.monotone_posVariationFun := rfl

@[simp] lemma BV.posVariation_apply (f : BV x y hxy Y) (z : Set.Icc x y) :
    f.posVariation z = posVariationFun hxy f z := rfl

/-- Bundled negative variation function $\mathcal{V}_f^- \in \mathcal{BV}[x, y]$. -/
noncomputable def BV.negVariation (f : BV x y hxy Y) : BV x y hxy Y :=
  BV.ofMonotone hxy f.isBV.monotone_negVariationFun

lemma BV.negVariation_def (f : BV x y hxy Y) :
    f.negVariation = BV.ofMonotone hxy f.isBV.monotone_negVariationFun := rfl

@[simp] lemma BV.negVariation_apply (f : BV x y hxy Y) (z : Set.Icc x y) :
    f.negVariation z = negVariationFun hxy f z := rfl

lemma BV.posVariation_leftPt (f : BV x y hxy Y) : f.posVariation (leftPt hxy) = 0 :=
  posVariationFun_leftPt hxy f

lemma BV.negVariation_leftPt (f : BV x y hxy Y) : f.negVariation (leftPt hxy) = 0 :=
  negVariationFun_leftPt hxy f

lemma BV.posVariation_rightPt (f : BV x y hxy Y) :
    f.posVariation (rightPt hxy) = f.posVar := f.isBV.posVariationFun_rightPt

lemma BV.negVariation_rightPt (f : BV x y hxy Y) :
    f.negVariation (rightPt hxy) = f.negVar := f.isBV.negVariationFun_rightPt

/-- `f.posVariation` is monotonically increasing on `Set.Icc x y`. -/
theorem BV.monotone_posVariation (f : BV x y hxy Y) : Monotone f.posVariation :=
  f.isBV.monotone_posVariationFun

/-- `f.negVariation` is monotonically increasing on `Set.Icc x y`. -/
theorem BV.monotone_negVariation (f : BV x y hxy Y) : Monotone f.negVariation :=
  f.isBV.monotone_negVariationFun

/-- `f.posVariation` lies in the positive cone of `BV x y hxy Y`. -/
theorem BV.posVariation_nonneg (f : BV x y hxy Y) : 0 ≤ f.posVariation :=
  fun z ↦ f.isBV.posVariationFun_nonneg z

/-- `f.negVariation` lies in the positive cone of `BV x y hxy Y`. -/
theorem BV.negVariation_nonneg (f : BV x y hxy Y) : 0 ≤ f.negVariation :=
  fun z ↦ f.isBV.negVariationFun_nonneg z

/-- Bundled variation-function sum identity $\mathcal{V}_f = \mathcal{V}_f^+ + \mathcal{V}_f^-$. -/
theorem BV.variation_eq_posVariation_add_negVariation (f : BV x y hxy Y) :
    f.variation = f.posVariation + f.negVariation := by
  ext z; exact variationFun_apply_eq_posVariationFun_add_negVariationFun hxy f z

/-- Bundled Jordan decomposition $f = f(x) + \mathcal{V}_f^+ - \mathcal{V}_f^-$ in
`BV x y hxy Y`. -/
theorem BV.eq_constBV_add_posVariation_sub_negVariation (f : BV x y hxy Y) :
    f = constBV hxy (f (leftPt hxy)) + f.posVariation - f.negVariation := by
  ext z; exact congrFun (eq_const_add_posVariationFun_sub_negVariationFun hxy f) z

/-- Every function in `BV x y hxy Y` is the difference of two monotonically increasing `BV`
functions. -/
theorem BV.exists_monotone_sub (f : BV x y hxy Y) :
    ∃ g₁ g₂ : BV x y hxy Y, Monotone g₁ ∧ Monotone g₂ ∧ f = g₁ - g₂ :=
  ⟨constBV hxy (f (leftPt hxy)) + f.posVariation, f.negVariation,
   monotone_const.add f.monotone_posVariation, f.monotone_negVariation,
   f.eq_constBV_add_posVariation_sub_negVariation⟩

@[simp] lemma BV.variation_posVariation (f : BV x y hxy Y) :
    f.posVariation.variation = f.posVariation :=
  f.posVariation.variation_eq_self_of_monotone f.monotone_posVariation f.posVariation_leftPt

@[simp] lemma BV.variation_negVariation (f : BV x y hxy Y) :
    f.negVariation.variation = f.negVariation :=
  f.negVariation.variation_eq_self_of_monotone f.monotone_negVariation f.negVariation_leftPt

@[simp] lemma BV.totalVar_posVariation (f : BV x y hxy Y) :
    f.posVariation.totalVar = f.posVar := by
  rw [← f.posVariation.variation_rightPt, f.variation_posVariation, f.posVariation_rightPt]

@[simp] lemma BV.totalVar_negVariation (f : BV x y hxy Y) :
    f.negVariation.totalVar = f.negVar := by
  rw [← f.negVariation.variation_rightPt, f.variation_negVariation, f.negVariation_rightPt]

end DedekindCompletePosNegVariationFun

end PosNegVariationFunctions

/-! ### Variation Function Inequalities -/

section VariationFunctionInequalities

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}
  {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Unbundled subadditivity $\mathcal{V}_{f + g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem IsBV.variationFun_add_le {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    variationFun hxy (f + g) ≤ variationFun hxy f + variationFun hxy g := by
  intro z; rw [Pi.add_apply, variationFun_def, variationFun_def, variationFun_def]
  have hrestr : Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 (f + g) =
      Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 f +
        Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 g :=
    funext fun _ ↦ by simp only [Pi.add_apply, restrictLeft_apply]
  rw [hrestr]
  exact (hf.restrictLeft (hxz := z.2.1) (hzy := z.2.2)).totalVar_add_le
    (hg.restrictLeft (hxz := z.2.1) (hzy := z.2.2))

/-- Unbundled subadditivity $\mathcal{V}_{f - g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem IsBV.variationFun_sub_le {f g : Set.Icc x y → Y} (hf : IsBV hxy f) (hg : IsBV hxy g) :
    variationFun hxy (f - g) ≤ variationFun hxy f + variationFun hxy g := by
  rw [sub_eq_add_neg, ← variationFun_neg hxy g]; exact hf.variationFun_add_le hg.neg

/-- Unbundled reverse triangle inequality $|\mathcal{V}_f(z) - \mathcal{V}_g(z)| \le
\mathcal{V}_{f + g}(z)$. -/
theorem IsBV.abs_variationFun_sub_le_variationFun_add {f g : Set.Icc x y → Y}
    (hf : IsBV hxy f) (hg : IsBV hxy g) (z : Set.Icc x y) :
    |variationFun hxy f z - variationFun hxy g z| ≤ variationFun hxy (f + g) z := by
  have h₁ : variationFun hxy f z - variationFun hxy g z ≤ variationFun hxy (f + g) z := by
    have hf_eq : f = (f + g) - g := by ext w; simp
    have hle := ((hf.add hg).variationFun_sub_le hg) z
    rw [← hf_eq] at hle; exact sub_le_iff_le_add.mpr hle
  have h₂ : -(variationFun hxy f z - variationFun hxy g z) ≤ variationFun hxy (f + g) z := by
    have hg_eq : g = (f + g) - f := by ext w; simp
    have hle := ((hf.add hg).variationFun_sub_le hf) z
    rw [← hg_eq] at hle; rw [neg_sub]; exact sub_le_iff_le_add.mpr hle
  rw [Abs.abs_eq_abs]; exact abs_le'.mpr ⟨h₁, h₂⟩

/-- Unbundled reverse triangle inequality $|\mathcal{V}_f(z) - \mathcal{V}_g(z)| \le
\mathcal{V}_{f - g}(z)$. -/
theorem IsBV.abs_variationFun_sub_le_variationFun_sub {f g : Set.Icc x y → Y}
    (hf : IsBV hxy f) (hg : IsBV hxy g) (z : Set.Icc x y) :
    |variationFun hxy f z - variationFun hxy g z| ≤ variationFun hxy (f - g) z := by
  have h := hf.abs_variationFun_sub_le_variationFun_add hg.neg z
  rwa [variationFun_neg, ← sub_eq_add_neg] at h

/-- Unbundled reverse triangle inequality $|\mathcal{V}(f) - \mathcal{V}(g)| \le
\mathcal{V}(f + g)$. -/
theorem IsBV.abs_totalVar_sub_le_totalVar_add {f g : Set.Icc x y → Y}
    (hf : IsBV hxy f) (hg : IsBV hxy g) :
    |totalVar hxy f - totalVar hxy g| ≤ totalVar hxy (f + g) := by
  simpa only [variationFun_rightPt] using
    hf.abs_variationFun_sub_le_variationFun_add hg (rightPt hxy)

/-- Unbundled reverse triangle inequality $|\mathcal{V}(f) - \mathcal{V}(g)| \le
\mathcal{V}(f - g)$. -/
theorem IsBV.abs_totalVar_sub_le_totalVar_sub {f g : Set.Icc x y → Y}
    (hf : IsBV hxy f) (hg : IsBV hxy g) :
    |totalVar hxy f - totalVar hxy g| ≤ totalVar hxy (f - g) := by
  simpa only [variationFun_rightPt] using
    hf.abs_variationFun_sub_le_variationFun_sub hg (rightPt hxy)

/-- Bundled subadditivity $\mathcal{V}_{f + g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem BV.variation_add_le (f g : BV x y hxy Y) :
    (f + g).variation ≤ f.variation + g.variation := f.isBV.variationFun_add_le g.isBV

/-- Bundled subadditivity $\mathcal{V}_{f - g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem BV.variation_sub_le (f g : BV x y hxy Y) :
    (f - g).variation ≤ f.variation + g.variation := f.isBV.variationFun_sub_le g.isBV

/-- Lower bound $\mathcal{V}_f - \mathcal{V}_g \le |\mathcal{V}_f - \mathcal{V}_g|$. -/
theorem BV.variation_sub_le_abs_variation_sub (f g : BV x y hxy Y) :
    f.variation - g.variation ≤ |f.variation - g.variation| :=
  self_le_abs_aos (f.variation - g.variation)

/-- Lower bound $-(\mathcal{V}_f - \mathcal{V}_g) \le |\mathcal{V}_f - \mathcal{V}_g|$. -/
theorem BV.neg_variation_sub_le_abs_variation_sub (f g : BV x y hxy Y) :
    -(f.variation - g.variation) ≤ |f.variation - g.variation| :=
  neg_le_abs_aos (f.variation - g.variation)

/-- Bundled reverse triangle inequality $|\mathcal{V}_f - \mathcal{V}_g| \le \mathcal{V}_{f + g}$.
-/
theorem BV.abs_variation_sub_le_variation_add (f g : BV x y hxy Y) :
    |f.variation - g.variation| ≤ (f + g).variation :=
  fun z ↦ f.isBV.abs_variationFun_sub_le_variationFun_add g.isBV z

/-- Bundled reverse triangle inequality $|\mathcal{V}_f - \mathcal{V}_g| \le \mathcal{V}_{f - g}$.
-/
theorem BV.abs_variation_sub_le_variation_sub (f g : BV x y hxy Y) :
    |f.variation - g.variation| ≤ (f - g).variation :=
  fun z ↦ f.isBV.abs_variationFun_sub_le_variationFun_sub g.isBV z

/-- Complete three-step inequality chain
$\pm(\mathcal{V}_f - \mathcal{V}_g) \le |\mathcal{V}_f - \mathcal{V}_g| \le
\mathcal{V}_{f + g} \le \mathcal{V}_f + \mathcal{V}_g$ in `BV x y hxy Y`. -/
theorem BV.variation_add_ineq_chain (f g : BV x y hxy Y) :
    (f.variation - g.variation ≤ |f.variation - g.variation| ∧
        -(f.variation - g.variation) ≤ |f.variation - g.variation|) ∧
      |f.variation - g.variation| ≤ (f + g).variation ∧
      (f + g).variation ≤ f.variation + g.variation :=
  ⟨⟨BV.variation_sub_le_abs_variation_sub f g, BV.neg_variation_sub_le_abs_variation_sub f g⟩,
   BV.abs_variation_sub_le_variation_add f g, BV.variation_add_le f g⟩

/-- Complete three-step inequality chain
$\pm(\mathcal{V}_f - \mathcal{V}_g) \le |\mathcal{V}_f - \mathcal{V}_g| \le
\mathcal{V}_{f - g} \le \mathcal{V}_f + \mathcal{V}_g$ in `BV x y hxy Y`. -/
theorem BV.variation_sub_ineq_chain (f g : BV x y hxy Y) :
    (f.variation - g.variation ≤ |f.variation - g.variation| ∧
        -(f.variation - g.variation) ≤ |f.variation - g.variation|) ∧
      |f.variation - g.variation| ≤ (f - g).variation ∧
      (f - g).variation ≤ f.variation + g.variation :=
  ⟨⟨BV.variation_sub_le_abs_variation_sub f g, BV.neg_variation_sub_le_abs_variation_sub f g⟩,
   BV.abs_variation_sub_le_variation_sub f g, BV.variation_sub_le f g⟩

/-- Bundled reverse triangle inequality $|\mathcal{V}(f) - \mathcal{V}(g)| \le
\mathcal{V}(f + g)$. -/
theorem BV.abs_totalVar_sub_le_totalVar_add (f g : BV x y hxy Y) :
    |f.totalVar - g.totalVar| ≤ (f + g).totalVar :=
  f.isBV.abs_totalVar_sub_le_totalVar_add g.isBV

/-- Bundled reverse triangle inequality $|\mathcal{V}(f) - \mathcal{V}(g)| \le
\mathcal{V}(f - g)$. -/
theorem BV.abs_totalVar_sub_le_totalVar_sub (f g : BV x y hxy Y) :
    |f.totalVar - g.totalVar| ≤ (f - g).totalVar :=
  f.isBV.abs_totalVar_sub_le_totalVar_sub g.isBV

/-- Complete total-variation inequality chain
$\pm(\mathcal{V}(f) - \mathcal{V}(g)) \le |\mathcal{V}(f) - \mathcal{V}(g)| \le
\mathcal{V}(f + g) \le \mathcal{V}(f) + \mathcal{V}(g)$. -/
theorem BV.totalVar_add_ineq_chain (f g : BV x y hxy Y) :
    (f.totalVar - g.totalVar ≤ |f.totalVar - g.totalVar| ∧
        -(f.totalVar - g.totalVar) ≤ |f.totalVar - g.totalVar|) ∧
      |f.totalVar - g.totalVar| ≤ (f + g).totalVar ∧
      (f + g).totalVar ≤ f.totalVar + g.totalVar :=
  ⟨⟨BV.totalVar_sub_le_abs_totalVar_sub f g, BV.neg_totalVar_sub_le_abs_totalVar_sub f g⟩,
   BV.abs_totalVar_sub_le_totalVar_add f g, BV.totalVar_add_le f g⟩

/-- Complete total-variation inequality chain
$\pm(\mathcal{V}(f) - \mathcal{V}(g)) \le |\mathcal{V}(f) - \mathcal{V}(g)| \le
\mathcal{V}(f - g) \le \mathcal{V}(f) + \mathcal{V}(g)$. -/
theorem BV.totalVar_sub_ineq_chain (f g : BV x y hxy Y) :
    (f.totalVar - g.totalVar ≤ |f.totalVar - g.totalVar| ∧
        -(f.totalVar - g.totalVar) ≤ |f.totalVar - g.totalVar|) ∧
      |f.totalVar - g.totalVar| ≤ (f - g).totalVar ∧
      (f - g).totalVar ≤ f.totalVar + g.totalVar :=
  ⟨⟨BV.totalVar_sub_le_abs_totalVar_sub f g, BV.neg_totalVar_sub_le_abs_totalVar_sub f g⟩,
   BV.abs_totalVar_sub_le_totalVar_sub f g, BV.totalVar_sub_le f g⟩

/-- Additivity $\mathcal{V}_{\mathcal{V}_f + \mathcal{V}_g} = \mathcal{V}_f + \mathcal{V}_g$ of the
variation operator on variation functions. -/
theorem BV.variation_variation_add (f g : BV x y hxy Y) :
    (f.variation + g.variation).variation = f.variation + g.variation :=
  (f.variation + g.variation).variation_eq_self_of_monotone
    (f.monotone_variation.add g.monotone_variation) (by simp)

/-- Upper bound $\mathcal{V}_{\mathcal{V}_f + \mathcal{V}_g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem BV.variation_variation_add_le (f g : BV x y hxy Y) :
    (f.variation + g.variation).variation ≤ f.variation + g.variation :=
  (BV.variation_variation_add f g).le

/-- Upper bound $\mathcal{V}_{\mathcal{V}_f - \mathcal{V}_g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem BV.variation_variation_sub_le (f g : BV x y hxy Y) :
    (f.variation - g.variation).variation ≤ f.variation + g.variation := by
  simpa only [f.variation_variation, g.variation_variation] using
    BV.variation_sub_le f.variation g.variation

/-- Second-order variation inequality $|\mathcal{V}_f - \mathcal{V}_g| \le
\mathcal{V}_{\mathcal{V}_f + \mathcal{V}_g}$. -/
theorem BV.abs_variation_sub_le_variation_variation_add (f g : BV x y hxy Y) :
    |f.variation - g.variation| ≤ (f.variation + g.variation).variation := by
  simpa only [f.variation_variation, g.variation_variation] using
    BV.abs_variation_sub_le_variation_add f.variation g.variation

/-- Second-order variation inequality $|\mathcal{V}_f - \mathcal{V}_g| \le
\mathcal{V}_{\mathcal{V}_f - \mathcal{V}_g}$. -/
theorem BV.abs_variation_sub_le_variation_variation_sub (f g : BV x y hxy Y) :
    |f.variation - g.variation| ≤ (f.variation - g.variation).variation := by
  simpa only [f.variation_variation, g.variation_variation] using
    BV.abs_variation_sub_le_variation_sub f.variation g.variation

/-- Complete second-order inequality chain
$\pm(\mathcal{V}_f - \mathcal{V}_g) \le |\mathcal{V}_f - \mathcal{V}_g| \le
\mathcal{V}_{\mathcal{V}_f + \mathcal{V}_g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem BV.variation_variation_add_ineq_chain (f g : BV x y hxy Y) :
    (f.variation - g.variation ≤ |f.variation - g.variation| ∧
        -(f.variation - g.variation) ≤ |f.variation - g.variation|) ∧
      |f.variation - g.variation| ≤ (f.variation + g.variation).variation ∧
      (f.variation + g.variation).variation ≤ f.variation + g.variation :=
  ⟨⟨BV.variation_sub_le_abs_variation_sub f g, BV.neg_variation_sub_le_abs_variation_sub f g⟩,
   BV.abs_variation_sub_le_variation_variation_add f g, BV.variation_variation_add_le f g⟩

/-- Complete second-order inequality chain
$\pm(\mathcal{V}_f - \mathcal{V}_g) \le |\mathcal{V}_f - \mathcal{V}_g| \le
\mathcal{V}_{\mathcal{V}_f - \mathcal{V}_g} \le \mathcal{V}_f + \mathcal{V}_g$. -/
theorem BV.variation_variation_sub_ineq_chain (f g : BV x y hxy Y) :
    (f.variation - g.variation ≤ |f.variation - g.variation| ∧
        -(f.variation - g.variation) ≤ |f.variation - g.variation|) ∧
      |f.variation - g.variation| ≤ (f.variation - g.variation).variation ∧
      (f.variation - g.variation).variation ≤ f.variation + g.variation :=
  ⟨⟨BV.variation_sub_le_abs_variation_sub f g, BV.neg_variation_sub_le_abs_variation_sub f g⟩,
   BV.abs_variation_sub_le_variation_variation_sub f g, BV.variation_variation_sub_le f g⟩

end VariationFunctionInequalities

end Papers.arxiv_2302_11811
