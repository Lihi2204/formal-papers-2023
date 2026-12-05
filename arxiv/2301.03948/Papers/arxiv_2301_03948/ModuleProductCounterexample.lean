module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "Uniqueness of
   Norm and Faithfulness of some Product Banach Algebras", arXiv:2301.03948 (v1),
   https://arxiv.org/abs/2301.03948v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03948.ModuleProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Counterexample to Necessity in Theorem 2.15 via $\mathcal{B}(\ell^2) \times_m \ell^2$

This module formalizes the Banach-bimodule counterexample showing that the necessity direction of
Theorem 2.15 in H. V. Dedania and J. G. Patel (`arXiv:2301.03948v1`, lines 163–169) fails in
general: for $\mathcal{A} = \mathcal{B}(\ell^2(\mathbb{N}))$ and $\mathcal{X} = \ell^2(\mathbb{N})$
equipped with left operator evaluation and trivial right action, $\mathcal{A} \times_m \mathcal{X}$
admits a unique algebra norm up to equivalence whereas $\mathcal{X}$ (with zero multiplication)
admits infinitely many inequivalent algebra norms.

## Main declarations

- `Papers.arxiv_2301_03948.SeqL2`: wrapper around `lp (fun _ : ℕ => ℂ) 2` endowed with left
  evaluation by `SeqL2 →L[ℂ] SeqL2` and zero right action.
- `Papers.arxiv_2301_03948.SeqL2.hasUniqueAlgebraNorm_clm_seqL2`: Eidelheit's theorem showing
  that $\mathcal{B}(\ell^2(\mathbb{N}))$ has a unique algebra norm.
- `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_moduleProd_seqL2`: uniqueness of algebra norm on
  $\mathcal{B}(\ell^2(\mathbb{N})) \times_m \ell^2(\mathbb{N})$.
- `Papers.arxiv_2301_03948.infinite_algebraNormClasses_zeroMul_seqL2`: infinitude of algebra
  norm equivalence classes on `ZeroMulAlgebra SeqL2`.
- `Papers.arxiv_2301_03948.not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd`: counterexample
  witnessing that `HasUniqueAlgebraNorm (ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2)` holds while
  `HasUniqueAlgebraNorm (ZeroMulAlgebra SeqL2)` fails.
- `Papers.arxiv_2301_03948.not_hasUniqueAlgebraNorm_zeroMul_lp2`: failure of uniqueness of
  algebra norm on `ZeroMulAlgebra (lp (fun _ : ℕ => ℂ) 2)`.
- `Papers.arxiv_2301_03948.not_theorem_2_15_necessity`: explicit universal refutation of the
  necessity direction of Theorem 2.15 over all complex Banach algebras and complex Banach
  bimodules.

## Source correspondence

- `Article_JGP_.tex`, Theorem 2.15 (lines 163–169):
  `SeqL2.hasUniqueAlgebraNorm_clm_seqL2`, `hasUniqueAlgebraNorm_moduleProd_seqL2`,
  `infinite_algebraNormClasses_zeroMul_seqL2`, `not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd`,
  `not_hasUniqueAlgebraNorm_zeroMul_lp2`, `not_theorem_2_15_necessity`.

## Formalization notes

- Disproves the literal necessity statement of Theorem 2.15 (`Article_JGP_.tex`, lines 163–169,
  `arXiv:2301.03948v1`) via `not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd`,
  `not_hasUniqueAlgebraNorm_zeroMul_lp2`, and `not_theorem_2_15_necessity`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03948

/-- Dedicated wrapper for the complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ used in the
counterexample $\mathcal{B}(\ell^2(\mathbb{N})) \times_m \ell^2(\mathbb{N})$. -/
@[ext]
structure SeqL2 where
  /-- Underlying square-summable sequence in `lp (fun _ : ℕ => ℂ) 2`. -/
  val : lp (fun _ : ℕ => ℂ) 2

namespace SeqL2

instance : Zero SeqL2 where zero := ⟨0⟩
instance : Add SeqL2 where add x y := ⟨x.val + y.val⟩
instance : Neg SeqL2 where neg x := ⟨-x.val⟩
instance : Sub SeqL2 where sub x y := ⟨x.val - y.val⟩
instance : SMul ℕ SeqL2 where smul n x := ⟨n • x.val⟩
instance : SMul ℤ SeqL2 where smul n x := ⟨n • x.val⟩
instance : SMul ℂ SeqL2 where smul c x := ⟨c • x.val⟩
instance : Norm SeqL2 where norm x := ‖x.val‖
instance : Inner ℂ SeqL2 where inner x y := ⟪x.val, y.val⟫_ℂ

instance instAddCommGroup : AddCommGroup SeqL2 :=
  Function.Injective.addCommGroup SeqL2.val (fun _ _ h ↦ SeqL2.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNormedAddCommGroup : NormedAddCommGroup SeqL2 :=
  { instAddCommGroup, (inferInstance : Norm SeqL2) with
    dist := fun x y ↦ ‖-x.val + y.val‖
    dist_self := fun x ↦ by simp
    dist_comm := fun x y ↦ by
      have h : -x.val + y.val = -(-y.val + x.val) := by abel
      rw [h, norm_neg]
    dist_triangle := fun x y z ↦ by
      have h : -x.val + z.val = (-x.val + y.val) + (-y.val + z.val) := by abel
      rw [h]
      exact norm_add_le _ _
    eq_of_dist_eq_zero := fun h ↦ SeqL2.ext (neg_add_eq_zero.mp (norm_eq_zero.mp h))
    dist_eq := fun _ _ ↦ rfl }

instance instInnerProductSpace : InnerProductSpace ℂ SeqL2 :=
  { instNormedAddCommGroup, (inferInstance : Inner ℂ SeqL2) with
    one_smul := fun x ↦ SeqL2.ext (one_smul ℂ x.val)
    mul_smul := fun c d x ↦ SeqL2.ext (mul_smul c d x.val)
    smul_zero := fun c ↦ SeqL2.ext (smul_zero c)
    smul_add := fun c x y ↦ SeqL2.ext (smul_add c x.val y.val)
    add_smul := fun c d x ↦ SeqL2.ext (add_smul c d x.val)
    zero_smul := fun x ↦ SeqL2.ext (zero_smul ℂ x.val)
    norm_smul_le := fun c x ↦ norm_smul_le c x.val
    norm_sq_eq_re_inner := fun x ↦ InnerProductSpace.norm_sq_eq_re_inner x.val
    conj_inner_symm := fun x y ↦ inner_conj_symm x.val y.val
    add_left := fun x y z ↦ inner_add_left (𝕜 := ℂ) x.val y.val z.val
    smul_left := fun x y c ↦ inner_smul_left (𝕜 := ℂ) x.val y.val c }

@[simp, grind =] theorem val_zero : (0 : SeqL2).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : SeqL2) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : SeqL2) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : SeqL2) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul (c : ℂ) (x : SeqL2) : (c • x).val = c • x.val := rfl
@[simp, grind =] theorem norm_def (x : SeqL2) : ‖x‖ = ‖x.val‖ := rfl
@[simp, grind =] theorem inner_def (x y : SeqL2) : ⟪x, y⟫_ℂ = ⟪x.val, y.val⟫_ℂ := rfl

/-- Linear isometric equivalence between `SeqL2` and `lp (fun _ : ℕ => ℂ) 2`. -/
def toLp : SeqL2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv _ := SeqL2.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace SeqL2 :=
  (IsometryEquiv.completeSpace_iff toLp.toIsometryEquiv).mpr inferInstance

/-- Left action of `SeqL2 →L[ℂ] SeqL2` on `SeqL2` by operator evaluation `T • x = T x`. -/
instance instModuleOp : Module (SeqL2 →L[ℂ] SeqL2) SeqL2 where
  smul T x := T x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero T := map_zero T
  smul_add T x y := map_add T x y
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance instIsBoundedSMulOp : IsBoundedSMul (SeqL2 →L[ℂ] SeqL2) SeqL2 :=
  IsBoundedSMul.of_norm_smul_le fun T x ↦ T.le_opNorm x

instance instIsScalarTowerOp : IsScalarTower ℂ (SeqL2 →L[ℂ] SeqL2) SeqL2 where
  smul_assoc _ _ _ := rfl

instance instSMulCommClassOp : SMulCommClass ℂ (SeqL2 →L[ℂ] SeqL2) SeqL2 where
  smul_comm c T x := (map_smul T c x).symm

/-- Trivial right action of `SeqL2 →L[ℂ] SeqL2` on `SeqL2` (`MulOpposite.op T • x = 0`). -/
instance instSMulOpOpposite : SMul (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  smul _ _ := 0

instance instNonUnitalModuleOpOpposite : NonUnitalModule (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  smul_zero _ := rfl
  smul_add _ _ _ := (add_zero 0).symm
  add_smul _ _ _ := (add_zero 0).symm
  zero_smul _ := rfl

instance instIsBoundedSMulOpOpposite : IsBoundedSMul (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  dist_smul_pair' _ _ _ := by
    change dist (0 : SeqL2) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg dist_nonneg dist_nonneg
  dist_pair_smul' _ _ _ := by
    change dist (0 : SeqL2) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg dist_nonneg dist_nonneg

instance instIsScalarTowerOpOppositeSelf :
    IsScalarTower (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  smul_assoc _ _ _ := rfl

instance instSMulCommClassOpOpposite :
    SMulCommClass (SeqL2 →L[ℂ] SeqL2) (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  smul_comm T _ _ := map_zero T

instance instIsScalarTowerOpOpposite :
    IsScalarTower ℂ (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  smul_assoc c _ _ := (smul_zero c).symm

instance instSMulCommClassComplexOpOpposite :
    SMulCommClass ℂ (SeqL2 →L[ℂ] SeqL2)ᵐᵒᵖ SeqL2 where
  smul_comm c _ _ := smul_zero c

/-- Construct a `SeqL2` element from a square-summable sequence `f : ℕ → ℂ`. -/
private def mkOfSummable (f : ℕ → ℂ)
    (hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal) : SeqL2 :=
  ⟨⟨f, memℓp_gen hf⟩⟩

@[simp]
private theorem mkOfSummable_apply (f : ℕ → ℂ)
    (hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal) (n : ℕ) :
    (mkOfSummable f hf).val n = f n := rfl

private theorem norm_mkOfSummable_rpow (f : ℕ → ℂ)
    (hf : Summable fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal) :
    ‖mkOfSummable f hf‖ ^ (2 : ℝ≥0∞).toReal = ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ≥0∞).toReal :=
  lp.norm_rpow_eq_tsum (by norm_num) ⟨f, memℓp_gen hf⟩

/-- Standard `n`-th basis vector `e_n` of `SeqL2`. -/
private def basisVec (n : ℕ) : SeqL2 :=
  ⟨lp.single 2 n (1 : ℂ)⟩

private theorem norm_basisVec (n : ℕ) : ‖basisVec n‖ = 1 := by
  simp [basisVec, lp.norm_single]

/-- `SeqL2` is nontrivial, witnessed by `basisVec 0` and `0`. -/
instance instNontrivial : Nontrivial SeqL2 where
  exists_pair_ne := ⟨basisVec 0, 0, fun h ↦ by
    have hnorm := norm_basisVec 0
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm⟩

private theorem inner_basisVec_left (n : ℕ) (x : SeqL2) : ⟪basisVec n, x⟫_ℂ = x.val n := by
  simp [basisVec, lp.inner_single_left]

private theorem inner_basisVec_self (n : ℕ) : ⟪basisVec n, basisVec n⟫_ℂ = 1 := by
  simp [basisVec]

/-- Rank-one operator `z ↦ ⟪y, z⟫_ℂ • x` on `SeqL2`. -/
private def rankOne (x y : SeqL2) : SeqL2 →L[ℂ] SeqL2 :=
  (innerSL ℂ y).smulRight x

private theorem rankOne_apply (x y z : SeqL2) : rankOne x y z = ⟪y, z⟫_ℂ • x := rfl

private theorem norm_rankOne_le (x y : SeqL2) : ‖rankOne x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [rankOne_apply, norm_smul]
  have hcs : ‖⟪y, z⟫_ℂ‖ ≤ ‖y‖ * ‖z‖ := norm_inner_le_norm y z
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]

private theorem mul_rankOne (T : SeqL2 →L[ℂ] SeqL2) (x y : SeqL2) :
    T * rankOne x y = rankOne (T x) y := by
  ext z
  simp [ContinuousLinearMap.mul_def, rankOne_apply]

private theorem rankOne_mul_rankOne (x y u v : SeqL2) :
    rankOne x y * rankOne u v = rankOne (⟪y, u⟫_ℂ • x) v := by
  ext z
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    rankOne_apply, inner_smul_right, smul_smul]

private theorem extend_norm_sq_eq {ι : ℕ → ℕ} (hι : Function.Injective ι) (x : SeqL2) :
    (fun n : ℕ ↦ ‖Function.extend ι (⇑x.val) 0 n‖ ^ (2 : ℝ≥0∞).toReal) =
      Function.extend ι (fun m : ℕ ↦ ‖x.val m‖ ^ (2 : ℝ≥0∞).toReal) 0 := by
  ext n
  by_cases hn : n ∈ Set.range ι
  · rcases hn with ⟨m, rfl⟩; simp [Function.Injective.extend_apply hι]
  · simp [Function.extend_apply' _ _ _ hn]

private theorem summable_extend_norm_sq {ι : ℕ → ℕ} (hι : Function.Injective ι) (x : SeqL2) :
    Summable fun n : ℕ ↦ ‖Function.extend ι (⇑x.val) 0 n‖ ^ (2 : ℝ≥0∞).toReal := by
  rw [extend_norm_sq_eq hι x]
  exact (summable_extend_zero hι).mpr ((lp.memℓp x.val).summable (by norm_num))

/-- Isometric zero-extension operator along an injection `ι : ℕ → ℕ`. -/
private def extendOp {ι : ℕ → ℕ} (hι : Function.Injective ι) : SeqL2 →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkOfSummable (Function.extend ι (⇑x.val) 0) (summable_extend_norm_sq hι x)
      map_add' := fun x y ↦ by
        ext n
        change Function.extend ι (⇑(x + y).val) 0 n =
          Function.extend ι (⇑x.val) 0 n + Function.extend ι (⇑y.val) 0 n
        by_cases hn : n ∈ Set.range ι
        · rcases hn with ⟨m, rfl⟩
          rw [Function.Injective.extend_apply hι, Function.Injective.extend_apply hι,
            Function.Injective.extend_apply hι]
          rfl
        · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn,
            Function.extend_apply' _ _ _ hn, Pi.zero_apply, add_zero]
      map_smul' := fun c x ↦ by
        ext n
        change Function.extend ι (⇑(c • x).val) 0 n = c * Function.extend ι (⇑x.val) 0 n
        by_cases hn : n ∈ Set.range ι
        · rcases hn with ⟨m, rfl⟩
          rw [Function.Injective.extend_apply hι, Function.Injective.extend_apply hι]
          rfl
        · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn,
            Pi.zero_apply, mul_zero] }
    1
    (fun x ↦ by
      rw [one_mul]
      refine le_of_eq ?_
      have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hpow : ‖mkOfSummable (Function.extend ι (⇑x.val) 0)
          (summable_extend_norm_sq hι x)‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [norm_mkOfSummable_rpow, extend_norm_sq_eq hι x, tsum_extend_zero hι]
        exact (lp.norm_rpow_eq_tsum hpos x.val).symm
      exact Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) hpow)

private theorem extendOp_apply {ι : ℕ → ℕ} (hι : Function.Injective ι) (x : SeqL2) (n : ℕ) :
    (extendOp hι x).val n = Function.extend ι (⇑x.val) 0 n := rfl

private theorem norm_extendOp_le {ι : ℕ → ℕ} (hι : Function.Injective ι) :
    ‖extendOp hι‖ ≤ 1 :=
  (LinearMap.mkContinuous_norm_le _ zero_le_one _).trans_eq (by norm_num)

private theorem summable_restrict_norm_sq {ι : ℕ → ℕ} (hι : Function.Injective ι) (y : SeqL2) :
    Summable fun m : ℕ ↦ ‖y.val (ι m)‖ ^ (2 : ℝ≥0∞).toReal :=
  ((lp.memℓp y.val).summable (by norm_num)).comp_injective hι

/-- Contractive coordinate restriction operator along an injection `ι : ℕ → ℕ`. -/
private def restrictOp {ι : ℕ → ℕ} (hι : Function.Injective ι) : SeqL2 →L[ℂ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ mkOfSummable (fun m ↦ y.val (ι m)) (summable_restrict_norm_sq hι y)
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl }
    1
    (fun y ↦ by
      rw [one_mul]
      have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum : Summable fun n : ℕ ↦ ‖y.val n‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.memℓp y.val).summable hpos
      have hext : Summable (Function.extend ι (fun m : ℕ ↦ ‖y.val (ι m)‖ ^ (2 : ℝ≥0∞).toReal) 0) :=
        (summable_extend_zero hι).mpr (hsum.comp_injective hι)
      have hle : ∑' m : ℕ, ‖y.val (ι m)‖ ^ (2 : ℝ≥0∞).toReal ≤
          ∑' n : ℕ, ‖y.val n‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← tsum_extend_zero hι]
        refine hext.tsum_le_tsum (fun n ↦ ?_) hsum
        by_cases hn : n ∈ Set.range ι
        · rcases hn with ⟨m, rfl⟩; simp [Function.Injective.extend_apply hι]
        · rw [Function.extend_apply' _ _ _ hn]; positivity
      have hpow : ‖mkOfSummable (fun m ↦ y.val (ι m))
          (summable_restrict_norm_sq hι y)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖y‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [norm_mkOfSummable_rpow]
        exact hle.trans_eq (lp.norm_rpow_eq_tsum hpos y.val).symm
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpos).mp hpow)

private theorem restrictOp_apply {ι : ℕ → ℕ} (hι : Function.Injective ι) (y : SeqL2) (m : ℕ) :
    (restrictOp hι y).val m = y.val (ι m) := rfl

private theorem norm_restrictOp_le {ι : ℕ → ℕ} (hι : Function.Injective ι) :
    ‖restrictOp hι‖ ≤ 1 :=
  (LinearMap.mkContinuous_norm_le _ zero_le_one _).trans_eq (by norm_num)

private theorem restrictOp_mul_extendOp_self {ι : ℕ → ℕ} (hι : Function.Injective ι) :
    restrictOp hι * extendOp hι = 1 := by
  ext x m
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    restrictOp_apply, extendOp_apply, Function.Injective.extend_apply hι,
    one_apply_eq_self]

private theorem restrictOp_mul_extendOp_disjoint {ι₁ ι₂ : ℕ → ℕ} (hι₁ : Function.Injective ι₁)
    (hι₂ : Function.Injective ι₂) (hdisj : ∀ m₁ m₂, ι₁ m₁ ≠ ι₂ m₂) :
    restrictOp hι₁ * extendOp hι₂ = 0 := by
  ext x m
  have hn : ι₁ m ∉ Set.range ι₂ := by rintro ⟨m₂, hm₂⟩; exact hdisj m m₂ hm₂.symm
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    restrictOp_apply, extendOp_apply, Function.extend_apply' _ _ _ hn]
  rfl

private def blockIdx (k m : ℕ) : ℕ := Nat.pairEquiv (k, m)

private theorem blockIdx_injective (k : ℕ) : Function.Injective (blockIdx k) :=
  fun _ _ h ↦ (Prod.mk.inj (Nat.pairEquiv.injective h)).2

private def shiftIdx (n : ℕ) : ℕ :=
  Nat.pairEquiv ((Nat.pairEquiv.symm n).1 + 1, (Nat.pairEquiv.symm n).2)

private theorem shiftIdx_injective : Function.Injective shiftIdx := by
  intro n₁ n₂ h
  have hp := Prod.mk.inj (Nat.pairEquiv.injective h)
  exact Nat.pairEquiv.symm.injective (Prod.ext (Nat.succ.inj hp.1) hp.2)

private def blockEmbed (k : ℕ) : SeqL2 →L[ℂ] SeqL2 := extendOp (blockIdx_injective k)
private def blockProj (k : ℕ) : SeqL2 →L[ℂ] SeqL2 := restrictOp (blockIdx_injective k)
private def blockRightShift : SeqL2 →L[ℂ] SeqL2 := extendOp shiftIdx_injective
private def blockLeftShift : SeqL2 →L[ℂ] SeqL2 := restrictOp shiftIdx_injective

private theorem blockProj_mul_blockEmbed_self (k : ℕ) : blockProj k * blockEmbed k = 1 :=
  restrictOp_mul_extendOp_self (blockIdx_injective k)

private theorem blockProj_mul_blockEmbed_ne {j k : ℕ} (hjk : j ≠ k) :
    blockProj j * blockEmbed k = 0 :=
  restrictOp_mul_extendOp_disjoint (blockIdx_injective j) (blockIdx_injective k) fun _ _ h ↦
    hjk (Prod.mk.inj (Nat.pairEquiv.injective h)).1

private theorem blockEmbed_succ (k : ℕ) : blockEmbed (k + 1) = blockRightShift * blockEmbed k := by
  ext x n
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  change (extendOp (blockIdx_injective (k + 1)) x).val n =
    (extendOp shiftIdx_injective (extendOp (blockIdx_injective k) x)).val n
  rw [extendOp_apply, extendOp_apply]
  obtain ⟨⟨a, m⟩, rfl⟩ := Nat.pairEquiv.surjective n
  cases a with
  | zero =>
    have hn1 : Nat.pairEquiv (0, m) ∉ Set.range (blockIdx (k + 1)) := by
      rintro ⟨m', hm'⟩
      exact Nat.succ_ne_zero k (Prod.mk.inj (Nat.pairEquiv.injective hm')).1
    have hn2 : Nat.pairEquiv (0, m) ∉ Set.range shiftIdx := by
      rintro ⟨n', hn'⟩
      exact Nat.succ_ne_zero _ (Prod.mk.inj (Nat.pairEquiv.injective hn')).1
    rw [Function.extend_apply' _ _ _ hn1, Function.extend_apply' _ _ _ hn2]
  | succ a =>
    have hshift : shiftIdx (Nat.pairEquiv (a, m)) = Nat.pairEquiv (a + 1, m) := by
      simp [shiftIdx]
    rw [← hshift, Function.Injective.extend_apply shiftIdx_injective, extendOp_apply]
    by_cases hak : a = k
    · subst hak
      have hb1 : blockIdx (a + 1) m = shiftIdx (Nat.pairEquiv (a, m)) := hshift.symm
      have hb2 : blockIdx a m = Nat.pairEquiv (a, m) := rfl
      rw [← hb1, Function.Injective.extend_apply (blockIdx_injective (a + 1)), ← hb2,
        Function.Injective.extend_apply (blockIdx_injective a)]
    · have hn1 : shiftIdx (Nat.pairEquiv (a, m)) ∉ Set.range (blockIdx (k + 1)) := by
        rintro ⟨m', hm'⟩
        rw [hshift] at hm'
        exact hak (Nat.succ.inj (Prod.mk.inj (Nat.pairEquiv.injective hm')).1).symm
      have hn2 : Nat.pairEquiv (a, m) ∉ Set.range (blockIdx k) := by
        rintro ⟨m', hm'⟩
        exact hak (Prod.mk.inj (Nat.pairEquiv.injective hm')).1.symm
      rw [Function.extend_apply' _ _ _ hn1, Function.extend_apply' _ _ _ hn2]
      simp

private theorem blockEmbed_eq_pow (k : ℕ) : blockEmbed k = blockRightShift ^ k * blockEmbed 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [blockEmbed_succ, ih, pow_succ', mul_assoc]

private theorem blockProj_succ (k : ℕ) : blockProj (k + 1) = blockProj k * blockLeftShift := by
  ext y m
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  change (restrictOp (blockIdx_injective (k + 1)) y).val m =
    (restrictOp (blockIdx_injective k) (restrictOp shiftIdx_injective y)).val m
  simp [restrictOp_apply, blockIdx, shiftIdx]

private theorem blockProj_eq_pow (k : ℕ) : blockProj k = blockProj 0 * blockLeftShift ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [blockProj_succ, ih, pow_succ, ← mul_assoc]

private theorem map_mul_pow_le {R : Type*} [Ring R] [Module ℂ R]
    (p : NonUnitalAlgebraNorm R) (x a : R) (n : ℕ) : p (x * a ^ n) ≤ p x * p a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact (p.map_mul_le_mul (x * a ^ n) a).trans
      (mul_le_mul_of_nonneg_right ih (p.apply_nonneg a))

private theorem map_pow_mul_le {R : Type*} [Ring R] [Module ℂ R]
    (p : NonUnitalAlgebraNorm R) (a x : R) (n : ℕ) : p (a ^ n * x) ≤ p a ^ n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (p.map_mul_le_mul a (a ^ n * x)).trans
      (mul_le_mul_of_nonneg_left ih (p.apply_nonneg a))

/-- Every complex algebra norm `p` on `SeqL2 →L[ℂ] SeqL2` is dominated by a constant multiple of
the operator norm. -/
private theorem algebraNorm_le_const_mul_opNorm (p : NonUnitalAlgebraNorm (SeqL2 →L[ℂ] SeqL2)) :
    ∃ C > 0, ∀ B : SeqL2 →L[ℂ] SeqL2, p B ≤ C * ‖B‖ := by
  by_contra hnot
  push Not at hnot
  let M : ℝ := max 2 (p blockLeftShift * p blockRightShift + 1)
  have hM_ge2 : (2 : ℝ) ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_prod : p blockLeftShift * p blockRightShift ≤ M :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  let K₀ : ℝ := p (blockProj 0) * p (blockEmbed 0) + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hex : ∀ k : ℕ, ∃ B : SeqL2 →L[ℂ] SeqL2,
      ‖B‖ ≤ 1 ∧ (4 * M) ^ k * K₀ ≤ p B := by
    intro k
    obtain ⟨B₀, hB₀⟩ := hnot ((4 * M) ^ k * K₀) (by positivity)
    have hB₀_ne : B₀ ≠ 0 := by
      intro h0
      subst h0
      simp at hB₀
    have hn_pos : 0 < ‖B₀‖ := norm_pos_iff.mpr hB₀_ne
    refine ⟨(‖B₀‖⁻¹ : ℂ) • B₀, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
        inv_mul_cancel₀ hn_pos.ne']
    · rw [p.map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
        inv_mul_eq_div, le_div_iff₀ hn_pos]
      exact hB₀.le
  choose B hB_norm hB_p using hex
  let term : ℕ → (SeqL2 →L[ℂ] SeqL2) :=
    fun k ↦ ((2 : ℂ)⁻¹ ^ k) • (blockEmbed k * B k * blockProj k)
  have hterm_norm : ∀ k : ℕ, ‖term k‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hemb : ‖blockEmbed k‖ ≤ 1 := norm_extendOp_le (blockIdx_injective k)
    have hprj : ‖blockProj k‖ ≤ 1 := norm_restrictOp_le (blockIdx_injective k)
    calc
      ‖term k‖ = (1 / 2 : ℝ) ^ k * ‖blockEmbed k * B k * blockProj k‖ := by
        simp [term, norm_smul]
      _ ≤ (1 / 2 : ℝ) ^ k * (‖blockEmbed k‖ * ‖B k‖ * ‖blockProj k‖) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) ^ k * (1 * 1 * 1) := by gcongr; exact hB_norm k
      _ = (1 / 2 : ℝ) ^ k := by ring
  have hsumm : Summable term :=
    Summable.of_norm_bounded summable_geometric_two hterm_norm
  let Bop : SeqL2 →L[ℂ] SeqL2 := ∑' k : ℕ, term k
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n ≤ p Bop := by
    intro n
    have hmul_eq : blockProj n * Bop * blockEmbed n = ((2 : ℂ)⁻¹ ^ n) • B n := by
      have h1 : HasSum (fun k ↦ blockProj n * term k * blockEmbed n)
          (blockProj n * Bop * blockEmbed n) :=
        ((hsumm.hasSum.mul_left (blockProj n)).mul_right (blockEmbed n))
      refine h1.tsum_eq.symm.trans ?_
      rw [tsum_eq_single n]
      · simp only [term, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc,
          blockProj_mul_blockEmbed_self, one_mul]
        rw [mul_assoc, blockProj_mul_blockEmbed_self, mul_one]
      · intro k hkn
        simp only [term, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have hleft : blockProj n * (blockEmbed k * B k * blockProj k) * blockEmbed n = 0 := by
          calc
            blockProj n * (blockEmbed k * B k * blockProj k) * blockEmbed n
                = ((blockProj n * blockEmbed k) * B k) * (blockProj k * blockEmbed n) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [blockProj_mul_blockEmbed_ne (Ne.symm hkn), zero_mul, zero_mul]
        rw [hleft, smul_zero]
    have hp_lhs : (2 : ℝ)⁻¹ ^ n * ((4 * M) ^ n * K₀) ≤ p (blockProj n * Bop * blockEmbed n) := by
      rw [hmul_eq, p.map_smul_eq_mul]
      simp only [norm_pow, norm_inv, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hB_p n) (by positivity)
    have hp_rhs : p (blockProj n * Bop * blockEmbed n) ≤ p Bop * (K₀ * M ^ n) := by
      have hproj_p : p (blockProj n) ≤ p (blockProj 0) * (p blockLeftShift) ^ n := by
        rw [blockProj_eq_pow]
        exact map_mul_pow_le p (blockProj 0) blockLeftShift n
      have hemb_p : p (blockEmbed n) ≤ (p blockRightShift) ^ n * p (blockEmbed 0) := by
        rw [blockEmbed_eq_pow]
        exact map_pow_mul_le p blockRightShift (blockEmbed 0) n
      have hpow_le : (p blockLeftShift) ^ n * (p blockRightShift) ^ n ≤ M ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hM_prod n
      calc
        p (blockProj n * Bop * blockEmbed n)
            ≤ p (blockProj n) * p Bop * p (blockEmbed n) :=
              (p.map_mul_le_mul _ _).trans
                (mul_le_mul_of_nonneg_right (p.map_mul_le_mul _ _) (p.apply_nonneg _))
        _ ≤ (p (blockProj 0) * (p blockLeftShift) ^ n) * p Bop *
              ((p blockRightShift) ^ n * p (blockEmbed 0)) := by
              gcongr
        _ = (p (blockProj 0) * p (blockEmbed 0)) *
              ((p blockLeftShift) ^ n * (p blockRightShift) ^ n) * p Bop := by ring
        _ ≤ K₀ * M ^ n * p Bop := by
              have hKle : p (blockProj 0) * p (blockEmbed 0) ≤ K₀ :=
                le_add_of_nonneg_right zero_le_one
              gcongr
        _ = p Bop * (K₀ * M ^ n) := by ring
    have hcancel : (2 : ℝ)⁻¹ ^ n * ((4 * M) ^ n * K₀) = (2 : ℝ) ^ n * (K₀ * M ^ n) := by
      calc
        (2 : ℝ)⁻¹ ^ n * ((4 * M) ^ n * K₀)
            = ((2 : ℝ)⁻¹ * 4) ^ n * (K₀ * M ^ n) := by rw [mul_pow, mul_pow]; ring
        _ = (2 : ℝ) ^ n * (K₀ * M ^ n) := by norm_num
    rw [hcancel] at hp_lhs
    have hprod_pos : 0 < K₀ * M ^ n := by positivity
    exact le_of_mul_le_mul_right (hp_lhs.trans hp_rhs) hprod_pos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p Bop) one_lt_two
  linarith [hbound n]

/-- Eidelheit's theorem for $\mathcal{B}(\ell^2(\mathbb{N}))$: every complex algebra norm on
`SeqL2 →L[ℂ] SeqL2` is equivalent to the operator norm. -/
theorem hasUniqueAlgebraNorm_clm_seqL2 : HasUniqueAlgebraNorm (SeqL2 →L[ℂ] SeqL2) := by
  rw [hasUniqueAlgebraNorm_iff, hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm]
  intro p
  obtain ⟨C₁, hC₁, hupper⟩ := algebraNorm_le_const_mul_opNorm p
  let e₀ : SeqL2 := basisVec 0
  have he₀_norm : ‖e₀‖ = 1 := norm_basisVec 0
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := inner_basisVec_self 0
  let Te₀ : SeqL2 →L[ℂ] SeqL2 := rankOne e₀ e₀
  have hTe₀_ne : Te₀ ≠ 0 := by
    intro h0
    have h1 : Te₀ e₀ = 0 := by rw [h0]; rfl
    have h2 : Te₀ e₀ = e₀ := by
      rw [show Te₀ = rankOne e₀ e₀ from rfl, rankOne_apply, he₀_inner, one_smul]
    rw [h2] at h1
    have : ‖e₀‖ = 0 := by rw [h1, norm_zero]
    linarith
  have hpTe₀_pos : 0 < p Te₀ :=
    lt_of_le_of_ne (p.apply_nonneg Te₀) (Ne.symm (mt (p.eq_zero_iff).mp hTe₀_ne))
  let ι := { pair : (SeqL2 →L[ℂ] SeqL2) × SeqL2 // p pair.1 ≤ 1 ∧ ‖pair.2‖ ≤ 1 }
  let g : ι → SeqL2 →L[ℂ] ℂ := fun i ↦ innerSL ℂ (i.1.1 i.1.2)
  have hpt : ∀ y : SeqL2, ∃ C : ℝ, ∀ i : ι, ‖g i y‖ ≤ C := by
    intro y
    refine ⟨p (rankOne e₀ y) * C₁ / p Te₀, fun i ↦ ?_⟩
    have hid : rankOne e₀ y * rankOne (i.1.1 i.1.2) e₀ = ⟪y, i.1.1 i.1.2⟫_ℂ • Te₀ := by
      calc
        rankOne e₀ y * rankOne (i.1.1 i.1.2) e₀
            = rankOne (⟪y, i.1.1 i.1.2⟫_ℂ • e₀) e₀ :=
              rankOne_mul_rankOne e₀ y (i.1.1 i.1.2) e₀
        _ = ⟪y, i.1.1 i.1.2⟫_ℂ • Te₀ := by
              rw [show Te₀ = rankOne e₀ e₀ from rfl]
              ext z
              simp only [rankOne_apply, smul_apply]
              rw [smul_comm]
    have hp_id :
        ‖⟪y, i.1.1 i.1.2⟫_ℂ‖ * p Te₀ ≤ p (rankOne e₀ y) * (p i.1.1 * p (rankOne i.1.2 e₀)) := by
      calc
        ‖⟪y, i.1.1 i.1.2⟫_ℂ‖ * p Te₀ = p (⟪y, i.1.1 i.1.2⟫_ℂ • Te₀) := (p.map_smul_eq_mul _ _).symm
        _ = p (rankOne e₀ y * (i.1.1 * rankOne i.1.2 e₀)) := by rw [mul_rankOne, hid]
        _ ≤ p (rankOne e₀ y) * p (i.1.1 * rankOne i.1.2 e₀) := p.map_mul_le_mul _ _
        _ ≤ p (rankOne e₀ y) * (p i.1.1 * p (rankOne i.1.2 e₀)) :=
              mul_le_mul_of_nonneg_left (p.map_mul_le_mul _ _) (p.apply_nonneg _)
    have hp_rx : p (rankOne i.1.2 e₀) ≤ C₁ := by
      calc
        p (rankOne i.1.2 e₀) ≤ C₁ * ‖rankOne i.1.2 e₀‖ := hupper _
        _ ≤ C₁ * (‖i.1.2‖ * ‖e₀‖) := mul_le_mul_of_nonneg_left (norm_rankOne_le _ _) hC₁.le
        _ ≤ C₁ * (1 * 1) := by
              gcongr
              · exact i.2.2
              · exact he₀_norm.le
        _ = C₁ := by ring
    have hp_mul : p (rankOne e₀ y) * (p i.1.1 * p (rankOne i.1.2 e₀)) ≤ p (rankOne e₀ y) * C₁ := by
      have : p i.1.1 * p (rankOne i.1.2 e₀) ≤ 1 * C₁ :=
        mul_le_mul i.2.1 hp_rx (p.apply_nonneg _) zero_le_one
      linarith [mul_le_mul_of_nonneg_left this (p.apply_nonneg (rankOne e₀ y))]
    have hgi : ‖g i y‖ = ‖⟪y, i.1.1 i.1.2⟫_ℂ‖ := by
      rw [innerSL_apply_apply, ← inner_conj_symm, RCLike.norm_conj]
    rw [hgi, le_div_iff₀ hpTe₀_pos]
    exact hp_id.trans hp_mul
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  let C₂ : ℝ := max C' 1
  have hC₂_pos : 0 < C₂ := by positivity
  have hlower : ∀ B : SeqL2 →L[ℂ] SeqL2, ‖B‖ ≤ C₂ * p B := by
    intro B
    refine ContinuousLinearMap.opNorm_le_bound B (by positivity) fun x ↦ ?_
    by_cases hB : B = 0
    · simp [hB]
    by_cases hx : x = 0
    · simp [hx]
    have hpB_pos : 0 < p B :=
      lt_of_le_of_ne (p.apply_nonneg B) (Ne.symm (mt (p.eq_zero_iff).mp hB))
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let B₁ : SeqL2 →L[ℂ] SeqL2 := ((p B)⁻¹ : ℂ) • B
    let x₁ : SeqL2 := (‖x‖⁻¹ : ℂ) • x
    have hpB₁ : p B₁ ≤ 1 := by
      rw [p.map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpB_pos.le,
        inv_mul_cancel₀ hpB_pos.ne']
    have hnx₁ : ‖x₁‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnx_pos.le,
        inv_mul_cancel₀ hnx_pos.ne']
    have hg_norm : ‖B₁ x₁‖ ≤ C₂ := by
      have h1 : ‖g ⟨(B₁, x₁), hpB₁, hnx₁⟩‖ ≤ C' := hC' ⟨(B₁, x₁), hpB₁, hnx₁⟩
      have h2 : ‖B₁ x₁‖ = ‖g ⟨(B₁, x₁), hpB₁, hnx₁⟩‖ := (innerSL_apply_norm ℂ (B₁ x₁)).symm
      exact h2.trans_le (h1.trans (le_max_left _ _))
    have hscale : B₁ x₁ = (((p B)⁻¹ * ‖x‖⁻¹ : ℝ) : ℂ) • B x := by
      simp only [B₁, x₁, smul_apply, map_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hg_norm
    have hmul := mul_le_mul_of_nonneg_left hg_norm (mul_nonneg hpB_pos.le hnx_pos.le)
    have hcancel : (p B * ‖x‖) * ((p B)⁻¹ * ‖x‖⁻¹ * ‖B x‖) = ‖B x‖ := by
      calc
        (p B * ‖x‖) * ((p B)⁻¹ * ‖x‖⁻¹ * ‖B x‖)
            = (p B * (p B)⁻¹) * (‖x‖ * ‖x‖⁻¹) * ‖B x‖ := by ring
        _ = ‖B x‖ := by
            rw [mul_inv_cancel₀ hpB_pos.ne', mul_inv_cancel₀ hnx_pos.ne', one_mul, one_mul]
    rw [hcancel] at hmul
    exact hmul.trans_eq (by ring)
  exact ⟨C₁, hC₁, C₂, hC₂_pos, fun B ↦ ⟨hupper B, hlower B⟩⟩

end SeqL2

/-- For $\mathcal{A} = \mathcal{B}(\ell^2(\mathbb{N}))$ and $\mathcal{X} = \ell^2(\mathbb{N})$
equipped with left operator evaluation and zero right action, the module product algebra
$\mathcal{A} \times_m \mathcal{X}$ has a unique algebra norm up to equivalence. -/
theorem hasUniqueAlgebraNorm_moduleProd_seqL2 :
    HasUniqueAlgebraNorm (ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) := by
  rw [hasUniqueAlgebraNorm_iff]
  rw [hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm]
  intro Q
  let inlAlg : (SeqL2 →L[ℂ] SeqL2) →ₙₐ[ℂ] ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2 :=
    { toFun := fun T ↦ ⟨T, 0⟩
      map_smul' := fun _ _ ↦ by ext <;> simp
      map_zero' := rfl
      map_add' := fun _ _ ↦ by ext <;> simp
      map_mul' := fun T S ↦ by ext <;> simp }
  let pB : NonUnitalAlgebraNorm (SeqL2 →L[ℂ] SeqL2) :=
    Q.comapOfInjective inlAlg fun _ _ h ↦ congrArg ModuleProd.fst h
  have hpB_equiv : pB.Equiv (NonUnitalAlgebraNorm.ofNorm (SeqL2 →L[ℂ] SeqL2)) :=
    ((hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm (A := SeqL2 →L[ℂ] SeqL2)).mp
      SeqL2.hasUniqueAlgebraNorm_clm_seqL2) pB
  rcases hpB_equiv with ⟨M₁, hM₁, M₂, hM₂, hpB⟩
  let e₀ : SeqL2 := SeqL2.basisVec 0
  have he₀_norm : ‖e₀‖ = 1 := SeqL2.norm_basisVec 0
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := SeqL2.inner_basisVec_self 0
  have hze₀_ne : (⟨0, e₀⟩ : ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) ≠ 0 := by
    intro h0
    have : e₀ = 0 := congrArg ModuleProd.snd h0
    have : ‖e₀‖ = 0 := by rw [this, norm_zero]
    linarith
  have hQe₀_pos : 0 < Q ⟨0, e₀⟩ :=
    lt_of_le_of_ne (Q.apply_nonneg _) (Ne.symm (mt (Q.eq_zero_iff).mp hze₀_ne))
  let Kx : ℝ := M₁ * Q ⟨0, e₀⟩ + 1
  have hKx_pos : 0 < Kx := by positivity
  have hQ_snd_upper : ∀ x : SeqL2, Q ⟨0, x⟩ ≤ Kx * ‖x‖ := by
    intro x
    have hprod : (⟨SeqL2.rankOne x e₀, 0⟩ : ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) * ⟨0, e₀⟩ =
        ⟨0, x⟩ := by
      refine ModuleProd.ext (by simp) ?_
      change SeqL2.rankOne x e₀ e₀ + 0 = x
      rw [add_zero, SeqL2.rankOne_apply, he₀_inner, one_smul]
    calc
      Q ⟨0, x⟩ = Q (⟨SeqL2.rankOne x e₀, 0⟩ * ⟨0, e₀⟩) := by rw [hprod]
      _ ≤ Q ⟨SeqL2.rankOne x e₀, 0⟩ * Q ⟨0, e₀⟩ := Q.map_mul_le_mul _ _
      _ ≤ (M₁ * ‖SeqL2.rankOne x e₀‖) * Q ⟨0, e₀⟩ :=
            mul_le_mul_of_nonneg_right (hpB _).1 (Q.apply_nonneg _)
      _ ≤ (M₁ * (‖x‖ * ‖e₀‖)) * Q ⟨0, e₀⟩ := by
            gcongr
            exact SeqL2.norm_rankOne_le x e₀
      _ = (M₁ * Q ⟨0, e₀⟩) * ‖x‖ := by rw [he₀_norm]; ring
      _ ≤ Kx * ‖x‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  let Kx' : ℝ := M₁ / Q ⟨0, e₀⟩ + 1
  have hKx'_pos : 0 < Kx' := by positivity
  have hQ_snd_lower : ∀ x : SeqL2, ‖x‖ ≤ Kx' * Q ⟨0, x⟩ := by
    intro x
    by_cases hx : x = 0
    · simp only [hx, norm_zero]
      exact mul_nonneg hKx'_pos.le (Q.apply_nonneg _)
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hprod : (⟨SeqL2.rankOne e₀ x, 0⟩ : ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) * ⟨0, x⟩ =
        ((‖x‖ : ℂ) ^ 2) • ⟨0, e₀⟩ := by
      refine ModuleProd.ext (by simp) ?_
      change SeqL2.rankOne e₀ x x + 0 = ((‖x‖ : ℂ) ^ 2) • e₀
      rw [add_zero, SeqL2.rankOne_apply, inner_self_eq_norm_sq_to_K]
      rfl
    have hsq : ‖x‖ ^ 2 * Q ⟨0, e₀⟩ ≤ M₁ * ‖x‖ * Q ⟨0, x⟩ := by
      calc
        ‖x‖ ^ 2 * Q ⟨0, e₀⟩ = Q (((‖x‖ : ℂ) ^ 2) • ⟨0, e₀⟩) := by
          rw [Q.map_smul_eq_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnx_pos.le]
        _ = Q (⟨SeqL2.rankOne e₀ x, 0⟩ * ⟨0, x⟩) := by rw [hprod]
        _ ≤ Q ⟨SeqL2.rankOne e₀ x, 0⟩ * Q ⟨0, x⟩ := Q.map_mul_le_mul _ _
        _ ≤ (M₁ * ‖SeqL2.rankOne e₀ x‖) * Q ⟨0, x⟩ :=
              mul_le_mul_of_nonneg_right (hpB _).1 (Q.apply_nonneg _)
        _ ≤ (M₁ * (‖e₀‖ * ‖x‖)) * Q ⟨0, x⟩ := by
              gcongr
              exact SeqL2.norm_rankOne_le e₀ x
        _ = M₁ * ‖x‖ * Q ⟨0, x⟩ := by rw [he₀_norm]; ring
    have hdiv : ‖x‖ ≤ (M₁ / Q ⟨0, e₀⟩) * Q ⟨0, x⟩ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hQe₀_pos]
      have hsq' : (‖x‖ * Q ⟨0, e₀⟩) * ‖x‖ ≤ (M₁ * Q ⟨0, x⟩) * ‖x‖ := by linarith
      exact le_of_mul_le_mul_right hsq' hnx_pos
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Q.apply_nonneg _))
  let Cup : ℝ := max M₁ Kx
  let Cdn : ℝ := M₂ * Q ⟨1, 0⟩ + Kx' * (1 + Q ⟨1, 0⟩) + 1
  refine ⟨Cup, by positivity, Cdn, by positivity, fun z ↦ ⟨?_, ?_⟩⟩
  · have hz_split : z = ⟨z.fst, 0⟩ + ⟨0, z.snd⟩ := by ext <;> simp
    calc
      Q z = Q (⟨z.fst, 0⟩ + ⟨0, z.snd⟩) := congrArg Q hz_split
      _ ≤ Q ⟨z.fst, 0⟩ + Q ⟨0, z.snd⟩ := map_add_le_add Q _ _
      _ ≤ M₁ * ‖z.fst‖ + Kx * ‖z.snd‖ := add_le_add (hpB z.fst).1 (hQ_snd_upper z.snd)
      _ ≤ Cup * ‖z.fst‖ + Cup * ‖z.snd‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = Cup * ‖z‖ := by simp [ModuleProd.norm_def, mul_add]
  · have hproj_fst : z * (⟨1, 0⟩ : ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) = ⟨z.fst, 0⟩ := by
      refine ModuleProd.ext (by simp) ?_
      change z.fst • (0 : SeqL2) + (0 : SeqL2) = 0
      simp
    have hQ_fst : Q ⟨z.fst, 0⟩ ≤ Q ⟨1, 0⟩ * Q z := by
      rw [← hproj_fst, mul_comm (Q ⟨1, 0⟩)]
      exact Q.map_mul_le_mul z ⟨1, 0⟩
    have hQ_snd : Q ⟨0, z.snd⟩ ≤ (1 + Q ⟨1, 0⟩) * Q z := by
      have hsnd_eq : (⟨0, z.snd⟩ : ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) = z - ⟨z.fst, 0⟩ := by
        ext <;> simp
      rw [hsnd_eq, sub_eq_add_neg]
      calc
        Q (z + -⟨z.fst, 0⟩) ≤ Q z + Q (-⟨z.fst, 0⟩) := map_add_le_add Q _ _
        _ = Q z + Q ⟨z.fst, 0⟩ := by rw [map_neg_eq_map]
        _ ≤ Q z + Q ⟨1, 0⟩ * Q z := add_le_add_right hQ_fst (Q z)
        _ = (1 + Q ⟨1, 0⟩) * Q z := by ring
    calc
      ‖z‖ = ‖z.fst‖ + ‖z.snd‖ := rfl
      _ ≤ M₂ * Q ⟨z.fst, 0⟩ + Kx' * Q ⟨0, z.snd⟩ :=
            add_le_add (hpB z.fst).2 (hQ_snd_lower z.snd)
      _ ≤ M₂ * (Q ⟨1, 0⟩ * Q z) + Kx' * ((1 + Q ⟨1, 0⟩) * Q z) :=
            add_le_add (mul_le_mul_of_nonneg_left hQ_fst hM₂.le)
              (mul_le_mul_of_nonneg_left hQ_snd hKx'_pos.le)
      _ ≤ Cdn * Q z := by
            have : (M₂ * Q ⟨1, 0⟩ + Kx' * (1 + Q ⟨1, 0⟩)) * Q z ≤ Cdn * Q z :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Q.apply_nonneg _)
            linarith

/-- The zero-multiplication Banach algebra `ZeroMulAlgebra SeqL2` admits infinitely many
inequivalent complex algebra norms. -/
theorem infinite_algebraNormClasses_zeroMul_seqL2 :
    (algebraNormClasses (ZeroMulAlgebra SeqL2)).Infinite := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ SeqL2
  have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex ℂ SeqL2) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ SeqL2) := Fintype.ofFinite _
    have : FiniteDimensional ℂ SeqL2 := Module.Finite.of_basis b
    let N : ℕ := Module.finrank ℂ SeqL2 + 1
    have hli : LinearIndependent ℂ (fun i : Fin N ↦ SeqL2.basisVec i.1) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      have h0 : ⟪SeqL2.basisVec i.1, ∑ j : Fin N, c j • SeqL2.basisVec j.1⟫_ℂ = 0 := by
        rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          ⟪SeqL2.basisVec i.1, c j • SeqL2.basisVec j.1⟫_ℂ = if j = i then c i else 0 := by
        intro j _
        rw [inner_smul_right, SeqL2.inner_basisVec_left]
        by_cases hji : j = i
        · subst hji
          simp [SeqL2.basisVec]
        · have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
          simp only [hji, ↓reduceIte, SeqL2.basisVec, lp.coeFn_single, mul_eq_zero]
          exact Or.inr (Pi.single_eq_of_ne hne.symm _)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      simpa using h0
    have hcard := hli.fintype_card_le_finrank
    simp [N] at hcard
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℂ SeqL2 := Infinite.natEmbedding _
  let g : ℕ → ℕ → Module.Basis.ofVectorSpaceIndex ℂ SeqL2 := fun n k ↦ emb (Nat.pairEquiv (n, k))
  have hg_inj : ∀ {n₁ k₁ n₂ k₂ : ℕ}, g n₁ k₁ = g n₂ k₂ → n₁ = n₂ ∧ k₁ = k₂ := by
    intro n₁ k₁ n₂ k₂ h
    have hp := Prod.mk.inj (Nat.pairEquiv.injective (emb.injective h))
    exact ⟨hp.1, hp.2⟩
  let φ : ℕ → (SeqL2 →ₗ[ℂ] ℂ) := fun n ↦
    b.constr ℂ fun i ↦
      if h : ∃ k : ℕ, g n k = i then ((Classical.choose h : ℕ) : ℂ) * ‖b i‖ else 0
  have hφ_same : ∀ n k : ℕ, φ n (b (g n k)) = (k : ℂ) * ‖b (g n k)‖ := by
    intro n k
    simp only [φ, Module.Basis.constr_basis]
    have hex : ∃ k' : ℕ, g n k' = g n k := ⟨k, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hk : Classical.choose hex = k := (hg_inj (Classical.choose_spec hex)).2
    rw [hk]
  have hφ_diff : ∀ {n m : ℕ}, n ≠ m → ∀ k : ℕ, φ n (b (g m k)) = 0 := by
    intro n m hnm k
    simp only [φ, Module.Basis.constr_basis]
    have hnex : ¬ ∃ k' : ℕ, g n k' = g m k := by
      rintro ⟨k', hk'⟩
      exact hnm (hg_inj hk').1
    simp only [hnex, ↓reduceDIte]
  let pNorm : ℕ → NonUnitalAlgebraNorm (ZeroMulAlgebra SeqL2) := fun n ↦
    { toFun := fun z ↦ ‖z.val‖ + ‖φ n z.val‖
      map_zero' := by simp
      add_le' := fun x y ↦ by
        simp only [ZeroMulAlgebra.val_add, map_add]
        linarith [norm_add_le x.val y.val, norm_add_le (φ n x.val) (φ n y.val)]
      neg' := fun x ↦ by simp
      mul_le' := fun x y ↦ by
        simp only [ZeroMulAlgebra.val_mul, norm_zero, map_zero, add_zero]
        exact mul_nonneg (by positivity) (by positivity)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have hn0 : ‖x.val‖ = 0 := by linarith [norm_nonneg x.val, norm_nonneg (φ n x.val)]
        exact ZeroMulAlgebra.ext (norm_eq_zero.mp hn0)
      smul' := fun c x ↦ by
        simp only [ZeroMulAlgebra.val_smul, map_smul, norm_smul, mul_add] }
  have hinj_class : Function.Injective (fun n : ℕ ↦ (pNorm n).toClass) := by
    intro m n hmn
    by_contra hne
    have hequiv : (pNorm m).Equiv (pNorm n) := NonUnitalAlgebraNorm.toClass_eq_iff.mp hmn
    rcases hequiv with ⟨C₁, hC₁, _, _, hbound⟩
    let k : ℕ := ⌈C₁⌉₊ + 1
    let v : SeqL2 := (‖b (g m k)‖⁻¹ : ℂ) • b (g m k)
    have hbi_ne : b (g m k) ≠ 0 := b.ne_zero (g m k)
    have hnb_pos : 0 < ‖b (g m k)‖ := norm_pos_iff.mpr hbi_ne
    have hnv : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnb_pos.le,
        inv_mul_cancel₀ hnb_pos.ne']
    have hφm_v : φ m v = (k : ℂ) := by
      simp only [v, map_smul, hφ_same, smul_eq_mul]
      calc
        (‖b (g m k)‖⁻¹ : ℂ) * ((k : ℂ) * ‖b (g m k)‖)
            = (k : ℂ) * ((‖b (g m k)‖⁻¹ : ℂ) * (‖b (g m k)‖ : ℂ)) := by ring
        _ = (k : ℂ) := by
            have hneC : (‖b (g m k)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb_pos.ne'
            rw [inv_mul_cancel₀ hneC, mul_one]
    have hφn_v : φ n v = 0 := by
      simp [v, map_smul, hφ_diff (Ne.symm hne) k]
    have hpm : pNorm m ⟨v⟩ = 1 + (k : ℝ) := by
      change ‖v‖ + ‖φ m v‖ = 1 + (k : ℝ)
      rw [hnv, hφm_v, norm_natCast]
    have hpn : pNorm n ⟨v⟩ = 1 := by
      change ‖v‖ + ‖φ n v‖ = 1
      rw [hnv, hφn_v, norm_zero, add_zero]
    have hle := (hbound ⟨v⟩).1
    rw [hpm, hpn, mul_one] at hle
    have hk_gt : C₁ < (k : ℝ) := by
      have hceil : C₁ ≤ (⌈C₁⌉₊ : ℝ) := Nat.le_ceil C₁
      have hk_eq : (k : ℝ) = (⌈C₁⌉₊ : ℝ) + 1 := by simp [k]
      linarith
    linarith
  exact Set.infinite_of_injective_forall_mem hinj_class fun n ↦ mem_algebraNormClasses _

/-- For $\mathcal{A} = \mathcal{B}(\ell^2(\mathbb{N}))$ and $\mathcal{X} = \ell^2(\mathbb{N})$
with left operator evaluation and zero right action, $\mathcal{A} \times_m \mathcal{X}$ has a
unique algebra norm while `ZeroMulAlgebra SeqL2` does not. -/
theorem not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd :
    HasUniqueAlgebraNorm (ModuleProd (SeqL2 →L[ℂ] SeqL2) SeqL2) ∧
      ¬ HasUniqueAlgebraNorm (ZeroMulAlgebra SeqL2) := by
  refine ⟨hasUniqueAlgebraNorm_moduleProd_seqL2, fun huniq ↦ ?_⟩
  rcases huniq with ⟨c, hc⟩
  have hfin : (algebraNormClasses (ZeroMulAlgebra SeqL2)).Finite := by
    rw [hc]
    exact Set.finite_singleton c
  exact infinite_algebraNormClasses_zeroMul_seqL2 hfin

/-- The zero-multiplication Banach algebra `ZeroMulAlgebra (lp (fun _ : ℕ => ℂ) 2)` does not
admit a unique complex algebra norm. -/
theorem not_hasUniqueAlgebraNorm_zeroMul_lp2 :
    ¬ HasUniqueAlgebraNorm (ZeroMulAlgebra (lp (fun _ : ℕ => ℂ) 2)) := by
  let e : ZeroMulAlgebra SeqL2 ≃ₙₐ[ℂ] ZeroMulAlgebra (lp (fun _ : ℕ => ℂ) 2) :=
    { toFun := fun x ↦ ⟨SeqL2.toLp x.val⟩
      invFun := fun y ↦ ⟨SeqL2.toLp.symm y.val⟩
      left_inv := fun x ↦ ZeroMulAlgebra.ext (SeqL2.toLp.left_inv x.val)
      right_inv := fun y ↦ ZeroMulAlgebra.ext (SeqL2.toLp.right_inv y.val)
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun x y ↦ ZeroMulAlgebra.ext (SeqL2.toLp.map_add x.val y.val)
      map_smul' := fun c x ↦ ZeroMulAlgebra.ext (SeqL2.toLp.map_smul c x.val) }
  rw [hasUniqueAlgebraNorm_iff]
  intro h
  exact not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd.2
    ((exists_algebraNormClasses_eq_singleton_congr e).mpr h)

/-- Literal refutation of the necessity direction of Theorem 2.15 (`Article_JGP_.tex`,
lines 163–169, `arXiv:2301.03948v1`): it is false that for every complex Banach algebra `A`
and complex Banach `A`-bimodule `X`, uniqueness of algebra norm on `ModuleProd A X` implies
uniqueness of algebra norm on `ZeroMulAlgebra X`. -/
theorem not_theorem_2_15_necessity :
    ¬ ∀ (A X : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
        [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
        [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
        [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]
        [IsScalarTower ℂ A X] [SMulCommClass ℂ Aᵐᵒᵖ X]
        [SMulCommClass ℂ A X] [IsScalarTower ℂ Aᵐᵒᵖ X]
        [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X],
        HasUniqueAlgebraNorm (ModuleProd A X) →
          HasUniqueAlgebraNorm A ∧ HasUniqueAlgebraNorm (ZeroMulAlgebra X) := by
  intro h
  exact not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd.2
    (h (SeqL2 →L[ℂ] SeqL2) SeqL2 not_hasUniqueAlgebraNorm_zeroMul_lp2_of_moduleProd.1).2

end Papers.arxiv_2301_03948
