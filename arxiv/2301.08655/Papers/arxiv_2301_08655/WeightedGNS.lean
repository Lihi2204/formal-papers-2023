module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Papers.arxiv_2301_08655.DerivationImplementation
public import Papers.arxiv_2301_08655.QuantumAnnulus
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weighted Sequence Spaces, Invariant States, and GNS Hilbert Spaces

Formalizes Sec. 3.3–3.4 of *Implementations of Derivations on the Quantum Annulus*
(`arXiv:2301.08655`): `IsSummablePosWeight`, `IsNormalizedWeight`, `WeightedSeqSpace` (`ℓ²_w(ℤ)`),
`weightedSeqToL2Z`, `hilbertBasisWeightedSeq`, `c00WeightedSubmodule`, `WeightedFourierSpace`,
`tauWeight` (`τ_w`), `faithful_tauWeight`, `tauWeight_conj_rotDiag`, `annulusToWeightedFourier`,
`gnsEquivWeightedFourier`, `leftMulRep` (`π_w`), and `rotUnitary` (`V_θ^w`), corresponding to
`Implem_Der_Annulus.tex` (lines 260–295, 343–345).
-/

public section

open Complex ContinuousLinearMap Filter Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2301_08655

-- ### Weights
/-- Summable strictly positive weight `w : ℤ → ℝ`. -/
def IsSummablePosWeight (w : ℤ → ℝ) : Prop := (∀ l : ℤ, 0 < w l) ∧ Summable w
/-- Definitional characterization of `IsSummablePosWeight`. -/
theorem isSummablePosWeight_def (w : ℤ → ℝ) :
    IsSummablePosWeight w ↔ (∀ l : ℤ, 0 < w l) ∧ Summable w := by rfl
/-- Strict positivity at each index for a `IsSummablePosWeight`. -/
theorem IsSummablePosWeight.pos {w : ℤ → ℝ} (hw : IsSummablePosWeight w) (l : ℤ) : 0 < w l :=
  hw.1 l
/-- Summability of a `IsSummablePosWeight`. -/
theorem IsSummablePosWeight.summable {w : ℤ → ℝ} (hw : IsSummablePosWeight w) : Summable w :=
  hw.2
/-- Normalized summable strictly positive weight (`∑' l, w l = 1`). -/
def IsNormalizedWeight (w : ℤ → ℝ) : Prop := IsSummablePosWeight w ∧ ∑' l : ℤ, w l = 1
/-- Definitional characterization of `IsNormalizedWeight`. -/
theorem isNormalizedWeight_def (w : ℤ → ℝ) :
    IsNormalizedWeight w ↔ IsSummablePosWeight w ∧ ∑' l : ℤ, w l = 1 := by rfl
/-- A normalized weight is a summable positive weight. -/
theorem IsNormalizedWeight.isSummablePosWeight {w : ℤ → ℝ} (hw : IsNormalizedWeight w) :
    IsSummablePosWeight w := hw.1
/-- Total mass of a normalized weight is `1`. -/
theorem IsNormalizedWeight.tsum_eq_one {w : ℤ → ℝ} (hw : IsNormalizedWeight w) :
    ∑' l : ℤ, w l = 1 := hw.2

-- ### Weighted Sequence Space
/-- Weighted Hilbert sequence space `ℓ²_w(ℤ)` wrapping `SequenceSpace.WeightedLp 2`. -/
structure WeightedSeqSpace (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) : Type where
  /-- Underlying element of `SequenceSpace.WeightedLp 2` with weight `√(w l)`. -/
  toWeightedLp :
    SequenceSpace.WeightedLp 2 (fun l ↦ √(w l)) (fun l ↦ Real.sqrt_pos.mpr (hw l)) ℂ

namespace WeightedSeqSpace

variable {w : ℤ → ℝ} {hw : ∀ l : ℤ, 0 < w l}

/-- Function-like coercion viewing `f : WeightedSeqSpace w hw` as `ℤ → ℂ`. -/
noncomputable instance instFunLike : FunLike (WeightedSeqSpace w hw) ℤ ℂ where
  coe f l := f.toWeightedLp l
  coe_injective f g h := by
    cases f; cases g; exact congrArg mk (SequenceSpace.WeightedLp.ext (congrFun h))
/-- Coordinatewise extensionality for `WeightedSeqSpace w hw`. -/
@[ext] theorem ext {f g : WeightedSeqSpace w hw} (h : ∀ l : ℤ, f l = g l) : f = g :=
  DFunLike.ext f g h
/-- Coordinate evaluation of `f.toWeightedLp` agrees with `f`. -/
@[simp] theorem toWeightedLp_apply (f : WeightedSeqSpace w hw) (l : ℤ) :
    f.toWeightedLp l = f l := by rfl
private theorem hasSum_weighted_norm_sq_raw (f : WeightedSeqSpace w hw) :
    HasSum (fun l : ℤ ↦ w l * ‖f l‖ ^ 2) (‖f.toWeightedLp‖ ^ 2) := by
  convert SequenceSpace.WeightedLp.hasSum_mul_norm_rpow (by norm_num) f.toWeightedLp using 1
  · ext l; rw [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, Real.sq_sqrt (hw l).le]; rfl
  · simp [ENNReal.toReal_ofNat]
private theorem summable_weighted_inner (f g : WeightedSeqSpace w hw) :
    Summable fun l : ℤ ↦ (w l : ℂ) * Star.star (f l) * g l := by
  refine (((hasSum_weighted_norm_sq_raw f).summable.add
    (hasSum_weighted_norm_sq_raw g).summable).div_const 2).of_norm_bounded fun l ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw l).le, norm_star]
  linarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖f l‖ ‖g l‖) (hw l).le]
/-- Diamond-free `NormedAddCommGroup` on `WeightedSeqSpace w hw` from `WeightedLp`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSeqSpace w hw) :=
  { zero := ⟨0⟩, neg := fun f ↦ ⟨-f.toWeightedLp⟩,
    add := fun f g ↦ ⟨f.toWeightedLp + g.toWeightedLp⟩,
    sub := fun f g ↦ ⟨f.toWeightedLp - g.toWeightedLp⟩,
    nsmul := fun n f ↦ ⟨n • f.toWeightedLp⟩, zsmul := fun n f ↦ ⟨n • f.toWeightedLp⟩,
    norm := fun f ↦ ‖f.toWeightedLp‖, dist := fun f g ↦ dist f.toWeightedLp g.toWeightedLp,
    edist := fun f g ↦ edist f.toWeightedLp g.toWeightedLp,
    add_assoc := fun _ _ _ ↦ congrArg mk (add_assoc _ _ _), dist_self := fun _ ↦ dist_self _,
    zero_add := fun _ ↦ congrArg mk (zero_add _), add_zero := fun _ ↦ congrArg mk (add_zero _),
    nsmul_zero := fun _ ↦ congrArg mk (zero_nsmul _), edist_dist := fun _ _ ↦ edist_dist _ _,
    nsmul_succ := fun n _ ↦ congrArg mk (succ_nsmul _ n),
    zsmul_zero' := fun _ ↦ congrArg mk (zero_zsmul _), dist_comm := fun _ _ ↦ dist_comm _ _,
    zsmul_succ' := fun n f ↦ congrArg mk (by
      change (((n + 1 : ℕ) : ℤ) • f.toWeightedLp) = (n : ℤ) • f.toWeightedLp + f.toWeightedLp
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]),
    zsmul_neg' := fun n f ↦ congrArg mk (by
      change (Int.negSucc n • f.toWeightedLp) = -((n.succ : ℤ) • f.toWeightedLp)
      rw [negSucc_zsmul, natCast_zsmul]),
    neg_add_cancel := fun _ ↦ congrArg mk (neg_add_cancel _),
    add_comm := fun _ _ ↦ congrArg mk (add_comm _ _),
    sub_eq_add_neg := fun _ _ ↦ congrArg mk (sub_eq_add_neg _ _),
    dist_triangle := fun _ _ _ ↦ dist_triangle _ _ _,
    eq_of_dist_eq_zero := fun h ↦ congrArg mk (eq_of_dist_eq_zero h),
    dist_eq := fun f g ↦ dist_eq_norm_neg_add f.toWeightedLp g.toWeightedLp }
/-- Diamond-free `InnerProductSpace ℂ` structure on `WeightedSeqSpace w hw`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (WeightedSeqSpace w hw) :=
  { smul := fun c f ↦ ⟨c • f.toWeightedLp⟩, one_smul := fun _ ↦ congrArg mk (one_smul _ _),
    mul_smul := fun _ _ _ ↦ congrArg mk (mul_smul _ _ _),
    smul_zero := fun _ ↦ congrArg mk (smul_zero _),
    zero_smul := fun _ ↦ congrArg mk (zero_smul _ _),
    smul_add := fun _ _ _ ↦ congrArg mk (smul_add _ _ _),
    add_smul := fun _ _ _ ↦ congrArg mk (add_smul _ _ _),
    norm_smul_le := fun c f ↦ norm_smul_le c f.toWeightedLp,
    inner := fun f g ↦ ∑' l : ℤ, (w l : ℂ) * Star.star (f l) * g l,
    norm_sq_eq_re_inner := fun f ↦ by
      change ‖f.toWeightedLp‖ ^ 2 = (∑' l : ℤ, (w l : ℂ) * Star.star (f l) * f l).re
      simp_rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re, (hasSum_weighted_norm_sq_raw f).tsum_eq],
    conj_inner_symm := fun f g ↦ by
      rw [Complex.conj_tsum]; exact tsum_congr fun l ↦ by simp; ring,
    add_left := fun f₁ f₂ g ↦ by
      change ∑' l : ℤ, (w l : ℂ) * Star.star (f₁ l + f₂ l) * g l = _
      simp_rw [star_add, mul_add, add_mul]
      exact (summable_weighted_inner f₁ g).tsum_add (summable_weighted_inner f₂ g),
    smul_left := fun f g c ↦ by
      change ∑' l : ℤ, (w l : ℂ) * Star.star (c * f l) * g l = _
      have ht (l : ℤ) : (w l : ℂ) * Star.star (c * f l) * g l =
          starRingEnd ℂ c * ((w l : ℂ) * Star.star (f l) * g l) := by
        simp only [Complex.star_def, map_mul]; ring
      simp_rw [ht, tsum_mul_left] }
/-- Completeness of `WeightedSeqSpace w hw`. -/
noncomputable instance instCompleteSpace : CompleteSpace (WeightedSeqSpace w hw) :=
  ({ toFun := toWeightedLp, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl } :
    WeightedSeqSpace w hw ≃ᵢ _).completeSpace_iff.mpr inferInstance
/-- Coordinate evaluation of `0 : WeightedSeqSpace w hw`. -/
@[simp] theorem zero_apply (l : ℤ) : (0 : WeightedSeqSpace w hw) l = 0 := by rfl
/-- Coordinate evaluation of `f + g` in `WeightedSeqSpace w hw`. -/
@[simp] theorem add_apply (f g : WeightedSeqSpace w hw) (l : ℤ) : (f + g) l = f l + g l := by rfl
/-- Coordinate evaluation of `-f` in `WeightedSeqSpace w hw`. -/
@[simp] theorem neg_apply (f : WeightedSeqSpace w hw) (l : ℤ) : (-f) l = -f l := by rfl
/-- Coordinate evaluation of `f - g` in `WeightedSeqSpace w hw`. -/
@[simp] theorem sub_apply (f g : WeightedSeqSpace w hw) (l : ℤ) : (f - g) l = f l - g l := by rfl
/-- Coordinate evaluation of `c • f` in `WeightedSeqSpace w hw`. -/
@[simp] theorem smul_apply (c : ℂ) (f : WeightedSeqSpace w hw) (l : ℤ) :
    (c • f) l = c * f l := by rfl
/-- Coordinate evaluation of a finite sum in `WeightedSeqSpace w hw`. -/
@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → WeightedSeqSpace w hw) (l : ℤ) :
    (∑ k ∈ s, F k) l = ∑ k ∈ s, F k l := by
  let φ : WeightedSeqSpace w hw →+ (ℤ → ℂ) := ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
  change φ (∑ k ∈ s, F k) l = _; rw [map_sum, Finset.sum_apply]; rfl
/-- Norm on `WeightedSeqSpace w hw` equals the underlying `WeightedLp` norm. -/
theorem norm_eq_weightedLp (f : WeightedSeqSpace w hw) : ‖f‖ = ‖f.toWeightedLp‖ := by rfl
/-- Each weighted coordinate norm `√(w l) * ‖f l‖` is bounded by `‖f‖`. -/
theorem norm_mul_apply_le_norm (f : WeightedSeqSpace w hw) (l : ℤ) : √(w l) * ‖f l‖ ≤ ‖f‖ :=
  SequenceSpace.WeightedLp.norm_mul_apply_le_norm (by norm_num) f.toWeightedLp l
/-- `HasSum` inner product identity in `WeightedSeqSpace w hw`. -/
theorem hasSum_inner (f g : WeightedSeqSpace w hw) :
    HasSum (fun l : ℤ ↦ (w l : ℂ) * Star.star (f l) * g l) ⟪f, g⟫_ℂ :=
  (summable_weighted_inner f g).hasSum
/-- Inner product in `WeightedSeqSpace w hw` as an infinite sum. -/
theorem inner_eq_tsum (f g : WeightedSeqSpace w hw) :
    ⟪f, g⟫_ℂ = ∑' l : ℤ, (w l : ℂ) * Star.star (f l) * g l := by rfl
/-- `HasSum` Parseval norm-squared identity in `WeightedSeqSpace w hw`. -/
theorem hasSum_norm_sq (f : WeightedSeqSpace w hw) :
    HasSum (fun l : ℤ ↦ w l * ‖f l‖ ^ 2) (‖f‖ ^ 2) := hasSum_weighted_norm_sq_raw f
/-- Parseval norm-squared identity in `WeightedSeqSpace w hw`. -/
theorem norm_sq_eq_tsum (f : WeightedSeqSpace w hw) :
    ‖f‖ ^ 2 = ∑' l : ℤ, w l * ‖f l‖ ^ 2 := (hasSum_norm_sq f).tsum_eq.symm
/-- Construct an element of `WeightedSeqSpace w hw` from `Memℓp (fun l ↦ √(w l) * ‖f l‖) 2`. -/
noncomputable def ofMemℓp (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (f : ℤ → ℂ)
    (hf : Memℓp (fun l : ℤ ↦ √(w l) * ‖f l‖) 2) : WeightedSeqSpace w hw :=
  ⟨SequenceSpace.WeightedLp.ofMemℓp f hf⟩
/-- Coordinate evaluation of `WeightedSeqSpace.ofMemℓp`. -/
@[simp] theorem ofMemℓp_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (f : ℤ → ℂ)
    (hf : Memℓp (fun l : ℤ ↦ √(w l) * ‖f l‖) 2) (l : ℤ) : ofMemℓp w hw f hf l = f l := by rfl
/-- Construct an element of `WeightedSeqSpace w hw` from summability of `w l * ‖f l‖ ^ 2`. -/
noncomputable def ofSummable (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (f : ℤ → ℂ)
    (hf : Summable fun l : ℤ ↦ w l * ‖f l‖ ^ 2) : WeightedSeqSpace w hw :=
  ⟨SequenceSpace.WeightedLp.ofSummableRpow f (by norm_num) (by
    convert hf using 1; ext l
    rw [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, Real.sq_sqrt (hw l).le])⟩
/-- Coordinate evaluation of `WeightedSeqSpace.ofSummable`. -/
@[simp] theorem ofSummable_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (f : ℤ → ℂ)
    (hf : Summable fun l : ℤ ↦ w l * ‖f l‖ ^ 2) (l : ℤ) : ofSummable w hw f hf l = f l := by rfl
/-- Point-mass sequence supported at `l : ℤ` with value `c : ℂ` in `WeightedSeqSpace w hw`. -/
noncomputable def single (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) (c : ℂ) :
    WeightedSeqSpace w hw := ⟨SequenceSpace.WeightedLp.single 2 l c⟩
/-- Coordinate evaluation of `WeightedSeqSpace.single`. -/
@[simp] theorem single_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) (c : ℂ) (k : ℤ) :
    single w hw l c k = if k = l then c else 0 := by
  change (SequenceSpace.WeightedLp.single (w := fun l ↦ √(w l))
    (hw := fun l ↦ Real.sqrt_pos.mpr (hw l)) 2 l c) k = _
  rw [SequenceSpace.WeightedLp.single_apply, Pi.single_apply]
/-- Norm of `WeightedSeqSpace.single w hw l c` equals `√(w l) * ‖c‖`. -/
@[simp] theorem norm_single (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) (c : ℂ) :
    ‖single w hw l c‖ = √(w l) * ‖c‖ :=
  norm_eq_weightedLp (single w hw l c) ▸ SequenceSpace.WeightedLp.norm_single (by norm_num) l c

end WeightedSeqSpace

private theorem memℓp_sqrt_mul {w : ℤ → ℝ} {hw : ∀ l : ℤ, 0 < w l} (f : WeightedSeqSpace w hw) :
    Memℓp (fun l : ℤ ↦ (√(w l) : ℂ) * f l) 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
    convert (WeightedSeqSpace.hasSum_norm_sq f).summable using 1; ext l
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw l).le])
/-- Canonical linear isometric equivalence `ℓ²_w(ℤ) ≃ₗᵢ[ℂ] ℓ²(ℤ)` (`f l ↦ √(w l) * f l`). -/
noncomputable def weightedSeqToL2Z (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    WeightedSeqSpace w hw ≃ₗᵢ[ℂ] L2Z where
  toFun f := ⟨fun l ↦ (√(w l) : ℂ) * f l, memℓp_sqrt_mul f⟩
  invFun ψ := WeightedSeqSpace.ofMemℓp w hw (fun l ↦ ((√(w l) : ℝ)⁻¹ : ℂ) * ψ l)
    ((lp.memℓp ψ).mono' fun l ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw l)).ne', one_mul])
  left_inv f := WeightedSeqSpace.ext fun l ↦
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw l)).ne') (f l)
  right_inv ψ := lp.ext (funext fun l ↦
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw l)).ne') (ψ l))
  map_add' f g := lp.ext (funext fun l ↦ by
    change (√(w l) : ℂ) * (f + g) l = ((⟨_, memℓp_sqrt_mul f⟩ : L2Z) + ⟨_, memℓp_sqrt_mul g⟩) l
    rw [WeightedSeqSpace.add_apply, mul_add, lp.coeFn_add]; rfl)
  map_smul' c f := lp.ext (funext fun l ↦ by
    change (√(w l) : ℂ) * (c • f) l = _; simp [mul_left_comm, lp.coeFn_smul, RingHom.id_apply])
  norm_map' f := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <|
    HasSum.unique (by
      convert lp.hasSum_norm (p := 2) (by norm_num) (⟨_, memℓp_sqrt_mul f⟩ : L2Z) using 1
      · ext l; rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw l).le]
      · simp [ENNReal.toReal_ofNat]) (WeightedSeqSpace.hasSum_norm_sq f)
/-- Coordinate evaluation of `weightedSeqToL2Z`. -/
@[simp] theorem weightedSeqToL2Z_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedSeqSpace w hw) (l : ℤ) : weightedSeqToL2Z w hw f l = (√(w l) : ℂ) * f l := by rfl
/-- Coordinate evaluation of `(weightedSeqToL2Z w hw).symm`. -/
@[simp] theorem weightedSeqToL2Z_symm_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (ψ : L2Z)
    (l : ℤ) : (weightedSeqToL2Z w hw).symm ψ l = ((√(w l) : ℝ)⁻¹ : ℂ) * ψ l := by rfl
/-- Normalized orthonormal basis vector `E_l^w = (√(w l))⁻¹ • single w hw l 1` in `ℓ²_w(ℤ)`. -/
noncomputable def basisEW (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) : WeightedSeqSpace w hw :=
  ((√(w l) : ℝ)⁻¹ : ℂ) • WeightedSeqSpace.single w hw l 1
/-- Coordinate evaluation of `basisEW w hw l`. -/
@[simp] theorem basisEW_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l k : ℤ) :
    basisEW w hw l k = if k = l then ((√(w l) : ℝ)⁻¹ : ℂ) else 0 := by
  rw [basisEW, WeightedSeqSpace.smul_apply, WeightedSeqSpace.single_apply]; split_ifs <;> simp
/-- `weightedSeqToL2Z` maps `basisEW w hw l` to `basisE l`. -/
@[simp] theorem weightedSeqToL2Z_basisEW (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    weightedSeqToL2Z w hw (basisEW w hw l) = basisE l := by
  ext k; rw [weightedSeqToL2Z_apply, basisEW_apply, basisE_apply]
  by_cases h : k = l <;> simp [h, Ne.symm, (Real.sqrt_pos.mpr (hw l)).ne']
/-- `basisEW w hw l` has unit norm in `ℓ²_w(ℤ)`. -/
@[simp] theorem norm_basisEW (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    ‖basisEW w hw l‖ = 1 := by
  rw [← (weightedSeqToL2Z w hw).norm_map, weightedSeqToL2Z_basisEW, norm_basisE]
/-- `(weightedSeqToL2Z w hw).symm` maps `basisE l` to `basisEW w hw l`. -/
@[simp] theorem weightedSeqToL2Z_symm_basisE (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    (weightedSeqToL2Z w hw).symm (basisE l) = basisEW w hw l :=
  (weightedSeqToL2Z w hw).injective (by simp)
/-- Canonical orthonormal Hilbert basis `{E_l^w}_{l ∈ ℤ}` on `ℓ²_w(ℤ)`. -/
noncomputable def hilbertBasisWeightedSeq (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    HilbertBasis ℤ ℂ (WeightedSeqSpace w hw) :=
  HilbertBasis.ofRepr ((weightedSeqToL2Z w hw).trans hilbertBasisL2Z.repr)
/-- Evaluation of `hilbertBasisWeightedSeq` at index `l` equals `basisEW w hw l`. -/
@[simp] theorem hilbertBasisWeightedSeq_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    hilbertBasisWeightedSeq w hw l = basisEW w hw l := by
  rw [← (hilbertBasisWeightedSeq w hw).repr_symm_single l]; change (weightedSeqToL2Z w hw).symm
    (hilbertBasisL2Z.repr.symm (lp.single 2 l 1)) = _
  rw [hilbertBasisL2Z.repr_symm_single, hilbertBasisL2Z_apply, weightedSeqToL2Z_symm_basisE]
/-- Dense submodule `c₀₀(ℤ) ⊆ ℓ²_w(ℤ)` of finitely supported sequences. -/
noncomputable def c00WeightedSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    Submodule ℂ (WeightedSeqSpace w hw) where
  carrier := {f : WeightedSeqSpace w hw | IsEventuallyZero (fun l : ℤ ↦ f l)}
  zero_mem' := (isEventuallyZero_def _).mpr ⟨0, fun _ _ ↦ rfl⟩
  add_mem' hx hy := by simpa only [Set.mem_ofPred_eq, WeightedSeqSpace.add_apply] using hx.add hy
  smul_mem' c {x} hx := by
    simpa only [Set.mem_ofPred_eq, WeightedSeqSpace.smul_apply] using hx.smul c
/-- Membership characterization for `c00WeightedSubmodule`. -/
@[simp] theorem mem_c00WeightedSubmodule_iff (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedSeqSpace w hw) :
    f ∈ c00WeightedSubmodule w hw ↔ IsEventuallyZero (fun l : ℤ ↦ f l) := by rfl
/-- Every `single w hw l c` lies in `c00WeightedSubmodule w hw`. -/
theorem single_mem_c00WeightedSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) (c : ℂ) :
    WeightedSeqSpace.single w hw l c ∈ c00WeightedSubmodule w hw :=
  (isEventuallyZero_def _).mpr ⟨l.natAbs + 1, fun k hk ↦ by
    simp [show k ≠ l by rcases le_total 0 k with h | h <;>
      [rw [abs_of_nonneg h] at hk; rw [abs_of_nonpos h] at hk] <;> omega]⟩
/-- Every `basisEW w hw l` lies in `c00WeightedSubmodule w hw`. -/
theorem basisEW_mem_c00WeightedSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    basisEW w hw l ∈ c00WeightedSubmodule w hw :=
  (c00WeightedSubmodule w hw).smul_mem _ (single_mem_c00WeightedSubmodule w hw l 1)
/-- `c₀₀(ℤ)` is dense in `ℓ²_w(ℤ)`. -/
theorem dense_c00WeightedSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    Dense (c00WeightedSubmodule w hw : Set (WeightedSeqSpace w hw)) :=
  (show (c00WeightedSubmodule w hw : Set (WeightedSeqSpace w hw)) =
      (weightedSeqToL2Z w hw).symm '' (c00Submodule : Set L2Z) by
    ext f; simp only [SetLike.mem_coe, mem_c00WeightedSubmodule_iff, Set.mem_image,
      mem_c00Submodule_iff, isEventuallyZero_def]
    exact ⟨fun ⟨n, h⟩ ↦ ⟨weightedSeqToL2Z w hw f, ⟨n, fun l hl ↦ by simp [h l hl]⟩, by simp⟩,
      fun ⟨ψ, ⟨n, h⟩, hp⟩ ↦ ⟨n, fun l hl ↦ by simp [← hp, h l hl]⟩⟩) ▸
    (weightedSeqToL2Z w hw).symm.toHomeomorph.surjective.denseRange.dense_image
      (weightedSeqToL2Z w hw).symm.continuous dense_c00Submodule

-- ### Weighted Fourier Space
/-- Weighted Fourier Hilbert space `H_w = ℓ²(ℤ; ℓ²_w(ℤ))` (`\label{f_expansion}`, L275–277). -/
abbrev WeightedFourierSpace (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) : Type :=
  lp (fun _ : ℤ ↦ WeightedSeqSpace w hw) 2
/-- Inner product on `WeightedFourierSpace w hw` as an infinite sum over Fourier modes. -/
theorem weightedFourier_inner_eq_tsum {w : ℤ → ℝ} {hw : ∀ l : ℤ, 0 < w l}
    (f g : WeightedFourierSpace w hw) : ⟪f, g⟫_ℂ = ∑' n : ℤ, ⟪f n, g n⟫_ℂ := lp.inner_eq_tsum f g
/-- `HasSum` norm-squared identity on `WeightedFourierSpace w hw`. -/
theorem weightedFourier_hasSum_norm_sq {w : ℤ → ℝ} {hw : ∀ l : ℤ, 0 < w l}
    (f : WeightedFourierSpace w hw) : HasSum (fun n : ℤ ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) f
/-- Parseval norm-squared identity on `WeightedFourierSpace w hw`. -/
theorem weightedFourier_norm_sq_eq_tsum {w : ℤ → ℝ} {hw : ∀ l : ℤ, 0 < w l}
    (f : WeightedFourierSpace w hw) : ‖f‖ ^ 2 = ∑' n : ℤ, ‖f n‖ ^ 2 :=
  (weightedFourier_hasSum_norm_sq f).tsum_eq.symm
/-- Single Fourier mode `V^n h(L)` in `WeightedFourierSpace w hw`. -/
noncomputable def weightedModeSingle (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n : ℤ)
    (h : WeightedSeqSpace w hw) : WeightedFourierSpace w hw := lp.single 2 n h
/-- Mode evaluation of `weightedModeSingle`. -/
@[simp] theorem weightedModeSingle_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n m : ℤ)
    (h : WeightedSeqSpace w hw) : weightedModeSingle w hw n h m = if m = n then h else 0 := by
  rw [weightedModeSingle, lp.single_apply, Pi.single_apply]
/-- Norm of `weightedModeSingle w hw n h` equals `‖h‖`. -/
@[simp] theorem norm_weightedModeSingle (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n : ℤ)
    (h : WeightedSeqSpace w hw) : ‖weightedModeSingle w hw n h‖ = ‖h‖ :=
  lp.norm_single (E := fun _ ↦ WeightedSeqSpace w hw) (by norm_num) n h
/-- Inner product with `weightedModeSingle` on the left. -/
@[simp] theorem inner_weightedModeSingle_left (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n : ℤ)
    (h : WeightedSeqSpace w hw) (f : WeightedFourierSpace w hw) :
    ⟪weightedModeSingle w hw n h, f⟫_ℂ = ⟪h, f n⟫_ℂ :=
  lp.inner_single_left (G := fun _ ↦ WeightedSeqSpace w hw) n h f
/-- Inner product with `weightedModeSingle` on the right. -/
@[simp] theorem inner_weightedModeSingle_right (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n : ℤ)
    (h : WeightedSeqSpace w hw) (f : WeightedFourierSpace w hw) :
    ⟪f, weightedModeSingle w hw n h⟫_ℂ = ⟪f n, h⟫_ℂ :=
  lp.inner_single_right (G := fun _ ↦ WeightedSeqSpace w hw) n h f
/-- Subspace of finite Laurent series in `WeightedFourierSpace w hw` with `c₀₀⁺⁺(ℤ)` entries. -/
noncomputable def weightedLaurentSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    Submodule ℂ (WeightedFourierSpace w hw) where
  carrier := {f : WeightedFourierSpace w hw | (∃ s : Finset ℤ, ∀ n : ℤ, n ∉ s → f n = 0) ∧
    ∀ n : ℤ, IsEventuallyConst (fun l : ℤ ↦ f n l)}
  zero_mem' := ⟨⟨∅, fun _ _ ↦ rfl⟩, fun _ ↦ isEventuallyConst_const 0⟩
  add_mem' {f g} hf hg := by
    classical
    obtain ⟨⟨sf, hsf⟩, hcf⟩ := hf; obtain ⟨⟨sg, hsg⟩, hcg⟩ := hg
    exact ⟨⟨sf ∪ sg, fun n hn ↦ by simp [hsf n (hn <| Finset.mem_union_left sg ·),
      hsg n (hn <| Finset.mem_union_right sf ·)]⟩, fun n ↦ by
      simpa only [lp.coeFn_add, Pi.add_apply, WeightedSeqSpace.add_apply] using (hcf n).add (hcg n)⟩
  smul_mem' c {f} hf := ⟨⟨hf.1.choose, fun n hn ↦ by simp [hf.1.choose_spec n hn]⟩, fun n ↦ by
    simpa only [lp.coeFn_smul, Pi.smul_apply, WeightedSeqSpace.smul_apply] using (hf.2 n).smul c⟩
/-- Membership characterization for `weightedLaurentSubmodule`. -/
@[simp] theorem mem_weightedLaurentSubmodule_iff (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedFourierSpace w hw) :
    f ∈ weightedLaurentSubmodule w hw ↔ (∃ s : Finset ℤ, ∀ n : ℤ, n ∉ s → f n = 0) ∧
      ∀ n : ℤ, IsEventuallyConst (fun l : ℤ ↦ f n l) := by rfl
private theorem exists_finSum_c00_dist_lt (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l)
    (f : WeightedFourierSpace w hw) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (g : ℤ → WeightedSeqSpace w hw), (∀ n : ℤ, g n ∈ c00WeightedSubmodule w hw) ∧
      dist (∑ n ∈ s, weightedModeSingle w hw n (g n)) f < ε := by
  classical
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp (lp.hasSum_single ENNReal.ofNat_ne_top f))
    (ε / 2) (half_pos hε)).exists
  choose g hgd hgm using fun n : ℤ ↦ Metric.dense_iff.mp
    (dense_c00WeightedSubmodule w hw) (f n) (ε / (2 * ((s.card : ℝ) + 1))) (by positivity)
  refine ⟨s, g, hgm, (dist_triangle _ (∑ n ∈ s, lp.single 2 n (f n)) f).trans_lt
    (add_halves ε ▸ add_lt_add ?_ hs)⟩
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum
    (g := fun _ ↦ ε / (2 * ((s.card : ℝ) + 1))) fun n _ ↦ ?_).trans_lt ?_)
  · rw [show weightedModeSingle w hw n (g n) - lp.single 2 n (f n) =
        lp.single (E := fun _ ↦ WeightedSeqSpace w hw) 2 n (g n - f n) by
        ext m l; simp [lp.single_apply, Pi.single_apply],
      lp.norm_single (E := fun _ ↦ WeightedSeqSpace w hw) (by norm_num) n, ← dist_eq_norm]
    exact (hgd n).le
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
/-- `weightedLaurentSubmodule w hw` is dense in `WeightedFourierSpace w hw`. -/
theorem dense_weightedLaurentSubmodule (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    Dense (weightedLaurentSubmodule w hw : Set (WeightedFourierSpace w hw)) := by
  classical
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨s, g, hg_mem, hdist⟩ := exists_finSum_c00_dist_lt w hw f hε
  have hsum (n : ℤ) :
      (∑ k ∈ s, weightedModeSingle w hw k (g k)) n = if n ∈ s then g n else 0 := by
    simp only [lp.coeFn_sum, Finset.sum_apply, weightedModeSingle_apply]
    convert Finset.sum_ite_eq s n g
  refine ⟨_, hdist,
    ⟨⟨s, fun n hn ↦ by rw [hsum, ite_eq_right_iff.mpr (absurd · hn)]⟩, fun n ↦ ?_⟩⟩
  rw [hsum]; split_ifs with hn
  · exact (hg_mem n).isEventuallyConst
  · exact isEventuallyConst_const 0

-- ### Invariant Weight Functional and GNS Equivalence
private theorem inner_basisE_left (k : ℤ) (y : L2Z) : ⟪basisE k, y⟫_ℂ = y k := by
  rw [basisE_def, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
private theorem norm_op_basisE_le (T : L2Z →L[ℂ] L2Z) (l : ℤ) : ‖T (basisE l)‖ ≤ ‖T‖ := by
  simpa [norm_basisE] using T.le_opNorm (basisE l)
private theorem summable_weighted_sq_of_le {w : ℤ → ℝ} (hw : IsSummablePosWeight w)
    {g : ℤ → ℝ} {C : ℝ} (hg : ∀ l : ℤ, 0 ≤ g l) (hle : ∀ l : ℤ, g l ≤ C) :
    Summable fun l : ℤ ↦ w l * g l ^ 2 :=
  (hw.summable.mul_right (C ^ 2)).of_norm_bounded fun l ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hw.pos l).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg l) (hle l) 2) (hw.pos l).le
private theorem diagOp_rot_conj_basisE (θ : ℝ)
    (h1 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ ≤ C)
    (h2 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))‖ ≤ C)
    (T : L2Z →L[ℂ] L2Z) (m l : ℤ) :
    (diagOp (fun k ↦ Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) h1 (T (diagOp (fun k ↦
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (k : ℂ))) h2 (basisE l)))) m =
      Complex.exp (Complex.I * ((m - l : ℤ) : ℂ) * (θ : ℂ)) * T (basisE l) m := by
  rw [diagOp_basisE, map_smul, diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
private theorem summable_weighted_op_norm_sq {w : ℤ → ℝ} (hw : IsSummablePosWeight w)
    (T : L2Z →L[ℂ] L2Z) : Summable fun l : ℤ ↦ w l * ‖T (basisE l)‖ ^ 2 :=
  summable_weighted_sq_of_le hw (fun _ ↦ norm_nonneg _) (norm_op_basisE_le T)
private theorem tauWeight_star_mul_term (w : ℤ → ℝ) (a : quantumAnnulusAlg) (l : ℤ) :
    (w l : ℂ) * ⟪basisE l, ((star a * a : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ =
      ((w l * ‖(a : L2Z →L[ℂ] L2Z) (basisE l)‖ ^ 2 : ℝ) : ℂ) := by
  change (w l : ℂ) * ⟪basisE l, (a : L2Z →L[ℂ] L2Z).adjoint ((a : L2Z →L[ℂ] L2Z) (basisE l))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
private theorem tauWeight_add_tsum (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (x y : quantumAnnulusAlg) :
    ∑' l : ℤ, (w l : ℂ) * ⟪basisE l, ((x + y : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ =
      ∑' l : ℤ, (w l : ℂ) * ⟪basisE l, (x : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ +
        ∑' l : ℤ, (w l : ℂ) * ⟪basisE l, (y : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ := by
  have hs (T : L2Z →L[ℂ] L2Z) : Summable fun l : ℤ ↦ (w l : ℂ) * ⟪basisE l, T (basisE l)⟫_ℂ :=
    (hw.summable.mul_right ‖T‖).of_norm_bounded fun l ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw.pos l).le]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans <| by
        rw [norm_basisE, one_mul]; exact norm_op_basisE_le T l) (hw.pos l).le
  have ht (l : ℤ) : (w l : ℂ) * ⟪basisE l, ((x + y : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z)
      (basisE l)⟫_ℂ = (w l : ℂ) * ⟪basisE l, (x : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ +
      (w l : ℂ) * ⟪basisE l, (y : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ := by
    rw [AddMemClass.coe_add, add_apply, inner_add_right, mul_add]
  rw [tsum_congr ht]; exact (hs x).tsum_add (hs y)
/-- Invariant positive linear functional `τ_w(a) = ∑' l, w(l) ⟪E_l, a E_l⟫` (L261–268). -/
noncomputable def tauWeight (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    quantumAnnulusAlg →ₚ[ℂ] ℂ where
  toFun a := ∑' l : ℤ, (w l : ℂ) * ⟪basisE l, (a : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ
  map_add' := tauWeight_add_tsum w hw
  map_smul' c a := by
    have ht (l : ℤ) : (w l : ℂ) * ⟪basisE l, ((c • a : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z)
        (basisE l)⟫_ℂ = c * ((w l : ℂ) * ⟪basisE l, (a : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ) := by
      change (w l : ℂ) * ⟪basisE l, (c • (a : L2Z →L[ℂ] L2Z)) (basisE l)⟫_ℂ = _
      rw [smul_apply, inner_smul_right, mul_left_comm]
    rw [tsum_congr ht, tsum_mul_left, RingHom.id_apply, smul_eq_mul]
  monotone' a b hab := by
    rcases (StarOrderedRing.le_iff a b).mp hab with ⟨p, hp, hbp⟩
    dsimp only; rw [hbp, tauWeight_add_tsum w hw]; refine le_add_of_nonneg_right ?_
    refine AddSubmonoid.closure_induction (motive := fun (x : quantumAnnulusAlg) _ ↦
      0 ≤ ∑' l : ℤ, (w l : ℂ) * ⟪basisE l, (x : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [tauWeight_add_tsum w hw]; exact add_nonneg hx hy) hp
    rintro _ ⟨b, rfl⟩; simp_rw [tauWeight_star_mul_term w b, ← Complex.ofReal_tsum]
    exact Complex.zero_le_real.mpr (tsum_nonneg fun l ↦ mul_nonneg (hw.pos l).le (sq_nonneg _))
/-- Explicit formula for `tauWeight w hw a`. -/
theorem tauWeight_apply (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (a : quantumAnnulusAlg) :
    tauWeight w hw a = ∑' l : ℤ, (w l : ℂ) * ⟪basisE l, (a : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ := by rfl
/-- Evaluation of `tauWeight` at the identity `1` equals `∑' l, w l`. -/
theorem tauWeight_one_eq_tsum (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    tauWeight w hw 1 = ((∑' l : ℤ, w l : ℝ) : ℂ) := by
  simp [tauWeight_apply, Complex.ofReal_tsum]
/-- For normalized `w`, `tauWeight w hw.isSummablePosWeight` is a state (`τ_w(1) = 1`). -/
theorem tauWeight_one (w : ℤ → ℝ) (hw : IsNormalizedWeight w) :
    tauWeight w hw.isSummablePosWeight 1 = 1 := by
  rw [tauWeight_one_eq_tsum, hw.tsum_eq_one, Complex.ofReal_one]
/-- Evaluation of `tauWeight` on monomials `V^n a(L)`. -/
theorem tauWeight_shiftPow_mul_diagAnnulus (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (n : ℤ) {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    tauWeight w hw (shiftPowAnnulus n * diagAnnulus ha) =
      if n = 0 then ∑' l : ℤ, (w l : ℂ) * a l else 0 := by
  rw [tauWeight_apply]; simp_rw [show ∀ l : ℤ, ⟪basisE l, ((shiftPowAnnulus n * diagAnnulus ha :
      quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ = if n = 0 then a l else 0 from fun l ↦ by
    rw [MulMemClass.coe_mul, shiftPowAnnulus_coe, diagAnnulus_coe]
    change ⟪basisE l, shiftPow n (diagOp a ha.bounded (basisE l))⟫_ℂ = _
    rw [diagOp_basisE, map_smul, shiftPow_basisE, inner_smul_right, inner_basisE]
    by_cases hn : n = 0 <;> simp [hn]]
  split_ifs <;> simp
/-- Explicit sum formula `τ_w(a^* a) = ∑' l, w l * ‖a E_l‖ ^ 2`. -/
theorem tauWeight_star_mul_self (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (a : quantumAnnulusAlg) :
    tauWeight w hw (star a * a) =
      ((∑' l : ℤ, w l * ‖(a : L2Z →L[ℂ] L2Z) (basisE l)‖ ^ 2 : ℝ) : ℂ) := by
  rw [tauWeight_apply]; simp_rw [tauWeight_star_mul_term w a, Complex.ofReal_tsum]
/-- `tauWeight w hw` is faithful on `quantumAnnulusAlg` (line 270). -/
theorem faithful_tauWeight (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    IsFaithfulPositiveFunctional (tauWeight w hw) := by
  rw [isFaithfulPositiveFunctional_def]; intro a ha
  rw [tauWeight_star_mul_self, Complex.ofReal_eq_zero] at ha
  refine Subtype.ext (ext_basisE fun l ↦ ?_)
  have h0 : w l * ‖(a : L2Z →L[ℂ] L2Z) (basisE l)‖ ^ 2 = 0 := le_antisymm
    (ha ▸ (summable_weighted_op_norm_sq hw a).le_tsum l fun k _ ↦
      mul_nonneg (hw.pos k).le (sq_nonneg _)) (mul_nonneg (hw.pos l).le (sq_nonneg _))
  exact (mul_eq_zero.mp h0).elim (fun h ↦ absurd h (hw.pos l).ne') (by simp)
/-- Invariance of `tauWeight` under conjugation by diagonal unitary `e^{i θ L}` (line 270). -/
theorem tauWeight_conj_rotDiag (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (θ : ℝ)
    (h1 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ ≤ C)
    (h2 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))‖ ≤ C)
    (a b : quantumAnnulusAlg)
    (hb : (b : L2Z →L[ℂ] L2Z) =
      diagOp (fun l ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))) h1 * (a : L2Z →L[ℂ] L2Z) *
        diagOp (fun l ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))) h2) :
    tauWeight w hw b = tauWeight w hw a := by
  rw [tauWeight_apply, tauWeight_apply]; refine tsum_congr fun l ↦ congrArg ((w l : ℂ) * ·) ?_
  rw [inner_basisE_left, inner_basisE_left, hb]
  exact (diagOp_rot_conj_basisE θ h1 h2 (a : L2Z →L[ℂ] L2Z) l l).trans (by simp)
private noncomputable def modeCoeff (T : L2Z →L[ℂ] L2Z) (n l : ℤ) : ℂ :=
  ⟪basisE (l + n), T (basisE l)⟫_ℂ
private theorem hasSum_modeCoeff_sq (T : L2Z →L[ℂ] L2Z) (l : ℤ) :
    HasSum (fun n : ℤ ↦ ‖modeCoeff T n l‖ ^ 2) (‖T (basisE l)‖ ^ 2) := by
  have hr := lp.hasSum_norm (p := 2) (by norm_num) (hilbertBasisL2Z.repr (T (basisE l)))
  simp_rw [hilbertBasisL2Z.repr.norm_map, ENNReal.toReal_ofNat, Real.rpow_two] at hr
  exact (Equiv.addLeft l).hasSum_iff.mpr <| hr.congr_fun fun m ↦ by
    rw [hilbertBasisL2Z.repr_apply_apply, hilbertBasisL2Z_apply]
private theorem summable_weighted_modeCoeff_mode (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (T : L2Z →L[ℂ] L2Z) (n : ℤ) : Summable fun l : ℤ ↦ w l * ‖modeCoeff T n l‖ ^ 2 :=
  summable_weighted_sq_of_le hw (fun _ ↦ norm_nonneg _) fun l ↦
    (norm_inner_le_norm _ _).trans <| by rw [norm_basisE, one_mul]; exact norm_op_basisE_le T l
private noncomputable def annulusToWeightedFourierMode (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) (n : ℤ) : WeightedSeqSpace w hw.pos :=
  WeightedSeqSpace.ofSummable w hw.pos (modeCoeff (a : L2Z →L[ℂ] L2Z) n)
    (summable_weighted_modeCoeff_mode w hw a n)
private theorem hasSum_norm_mode_sq (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) :
    HasSum (fun n : ℤ ↦ ‖annulusToWeightedFourierMode w hw a n‖ ^ 2)
      (∑' l : ℤ, w l * ‖(a : L2Z →L[ℂ] L2Z) (basisE l)‖ ^ 2) := by
  let φ (n l : ℤ) : ℝ := w l * ‖modeCoeff (a : L2Z →L[ℂ] L2Z) n l‖ ^ 2
  have hnn (n l : ℤ) : 0 ≤ φ n l := mul_nonneg (hw.pos l).le (sq_nonneg _)
  have hrow (l : ℤ) : HasSum (fun n ↦ φ n l) (w l * ‖(a : L2Z →L[ℂ] L2Z) (basisE l)‖ ^ 2) :=
    (hasSum_modeCoeff_sq (a : L2Z →L[ℂ] L2Z) l).mul_left (w l)
  have hp : Summable fun p : ℤ × ℤ ↦ φ p.1 p.2 := (NNReal.summable_coe.mpr
    (ENNReal.summable_toNNReal_of_tsum_ne_top (f := fun p : ℤ × ℤ ↦ ENNReal.ofReal (φ p.1 p.2))
      (by rw [tsum_prod', tsum_comm]
          simp_rw [fun l ↦ (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hnn _ l) (hrow l).summable).symm,
            fun l ↦ (hrow l).tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg
              (fun l ↦ mul_nonneg (hw.pos l).le (sq_nonneg _)) (summable_weighted_op_norm_sq hw a)]
          exact ENNReal.ofReal_ne_top))).congr fun p ↦ Real.coe_toNNReal _ (hnn _ _)
  have hc := (hp.tsum_comm' (fun n ↦ summable_weighted_modeCoeff_mode w hw a n)
    (fun l ↦ (hrow l).summable)).symm
  rw [show (fun l ↦ ∑' n, φ n l) = _ from funext fun l ↦ (hrow l).tsum_eq] at hc
  simp_rw [fun n ↦ WeightedSeqSpace.norm_sq_eq_tsum (annulusToWeightedFourierMode w hw a n)]
  exact (show HasSum (fun n ↦ ∑' l, φ n l) _ from hc ▸ hp.prod.hasSum)
private theorem memℓp_annulusToWeightedFourierMode (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) : Memℓp (annulusToWeightedFourierMode w hw a) 2 :=
  (memℓp_gen_iff (by norm_num)).mpr (by
    convert (hasSum_norm_mode_sq w hw a).summable using 1; ext n; simp [ENNReal.toReal_ofNat])
/-- Canonical continuous linear embedding `A →L[ℂ] H_w` (`\label{f_expansion}`, L275–279). -/
noncomputable def annulusToWeightedFourier (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    quantumAnnulusAlg →L[ℂ] WeightedFourierSpace w hw.pos :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨annulusToWeightedFourierMode w hw a,
        memℓp_annulusToWeightedFourierMode w hw a⟩
      map_add' := fun a b ↦ by
        ext n l; change modeCoeff ((a + b : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l =
          modeCoeff (a : L2Z →L[ℂ] L2Z) n l + modeCoeff (b : L2Z →L[ℂ] L2Z) n l
        simp [modeCoeff, inner_add_right]
      map_smul' := fun c a ↦ by
        ext n l; change modeCoeff ((c • a : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l =
          c * modeCoeff (a : L2Z →L[ℂ] L2Z) n l
        simp [modeCoeff, inner_smul_right] }
    (√(∑' l : ℤ, w l)) fun a ↦ (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp <| by
      let ψ : WeightedFourierSpace w hw.pos := ⟨_, memℓp_annulusToWeightedFourierMode w hw a⟩
      change ‖ψ‖ ^ 2 ≤ _
      rw [(weightedFourier_hasSum_norm_sq ψ).unique (hasSum_norm_mode_sq w hw a)]
      exact ((summable_weighted_op_norm_sq hw a).tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_op_basisE_le a l) 2) (hw.pos l).le)
        (hw.summable.mul_right _)).trans_eq (by
          rw [tsum_mul_right, mul_pow, Real.sq_sqrt (tsum_nonneg fun l ↦ (hw.pos l).le)]; rfl)
/-- Mode-wise coordinate evaluation of `annulusToWeightedFourier w hw a`. -/
@[simp] theorem annulusToWeightedFourier_apply_mode (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) (n l : ℤ) :
    (annulusToWeightedFourier w hw a n) l =
      ⟪basisE (l + n), (a : L2Z →L[ℂ] L2Z) (basisE l)⟫_ℂ := by rfl
/-- Mode-wise evaluation of `annulusToWeightedFourier` on `𝒜` agrees with `opFourierCoeff`. -/
theorem annulusToWeightedFourier_laurent_apply_mode (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (x : laurentAnnulusSubalg) (n l : ℤ) :
    (annulusToWeightedFourier w hw (x : quantumAnnulusAlg) n) l =
      opFourierCoeff ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l := by
  obtain ⟨s, hconst, hzero, hx_eq⟩ := laurentAnnulus_fourier_decomp x
  rw [annulusToWeightedFourier_apply_mode]; conv_lhs => rw [hx_eq]
  rw [sum_apply, inner_sum, Finset.sum_congr rfl (g := fun k ↦ if k = n then
      opFourierCoeff ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l else 0) fun k _ ↦ by
    change ⟪basisE (l + n), shiftPow k (diagOp _ _ (basisE l))⟫_ℂ = _
    rw [diagOp_basisE, map_smul, shiftPow_basisE, inner_smul_right, inner_basisE]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, show l + n ≠ l + k by omega]]
  by_cases hn : n ∈ s <;> simp [hn, hzero]
/-- Norm-squared formula `‖annulusToWeightedFourier w hw a‖ ^ 2 = ∑' l, w l * ‖a E_l‖ ^ 2`. -/
theorem norm_annulusToWeightedFourier_sq (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) :
    ‖annulusToWeightedFourier w hw a‖ ^ 2 =
      ∑' l : ℤ, w l * ‖(a : L2Z →L[ℂ] L2Z) (basisE l)‖ ^ 2 :=
  (weightedFourier_hasSum_norm_sq (annulusToWeightedFourier w hw a)).unique
    (hasSum_norm_mode_sq w hw a)
/-- Operator norm bound `‖annulusToWeightedFourier w hw a‖ ≤ √(∑' l, w l) * ‖a‖`. -/
theorem norm_annulusToWeightedFourier_le (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) : ‖annulusToWeightedFourier w hw a‖ ≤ √(∑' l : ℤ, w l) * ‖a‖ :=
  (annulusToWeightedFourier w hw).le_opNorm a |>.trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg _))
/-- `annulusToWeightedFourier` preserves pre-GNS inner products `⟪Φ_w(a), Φ_w(b)⟫ = τ_w(a^* b)`. -/
theorem inner_annulusToWeightedFourier (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a b : quantumAnnulusAlg) :
    ⟪annulusToWeightedFourier w hw a, annulusToWeightedFourier w hw b⟫_ℂ =
      tauWeight w hw (star a * b) := by
  have hsq (c : quantumAnnulusAlg) :
      ((‖annulusToWeightedFourier w hw c‖ ^ 2 : ℝ) : ℂ) = tauWeight w hw (star c * c) := by
    rw [norm_annulusToWeightedFourier_sq, tauWeight_star_mul_self]
  rw [inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap, ← Complex.ofReal_pow]
  rw [← map_add (annulusToWeightedFourier w hw), ← map_sub (annulusToWeightedFourier w hw),
    ← map_smul (annulusToWeightedFourier w hw), ← map_sub (annulusToWeightedFourier w hw),
    ← map_add (annulusToWeightedFourier w hw)]
  simp_rw [hsq]; simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I,
    add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_add, map_sub,
    map_smul, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring
/-- Image of a Laurent monomial `V^n c(L)` under `annulusToWeightedFourier`. -/
theorem annulusToWeightedFourier_shiftPow_mul_diagAnnulus (w : ℤ → ℝ)
    (hw : IsSummablePosWeight w) (n : ℤ) {c : ℤ → ℂ} (hc : IsConvergentSeq c)
    (hc_sum : Summable fun l : ℤ ↦ w l * ‖c l‖ ^ 2 := by
      obtain ⟨C, hC⟩ := hc.bounded
      refine (hw.summable.mul_right (C ^ 2)).of_norm_bounded fun l ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hw.pos l).le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC l) 2) (hw.pos l).le) :
    annulusToWeightedFourier w hw (shiftPowAnnulus n * diagAnnulus hc) =
      weightedModeSingle w hw.pos n (WeightedSeqSpace.ofSummable w hw.pos c hc_sum) := by
  ext m l; rw [annulusToWeightedFourier_apply_mode, weightedModeSingle_apply, MulMemClass.coe_mul,
    shiftPowAnnulus_coe, diagAnnulus_coe]
  change ⟪basisE (l + m), shiftPow n (diagOp c hc.bounded (basisE l))⟫_ℂ = _
  rw [diagOp_basisE, map_smul, shiftPow_basisE, inner_smul_right, inner_basisE]
  by_cases h : m = n <;> simp [h]
/-- `annulusToWeightedFourier` maps `laurentAnnulusSubalg` into `weightedLaurentSubmodule`. -/
theorem annulusToWeightedFourier_laurent_mem (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (x : laurentAnnulusSubalg) :
    annulusToWeightedFourier w hw (x : quantumAnnulusAlg) ∈ weightedLaurentSubmodule w hw.pos :=
  let ⟨s, hconst, hzero, _⟩ := laurentAnnulus_fourier_decomp x
  ⟨⟨s, fun n hn ↦ by ext l; rw [annulusToWeightedFourier_laurent_apply_mode, hzero n hn]; rfl⟩,
    fun n ↦ by simp_rw [annulusToWeightedFourier_laurent_apply_mode w hw x n]; exact hconst n⟩
/-- `annulusToWeightedFourier w hw` has dense range in `WeightedFourierSpace w hw.pos` (L279). -/
theorem denseRange_annulusToWeightedFourier (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    DenseRange (annulusToWeightedFourier w hw) := by
  rw [DenseRange, Metric.dense_iff]; intro f ε hε
  obtain ⟨s, g, hg_mem, hdist⟩ := exists_finSum_c00_dist_lt w hw.pos f hε
  have hg_conv (n : ℤ) : IsConvergentSeq (fun l : ℤ ↦ g n l) :=
    ((mem_c00WeightedSubmodule_iff w hw.pos (g n)).mp
      (hg_mem n)).isEventuallyConst.isConvergentSeq
  refine ⟨_, hdist, ⟨∑ n ∈ s, shiftPowAnnulus n * diagAnnulus (hg_conv n),
    (map_sum _ _ _).trans <| Finset.sum_congr rfl fun n _ ↦
      (annulusToWeightedFourier_shiftPow_mul_diagAnnulus w hw n (hg_conv n)
        (WeightedSeqSpace.hasSum_norm_sq (g n)).summable).trans (by congr 1)⟩⟩
private theorem annulusToWeightedFourier_norm_eq_toGNS (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) :
    ‖(annulusToWeightedFourier w hw).toLinearMap a‖ = ‖(tauWeight w hw).toGNS.toLinearMap a‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <| by
    have h1 : (‖annulusToWeightedFourier w hw a‖ ^ 2 : ℂ) = tauWeight w hw (star a * a) := by
      rw [← Complex.ofReal_pow, norm_annulusToWeightedFourier_sq, tauWeight_star_mul_self]
    have h2 : (‖(tauWeight w hw).toGNS a‖ ^ 2 : ℂ) = tauWeight w hw (star a * a) := by
      rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
        (tauWeight w hw).preGNS_norm_sq, (tauWeight w hw).ofPreGNS_toPreGNS]
    exact_mod_cast h1.trans h2.symm
/-- Unitary GNS equivalence `(tauWeight w hw).GNS ≃ₗᵢ[ℂ] WeightedFourierSpace w hw.pos`. -/
noncomputable def gnsEquivWeightedFourier (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    (tauWeight w hw).GNS ≃ₗᵢ[ℂ] WeightedFourierSpace w hw.pos :=
  let f := LinearMap.extendOfIsometry (annulusToWeightedFourier w hw).toLinearMap
    (e := (tauWeight w hw).toGNS.toLinearMap) (tauWeight w hw).denseRange_toGNS
    (annulusToWeightedFourier_norm_eq_toGNS w hw)
  LinearIsometryEquiv.ofSurjective f <| Set.range_eq_univ.mp <| by
    rw [← f.isometry.isUniformInducing.isComplete_range.isClosed.closure_eq,
      ((denseRange_annulusToWeightedFourier w hw).mono ?_).closure_eq]
    rintro _ ⟨a, rfl⟩; exact ⟨(tauWeight w hw).toGNS a, LinearMap.extendOfIsometry_eq _ _ _ a⟩
/-- `gnsEquivWeightedFourier` intertwines `(tauWeight w hw).toGNS` and `annulusToWeightedFourier` -/
theorem gnsEquivWeightedFourier_toGNS (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a : quantumAnnulusAlg) :
    gnsEquivWeightedFourier w hw ((tauWeight w hw).toGNS a) = annulusToWeightedFourier w hw a :=
  LinearMap.extendOfIsometry_eq (annulusToWeightedFourier w hw).toLinearMap
    (tauWeight w hw).denseRange_toGNS (annulusToWeightedFourier_norm_eq_toGNS w hw) a

-- ### Left Multiplication Representation and Rotation Unitaries
private noncomputable def conjStarAlgHom {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ρ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (U : H₁ ≃ₗᵢ[ℂ] H₂) : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun a := U.toContinuousLinearEquiv.toContinuousLinearMap ∘L ρ a ∘L
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := ext fun x ↦ by simp [ContinuousLinearMap.comp_apply]
  map_mul' a b := ext fun x ↦ by simp [ContinuousLinearMap.comp_apply]
  map_zero' := ext fun x ↦ by simp
  map_add' a b := ext fun x ↦ by simp [ContinuousLinearMap.comp_apply]
  commutes' r := ext fun x ↦ by
    simp [ContinuousLinearMap.comp_apply, Algebra.algebraMap_eq_smul_one]
  map_star' a := ext fun y ↦ ext_inner_left ℂ fun x ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪x, U (ρ (star a) (U.symm y))⟫_ℂ = ⟪U (ρ a (U.symm x)), y⟫_ℂ
    conv_lhs => rw [← U.apply_symm_apply x, U.inner_map_map]
    conv_rhs => rw [← U.apply_symm_apply y, U.inner_map_map]
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
/-- GNS left-multiplication `⋆`-representation `π_w : A →⋆ₐ[ℂ] B(H_w)` (lines 281–284). -/
noncomputable def leftMulRep (w : ℤ → ℝ) (hw : IsSummablePosWeight w) :
    quantumAnnulusAlg →⋆ₐ[ℂ]
      (WeightedFourierSpace w hw.pos →L[ℂ] WeightedFourierSpace w hw.pos) :=
  conjStarAlgHom (tauWeight w hw).gnsStarAlgHom (gnsEquivWeightedFourier w hw)
/-- Definitional formula for `leftMulRep`. -/
theorem leftMulRep_def (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (a : quantumAnnulusAlg) :
    leftMulRep w hw a =
      (gnsEquivWeightedFourier w hw).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (tauWeight w hw).gnsStarAlgHom a ∘L
        (gnsEquivWeightedFourier w hw).symm.toContinuousLinearEquiv.toContinuousLinearMap := by rfl
/-- Evaluation formula for `leftMulRep`. -/
@[simp] theorem leftMulRep_apply (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (a : quantumAnnulusAlg)
    (f : WeightedFourierSpace w hw.pos) :
    leftMulRep w hw a f = gnsEquivWeightedFourier w hw
      ((tauWeight w hw).gnsStarAlgHom a ((gnsEquivWeightedFourier w hw).symm f)) := by rfl
/-- `π_w(a) Φ_w(b) = Φ_w(a * b)` (lines 281–284). -/
theorem leftMulRep_annulusToWeightedFourier (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (a b : quantumAnnulusAlg) :
    leftMulRep w hw a (annulusToWeightedFourier w hw b) =
      annulusToWeightedFourier w hw (a * b) := by
  have hb : (gnsEquivWeightedFourier w hw).symm (annulusToWeightedFourier w hw b) =
      (tauWeight w hw).toGNS b :=
    (gnsEquivWeightedFourier w hw).symm_apply_eq.mpr (gnsEquivWeightedFourier_toGNS w hw b).symm
  have hmul : (tauWeight w hw).gnsStarAlgHom a ((tauWeight w hw).toGNS b) =
      (tauWeight w hw).toGNS (a * b) := by
    simp [PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
  exact (leftMulRep_apply w hw a _).trans <|
    (congrArg (gnsEquivWeightedFourier w hw) <|
      (congrArg ((tauWeight w hw).gnsStarAlgHom a) hb).trans hmul).trans
      (gnsEquivWeightedFourier_toGNS w hw (a * b))
private noncomputable def fourierEvalCLM (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n l : ℤ) :
    WeightedFourierSpace w hw →L[ℂ] ℂ :=
  ({ toFun := fun u : WeightedSeqSpace w hw ↦ u l,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      WeightedSeqSpace w hw →ₗ[ℂ] ℂ).mkContinuous (√(w l))⁻¹ (fun u ↦ by
    change ‖u l‖ ≤ (√(w l))⁻¹ * ‖u‖; rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (hw l)),
      mul_comm]; exact WeightedSeqSpace.norm_mul_apply_le_norm u l) ∘L
    lp.evalCLM ℂ (fun _ : ℤ ↦ WeightedSeqSpace w hw) 2 n
private theorem fourierEvalCLM_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (n l : ℤ)
    (f : WeightedFourierSpace w hw) : fourierEvalCLM w hw n l f = f n l := rfl
private theorem fourierEvalCLM_eq_of_dense {w : ℤ → ℝ} (hw : IsSummablePosWeight w)
    (T S : WeightedFourierSpace w hw.pos →L[ℂ] ℂ) (h : ∀ a : quantumAnnulusAlg,
      T (annulusToWeightedFourier w hw a) = S (annulusToWeightedFourier w hw a))
    (f : WeightedFourierSpace w hw.pos) : T f = S f :=
  congrArg (· f) (ContinuousLinearMap.ext fun g ↦ (denseRange_annulusToWeightedFourier w hw)
    |>.induction_on g (isClosed_eq T.continuous S.continuous) h)
/-- Left multiplication by `V^k` shifts Fourier modes: `(π_w(V^k) f)_n(l) = f_{n - k}(l)`. -/
theorem leftMulRep_shiftPowAnnulus_apply (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    (k : ℤ) (f : WeightedFourierSpace w hw.pos) (n l : ℤ) :
    (leftMulRep w hw (shiftPowAnnulus k) f n) l = f (n - k) l :=
  fourierEvalCLM_eq_of_dense hw ((fourierEvalCLM w hw.pos n l).comp
    (leftMulRep w hw (shiftPowAnnulus k))) (fourierEvalCLM w hw.pos (n - k) l) (fun a ↦ by
      simp only [ContinuousLinearMap.comp_apply, fourierEvalCLM_apply,
        leftMulRep_annulusToWeightedFourier, annulusToWeightedFourier_apply_mode,
        MulMemClass.coe_mul, shiftPowAnnulus_coe]
      change ⟪basisE (l + n), shiftPow k ((a : L2Z →L[ℂ] L2Z) (basisE l))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        shiftPow_star, shiftPow_basisE]; congr 2; ring) f
/-- Left multiplication by `c(L)` multiplies mode `n` at site `l` by `c(l + n)`. -/
theorem leftMulRep_diagAnnulus_apply (w : ℤ → ℝ) (hw : IsSummablePosWeight w)
    {c : ℤ → ℂ} (hc : IsConvergentSeq c) (f : WeightedFourierSpace w hw.pos) (n l : ℤ) :
    (leftMulRep w hw (diagAnnulus hc) f n) l = c (l + n) * f n l :=
  fourierEvalCLM_eq_of_dense hw ((fourierEvalCLM w hw.pos n l).comp
    (leftMulRep w hw (diagAnnulus hc))) (c (l + n) • fourierEvalCLM w hw.pos n l) (fun a ↦ by
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        fourierEvalCLM_apply, leftMulRep_annulusToWeightedFourier,
        annulusToWeightedFourier_apply_mode, MulMemClass.coe_mul, diagAnnulus_coe]
      change ⟪basisE (l + n), diagOp c hc.bounded ((a : L2Z →L[ℂ] L2Z) (basisE l))⟫_ℂ = _
      rw [inner_basisE_left, inner_basisE_left, diagOp_apply]) f
private theorem norm_exp_I_mul_int_real (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I ((n : ℝ) * θ)
private noncomputable def rotUnitaryFun (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ : ℝ)
    (f : WeightedFourierSpace w hw) : WeightedFourierSpace w hw :=
  ⟨fun n ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) • f n,
    (lp.memℓp f).mono' fun n ↦ by rw [norm_smul, norm_exp_I_mul_int_real, one_mul]⟩
private theorem rotUnitaryFun_cancel (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ₁ θ₂ : ℝ)
    (h : θ₁ + θ₂ = 0) (f : WeightedFourierSpace w hw) :
    rotUnitaryFun w hw θ₁ (rotUnitaryFun w hw θ₂ f) = f := lp.ext (funext fun n ↦ by
  change Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) • (Complex.exp _ • f n) = f n
  rw [smul_smul, ← Complex.exp_add, show Complex.I * (n : ℂ) * (θ₁ : ℂ) + Complex.I * (n : ℂ) *
    (θ₂ : ℂ) = Complex.I * (n : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ) by push_cast; ring, h]; simp)
/-- Unitary rotation group `V_θ^w` on `H_w` multiplying mode `n` by `e^{i n θ}` (L286–289). -/
noncomputable def rotUnitary (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ : ℝ) :
    WeightedFourierSpace w hw ≃ₗᵢ[ℂ] WeightedFourierSpace w hw where
  toFun := rotUnitaryFun w hw θ
  invFun := rotUnitaryFun w hw (-θ)
  left_inv f := rotUnitaryFun_cancel w hw (-θ) θ (neg_add_cancel θ) f
  right_inv f := rotUnitaryFun_cancel w hw θ (-θ) (add_neg_cancel θ) f
  map_add' f g := lp.ext (funext fun n ↦ smul_add _ (f n) (g n))
  map_smul' c f := lp.ext (funext fun n ↦ smul_comm _ c (f n))
  norm_map' f := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <|
    (weightedFourier_hasSum_norm_sq (rotUnitaryFun w hw θ f)).unique <|
      (weightedFourier_hasSum_norm_sq f).congr_fun fun n ↦ by
        change ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) • f n‖ ^ 2 = ‖f n‖ ^ 2
        rw [norm_smul, norm_exp_I_mul_int_real, one_mul]
/-- Mode-wise evaluation of `rotUnitary w hw θ`. -/
@[simp] theorem rotUnitary_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ : ℝ)
    (f : WeightedFourierSpace w hw) (n : ℤ) :
    rotUnitary w hw θ f n = Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) • f n := by rfl
/-- `rotUnitary w hw 0` is the identity linear isometry equivalence. -/
@[simp] theorem rotUnitary_zero (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) :
    rotUnitary w hw 0 = LinearIsometryEquiv.refl ℂ (WeightedFourierSpace w hw) := by ext f n l; simp
/-- Group homomorphism law `V_{θ₁ + θ₂}^w = V_{θ₁}^w ∘ V_{θ₂}^w`. -/
theorem rotUnitary_add (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ₁ θ₂ : ℝ)
    (f : WeightedFourierSpace w hw) :
    rotUnitary w hw (θ₁ + θ₂) f = rotUnitary w hw θ₁ (rotUnitary w hw θ₂ f) := by
  ext n l; simp only [rotUnitary_apply, WeightedSeqSpace.smul_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring
/-- Inverse of `rotUnitary w hw θ` is `rotUnitary w hw (-θ)`. -/
@[simp] theorem rotUnitary_symm (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (θ : ℝ) :
    (rotUnitary w hw θ).symm = rotUnitary w hw (-θ) := by ext f n l; rfl
/-- Compatibility of `V_θ^w` with diagonal conjugation `a ↦ e^{i θ L} a e^{-i θ L}`
under `annulusToWeightedFourier` (lines 286–294). -/
theorem rotUnitary_annulusToWeightedFourier (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (θ : ℝ)
    (h1 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ ≤ C)
    (h2 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))‖ ≤ C)
    (a b : quantumAnnulusAlg)
    (hb : (b : L2Z →L[ℂ] L2Z) =
      diagOp (fun l ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))) h1 * (a : L2Z →L[ℂ] L2Z) *
        diagOp (fun l ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))) h2) :
    rotUnitary w hw.pos θ (annulusToWeightedFourier w hw a) =
      annulusToWeightedFourier w hw b := by
  ext n l; rw [rotUnitary_apply, WeightedSeqSpace.smul_apply, annulusToWeightedFourier_apply_mode,
    annulusToWeightedFourier_apply_mode, hb, inner_basisE_left, inner_basisE_left]
  change _ = (diagOp _ h1 ((a : L2Z →L[ℂ] L2Z) (diagOp _ h2 (basisE l)))) (l + n)
  rw [diagOp_rot_conj_basisE]; congr 2; push_cast; ring
private theorem diagOp_rot_conj_laurent (θ : ℝ)
    (h1 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ ≤ C)
    (h2 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))‖ ≤ C)
    (c : laurentAnnulusSubalg) : ∃ c' : quantumAnnulusAlg, ((c : quantumAnnulusAlg) :
      L2Z →L[ℂ] L2Z) = diagOp (fun l ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))) h1 *
        (c' : L2Z →L[ℂ] L2Z) *
        diagOp (fun l ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))) h2 := by
  obtain ⟨s, hc_const, _, hc_eq⟩ := laurentAnnulus_fourier_decomp c
  let c' : quantumAnnulusAlg := ∑ n ∈ s, Complex.exp (Complex.I * (n : ℂ) * ((-θ : ℝ) : ℂ)) •
    (shiftPowAnnulus n * diagAnnulus (hc_const n).isConvergentSeq)
  have hc'_op : (c' : L2Z →L[ℂ] L2Z) = ∑ n ∈ s, Complex.exp (Complex.I * (n : ℂ) *
      ((-θ : ℝ) : ℂ)) • (shiftPow n * diagOp _ (hc_const n).bounded) := by
    change quantumAnnulusAlg.subtype c' = _; dsimp only [c']; rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [map_smul, map_mul]
    exact congrArg (_ • ·) (congrArg₂ (· * ·) (shiftPowAnnulus_coe n) (diagAnnulus_coe _))
  refine ⟨c', ?_⟩; ext ψ m
  change ((c : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) ψ m =
    (diagOp _ h1 ((c' : L2Z →L[ℂ] L2Z) (diagOp _ h2 ψ))) m
  rw [hc_eq, hc'_op]; simp only [diagOp_apply, sum_apply, smul_apply, lp.coeFn_sum, lp.coeFn_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply_eq_comp, shiftPow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show ∀ u v x y z : ℂ, u * (v * (x * (y * z))) = (u * v * y) * (x * z) from
    fun _ _ _ _ _ ↦ by ring, ← Complex.exp_add, ← Complex.exp_add, show Complex.I * (θ : ℂ) *
    (m : ℂ) + Complex.I * (n : ℂ) * ((-θ : ℝ) : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) *
    ((m - n : ℤ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
/-- Covariance intertwining `π_w(e^{i θ L} a e^{-i θ L}) = V_θ^w π_w(a) (V_θ^w)⁻¹` (L292). -/
theorem leftMulRep_conj_rotDiag (w : ℤ → ℝ) (hw : IsSummablePosWeight w) (θ : ℝ)
    (h1 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ ≤ C)
    (h2 : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))‖ ≤ C)
    (a b : quantumAnnulusAlg)
    (hb : (b : L2Z →L[ℂ] L2Z) =
      diagOp (fun l ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))) h1 * (a : L2Z →L[ℂ] L2Z) *
        diagOp (fun l ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))) h2) :
    leftMulRep w hw b =
      (rotUnitary w hw.pos θ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        leftMulRep w hw a ∘L
        (rotUnitary w hw.pos θ).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun f ↦ ((denseRange_annulusToWeightedFourier w hw).dense_image
    (annulusToWeightedFourier w hw).continuous dense_laurentAnnulusSubalg).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨c, hc, rfl⟩; obtain ⟨c', hconj_c'⟩ := diagOp_rot_conj_laurent θ h1 h2 ⟨c, hc⟩
  have hinv : diagOp (fun l ↦ Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ))) h2 *
      diagOp (fun l ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))) h1 = 1 := by
    ext ψ l; simp only [mul_apply_eq_comp, diagOp_apply, one_apply_eq_self, ← mul_assoc,
      ← Complex.exp_add, show Complex.I * ((-θ : ℝ) : ℂ) * (l : ℂ) +
        Complex.I * (θ : ℂ) * (l : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  have hbc : ((b * c : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) =
      diagOp _ h1 * ((a * c' : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) * diagOp _ h2 := by
    have hassoc (D₁ D₂ A C : L2Z →L[ℂ] L2Z) : (D₁ * A * D₂) * (D₁ * C * D₂) =
        D₁ * (A * ((D₂ * D₁) * C)) * D₂ := by simp only [mul_assoc]
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hb, hconj_c', hassoc, hinv, one_mul]
  change leftMulRep w hw b (annulusToWeightedFourier w hw c) = (rotUnitary w hw.pos θ)
    (leftMulRep w hw a ((rotUnitary w hw.pos θ).symm (annulusToWeightedFourier w hw c)))
  rw [leftMulRep_annulusToWeightedFourier, ← rotUnitary_annulusToWeightedFourier w hw θ h1 h2 c' c
    hconj_c', LinearIsometryEquiv.symm_apply_apply, leftMulRep_annulusToWeightedFourier,
    rotUnitary_annulusToWeightedFourier w hw θ h1 h2 (a * c') (b * c) hbc]
end Papers.arxiv_2301_08655
