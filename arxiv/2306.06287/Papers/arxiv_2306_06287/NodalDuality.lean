module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AugmentedLagrangian.PrimalDualSplitting
public import Papers.arxiv_2306_06287.FEMPositivity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quadrature-Weighted Nodal Hilbert Spaces, Fenchel Duality, and Proximal Decoupling (§3.1–§3.2)

Shared finite-dimensional quadrature-weighted Hilbert space `WeightedPiL2` and exact pointwise
nodal Fenchel-conjugate and Moreau–proximal decoupling theorems for the scalar (§3.1) and
multi-species system (§3.2) high-order finite element schemes of `arXiv:2306.06287v1`, verified
under standard Lean axioms.

## Main declarations

* **Quadrature node index types**: `STNodeIdx`, `SNodeIdx`.
* **Quadrature-weighted nodal Hilbert space**: `WeightedPiL2`, `weightedSumEReal`,
  `isProper_weightedSumEReal`, `convex_epigraph_weightedSumEReal`,
  `lowerSemicontinuous_weightedSumEReal`, `fenchelConjugate_weightedSumEReal`,
  `proximalMap_weightedSumEReal`.
* **Product-Hilbert Fenchel and proximal separability**: `fenchelConjugate_withLp_prod_add`,
  `proximalMap_withLp_prod_add`.

## Source correspondence

* `arXiv:2306.06287v1`, Section 3.1 (`duals`, `SD-scalarh1`–`SD-scalarh3`) and
  Section 3.2 (`SY-scalarh1`–`SY-scalarh3`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

/-! ### Private `EReal` Helpers -/

private lemma coe_mul_ereal_ne_bot {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    ((c : ℝ) : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec <;> simp_all [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]

private lemma coe_mul_ereal_ne_top {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊤) :
    ((c : ℝ) : EReal) * x ≠ ⊤ := by
  induction x using EReal.rec <;> simp_all [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]

private lemma lowerSemicontinuous_coe_mul_ereal {X : Type*} [TopologicalSpace X] {c : ℝ}
    (hc : 0 < c) {f : X → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ ((c : ℝ) : EReal) * f x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢
  intro y; induction y with
  | top => simp
  | bot =>
    convert hf ⊥ using 1; ext x; simp only [mem_preimage, mem_Iic, le_bot_iff]
    induction f x using EReal.rec <;> simp [EReal.coe_mul_bot_of_pos hc,
      EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul, EReal.coe_ne_bot]
  | coe r =>
    convert hf ((r / c : ℝ) : EReal) using 1; ext x; simp only [mem_preimage, mem_Iic]
    induction f x using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hc]
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | coe z =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀ hc, mul_comm]

private lemma lsc_ereal_add {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  rw [isOpen_iff_mem_nhds]; intro x hx; simp only [mem_preimage, mem_Ioi] at hx
  induction y using EReal.rec with
  | bot => filter_upwards with z; simp [bot_lt_iff_ne_bot, hfb z, hgb z]
  | top => exact absurd hx not_top_lt
  | coe c =>
    have hex : ∃ r₁ r₂ : ℝ, (r₁ : EReal) < f x ∧ (r₂ : EReal) < g x ∧ c < r₁ + r₂ := by
      induction hfx : f x using EReal.rec with
      | bot => exact absurd hfx (hfb x)
      | top =>
        induction hgx : g x using EReal.rec with
        | bot => exact absurd hgx (hgb x)
        | top => exact ⟨|c| + 1, |c| + 1, EReal.coe_lt_top _, EReal.coe_lt_top _,
            by linarith [le_abs_self c, abs_nonneg c]⟩
        | coe b =>
          rw [hfx, hgx] at hx
          exact ⟨|c| + |b| + 2, b - 1, EReal.coe_lt_top _, EReal.coe_lt_coe_iff.mpr (by linarith),
            by linarith [le_abs_self c, neg_le_abs b]⟩
      | coe a =>
        induction hgx : g x using EReal.rec with
        | bot => exact absurd hgx (hgb x)
        | top =>
          rw [hfx, hgx] at hx
          exact ⟨a - 1, |c| + |a| + 2, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _,
            by linarith [le_abs_self c, neg_le_abs a]⟩
        | coe b =>
          rw [hfx, hgx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx
          exact ⟨a - (a + b - c) / 3, b - (a + b - c) / 3,
            EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith),
            by linarith⟩
    obtain ⟨r₁, r₂, hr₁, hr₂, hc12⟩ := hex
    filter_upwards [(hf.isOpen_preimage (r₁ : EReal)).mem_nhds hr₁,
      (hg.isOpen_preimage (r₂ : EReal)).mem_nhds hr₂] with z hz₁ hz₂
    simp only [mem_preimage, mem_Ioi] at hz₁ hz₂ ⊢
    exact (EReal.coe_lt_coe_iff.mpr hc12).trans_le (EReal.coe_add r₁ r₂ ▸ add_le_add hz₁.le hz₂.le)

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_eq_top_of_mem {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) {a : ι} (ha : a ∈ s) (htop : f a = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f ha, htop]
  exact EReal.top_add_of_ne_bot (Finset.sum_induction _ (fun z ↦ z ≠ ⊥)
    (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp)
    fun i hi ↦ hnb i (Finset.mem_of_mem_erase hi))

private lemma ereal_sum_eq_bot_of_mem {ι : Type*} {s : Finset ι} {f : ι → EReal}
    {a : ι} (ha : a ∈ s) (hbot : f a = ⊥) : ∑ i ∈ s, f i = ⊥ := by
  classical
  rw [← Finset.add_sum_erase s f ha, hbot, EReal.bot_add]

private lemma fenchelConjugate_lt_real_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : IsProper f) (yStar : H) {m : ℝ}
    (hm : (m : EReal) < fenchelConjugate (innerₗ H) f yStar) :
    ∃ z : H, f z ≠ ⊤ ∧ m < ⟪z, yStar⟫_ℝ - (f z).toReal := by
  rw [fenchelConjugate_apply, lt_iSup_iff] at hm; obtain ⟨z, hz⟩ := hm
  have hz_nt : f z ≠ ⊤ := fun ht ↦ by rw [ht, EReal.sub_top] at hz; exact not_lt_bot hz
  rw [← EReal.coe_toReal hz_nt (hf.ne_bot z), ← EReal.coe_sub, EReal.coe_lt_coe_iff,
    innerₗ_apply_apply] at hz
  exact ⟨z, hz_nt, hz⟩

/-! ### Quadrature-Weighted Nodal Hilbert Space & Duality API -/

/-- Space-time composite `k`-point Gauss–Legendre node index type. -/
abbrev STNodeIdx (d N_T N_s k : ℕ) := (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k))

/-- Spatial composite `k`-point Gauss–Legendre node index type. -/
abbrev SNodeIdx (d N_s k : ℕ) := (Fin d → Fin N_s) × (Fin d → Fin k)

/-- Quadrature-weighted finite product Hilbert space with `⟪x, y⟫ = ∑ i, w i * ⟪x i, y i⟫`. -/
structure WeightedPiL2 {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) (E : Type*) where
  /-- Underlying indexed family of nodal values. -/
  toFun : ι → E

namespace WeightedPiL2

section VectorSpace
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i} {E : Type*}

/-- Function extensionality on `WeightedPiL2`. -/
@[ext] theorem ext {x y : WeightedPiL2 w hw E} (h : ∀ i, x.toFun i = y.toFun i) : x = y := by
  cases x; cases y; congr; exact funext h

/-- Pointwise zero vector in `WeightedPiL2`. -/
instance instZero [Zero E] : Zero (WeightedPiL2 w hw E) := ⟨⟨0⟩⟩
/-- Pointwise vector addition in `WeightedPiL2`. -/
instance instAdd [Add E] : Add (WeightedPiL2 w hw E) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
/-- Pointwise negation in `WeightedPiL2`. -/
instance instNeg [Neg E] : Neg (WeightedPiL2 w hw E) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
/-- Pointwise subtraction in `WeightedPiL2`. -/
instance instSub [Sub E] : Sub (WeightedPiL2 w hw E) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
/-- Pointwise real scalar multiplication in `WeightedPiL2`. -/
instance instSMul [SMul ℝ E] : SMul ℝ (WeightedPiL2 w hw E) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp, grind =] theorem zero_toFun [Zero E] (i : ι) : (0 : WeightedPiL2 w hw E).toFun i = 0 := rfl
@[simp, grind =] theorem add_toFun [Add E] (x y : WeightedPiL2 w hw E) (i : ι) :
    (x + y).toFun i = x.toFun i + y.toFun i := rfl
@[simp, grind =] theorem neg_toFun [Neg E] (x : WeightedPiL2 w hw E) (i : ι) :
    (-x).toFun i = -x.toFun i := rfl
@[simp, grind =] theorem sub_toFun [Sub E] (x y : WeightedPiL2 w hw E) (i : ι) :
    (x - y).toFun i = x.toFun i - y.toFun i := rfl
@[simp, grind =] theorem smul_toFun [SMul ℝ E] (c : ℝ) (x : WeightedPiL2 w hw E) (i : ι) :
    (c • x).toFun i = c • x.toFun i := rfl

/-- Additive abelian group structure on `WeightedPiL2`. -/
instance instAddCommGroup [AddCommGroup E] : AddCommGroup (WeightedPiL2 w hw E) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Real vector space structure on `WeightedPiL2`. -/
instance instModule [AddCommGroup E] [Module ℝ E] : Module ℝ (WeightedPiL2 w hw E) where
  one_smul _ := ext fun _ ↦ one_smul _ _; mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _; smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ ↦ zero_smul _ _

end VectorSpace

section InnerProduct
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product core for `WeightedPiL2 w hw E`. -/
@[implicit_reducible]
def core : InnerProductSpace.Core ℝ (WeightedPiL2 w hw E) where
  inner x y := ∑ i : ι, w i * ⟪x.toFun i, y.toFun i⟫_ℝ
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le real_inner_self_nonneg
  add_left x y z := by simp [inner_add_left, mul_add, Finset.sum_add_distrib]
  smul_left x y c := by simp [real_inner_smul_left, Finset.mul_sum, mul_left_comm]
  definite x hx := ext fun i ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw j).le real_inner_self_nonneg).mp hx i (Finset.mem_univ i)
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hw i).ne')

/-- Quadrature-weighted inner product instance on `WeightedPiL2`. -/
instance instInner : Inner ℝ (WeightedPiL2 w hw E) := core.toInner
/-- Normed additive group instance on `WeightedPiL2`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedPiL2 w hw E) :=
  core.toNormedAddCommGroup
/-- Real inner product space instance on `WeightedPiL2`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (WeightedPiL2 w hw E) :=
  InnerProductSpace.ofCore core.toCore

@[simp] theorem inner_eq (x y : WeightedPiL2 w hw E) :
    ⟪x, y⟫_ℝ = ∑ i : ι, w i * ⟪x.toFun i, y.toFun i⟫_ℝ := rfl

@[simp] theorem norm_sq_eq (x : WeightedPiL2 w hw E) :
    ‖x‖ ^ 2 = ∑ i : ι, w i * ‖x.toFun i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; simp only [real_inner_self_eq_norm_sq]

/-- Linear equivalence `WeightedPiL2 w hw E ≃ₗ[ℝ] PiLp 2 (fun _ : ι ↦ E)` via `√(w i)`. -/
def toPiLp : WeightedPiL2 w hw E ≃ₗ[ℝ] PiLp 2 (fun _ : ι ↦ E) where
  toFun x := WithLp.toLp 2 (fun i ↦ √(w i) • x.toFun i)
  invFun y := ⟨fun i ↦ (√(w i))⁻¹ • y i⟩
  left_inv x := ext fun i ↦ by
    change (√(w i))⁻¹ • (√(w i) • x.toFun i) = x.toFun i
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne', one_smul]
  right_inv y := by
    apply WithLp.ofLp_injective (p := 2); ext i
    change √(w i) • ((√(w i))⁻¹ • y.ofLp i) = y.ofLp i
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne', one_smul]
  map_add' x y := by
    apply WithLp.ofLp_injective (p := 2); ext i
    change √(w i) • (x.toFun i + y.toFun i) = √(w i) • x.toFun i + √(w i) • y.toFun i
    exact smul_add _ _ _
  map_smul' c x := by
    apply WithLp.ofLp_injective (p := 2); ext i
    change √(w i) • (c • x.toFun i) = c • (√(w i) • x.toFun i)
    exact smul_comm _ _ _

/-- `toPiLp` preserves norms. -/
theorem norm_toPiLp (x : WeightedPiL2 w hw E) : ‖toPiLp x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq,
    PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ E) (toPiLp x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖√(w i) • x.toFun i‖ ^ 2 = w i * ‖x.toFun i‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw i).le]

/-- Isometric equivalence `WeightedPiL2 w hw E ≃ᵢ PiLp 2 (fun _ : ι ↦ E)`. -/
def toPiLpIsometry : WeightedPiL2 w hw E ≃ᵢ PiLp 2 (fun _ : ι ↦ E) where
  toEquiv := toPiLp.toEquiv
  isometry_toFun := AddMonoidHomClass.isometry_of_norm toPiLp norm_toPiLp

/-- Continuity of nodal coordinate evaluation on `WeightedPiL2`. -/
theorem continuous_toFun_apply (i : ι) :
    Continuous (fun x : WeightedPiL2 w hw E ↦ x.toFun i) := by
  have heq : (fun x : WeightedPiL2 w hw E ↦ x.toFun i) =
      fun x ↦ (√(w i))⁻¹ • (toPiLp x i) := funext fun x ↦ by
    change x.toFun i = (√(w i))⁻¹ • (√(w i) • x.toFun i)
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne', one_smul]
  rw [heq]; exact ((PiLp.continuous_apply 2 (fun _ : ι ↦ E) i).comp
    toPiLpIsometry.continuous).const_smul _

/-- Completeness of `WeightedPiL2 w hw E` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (WeightedPiL2 w hw E) :=
  (toPiLpIsometry.completeSpace_iff).mpr inferInstance

/-- Finite-dimensionality of `WeightedPiL2 w hw E` when `E` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (WeightedPiL2 w hw E) := toPiLp.symm.finiteDimensional

end InnerProduct
end WeightedPiL2

/-- Weighted sum functional `∑ i, w i * φ i (x i)` on `WeightedPiL2 w hw E`. -/
def weightedSumEReal {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {E : Type*} (φ : ι → E → EReal) (x : WeightedPiL2 w hw E) : EReal :=
  ∑ i : ι, ((w i : ℝ) : EReal) * φ i (x.toFun i)

/-- Definitional unfolding of `weightedSumEReal`. -/
theorem weightedSumEReal_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {E : Type*} (φ : ι → E → EReal) (x : WeightedPiL2 w hw E) :
    weightedSumEReal w hw φ x = ∑ i : ι, ((w i : ℝ) : EReal) * φ i (x.toFun i) := rfl

@[simp, grind =] theorem weightedSumEReal_apply {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {E : Type*} (φ : ι → E → EReal) (x : WeightedPiL2 w hw E) :
    weightedSumEReal w hw φ x = ∑ i : ι, ((w i : ℝ) : EReal) * φ i (x.toFun i) := rfl

/-- `weightedSumEReal` never takes the value `⊥` when no component takes `⊥`. -/
theorem weightedSumEReal_ne_bot {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    {E : Type*} {φ : ι → E → EReal} (hφ : ∀ i z, φ i z ≠ ⊥) (x : WeightedPiL2 w hw E) :
    weightedSumEReal w hw φ x ≠ ⊥ :=
  Finset.sum_induction _ (fun a ↦ a ≠ ⊥)
    (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp) fun i _ ↦
    coe_mul_ereal_ne_bot (hw i) (hφ i (x.toFun i))

/-- Properness of `weightedSumEReal` when every nodal functional is proper. -/
theorem isProper_weightedSumEReal {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    {E : Type*} {φ : ι → E → EReal} (hφ : ∀ i, IsProper (φ i)) :
    IsProper (weightedSumEReal w hw φ) := by
  choose x₀ hx₀ using fun i ↦ (hφ i).exists_ne_top
  refine isProper_iff.mpr ⟨weightedSumEReal_ne_bot fun i ↦ (hφ i).ne_bot, ⟨x₀⟩, ?_⟩
  refine Finset.sum_induction _ (fun a ↦ a ≠ ⊤) (fun a b ha hb ↦ ?_) (by simp) fun i _ ↦
    coe_mul_ereal_ne_top (hw i) (hx₀ i)
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

/-- Epigraph convexity of `weightedSumEReal` when every nodal functional has convex epigraph. -/
theorem convex_epigraph_weightedSumEReal {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ι → E → EReal} (hφ : ∀ i, IsProper (φ i))
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | φ i q.1 ≤ q.2}) :
    Convex ℝ {q : WeightedPiL2 w hw E × ℝ | weightedSumEReal w hw φ q.1 ≤ q.2} := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  change weightedSumEReal w hw φ x₁ ≤ (y₁ : EReal) at h₁
  change weightedSumEReal w hw φ x₂ ≤ (y₂ : EReal) at h₂
  change weightedSumEReal w hw φ (a • x₁ + b • x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  have hfin : ∀ {x : WeightedPiL2 w hw E} {y : ℝ}, weightedSumEReal w hw φ x ≤ (y : EReal) →
      ∀ i, φ i (x.toFun i) ≠ ⊤ := fun {x y} hxy i htop ↦
    not_le.mpr (EReal.coe_lt_top y) (ereal_sum_eq_top_of_mem
      (fun j _ ↦ coe_mul_ereal_ne_bot (hw j) ((hφ j).ne_bot _)) (Finset.mem_univ i)
      (by rw [htop, EReal.coe_mul_top_of_pos (hw i)]) ▸ hxy)
  have hfin₁ := hfin h₁; have hfin₂ := hfin h₂
  have hsum_real : ∀ {x : WeightedPiL2 w hw E} {y : ℝ} (hf : ∀ i, φ i (x.toFun i) ≠ ⊤),
      weightedSumEReal w hw φ x ≤ (y : EReal) → ∑ i, w i * (φ i (x.toFun i)).toReal ≤ y := by
    intro x y hf hxy; change ∑ i, ((w i : ℝ) : EReal) * φ i (x.toFun i) ≤ (y : EReal) at hxy
    have hsum_eq : ∑ i, ((w i : ℝ) : EReal) * φ i (x.toFun i) =
        ((∑ i, w i * (φ i (x.toFun i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← EReal.coe_toReal (hf i) ((hφ i).ne_bot _)]
      exact (EReal.coe_mul _ _).symm
    rw [hsum_eq, EReal.coe_le_coe_iff] at hxy; exact hxy
  rw [weightedSumEReal_apply]
  calc ∑ i, ((w i : ℝ) : EReal) * φ i ((a • x₁ + b • x₂).toFun i)
      ≤ ∑ i, ((w i : ℝ) : EReal) *
          ((a * (φ i (x₁.toFun i)).toReal + b * (φ i (x₂.toFun i)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((hconv i) (x := (x₁.toFun i, (φ i (x₁.toFun i)).toReal))
            (show φ i (x₁.toFun i) ≤ (φ i (x₁.toFun i)).toReal from
              (EReal.coe_toReal (hfin₁ i) ((hφ i).ne_bot _)).ge)
            (y := (x₂.toFun i, (φ i (x₂.toFun i)).toReal))
            (show φ i (x₂.toFun i) ≤ (φ i (x₂.toFun i)).toReal from
              (EReal.coe_toReal (hfin₂ i) ((hφ i).ne_bot _)).ge) ha hb hab)
          (EReal.coe_nonneg.mpr (hw i).le)
    _ ≤ ((a * y₁ + b * y₂ : ℝ) : EReal) := by
        simp_rw [← EReal.coe_mul, ← ereal_coe_sum, EReal.coe_le_coe_iff, mul_add,
          Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]
        nlinarith [hsum_real hfin₁ h₁, hsum_real hfin₂ h₂]

/-- Lower semicontinuity of `weightedSumEReal` when every nodal functional is proper and LSC. -/
theorem lowerSemicontinuous_weightedSumEReal {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ι → E → EReal} (hφ : ∀ i, IsProper (φ i))
    (hlsc : ∀ i, LowerSemicontinuous (φ i)) :
    LowerSemicontinuous (weightedSumEReal w hw φ) := by
  classical
  change LowerSemicontinuous (fun x : WeightedPiL2 w hw E ↦
    ∑ i ∈ Finset.univ, ((w i : ℝ) : EReal) * φ i (x.toFun i))
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact lsc_ereal_add (lowerSemicontinuous_coe_mul_ereal (hw a)
        ((hlsc a).comp (WeightedPiL2.continuous_toFun_apply a))) ih
      (fun x ↦ coe_mul_ereal_ne_bot (hw a) ((hφ a).ne_bot _))
      (fun x ↦ Finset.sum_induction _ (fun z ↦ z ≠ ⊥)
        (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp)
        fun i _ ↦ coe_mul_ereal_ne_bot (hw i) ((hφ i).ne_bot _))

/-- Exact nodal Fenchel conjugate decoupling on `WeightedPiL2 w hw E`. -/
theorem fenchelConjugate_weightedSumEReal {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : ι → E → EReal}
    (hφ : ∀ i, IsProper (φ i)) (xStar : WeightedPiL2 w hw E) :
    fenchelConjugate (innerₗ (WeightedPiL2 w hw E)) (weightedSumEReal w hw φ) xStar =
      ∑ i : ι, ((w i : ℝ) : EReal) * fenchelConjugate (innerₗ E) (φ i) (xStar.toFun i) := by
  classical
  choose x₀ hx₀ using fun i ↦ (hφ i).exists_ne_top
  have hterm : ∀ (x : WeightedPiL2 w hw E),
      (innerₗ (WeightedPiL2 w hw E) x xStar : EReal) - weightedSumEReal w hw φ x =
        ∑ i : ι, ((w i : ℝ) : EReal) *
          ((innerₗ E (x.toFun i) (xStar.toFun i) : EReal) - φ i (x.toFun i)) := by
    intro x; by_cases hex : ∃ i, φ i (x.toFun i) = ⊤
    · obtain ⟨i₀, hi₀⟩ := hex
      change (⟪x, xStar⟫_ℝ : EReal) - ∑ i, ((w i : ℝ) : EReal) * φ i (x.toFun i) = _
      rw [ereal_sum_eq_top_of_mem (fun i _ ↦ coe_mul_ereal_ne_bot (hw i) ((hφ i).ne_bot _))
          (Finset.mem_univ i₀) (by rw [hi₀, EReal.coe_mul_top_of_pos (hw i₀)]),
        EReal.sub_top, ereal_sum_eq_bot_of_mem (Finset.mem_univ i₀)
          (by rw [hi₀, EReal.sub_top, EReal.coe_mul_bot_of_pos (hw i₀)])]
    · push Not at hex
      change (⟪x, xStar⟫_ℝ : EReal) - ∑ i, ((w i : ℝ) : EReal) * φ i (x.toFun i) = _
      have hsum2 : ∑ i, ((w i : ℝ) : EReal) * φ i (x.toFun i) =
          ((∑ i, w i * (φ i (x.toFun i)).toReal : ℝ) : EReal) := by
        rw [ereal_coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [← EReal.coe_toReal (hex i) ((hφ i).ne_bot _)]
        exact (EReal.coe_mul _ _).symm
      rw [WeightedPiL2.inner_eq, hsum2, ← EReal.coe_sub, ← Finset.sum_sub_distrib, ereal_coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [← EReal.coe_toReal (hex i) ((hφ i).ne_bot _)]
      rw [← EReal.coe_sub, ← EReal.coe_mul, innerₗ_apply_apply, EReal.coe_eq_coe_iff]; ring
  refine le_antisymm (fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [hterm x]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_fenchelConjugate (innerₗ E) (φ i) (x.toFun i) (xStar.toFun i))
      (EReal.coe_nonneg.mpr (hw i).le)
  · suffices hle : ∀ (S : Finset ι) (y₀ : ι → E), (∀ i ∉ S, φ i (y₀ i) ≠ ⊤) →
        (∑ i ∈ S, ((w i : ℝ) : EReal) * fenchelConjugate (innerₗ E) (φ i) (xStar.toFun i)) +
          ((∑ i ∈ Finset.univ \ S,
            w i * (innerₗ E (y₀ i) (xStar.toFun i) - (φ i (y₀ i)).toReal) : ℝ) : EReal) ≤
          fenchelConjugate (innerₗ (WeightedPiL2 w hw E)) (weightedSumEReal w hw φ) xStar by
      simpa using hle Finset.univ x₀ (by simp)
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro y₀ hy₀; simp only [Finset.sum_empty, zero_add, Finset.sdiff_empty]
      have hsub := sub_le_fenchelConjugate (innerₗ _) (weightedSumEReal w hw φ) ⟨y₀⟩ xStar
      rw [hterm ⟨y₀⟩] at hsub; refine le_trans ?_ hsub
      rw [ereal_coe_sum]; refine Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ?_
      have hφ_eq : φ i (y₀ i) = ((φ i (y₀ i)).toReal : EReal) :=
        (EReal.coe_toReal (hy₀ i (Finset.notMem_empty i)) ((hφ i).ne_bot _)).symm
      apply le_of_eq; conv_rhs => rw [hφ_eq, ← EReal.coe_sub, ← EReal.coe_mul]
    | @insert a S ha ih =>
      intro y₀ hy₀; rw [Finset.sum_insert ha, add_assoc]
      by_cases hS_top : ∑ i ∈ S, ((w i : ℝ) : EReal) *
          fenchelConjugate (innerₗ E) (φ i) (xStar.toFun i) = ⊤
      · have h0 := ih (Function.update y₀ a (x₀ a)) fun i hi ↦ by
          by_cases hia : i = a
          · subst hia; simpa using hx₀ i
          · simpa [hia] using hy₀ i fun hm ↦ hi (Finset.mem_of_mem_insert_of_ne hm hia)
        rw [hS_top, EReal.top_add_coe] at h0; rw [top_le_iff.mp h0]; exact le_top
      · have hS_nb : ∑ i ∈ S, ((w i : ℝ) : EReal) *
            fenchelConjugate (innerₗ E) (φ i) (xStar.toFun i) ≠ ⊥ :=
          Finset.sum_induction _ (fun z ↦ z ≠ ⊥)
            (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp) fun i _ ↦
            coe_mul_ereal_ne_bot (hw i) (fenchelConjugate_ne_bot (innerₗ E) (hx₀ i)
              (xStar.toFun i))
        set B := (∑ i ∈ S, ((w i : ℝ) : EReal) *
          fenchelConjugate (innerₗ E) (φ i) (xStar.toFun i)).toReal
        have hB_eq : ∑ i ∈ S, ((w i : ℝ) : EReal) *
            fenchelConjugate (innerₗ E) (φ i) (xStar.toFun i) = (B : EReal) :=
          (EReal.coe_toReal hS_top hS_nb).symm
        set C := (∑ i ∈ Finset.univ \ insert a S,
          w i * (innerₗ E (y₀ i) (xStar.toFun i) - (φ i (y₀ i)).toReal)) + B
        rw [hB_eq, add_comm (B : EReal), ← EReal.coe_add,
          ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot C)) (.inl (EReal.coe_ne_top C))]
        have hfc_nb := fenchelConjugate_ne_bot (innerₗ _)
          ((isProper_weightedSumEReal (w := w) (hw := hw) hφ).exists_ne_top.choose_spec) xStar
        by_cases hfc_top : fenchelConjugate (innerₗ (WeightedPiL2 w hw E))
            (weightedSumEReal w hw φ) xStar = ⊤
        · rw [hfc_top, EReal.top_sub_coe]; exact le_top
        · set R := (fenchelConjugate (innerₗ (WeightedPiL2 w hw E))
            (weightedSumEReal w hw φ) xStar).toReal
          have hR_eq : fenchelConjugate (innerₗ (WeightedPiL2 w hw E))
              (weightedSumEReal w hw φ) xStar = (R : EReal) :=
            (EReal.coe_toReal hfc_top hfc_nb).symm
          rw [hR_eq, ← EReal.coe_sub]
          have hbound : ∀ y : ℝ, (y : EReal) < fenchelConjugate (innerₗ E) (φ a) (xStar.toFun a) →
              w a * y ≤ R - C := by
            intro y hy; obtain ⟨za, hza_nt, hza⟩ :=
              fenchelConjugate_lt_real_witness (hφ a) (xStar.toFun a) hy
            have hstep := ih (Function.update y₀ a za) fun i hi ↦ by
              by_cases hia : i = a
              · subst hia; simpa using hza_nt
              · simpa [hia] using hy₀ i fun hm ↦ hi (Finset.mem_of_mem_insert_of_ne hm hia)
            have hsdiff : Finset.univ \ S = insert a (Finset.univ \ insert a S) := by
              ext i; by_cases hia : i = a <;> simp [hia, ha]
            rw [hsdiff, Finset.sum_insert (by simp : a ∉ Finset.univ \ insert a S), hB_eq, hR_eq,
              Function.update_self] at hstep
            have hrest : ∑ i ∈ Finset.univ \ insert a S,
                w i * (innerₗ E (Function.update y₀ a za i) (xStar.toFun i) -
                  (φ i (Function.update y₀ a za i)).toReal) =
                ∑ i ∈ Finset.univ \ insert a S,
                  w i * (innerₗ E (y₀ i) (xStar.toFun i) - (φ i (y₀ i)).toReal) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hia : i ≠ a := fun h ↦ by simp [h] at hi
                simp [hia]
            rw [hrest, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
            dsimp only [C]; nlinarith [hw a]
          have ha_fc_nb := fenchelConjugate_ne_bot (innerₗ E) (hx₀ a) (xStar.toFun a)
          by_cases ha_fc_top : fenchelConjugate (innerₗ E) (φ a) (xStar.toFun a) = ⊤
          · exfalso
            have hb1 := hbound ((R - C) / w a + 1) (by rw [ha_fc_top]; exact EReal.coe_lt_top _)
            rw [mul_add, mul_div_cancel₀ _ (hw a).ne', mul_one] at hb1; linarith [hw a]
          · rw [← EReal.coe_toReal ha_fc_top ha_fc_nb, ← EReal.coe_mul, EReal.coe_le_coe_iff,
              ← le_div_iff₀' (hw a)]
            refine le_of_forall_lt_imp_le_of_dense fun y hy ↦
              (le_div_iff₀' (hw a)).mpr (hbound y ?_)
            rw [← EReal.coe_toReal ha_fc_top ha_fc_nb, EReal.coe_lt_coe_iff]; exact hy

/-- Exact nodal Moreau–proximal decoupling on `WeightedPiL2 w hw E`. -/
theorem proximalMap_weightedSumEReal {ι : Type*} [Fintype ι] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : ι → E → EReal} (hφ : ∀ i, IsProper (φ i))
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | φ i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (φ i)) {r : ℝ≥0} (hr : 0 < r)
    (xBar : WeightedPiL2 w hw E) :
    proximalMap (weightedSumEReal w hw φ) r ((r : ℝ) • xBar) =
      ⟨fun i ↦ proximalMap (φ i) r ((r : ℝ) • xBar.toFun i)⟩ := by
  have hΦ_prop := isProper_weightedSumEReal (w := w) (hw := hw) hφ
  have hΦ_conv := convex_epigraph_weightedSumEReal (w := w) (hw := hw) hφ hconv
  have hΦ_lsc := lowerSemicontinuous_weightedSumEReal (w := w) (hw := hw) hφ hlsc
  refine ((eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ_prop hΦ_conv hΦ_lsc hr).mpr ?_).symm
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
  simp only [coe_edist_sq_div_eq_coe_dist_sq_div hr, dist_eq_norm, norm_sub_rev ((r : ℝ) • xBar)]
  have hdecomp : ∀ u : WeightedPiL2 w hw E,
      weightedSumEReal w hw φ u + ((‖u - (r : ℝ) • xBar‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal) =
        ∑ i : ι, ((w i : ℝ) : EReal) *
          (φ i (u.toFun i) +
            ((‖u.toFun i - (r : ℝ) • xBar.toFun i‖ ^ 2 / (2 * (r : ℝ)) : ℝ) : EReal)) := by
    intro u; dsimp only [weightedSumEReal]
    rw [WeightedPiL2.norm_sq_eq, Finset.sum_div, ereal_coe_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    induction hφi : φ i (u.toFun i) using EReal.rec with
    | bot => exact absurd hφi ((hφ i).ne_bot _)
    | top => simp [EReal.coe_mul_top_of_pos (hw i)]
    | coe y =>
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff,
        WeightedPiL2.sub_toFun, WeightedPiL2.smul_toFun]; ring
  rw [hdecomp, hdecomp]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (hw i).le)
  have hi := (eq_proximalMap_iff_mem_moreauYosidaResolvent (hφ i) (hconv i) (hlsc i) hr
    (x := (r : ℝ) • xBar.toFun i)
    (p := proximalMap (φ i) r ((r : ℝ) • xBar.toFun i))).mp rfl
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hi
  dsimp only
  simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hr, dist_eq_norm,
    norm_sub_rev ((r : ℝ) • xBar.toFun i)] using hi (z.toFun i)

/-- Separable Fenchel conjugate on an `L^2` Hilbert product `WithLp 2 (H₁ × H₂)`. -/
theorem fenchelConjugate_withLp_prod_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : IsProper f) (hg : IsProper g)
    (zStar : WithLp 2 (H₁ × H₂)) :
    fenchelConjugate (innerₗ (WithLp 2 (H₁ × H₂))) (fun z ↦ f z.ofLp.1 + g z.ofLp.2) zStar =
      fenchelConjugate (innerₗ H₁) f zStar.ofLp.1 +
      fenchelConjugate (innerₗ H₂) g zStar.ofLp.2 := by
  obtain ⟨u₀, hu₀⟩ := hf.exists_ne_top; obtain ⟨v₀, hv₀⟩ := hg.exists_ne_top
  set fc₁ := fenchelConjugate (innerₗ H₁) f zStar.ofLp.1
  set fc₂ := fenchelConjugate (innerₗ H₂) g zStar.ofLp.2
  have hnb1 : fc₁ ≠ ⊥ := fenchelConjugate_ne_bot (innerₗ H₁) hu₀ zStar.ofLp.1
  have hnb2 : fc₂ ≠ ⊥ := fenchelConjugate_ne_bot (innerₗ H₂) hv₀ zStar.ofLp.2
  have huv₀ : (fun z : WithLp 2 (H₁ × H₂) ↦ f z.ofLp.1 + g z.ofLp.2)
      (WithLp.toLp 2 (u₀, v₀)) ≠ ⊤ := by
    dsimp; induction hfu : f u₀ using EReal.rec <;> induction hgv : g v₀ using EReal.rec <;>
      simp_all [← EReal.coe_add]
  have hfc_nb := fenchelConjugate_ne_bot (innerₗ (WithLp 2 (H₁ × H₂)))
    (f := fun z : WithLp 2 (H₁ × H₂) ↦ f z.ofLp.1 + g z.ofLp.2) huv₀ zStar
  refine le_antisymm (fenchelConjugate_le (innerₗ _) fun z ↦ ?_) ?_
  · have hsub_eq : (innerₗ (WithLp 2 (H₁ × H₂)) z zStar : EReal) - (f z.ofLp.1 + g z.ofLp.2) =
        ((innerₗ H₁ z.ofLp.1 zStar.ofLp.1 : EReal) - f z.ofLp.1) +
        ((innerₗ H₂ z.ofLp.2 zStar.ofLp.2 : EReal) - g z.ofLp.2) := by
      simp only [innerₗ_apply_apply, WithLp.prod_inner_apply]
      induction hfz : f z.ofLp.1 using EReal.rec with
      | bot => exact absurd hfz (hf.ne_bot _)
      | top => simp [EReal.top_add_of_ne_bot (hg.ne_bot _), EReal.sub_top, EReal.bot_add]
      | coe a =>
        induction hgz : g z.ofLp.2 using EReal.rec with
        | bot => exact absurd hgz (hg.ne_bot _)
        | top => simp [EReal.sub_top, EReal.add_bot]
        | coe b => simp [← EReal.coe_add, ← EReal.coe_sub]; ring
    rw [hsub_eq]; exact add_le_add (sub_le_fenchelConjugate (innerₗ H₁) f z.ofLp.1 zStar.ofLp.1)
      (sub_le_fenchelConjugate (innerₗ H₂) g z.ofLp.2 zStar.ofLp.2)
  · by_cases hfc_top :
        fenchelConjugate (innerₗ (WithLp 2 (H₁ × H₂))) (fun z ↦ f z.ofLp.1 + g z.ofLp.2) zStar = ⊤
    · rw [hfc_top]; exact le_top
    · set R := (fenchelConjugate (innerₗ (WithLp 2 (H₁ × H₂)))
        (fun z ↦ f z.ofLp.1 + g z.ofLp.2) zStar).toReal
      have hR_eq : fenchelConjugate (innerₗ (WithLp 2 (H₁ × H₂)))
          (fun z ↦ f z.ofLp.1 + g z.ofLp.2) zStar = (R : EReal) :=
        (EReal.coe_toReal hfc_top hfc_nb).symm
      have hpair : ∀ (z₁ : H₁) (z₂ : H₂), f z₁ ≠ ⊤ → g z₂ ≠ ⊤ →
          (⟪z₁, zStar.ofLp.1⟫_ℝ - (f z₁).toReal) + (⟪z₂, zStar.ofLp.2⟫_ℝ - (g z₂).toReal) ≤ R := by
        intro z₁ z₂ hz₁ hz₂
        have hsub := sub_le_fenchelConjugate (innerₗ (WithLp 2 (H₁ × H₂)))
          (fun z ↦ f z.ofLp.1 + g z.ofLp.2) (WithLp.toLp 2 (z₁, z₂)) zStar
        rw [hR_eq, innerₗ_apply_apply, WithLp.prod_inner_apply] at hsub
        rw [← EReal.coe_toReal hz₁ (hf.ne_bot z₁), ← EReal.coe_toReal hz₂ (hg.ne_bot z₂),
          ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub; linarith
      have h1_nt : fc₁ ≠ ⊤ := fun htop ↦ by
        obtain ⟨z₁, hz₁_nt, hz₁⟩ := fenchelConjugate_lt_real_witness hf zStar.ofLp.1
          (m := R - (⟪v₀, zStar.ofLp.2⟫_ℝ - (g v₀).toReal) + 1)
          (by change (_ : EReal) < fc₁; rw [htop]; exact EReal.coe_lt_top _)
        linarith [hpair z₁ v₀ hz₁_nt hv₀]
      have h2_nt : fc₂ ≠ ⊤ := fun htop ↦ by
        obtain ⟨z₂, hz₂_nt, hz₂⟩ := fenchelConjugate_lt_real_witness hg zStar.ofLp.2
          (m := R - (⟪u₀, zStar.ofLp.1⟫_ℝ - (f u₀).toReal) + 1)
          (by change (_ : EReal) < fc₂; rw [htop]; exact EReal.coe_lt_top _)
        linarith [hpair u₀ z₂ hu₀ hz₂_nt]
      have h1_eq : fc₁ = (fc₁.toReal : EReal) := (EReal.coe_toReal h1_nt hnb1).symm
      have h2_eq : fc₂ = (fc₂.toReal : EReal) := (EReal.coe_toReal h2_nt hnb2).symm
      rw [hR_eq, h1_eq, h2_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_lt fun y hy ↦ ?_
      set ε := (fc₁.toReal + fc₂.toReal - y) / 2
      have hlt1 : ((fc₁.toReal - ε : ℝ) : EReal) < fenchelConjugate (innerₗ H₁) f zStar.ofLp.1 := by
        change ((fc₁.toReal - ε : ℝ) : EReal) < fc₁; conv_rhs => rw [h1_eq]
        rw [EReal.coe_lt_coe_iff]; dsimp only [ε]; linarith
      have hlt2 : ((fc₂.toReal - ε : ℝ) : EReal) < fenchelConjugate (innerₗ H₂) g zStar.ofLp.2 := by
        change ((fc₂.toReal - ε : ℝ) : EReal) < fc₂; conv_rhs => rw [h2_eq]
        rw [EReal.coe_lt_coe_iff]; dsimp only [ε]; linarith
      obtain ⟨z₁, hz₁_nt, hz₁⟩ := fenchelConjugate_lt_real_witness hf zStar.ofLp.1 hlt1
      obtain ⟨z₂, hz₂_nt, hz₂⟩ := fenchelConjugate_lt_real_witness hg zStar.ofLp.2 hlt2
      have h12 := hpair z₁ z₂ hz₁_nt hz₂_nt; dsimp only [ε] at hz₁ hz₂; linarith

/-- Separable Moreau–proximal map on `WithLp 2 (H₁ × H₂)`. -/
theorem proximalMap_withLp_prod_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f : H₁ → EReal} {g : H₂ → EReal} (hf : IsProper f) (hg : IsProper g)
    (hcf : Convex ℝ {q : H₁ × ℝ | f q.1 ≤ q.2}) (hcg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hlf : LowerSemicontinuous f) (hlg : LowerSemicontinuous g)
    {r : ℝ≥0} (hr : 0 < r) (zBar : WithLp 2 (H₁ × H₂)) :
    proximalMap (fun z : WithLp 2 (H₁ × H₂) ↦ f z.ofLp.1 + g z.ofLp.2) r ((r : ℝ) • zBar) =
      WithLp.toLp 2
        (proximalMap f r ((r : ℝ) • zBar.ofLp.1), proximalMap g r ((r : ℝ) • zBar.ofLp.2)) := by
  obtain ⟨u₀, hu₀⟩ := hf.exists_ne_top; obtain ⟨v₀, hv₀⟩ := hg.exists_ne_top
  have hP : IsProper (fun z : WithLp 2 (H₁ × H₂) ↦ f z.ofLp.1 + g z.ofLp.2) :=
    isProper_iff.mpr ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot _, hg.ne_bot _⟩,
      WithLp.toLp 2 (u₀, v₀), by
        dsimp; induction hfu : f u₀ using EReal.rec <;> induction hgv : g v₀ using EReal.rec <;>
          simp_all [← EReal.coe_add]⟩
  have hC : Convex ℝ {q : WithLp 2 (H₁ × H₂) × ℝ | f q.1.ofLp.1 + g q.1.ofLp.2 ≤ q.2} := by
    rintro ⟨x, y₁⟩ hx ⟨y, y₂⟩ hy a b ha hb hab
    change f x.ofLp.1 + g x.ofLp.2 ≤ (y₁ : EReal) at hx
    change f y.ofLp.1 + g y.ofLp.2 ≤ (y₂ : EReal) at hy
    have hfx_nt : f x.ofLp.1 ≠ ⊤ := fun ht ↦
      not_le.mpr (EReal.coe_lt_top y₁)
        (by rw [ht, EReal.top_add_of_ne_bot (hg.ne_bot _)] at hx; exact hx)
    have hgx_nt : g x.ofLp.2 ≠ ⊤ := fun ht ↦
      not_le.mpr (EReal.coe_lt_top y₁)
        (by rw [ht, EReal.add_top_of_ne_bot (hf.ne_bot _)] at hx; exact hx)
    have hfy_nt : f y.ofLp.1 ≠ ⊤ := fun ht ↦
      not_le.mpr (EReal.coe_lt_top y₂)
        (by rw [ht, EReal.top_add_of_ne_bot (hg.ne_bot _)] at hy; exact hy)
    have hgy_nt : g y.ofLp.2 ≠ ⊤ := fun ht ↦
      not_le.mpr (EReal.coe_lt_top y₂)
        (by rw [ht, EReal.add_top_of_ne_bot (hf.ne_bot _)] at hy; exact hy)
    have h1 := hcf (x := (x.ofLp.1, (f x.ofLp.1).toReal))
      (show f x.ofLp.1 ≤ (f x.ofLp.1).toReal from (EReal.coe_toReal hfx_nt (hf.ne_bot _)).ge)
      (y := (y.ofLp.1, (f y.ofLp.1).toReal))
      (show f y.ofLp.1 ≤ (f y.ofLp.1).toReal from (EReal.coe_toReal hfy_nt (hf.ne_bot _)).ge)
      ha hb hab
    have h2 := hcg (x := (x.ofLp.2, (g x.ofLp.2).toReal))
      (show g x.ofLp.2 ≤ (g x.ofLp.2).toReal from (EReal.coe_toReal hgx_nt (hg.ne_bot _)).ge)
      (y := (y.ofLp.2, (g y.ofLp.2).toReal))
      (show g y.ofLp.2 ≤ (g y.ofLp.2).toReal from (EReal.coe_toReal hgy_nt (hg.ne_bot _)).ge)
      ha hb hab
    change f (a • x + b • y).ofLp.1 + g (a • x + b • y).ofLp.2 ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
    refine (add_le_add h1 h2).trans ?_
    rw [← EReal.coe_toReal hfx_nt (hf.ne_bot _), ← EReal.coe_toReal hgx_nt (hg.ne_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hfy_nt (hf.ne_bot _), ← EReal.coe_toReal hgy_nt (hg.ne_bot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    dsimp at hx hy h1 h2 ⊢
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
  have hL : LowerSemicontinuous (fun z : WithLp 2 (H₁ × H₂) ↦ f z.ofLp.1 + g z.ofLp.2) :=
    lsc_ereal_add (hlf.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)))
      (hlg.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))
      (fun _ ↦ hf.ne_bot _) (fun _ ↦ hg.ne_bot _)
  refine ((eq_proximalMap_iff_mem_moreauYosidaResolvent hP hC hL hr).mpr ?_).symm
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
  simp only [coe_edist_sq_div_eq_coe_dist_sq_div hr, dist_eq_norm, norm_sub_rev ((r : ℝ) • zBar)]
  have hnorm : ∀ w : WithLp 2 (H₁ × H₂),
      ‖w - (r : ℝ) • zBar‖ ^ 2 / (2 * (r : ℝ)) =
        ‖w.ofLp.1 - (r : ℝ) • zBar.ofLp.1‖ ^ 2 / (2 * (r : ℝ)) +
        ‖w.ofLp.2 - (r : ℝ) • zBar.ofLp.2‖ ^ 2 / (2 * (r : ℝ)) := fun w ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp; ring
  have hrearr : ∀ (a b : EReal) (c d : ℝ), a ≠ ⊥ → b ≠ ⊥ →
      (a + b) + ((c + d : ℝ) : EReal) = (a + (c : EReal)) + (b + (d : EReal)) := by
    intro a b c d ha hb
    induction a using EReal.rec with
    | bot => exact absurd rfl ha
    | top =>
      rw [EReal.top_add_of_ne_bot hb, EReal.top_add_coe, EReal.top_add_coe,
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hb, EReal.coe_ne_bot d⟩)]
    | coe x =>
      induction b using EReal.rec with
      | bot => exact absurd rfl hb
      | top => simp [EReal.add_top_of_ne_bot]
      | coe y => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hnorm, hnorm, hrearr _ _ _ _ (hf.ne_bot _) (hg.ne_bot _),
    hrearr _ _ _ _ (hf.ne_bot _) (hg.ne_bot _)]
  have h1 := (eq_proximalMap_iff_mem_moreauYosidaResolvent hf hcf hlf hr
    (x := (r : ℝ) • zBar.ofLp.1) (p := proximalMap f r ((r : ℝ) • zBar.ofLp.1))).mp rfl
  have h2 := (eq_proximalMap_iff_mem_moreauYosidaResolvent hg hcg hlg hr
    (x := (r : ℝ) • zBar.ofLp.2) (p := proximalMap g r ((r : ℝ) • zBar.ofLp.2))).mp rfl
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at h1 h2
  change (f (proximalMap f r ((r : ℝ) • zBar.ofLp.1)) +
      ((‖proximalMap f r ((r : ℝ) • zBar.ofLp.1) - (r : ℝ) • zBar.ofLp.1‖ ^ 2 / (2 * (r : ℝ)) : ℝ) :
        EReal)) +
    (g (proximalMap g r ((r : ℝ) • zBar.ofLp.2)) +
      ((‖proximalMap g r ((r : ℝ) • zBar.ofLp.2) - (r : ℝ) • zBar.ofLp.2‖ ^ 2 / (2 * (r : ℝ)) : ℝ) :
        EReal)) ≤ _
  exact add_le_add
    (by simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hr, dist_eq_norm,
          norm_sub_rev ((r : ℝ) • zBar.ofLp.1)] using h1 z.ofLp.1)
    (by simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hr, dist_eq_norm,
          norm_sub_rev ((r : ℝ) • zBar.ofLp.2)] using h2 z.ofLp.2)

end Papers.arxiv_2306_06287

end

end
