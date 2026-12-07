module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v2), https://arxiv.org/abs/2305.05860v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossChains
public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cross-Forms, Weighted Inner Products, and Cross-Laplacians

Hilbert spaces `C^{k,l}(X, w)` of weighted real `(k, l)`-cross-forms on a crossimplicial
bicomplex `X`, elementary and orthonormal cross-form bases, top and bottom cross-coboundary
operators with `δ² = 0`, explicit weighted adjoint formulas, top and bottom cross-Laplacians built
on `ContinuousLinearMap.hodgeLaplacian`, unitary equivalences with
`AbstractSimplicialComplex.hodgeLaplacian`, and diagonal boundary operators `L^B_{k,-1}` and
`L^T_{-1,l}`.

## Main declarations

- `Papers.arxiv_2305_05860.WeightedCrossForm`, `WeightedCrossForm.inner_eq_sum`,
  `WeightedCrossForm.castForm`, `WeightedCrossForm.swapFormEquiv`,
  `WeightedCrossForm.elemForm`, `WeightedCrossForm.orthonormalForm`,
  `WeightedCrossForm.orthonormalFormBasis`, `WeightedCrossForm.finrank_weightedCrossForm`.
- `Papers.arxiv_2305_05860.topCoboundary`, `Papers.arxiv_2305_05860.botCoboundary`,
  `Papers.arxiv_2305_05860.topInCoboundary`, `Papers.arxiv_2305_05860.botInCoboundary`,
  `Papers.arxiv_2305_05860.adjoint_topCoboundary_apply`,
  `Papers.arxiv_2305_05860.adjoint_botCoboundary_apply`,
  `Papers.arxiv_2305_05860.topOutLaplacian`, `Papers.arxiv_2305_05860.topInLaplacian`,
  `Papers.arxiv_2305_05860.topCrossLaplacian`, `Papers.arxiv_2305_05860.botOutLaplacian`,
  `Papers.arxiv_2305_05860.botInLaplacian`, `Papers.arxiv_2305_05860.botCrossLaplacian`.
- `Papers.arxiv_2305_05860.topSimplicialWeight`, `Papers.arxiv_2305_05860.topHilbertEquiv`,
  `Papers.arxiv_2305_05860.topHilbertEquiv_topCrossLaplacian`,
  `Papers.arxiv_2305_05860.botSimplicialWeight`, `Papers.arxiv_2305_05860.botHilbertEquiv`,
  `Papers.arxiv_2305_05860.botHilbertEquiv_botCrossLaplacian`,
  `Papers.arxiv_2305_05860.topCrossLaplacian_neg_one_elemForm`,
  `Papers.arxiv_2305_05860.botCrossLaplacian_neg_one_elemForm`.

## Source correspondence

- `hodge.tex`: cross-forms, elementary forms, weighted inner product, coboundaries, adjoint
  formula, cross-Laplacians, horizontal simplicial Hodge comparison,
  and diagonal boundary operators (`hodge.tex:117-123`).

## Formalization Notes

- In `hodge.tex:122`, the diagonal entries of `L^B_{k,-1}` and `L^T_{-1,l}` equal
  `(w a)⁻¹ * X.degBO w a` and `(w a)⁻¹ * X.degTO w a`, specializing to `degBO` and `degTO` for
  unit weights.
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_05860

/-! ### 1. Weighted cross-form Hilbert spaces and elementary bases -/

/-- Space `C^{k,l}(X, w)` of real `(k, l)`-cross-forms on `X` equipped with a positive weight
system `w`. -/
@[ext]
structure WeightedCrossForm {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w) (k l : ℤ) where
  /-- The underlying coefficient function on `(k, l)`-crossimplices. -/
  toFun : X.Cell k l → ℝ

namespace WeightedCrossForm

section AlgebraicInstances

variable {V₁ V₂ : Type*} {X : CrossBicomplex V₁ V₂}
  {w : ∀ {k l : ℤ}, X.Cell k l → ℝ} {hw : X.IsPositiveWeight w} {k l : ℤ}

instance : CoeFun (WeightedCrossForm X w hw k l) (fun _ ↦ X.Cell k l → ℝ) where
  coe φ := φ.toFun

/-- Function evaluation on `WeightedCrossForm.mk` reduces to function application. -/
@[simp] theorem coe_mk (f : X.Cell k l → ℝ) :
    ((⟨f⟩ : WeightedCrossForm X w hw k l) : X.Cell k l → ℝ) = f := rfl

instance : AddCommGroup (WeightedCrossForm X w hw k l) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.toFun + ψ.toFun⟩
  neg φ := ⟨-φ.toFun⟩
  sub φ ψ := ⟨φ.toFun - ψ.toFun⟩
  nsmul n φ := ⟨n • φ.toFun⟩
  zsmul z φ := ⟨z • φ.toFun⟩
  add_assoc _ _ _ := WeightedCrossForm.ext (add_assoc _ _ _)
  zero_add _ := WeightedCrossForm.ext (zero_add _)
  add_zero _ := WeightedCrossForm.ext (add_zero _)
  nsmul_zero _ := WeightedCrossForm.ext (zero_nsmul _)
  nsmul_succ _ _ := WeightedCrossForm.ext (succ_nsmul _ _)
  zsmul_zero' _ := WeightedCrossForm.ext (zero_zsmul _)
  zsmul_succ' n φ := WeightedCrossForm.ext (SubNegMonoid.zsmul_succ' n φ.toFun)
  zsmul_neg' n φ := WeightedCrossForm.ext (SubNegMonoid.zsmul_neg' n φ.toFun)
  neg_add_cancel _ := WeightedCrossForm.ext (neg_add_cancel _)
  add_comm _ _ := WeightedCrossForm.ext (add_comm _ _)
  sub_eq_add_neg _ _ := WeightedCrossForm.ext (sub_eq_add_neg _ _)

instance : Module ℝ (WeightedCrossForm X w hw k l) where
  smul r φ := ⟨r • φ.toFun⟩
  one_smul _ := WeightedCrossForm.ext (one_smul _ _)
  mul_smul _ _ _ := WeightedCrossForm.ext (mul_smul _ _ _)
  smul_zero _ := WeightedCrossForm.ext (smul_zero _)
  smul_add _ _ _ := WeightedCrossForm.ext (smul_add _ _ _)
  add_smul _ _ _ := WeightedCrossForm.ext (add_smul _ _ _)
  zero_smul _ := WeightedCrossForm.ext (zero_smul _ _)

@[simp] theorem zero_apply (a : X.Cell k l) : (0 : WeightedCrossForm X w hw k l) a = 0 := rfl
@[simp] theorem add_apply (φ ψ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    (φ + ψ) a = φ a + ψ a := rfl
@[simp] theorem neg_apply (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    (-φ) a = -φ a := rfl
@[simp] theorem sub_apply (φ ψ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    (φ - ψ) a = φ a - ψ a := rfl
@[simp] theorem smul_apply (r : ℝ) (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    (r • φ) a = r * φ a := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → WeightedCrossForm X w hw k l)
    (a : X.Cell k l) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  let toAddHom : WeightedCrossForm X w hw k l →+ (X.Cell k l → ℝ) :=
    { toFun := fun φ ↦ φ.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change toAddHom (∑ i ∈ s, f i) a = ∑ i ∈ s, toAddHom (f i) a
  rw [map_sum, Finset.sum_apply]

end AlgebraicInstances

section HilbertStructure

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] {X : CrossBicomplex V₁ V₂}
  {w : ∀ {k l : ℤ}, X.Cell k l → ℝ} {hw : X.IsPositiveWeight w} {k l : ℤ}

instance : Inner ℝ (WeightedCrossForm X w hw k l) :=
  ⟨fun φ ψ ↦ let := Fintype.ofFinite (X.Cell k l); ∑ a : X.Cell k l, w a * φ a * ψ a⟩

/-- Finite sum formula for the weighted inner product on `WeightedCrossForm` (Eq. (6)). -/
@[simp, grind =]
theorem inner_eq_sum (φ ψ : WeightedCrossForm X w hw k l) [Fintype (X.Cell k l)] :
    ⟪φ, ψ⟫_ℝ = ∑ a : X.Cell k l, w a * φ a * ψ a := by
  change ∑ a ∈ @Finset.univ (X.Cell k l) (Fintype.ofFinite (X.Cell k l)), w a * φ a * ψ a = _
  convert rfl

/-- Finsum formula for the weighted inner product on `WeightedCrossForm`. -/
theorem inner_eq_finsum (φ ψ : WeightedCrossForm X w hw k l) :
    ⟪φ, ψ⟫_ℝ = ∑ᶠ a : X.Cell k l, w a * φ a * ψ a := by
  let := Fintype.ofFinite (X.Cell k l); rw [inner_eq_sum, finsum_eq_sum_of_fintype]

/-- Inner product space core for `WeightedCrossForm X w hw k l`. -/
@[instance_reducible]
def innerCore (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    (hw : X.IsPositiveWeight w) (k l : ℤ) :
    InnerProductSpace.Core ℝ (WeightedCrossForm X w hw k l) where
  toInner := inferInstance
  conj_inner_symm φ ψ := by
    let := Fintype.ofFinite (X.Cell k l); simp only [starRingEnd_apply, star_trivial, inner_eq_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  re_inner_nonneg φ := by
    let := Fintype.ofFinite (X.Cell k l); rw [RCLike.re_to_real, inner_eq_sum]
    exact Finset.sum_nonneg fun a _ ↦ mul_assoc (w a) (φ a) (φ a) ▸
      mul_nonneg (hw a).le (mul_self_nonneg (φ a))
  definite φ h := by
    let := Fintype.ofFinite (X.Cell k l); rw [inner_eq_sum] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_assoc (w a) (φ a) (φ a) ▸ mul_nonneg (hw a).le (mul_self_nonneg (φ a))).mp h
    ext a
    exact (mul_eq_zero.mp (mul_assoc (w a) (φ a) (φ a) ▸ hz a (Finset.mem_univ a))).elim
      (fun hwa ↦ absurd hwa (hw a).ne') mul_self_eq_zero.mp
  add_left φ₁ φ₂ ψ := by
    let := Fintype.ofFinite (X.Cell k l)
    simp only [inner_eq_sum, add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  smul_left φ ψ r := by
    let := Fintype.ofFinite (X.Cell k l)
    simp only [inner_eq_sum, smul_apply, starRingEnd_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

instance : NormedAddCommGroup (WeightedCrossForm X w hw k l) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedCrossForm X w hw k l) _ _ _
    (innerCore X w hw k l)

instance : InnerProductSpace ℝ (WeightedCrossForm X w hw k l) :=
  InnerProductSpace.ofCore (innerCore X w hw k l).toCore

instance : FiniteDimensional ℝ (WeightedCrossForm X w hw k l) := by
  let := Fintype.ofFinite (X.Cell k l)
  exact FiniteDimensional.of_injective
    ({ toFun := fun φ ↦ φ.toFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      WeightedCrossForm X w hw k l →ₗ[ℝ] (X.Cell k l → ℝ))
    (fun _ _ h ↦ WeightedCrossForm.ext h)

instance : CompleteSpace (WeightedCrossForm X w hw k l) :=
  FiniteDimensional.completeSpace ℝ (WeightedCrossForm X w hw k l)

end HilbertStructure

section EquivsAndBases

variable {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Linear isometric reindexing equivalence between weighted cross-forms along equal degree
integers `hk : k = k'` and `hl : l = l'`. -/
def castForm [Finite V₁] [Finite V₂] {k k' l l' : ℤ} (hk : k = k') (hl : l = l') :
    WeightedCrossForm X w hw k l ≃ₗᵢ[ℝ] WeightedCrossForm X w hw k' l' where
  toFun φ := ⟨fun b ↦ φ (CrossBicomplex.Cell.cast hk.symm hl.symm b)⟩
  invFun ψ := ⟨fun a ↦ ψ (CrossBicomplex.Cell.cast hk hl a)⟩
  left_inv _ := by subst hk; subst hl; ext a; rfl
  right_inv _ := by subst hk; subst hl; ext b; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := by
    subst hk; subst hl
    change ‖(⟨fun b ↦ φ (CrossBicomplex.Cell.cast rfl rfl b)⟩ : WeightedCrossForm X w hw k l)‖ =
      ‖φ‖
    congr 1

/-- Evaluation of `castForm` at a cell `b`. -/
@[simp] theorem castForm_apply [Finite V₁] [Finite V₂] {k k' l l' : ℤ} (hk : k = k') (hl : l = l')
    (φ : WeightedCrossForm X w hw k l) (b : X.Cell k' l') :
    castForm X w hw hk hl φ b = φ (CrossBicomplex.Cell.cast hk.symm hl.symm b) := rfl

/-- Evaluation of `(castForm X w hw hk hl).symm` at a cell `a`. -/
@[simp] theorem castForm_symm_apply [Finite V₁] [Finite V₂] {k k' l l' : ℤ} (hk : k = k')
    (hl : l = l') (ψ : WeightedCrossForm X w hw k' l') (a : X.Cell k l) :
    (castForm X w hw hk hl).symm ψ a = ψ (CrossBicomplex.Cell.cast hk hl a) := rfl

/-- Weight system transferred to the swapped bicomplex `X.swap`. -/
def swapWeight {l k : ℤ} (b : X.swap.Cell l k) : ℝ :=
  w ((CrossBicomplex.Cell.swapEquiv X k l).symm b)

/-- Positivity of `swapWeight` on `X.swap`. -/
theorem isPositiveWeight_swap (hw : X.IsPositiveWeight w) :
    X.swap.IsPositiveWeight (swapWeight X w) :=
  CrossBicomplex.isPositiveWeight_swap_iff.mpr hw

/-- Evaluation of `swapWeight X w` at a swapped cell `Cell.swap a` equals `w a`. -/
@[simp] theorem swapWeight_swap {k l : ℤ} (a : X.Cell k l) :
    swapWeight X w (CrossBicomplex.Cell.swap a) = w a := rfl

/-- Layer-swap linear isometric equivalence `C^{k,l}(X, w) ≃ₗᵢ[ℝ] C^{l,k}(X.swap, swapWeight)`. -/
def swapFormEquiv [Finite V₁] [Finite V₂] (k l : ℤ) :
    WeightedCrossForm X w hw k l ≃ₗᵢ[ℝ]
      WeightedCrossForm X.swap (swapWeight X w) (isPositiveWeight_swap X w hw) l k where
  toFun φ := ⟨fun b ↦ φ ((CrossBicomplex.Cell.swapEquiv X k l).symm b)⟩
  invFun ψ := ⟨fun a ↦ ψ (CrossBicomplex.Cell.swap a)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := by
    let g : WeightedCrossForm X.swap (swapWeight X w) (isPositiveWeight_swap X w hw) l k :=
      ⟨fun b ↦ φ ((CrossBicomplex.Cell.swapEquiv X k l).symm b)⟩
    change ‖g‖ = ‖φ‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1; simp_rw [inner_eq_finsum]
    exact finsum_comp_equiv (CrossBicomplex.Cell.swapEquiv X k l).symm
      (f := fun a ↦ w a * φ a * φ a)

/-- Evaluation of `swapFormEquiv` at a swapped cell `b`. -/
@[simp] theorem swapFormEquiv_apply [Finite V₁] [Finite V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) (b : X.swap.Cell l k) :
    swapFormEquiv X w hw k l φ b = φ ((CrossBicomplex.Cell.swapEquiv X k l).symm b) := rfl

/-- Evaluation of `swapFormEquiv` at `Cell.swap a` equals `φ a`. -/
theorem swapFormEquiv_apply_swap [Finite V₁] [Finite V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    swapFormEquiv X w hw k l φ (CrossBicomplex.Cell.swap a) = φ a := rfl

/-- Evaluation of `(swapFormEquiv X w hw k l).symm` at a cell `a`. -/
@[simp] theorem swapFormEquiv_symm_apply [Finite V₁] [Finite V₂] {k l : ℤ}
    (ψ : WeightedCrossForm X.swap (swapWeight X w) (isPositiveWeight_swap X w hw) l k)
    (a : X.Cell k l) :
    (swapFormEquiv X w hw k l).symm ψ a = ψ (CrossBicomplex.Cell.swap a) := rfl

/-- Elementary `(k, l)`-cross-form `e_a` taking value `1` on `a` and `0` elsewhere. -/
def elemForm {k l : ℤ} (a : X.Cell k l) : WeightedCrossForm X w hw k l :=
  ⟨by classical exact fun b ↦ if b = a then 1 else 0⟩

/-- `elemForm X w hw a` evaluates to `1` at `a`. -/
@[simp, grind =]
theorem elemForm_apply_self {k l : ℤ} (a : X.Cell k l) : elemForm X w hw a a = 1 := by
  classical
  dsimp only [elemForm, coe_mk]; split_ifs with h <;> [rfl; exact absurd rfl h]

/-- `elemForm X w hw a` vanishes at every cell `b ≠ a`. -/
@[simp, grind =]
theorem elemForm_apply_of_ne {k l : ℤ} {a b : X.Cell k l} (h : b ≠ a) :
    elemForm X w hw a b = 0 := by
  classical
  dsimp only [elemForm, coe_mk]; split_ifs with hba <;> [exact absurd hba h; rfl]

/-- Evaluation formula for `elemForm X w hw a` with an explicit `DecidableEq` instance. -/
theorem elemForm_apply {k l : ℤ} [DecidableEq (X.Cell k l)] (a b : X.Cell k l) :
    elemForm X w hw a b = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [h]

/-- Taking the inner product on the left with `elemForm X w hw a` scales the `a`-coordinate by
`w a`. -/
@[simp, grind =]
theorem inner_elemForm_left [Finite V₁] [Finite V₂] {k l : ℤ} (a : X.Cell k l)
    (φ : WeightedCrossForm X w hw k l) : ⟪elemForm X w hw a, φ⟫_ℝ = w a * φ a := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  rw [inner_eq_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [elemForm_apply_of_ne X w hw hba]
  · simp

/-- Taking the inner product on the right with `elemForm X w hw a` scales the `a`-coordinate by
`w a`. -/
@[simp, grind =]
theorem inner_elemForm_right [Finite V₁] [Finite V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) : ⟪φ, elemForm X w hw a⟫_ℝ = w a * φ a := by
  rw [real_inner_comm, inner_elemForm_left]

/-- Orthogonality relation for elementary cross-forms: `⟪e_a, e_b⟫ = w(a)` if `a = b`, else `0`. -/
theorem elemForm_inner [Finite V₁] [Finite V₂] {k l : ℤ} [DecidableEq (X.Cell k l)]
    (a b : X.Cell k l) :
    ⟪elemForm X w hw a, elemForm X w hw b⟫_ℝ = if a = b then w a else 0 := by
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl, inner_elemForm_left, elemForm_apply_self, mul_one]
  · rw [ite_eq_right h, inner_elemForm_left, elemForm_apply_of_ne X w hw h, mul_zero]

/-- Orthonormal basis vector `u_a = w(a)^{-1/2} e_a` associated to a cell `a`. -/
def orthonormalForm {k l : ℤ} (a : X.Cell k l) : WeightedCrossForm X w hw k l :=
  (Real.sqrt (w a))⁻¹ • elemForm X w hw a

/-- Evaluation of `orthonormalForm X w hw a` at `b`. -/
theorem orthonormalForm_apply {k l : ℤ} [DecidableEq (X.Cell k l)] (a b : X.Cell k l) :
    orthonormalForm X w hw a b = if b = a then (Real.sqrt (w a))⁻¹ else 0 := by
  dsimp only [orthonormalForm]; rw [smul_apply, elemForm_apply]; split_ifs <;> simp

/-- Orthonormality of `orthonormalForm X w hw`. -/
theorem orthonormal_orthonormalForm [Finite V₁] [Finite V₂] (k l : ℤ) :
    Orthonormal ℝ (orthonormalForm X w hw (k := k) (l := l)) := by
  classical
  rw [orthonormal_iff_ite]; intro a b
  dsimp only [orthonormalForm]; rw [real_inner_smul_left, real_inner_smul_right, elemForm_inner]
  split_ifs with h
  · subst h
    have hne : Real.sqrt (w a) ≠ 0 := (Real.sqrt_pos.mpr (hw a)).ne'
    calc (Real.sqrt (w a))⁻¹ * ((Real.sqrt (w a))⁻¹ * w a)
        = (Real.sqrt (w a))⁻¹ * ((Real.sqrt (w a))⁻¹ * (Real.sqrt (w a) * Real.sqrt (w a))) := by
          rw [Real.mul_self_sqrt (hw a).le]
      _ = 1 := by field_simp [hne]
  · simp

/-- Linear isometric isomorphism between `C^{k,l}(X, w)` and `EuclideanSpace ℝ (X.Cell k l)`
given by scaling each `a`-coordinate by `√(w a)`. -/
def toEuclideanSpace [Finite V₁] [Finite V₂] (k l : ℤ) [Fintype (X.Cell k l)] :
    WeightedCrossForm X w hw k l ≃ₗᵢ[ℝ] EuclideanSpace ℝ (X.Cell k l) where
  toFun φ := WithLp.toLp 2 fun a ↦ Real.sqrt (w a) * φ a
  invFun v := ⟨fun a ↦ (Real.sqrt (w a))⁻¹ * v a⟩
  left_inv φ := by ext a; exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hw a)).ne' (φ a)
  right_inv v := by ext a; exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hw a)).ne' (v a)
  map_add' φ ψ := by ext a; simp [mul_add]
  map_smul' r φ := by ext a; simp [mul_left_comm]
  norm_map' φ := by
    change ‖WithLp.toLp 2 (fun a ↦ Real.sqrt (w a) * φ a)‖ = ‖φ‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, inner_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc Real.sqrt (w a) * φ a * (Real.sqrt (w a) * φ a)
        = (Real.sqrt (w a) * Real.sqrt (w a)) * φ a * φ a := by ring
      _ = w a * φ a * φ a := by rw [Real.mul_self_sqrt (hw a).le]

/-- Canonical orthonormal basis of `WeightedCrossForm X w hw k l` formed by the normalized
elementary cross-forms `{w(a)^{-1/2} e_a}_{a ∈ X_{k,l}}`. -/
def orthonormalFormBasis [Finite V₁] [Finite V₂] (k l : ℤ) [Fintype (X.Cell k l)] :
    OrthonormalBasis (X.Cell k l) ℝ (WeightedCrossForm X w hw k l) :=
  OrthonormalBasis.ofRepr (toEuclideanSpace X w hw k l)

/-- The `a`-th vector of `orthonormalFormBasis` is `orthonormalForm X w hw a`. -/
@[simp, grind =]
theorem orthonormalFormBasis_apply [Finite V₁] [Finite V₂] (k l : ℤ) [Fintype (X.Cell k l)]
    (a : X.Cell k l) :
    orthonormalFormBasis X w hw k l a = orthonormalForm X w hw a := by
  classical
  ext b; dsimp only [orthonormalFormBasis]
  rw [OrthonormalBasis.coe_ofRepr, orthonormalForm_apply]
  change (Real.sqrt (w b))⁻¹ * (EuclideanSpace.single a (1 : ℝ)) b = _
  rw [PiLp.single_apply]; split_ifs with h <;> [subst h; skip] <;> simp

/-- The real dimension of `C^{k,l}(X, w)` equals the number of `(k, l)`-cells of `X`. -/
theorem finrank_weightedCrossForm [Finite V₁] [Finite V₂] (k l : ℤ) :
    Module.finrank ℝ (WeightedCrossForm X w hw k l) = Nat.card (X.Cell k l) := by
  let := Fintype.ofFinite (X.Cell k l)
  rw [(orthonormalFormBasis X w hw k l).repr.toLinearEquiv.finrank_eq,
    finrank_euclideanSpace, Nat.card_eq_fintype_card]

end EquivsAndBases

end WeightedCrossForm

/-! ### 2. Coboundary operators, adjoints, and cross-Laplacians -/

section CoboundariesAndLaplacians

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Top cross-coboundary operator `δ^{(1)}_{k,l} : C^{k,l}(X, w) →L[ℝ] C^{k+1,l}(X, w)`. -/
def topCoboundary [LinearOrder V₁] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw (k + 1) l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ ⟨fun a ↦ ∑ᶠ b : X.Cell k l,
        topBoundaryCell X ℝ a (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) *
          φ b⟩
      map_add' := fun φ ψ ↦ by
        let := Fintype.ofFinite (X.Cell k l); ext a
        simp only [WeightedCrossForm.add_apply, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      map_smul' := fun r φ ↦ by
        let := Fintype.ofFinite (X.Cell k l); ext a
        simp only [RingHom.id_apply, WeightedCrossForm.smul_apply, finsum_eq_sum_of_fintype,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring }

/-- Finsum formula for `topCoboundary`. -/
theorem topCoboundary_apply_finsum [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell (k + 1) l) :
    topCoboundary X w hw k l φ a =
      ∑ᶠ b : X.Cell k l,
        topBoundaryCell X ℝ a (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) *
          φ b := rfl

/-- Finite sum formula for `topCoboundary` when `[Fintype (X.Cell k l)]` is in scope. -/
theorem topCoboundary_apply [LinearOrder V₁] {k l : ℤ} [Fintype (X.Cell k l)]
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell (k + 1) l) :
    topCoboundary X w hw k l φ a =
      ∑ b : X.Cell k l,
        topBoundaryCell X ℝ a (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) *
          φ b := by
  rw [topCoboundary_apply_finsum, finsum_eq_sum_of_fintype]

/-- Evaluation of `topCoboundary` on an elementary `(k, l)`-form `e_b`. -/
@[simp, grind =]
theorem topCoboundary_elemForm [LinearOrder V₁] {k l : ℤ}
    (b : X.Cell k l) (a : X.Cell (k + 1) l) :
    topCoboundary X w hw k l (WeightedCrossForm.elemForm X w hw b) a =
      topBoundaryCell X ℝ a (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  rw [topCoboundary_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [WeightedCrossForm.elemForm_apply_of_ne X w hw hcb]
  · simp

/-- Explicit alternating sum formula for `topCoboundary` in nonnegative top degree `n : ℕ`. -/
theorem topCoboundary_apply_succ [LinearOrder V₁] {n : ℕ} {l : ℤ}
    (φ : WeightedCrossForm X w hw (n : ℤ) l) (a : X.Cell ((n + 1 : ℕ) : ℤ) l) :
    topCoboundary X w hw (n : ℤ) l φ a =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        φ (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a i)) := by
  classical
  let := Fintype.ofFinite (X.Cell (n : ℤ) l)
  rw [topCoboundary_apply]
  let f : Fin (n + 2) → X.Cell (n : ℤ) l :=
    fun i ↦ CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    CrossBicomplex.Cell.topFace_injective a (CrossBicomplex.Cell.ext (congrArg (fun c ↦ c.1) hij))
  have hsum : ∑ b : X.Cell (n : ℤ) l,
      topBoundaryCell X ℝ a
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (n : ℤ) 1).symm rfl b) * φ b =
      ∑ b ∈ Finset.univ.image f,
        topBoundaryCell X ℝ a
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (n : ℤ) 1).symm rfl b) * φ b := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbnmem ↦ ?_
    have hnot : CrossBicomplex.Cell.cast (add_sub_cancel_right (n : ℤ) 1).symm rfl b ∉
        X.topFaces a := by
      intro hmem
      have hmem' : CrossBicomplex.Cell.cast (by omega : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1) rfl
          (CrossBicomplex.Cell.cast (by omega : (n : ℤ) = (n : ℤ)) rfl b) ∈ X.topFaces a := hmem
      obtain ⟨i, hi⟩ := CrossBicomplex.mem_topFaces_iff_exists_topFace.mp hmem'
      exact hbnmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
        CrossBicomplex.Cell.ext (congrArg (fun d ↦ d.1) hi)⟩)
    rw [topBoundaryCell_apply_eq_zero_of_not_mem X ℝ a _ hnot, zero_mul]
  rw [hsum, Finset.sum_image (fun i _ j _ hij ↦ hf_inj hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : CrossBicomplex.Cell.cast (add_sub_cancel_right (n : ℤ) 1).symm rfl (f i) =
      CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a i) :=
    CrossBicomplex.Cell.ext rfl
  rw [hcast, topBoundaryCell_succ_apply_topFace]

/-- Evaluation of `topCoboundary` at `k = -1` and `0 ≤ l` restricts to the bottom horizontal
face `botHoriz a hl`. -/
theorem topCoboundary_apply_neg_one [LinearOrder V₁] {l : ℤ} (hl : 0 ≤ l)
    (φ : WeightedCrossForm X w hw (-1) l) (a : X.Cell 0 l) :
    topCoboundary X w hw (-1) l φ a = φ (CrossBicomplex.Cell.botHoriz a hl) := by
  classical
  let := Fintype.ofFinite (X.Cell (-1) l)
  rw [topCoboundary_apply, Finset.sum_eq_single (CrossBicomplex.Cell.botHoriz a hl)]
  · have hcast : CrossBicomplex.Cell.cast (add_sub_cancel_right (-1 : ℤ) 1).symm rfl
        (CrossBicomplex.Cell.botHoriz a hl) =
        CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.botHoriz a hl) :=
      CrossBicomplex.Cell.ext rfl
    rw [hcast, topBoundaryCell_zero_of_nonneg X ℝ hl a, Finsupp.single_eq_same, one_mul]
  · intro b _ hne
    have hne' : CrossBicomplex.Cell.cast (add_sub_cancel_right (-1 : ℤ) 1).symm rfl b ≠
        CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.botHoriz a hl) :=
      fun h ↦ hne (CrossBicomplex.Cell.ext (congrArg (fun c ↦ c.1) h))
    rw [topBoundaryCell_zero_of_nonneg X ℝ hl a, Finsupp.single_apply,
      ite_eq_right (Ne.symm hne'), zero_mul]
  · simp

omit [Finite V₁] [Finite V₂] in
private theorem topBoundaryCell_cast_apply [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    {k k' l l' : ℤ} (hk : k = k') (hl : l = l') (a : X.Cell k l)
    (b : X.Cell (k' - 1) l') :
    topBoundaryCell X ℝ (CrossBicomplex.Cell.cast hk hl a) b =
      topBoundaryCell X ℝ a (CrossBicomplex.Cell.cast (by omega) hl.symm b) := by
  subst hk; subst hl; rfl

/-- Top cross-coboundary squared vanishes: `δ^{(1)}_{k+1,l} ∘ δ^{(1)}_{k,l} = 0`. -/
theorem topCoboundary_comp_topCoboundary [LinearOrder V₁] (k l : ℤ) :
    (topCoboundary X w hw (k + 1) l).comp (topCoboundary X w hw k l) = 0 := by
  let := Fintype.ofFinite (X.Cell (k + 1) l); let := Fintype.ofFinite (X.Cell k l)
  let := Fintype.ofFinite (X.Cell ((k + 1 + 1) - 1) l)
  ext φ c
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
    WeightedCrossForm.zero_apply, topCoboundary_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  let d' : X.Cell ((k + 1 + 1 - 1) - 1) l := CrossBicomplex.Cell.cast (by omega) rfl
    (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl d)
  have hbb := congrArg (fun f ↦ (f (Finsupp.single c (1 : ℝ))) d')
    (topBoundary_comp_topBoundary X ℝ ((k + 1) + 1) l)
  dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hbb
  rw [topBoundary_single, one_smul] at hbb
  let e : X.Cell ((k + 1 + 1) - 1) l ≃ X.Cell (k + 1) l :=
    CrossBicomplex.Cell.castEquiv X (add_sub_cancel_right (k + 1) 1) (rfl : l = l)
  have hsingle : topBoundaryCell X ℝ c =
      ∑ b : X.Cell (k + 1) l,
        topBoundaryCell X ℝ c (e.symm b) • Finsupp.single (e.symm b) (1 : ℝ) := by
    rw [← (Finsupp.univ_sum_single (topBoundaryCell X ℝ c)), Fintype.sum_equiv e.symm]
    intro x; simp [Finsupp.smul_single]
  conv_lhs at hbb => rw [hsingle, map_sum]
  rw [Finsupp.finsetSum_apply] at hbb
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, topBoundary_single,
    one_smul, Finsupp.coe_zero, Pi.zero_apply] at hbb
  have hcoeff : ∑ b : X.Cell (k + 1) l,
      topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right (k + 1) 1).symm rfl b) *
        topBoundaryCell X ℝ b (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl d) =
      0 := by
    rw [← hbb]; refine Finset.sum_congr rfl fun b _ ↦ congrArg _ ?_
    change topBoundaryCell X ℝ b
        (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl d) =
      topBoundaryCell X ℝ
        (CrossBicomplex.Cell.cast (add_sub_cancel_right (k + 1) 1).symm rfl b) d'
    rw [topBoundaryCell_cast_apply]
    exact congrArg (topBoundaryCell X ℝ b) (CrossBicomplex.Cell.ext rfl)
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hcoeff, zero_mul]

/-- Incoming top cross-coboundary `C^{k-1,l}(X, w) →L[ℝ] C^{k,l}(X, w)`. -/
def topInCoboundary [LinearOrder V₁] (k l : ℤ) :
    WeightedCrossForm X w hw (k - 1) l →L[ℝ] WeightedCrossForm X w hw k l :=
  (WeightedCrossForm.castForm X w hw (sub_add_cancel k 1) rfl).toContinuousLinearMap.comp
    (topCoboundary X w hw (k - 1) l)

/-- Evaluation of `topInCoboundary` when `[Fintype (X.Cell (k - 1) l)]` is in scope. -/
theorem topInCoboundary_apply [LinearOrder V₁] {k l : ℤ} [Fintype (X.Cell (k - 1) l)]
    (φ : WeightedCrossForm X w hw (k - 1) l) (a : X.Cell k l) :
    topInCoboundary X w hw k l φ a = ∑ d : X.Cell (k - 1) l, topBoundaryCell X ℝ a d * φ d := by
  change (WeightedCrossForm.castForm X w hw (sub_add_cancel k 1) rfl
      (topCoboundary X w hw (k - 1) l φ)) a = _
  rw [WeightedCrossForm.castForm_apply, topCoboundary_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [topBoundaryCell_cast_apply]; congr 2

/-- Composition of `topCoboundary` with `topInCoboundary` vanishes:
`δ^{(1)}_{k,l} ∘ δ^{(1)}_{k-1,l} = 0`. -/
theorem topCoboundary_comp_topInCoboundary [LinearOrder V₁] (k l : ℤ) :
    (topCoboundary X w hw k l).comp (topInCoboundary X w hw k l) = 0 := by
  ext φ a
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
    WeightedCrossForm.zero_apply]
  let := Fintype.ofFinite (X.Cell k l); let := Fintype.ofFinite (X.Cell (k - 1 + 1) l)
  have heq : topCoboundary X w hw k l (topInCoboundary X w hw k l φ) a =
      topCoboundary X w hw ((k - 1) + 1) l (topCoboundary X w hw (k - 1) l φ)
        (CrossBicomplex.Cell.cast (by omega) rfl a) := by
    rw [topCoboundary_apply, topCoboundary_apply]
    let e : X.Cell k l ≃ X.Cell (k - 1 + 1) l :=
      CrossBicomplex.Cell.castEquiv X (sub_add_cancel k 1).symm (rfl : l = l)
    rw [← Fintype.sum_equiv e]; intro b
    rw [show (topInCoboundary X w hw k l φ) b = topCoboundary X w hw (k - 1) l φ (e b) from
      WeightedCrossForm.castForm_apply X w hw (sub_add_cancel k 1) rfl _ b]
    congr 1
    change topBoundaryCell X ℝ a (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) =
      topBoundaryCell X ℝ (CrossBicomplex.Cell.cast (by omega) rfl a)
        (CrossBicomplex.Cell.cast (add_sub_cancel_right (k - 1 + 1) 1).symm rfl (e b))
    rw [topBoundaryCell_cast_apply]
    exact congrArg (topBoundaryCell X ℝ a) (CrossBicomplex.Cell.ext rfl)
  rw [heq]
  have hcomp := congrArg (fun T ↦ T φ (CrossBicomplex.Cell.cast (by omega) rfl a))
    (topCoboundary_comp_topCoboundary X w hw (k - 1) l)
  simpa using hcomp

/-- Bottom cross-coboundary operator `δ^{(2)}_{k,l} : C^{k,l}(X, w) →L[ℝ] C^{k,l+1}(X, w)`. -/
def botCoboundary [LinearOrder V₂] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k (l + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ ⟨fun a ↦ ∑ᶠ b : X.Cell k l,
        botBoundaryCell X ℝ a (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b) *
          φ b⟩
      map_add' := fun φ ψ ↦ by
        let := Fintype.ofFinite (X.Cell k l); ext a
        simp only [WeightedCrossForm.add_apply, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      map_smul' := fun r φ ↦ by
        let := Fintype.ofFinite (X.Cell k l); ext a
        simp only [RingHom.id_apply, WeightedCrossForm.smul_apply, finsum_eq_sum_of_fintype,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring }

/-- `swapFormEquiv` intertwines `botCoboundary` on `X` with `topCoboundary` on `X.swap`. -/
theorem swapFormEquiv_botCoboundary [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    WeightedCrossForm.swapFormEquiv X w hw k (l + 1) (botCoboundary X w hw k l φ) =
      topCoboundary X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (WeightedCrossForm.swapFormEquiv X w hw k l φ) := by
  ext a'; rw [WeightedCrossForm.swapFormEquiv_apply, topCoboundary_apply_finsum]
  change (∑ᶠ b : X.Cell k l,
    botBoundaryCell X ℝ ((CrossBicomplex.Cell.swapEquiv X k (l + 1)).symm a')
      (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b) * φ b) = _
  rw [← finsum_comp_equiv (CrossBicomplex.Cell.swapEquiv X k l).symm
    (f := fun b ↦
      botBoundaryCell X ℝ ((CrossBicomplex.Cell.swapEquiv X k (l + 1)).symm a')
        (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b) * φ b)]
  refine finsum_congr fun b' ↦ ?_
  rw [WeightedCrossForm.swapFormEquiv_apply, botBoundaryCell_apply]
  congr 2

/-- Finite sum formula for `botCoboundary` when `[Fintype (X.Cell k l)]` is in scope. -/
theorem botCoboundary_apply [LinearOrder V₂] {k l : ℤ} [Fintype (X.Cell k l)]
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell k (l + 1)) :
    botCoboundary X w hw k l φ a =
      ∑ b : X.Cell k l,
        botBoundaryCell X ℝ a (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b) *
          φ b := by
  change ∑ᶠ b : X.Cell k l, _ = _; exact finsum_eq_sum_of_fintype _

/-- Evaluation of `botCoboundary` on an elementary `(k, l)`-form `e_b`. -/
@[simp, grind =]
theorem botCoboundary_elemForm [LinearOrder V₂] {k l : ℤ}
    (b : X.Cell k l) (a : X.Cell k (l + 1)) :
    botCoboundary X w hw k l (WeightedCrossForm.elemForm X w hw b) a =
      botBoundaryCell X ℝ a (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b) := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  rw [botCoboundary_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [WeightedCrossForm.elemForm_apply_of_ne X w hw hcb]
  · simp

/-- Explicit alternating sum formula for `botCoboundary` in nonnegative bottom degree `m : ℕ`. -/
theorem botCoboundary_apply_succ [LinearOrder V₂] {k : ℤ} {m : ℕ}
    (φ : WeightedCrossForm X w hw k (m : ℤ)) (a : X.Cell k ((m + 1 : ℕ) : ℤ)) :
    botCoboundary X w hw k (m : ℤ) φ a =
      ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) *
        φ (CrossBicomplex.Cell.cast rfl (by omega) (CrossBicomplex.Cell.botFace a i)) := by
  have h := congrArg (fun ψ ↦ ψ (CrossBicomplex.Cell.swap a)) (swapFormEquiv_botCoboundary X w hw φ)
  rw [WeightedCrossForm.swapFormEquiv_apply_swap] at h
  rw [h, topCoboundary_apply_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WeightedCrossForm.swapFormEquiv_apply]
  exact congrArg (fun c ↦ (-1 : ℝ) ^ (i : ℕ) * φ c) (CrossBicomplex.Cell.ext rfl)

/-- Evaluation of `botCoboundary` at `l = -1` and `0 ≤ k` restricts to the top horizontal
face `topHoriz a hk`. -/
theorem botCoboundary_apply_neg_one [LinearOrder V₂] {k : ℤ} (hk : 0 ≤ k)
    (φ : WeightedCrossForm X w hw k (-1)) (a : X.Cell k 0) :
    botCoboundary X w hw k (-1) φ a = φ (CrossBicomplex.Cell.topHoriz a hk) := by
  have h := congrArg (fun ψ ↦ ψ (CrossBicomplex.Cell.swap a)) (swapFormEquiv_botCoboundary X w hw φ)
  rw [WeightedCrossForm.swapFormEquiv_apply_swap] at h
  rw [h, topCoboundary_apply_neg_one X.swap _ _ hk _ (CrossBicomplex.Cell.swap a),
    WeightedCrossForm.swapFormEquiv_apply]
  exact congrArg φ (CrossBicomplex.Cell.ext rfl)

/-- Bottom cross-coboundary squared vanishes: `δ^{(2)}_{k,l+1} ∘ δ^{(2)}_{k,l} = 0`. -/
theorem botCoboundary_comp_botCoboundary [LinearOrder V₂] (k l : ℤ) :
    (botCoboundary X w hw k (l + 1)).comp (botCoboundary X w hw k l) = 0 := by
  ext φ a
  have h1 := congrArg (fun ψ ↦ ψ (CrossBicomplex.Cell.swap a))
    (swapFormEquiv_botCoboundary X w hw (botCoboundary X w hw k l φ))
  rw [WeightedCrossForm.swapFormEquiv_apply_swap, swapFormEquiv_botCoboundary] at h1
  have h2 := congrArg (fun T ↦ T (WeightedCrossForm.swapFormEquiv X w hw k l φ)
      (CrossBicomplex.Cell.swap a))
    (topCoboundary_comp_topCoboundary X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l k)
  simpa [h1] using h2

/-- Incoming bottom cross-coboundary `C^{k,l-1}(X, w) →L[ℝ] C^{k,l}(X, w)`. -/
def botInCoboundary [LinearOrder V₂] (k l : ℤ) :
    WeightedCrossForm X w hw k (l - 1) →L[ℝ] WeightedCrossForm X w hw k l :=
  (WeightedCrossForm.castForm X w hw rfl (sub_add_cancel l 1)).toContinuousLinearMap.comp
    (botCoboundary X w hw k (l - 1))

/-- `swapFormEquiv` intertwines `botInCoboundary` on `X` with `topInCoboundary` on `X.swap`. -/
theorem swapFormEquiv_botInCoboundary [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k (l - 1)) :
    WeightedCrossForm.swapFormEquiv X w hw k l (botInCoboundary X w hw k l φ) =
      topInCoboundary X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (WeightedCrossForm.swapFormEquiv X w hw k (l - 1) φ) := by
  ext b'; rw [WeightedCrossForm.swapFormEquiv_apply]
  change (WeightedCrossForm.castForm X w hw rfl (sub_add_cancel l 1)
      (botCoboundary X w hw k (l - 1) φ)) ((CrossBicomplex.Cell.swapEquiv X k l).symm b') =
    (WeightedCrossForm.castForm X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) (sub_add_cancel l 1) rfl
      (topCoboundary X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) (l - 1) k
        (WeightedCrossForm.swapFormEquiv X w hw k (l - 1) φ))) b'
  rw [WeightedCrossForm.castForm_apply, WeightedCrossForm.castForm_apply]
  have h := congrArg (fun ψ ↦ ψ (CrossBicomplex.Cell.cast (sub_add_cancel l 1).symm rfl b'))
    (swapFormEquiv_botCoboundary X w hw φ)
  rw [WeightedCrossForm.swapFormEquiv_apply] at h; rw [← h]; congr 1

/-- Evaluation of `botInCoboundary` when `[Fintype (X.Cell k (l - 1))]` is in scope. -/
theorem botInCoboundary_apply [LinearOrder V₂] {k l : ℤ} [Fintype (X.Cell k (l - 1))]
    (φ : WeightedCrossForm X w hw k (l - 1)) (a : X.Cell k l) :
    botInCoboundary X w hw k l φ a = ∑ d : X.Cell k (l - 1), botBoundaryCell X ℝ a d * φ d := by
  let := Fintype.ofFinite (X.swap.Cell (l - 1) k)
  have h := congrArg (fun ψ ↦ ψ (CrossBicomplex.Cell.swap a))
    (swapFormEquiv_botInCoboundary X w hw φ)
  rw [WeightedCrossForm.swapFormEquiv_apply_swap, topInCoboundary_apply] at h; rw [h]
  refine (Fintype.sum_equiv (CrossBicomplex.Cell.swapEquiv X k (l - 1)) _ _ fun d ↦ ?_).symm
  change botBoundaryCell X ℝ a d * φ d =
    topBoundaryCell X.swap ℝ a.swap d.swap *
      WeightedCrossForm.swapFormEquiv X w hw k (l - 1) φ d.swap
  rw [WeightedCrossForm.swapFormEquiv_apply_swap, botBoundaryCell_apply]

/-- Composition of `botCoboundary` with `botInCoboundary` vanishes. -/
theorem botCoboundary_comp_botInCoboundary [LinearOrder V₂] (k l : ℤ) :
    (botCoboundary X w hw k l).comp (botInCoboundary X w hw k l) = 0 := by
  ext φ a
  have h1 := congrArg (fun ψ ↦ ψ (CrossBicomplex.Cell.swap a))
    (swapFormEquiv_botCoboundary X w hw (botInCoboundary X w hw k l φ))
  rw [WeightedCrossForm.swapFormEquiv_apply_swap, swapFormEquiv_botInCoboundary] at h1
  have h2 := congrArg (fun T ↦ T (WeightedCrossForm.swapFormEquiv X w hw k (l - 1) φ)
      (CrossBicomplex.Cell.swap a))
    (topCoboundary_comp_topInCoboundary X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l k)
  simpa [h1] using h2

/-! #### Adjoint formulas (Eq. (7)) -/

/-- Explicit weighted adjoint formula for `topCoboundary` (Eq. (7)):
`(δ^{(1)}_{k,l})^* φ ([a]) = ∑ a', (w a' / w a) * ∂^{(1)}[a'](a) * φ a'`. -/
theorem adjoint_topCoboundary_apply [LinearOrder V₁] {k l : ℤ}
    [Fintype (X.Cell (k + 1) l)] (φ : WeightedCrossForm X w hw (k + 1) l) (a : X.Cell k l) :
    ContinuousLinearMap.adjoint (topCoboundary X w hw k l) φ a =
      ∑ a' : X.Cell (k + 1) l,
        (w a' / w a) *
          topBoundaryCell X ℝ a'
            (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) * φ a' := by
  have hwa : w a ≠ 0 := (hw a).ne'; apply mul_left_cancel₀ hwa
  rw [← WeightedCrossForm.inner_elemForm_left X w hw a,
    ContinuousLinearMap.adjoint_inner_right, WeightedCrossForm.inner_eq_sum]
  simp only [topCoboundary_elemForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ ↦ by field_simp [hwa]

/-- Finsum version of `adjoint_topCoboundary_apply`. -/
theorem adjoint_topCoboundary_apply_finsum [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw (k + 1) l) (a : X.Cell k l) :
    ContinuousLinearMap.adjoint (topCoboundary X w hw k l) φ a =
      ∑ᶠ a' : X.Cell (k + 1) l,
        (w a' / w a) *
          topBoundaryCell X ℝ a'
            (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) * φ a' := by
  let := Fintype.ofFinite (X.Cell (k + 1) l)
  rw [adjoint_topCoboundary_apply, finsum_eq_sum_of_fintype]

/-- Explicit weighted adjoint formula for `topInCoboundary`. -/
theorem adjoint_topInCoboundary_apply [LinearOrder V₁] {k l : ℤ}
    [Fintype (X.Cell k l)] (φ : WeightedCrossForm X w hw k l) (d : X.Cell (k - 1) l) :
    ContinuousLinearMap.adjoint (topInCoboundary X w hw k l) φ d =
      ∑ a : X.Cell k l, (w a / w d) * topBoundaryCell X ℝ a d * φ a := by
  have hwd : w d ≠ 0 := (hw d).ne'; apply mul_left_cancel₀ hwd
  rw [← WeightedCrossForm.inner_elemForm_left X w hw d,
    ContinuousLinearMap.adjoint_inner_right, WeightedCrossForm.inner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let := Fintype.ofFinite (X.Cell (k - 1) l)
  rw [topInCoboundary_apply, Finset.sum_eq_single d]
  · simp only [WeightedCrossForm.elemForm_apply_self, mul_one]; field_simp [hwd]
  · intro b _ hbd; simp [hbd]
  · simp

private theorem swapFormEquiv_adjoint_intertwine {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
    (U : E₁ ≃ₗᵢ[ℝ] E₂) (V : F₁ ≃ₗᵢ[ℝ] F₂) (T : E₁ →L[ℝ] F₁) (T' : E₂ →L[ℝ] F₂)
    (hcomm : ∀ x, V (T x) = T' (U x)) (y : F₁) :
    U (ContinuousLinearMap.adjoint T y) = ContinuousLinearMap.adjoint T' (V y) := by
  refine ext_inner_left ℝ fun x₂ ↦ ?_
  rw [← U.apply_symm_apply x₂, U.inner_map_map, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ← hcomm, V.inner_map_map]

/-- `swapFormEquiv` intertwines `(botCoboundary)†` with `(topCoboundary)†` on `X.swap`. -/
theorem swapFormEquiv_adjoint_botCoboundary [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k (l + 1)) :
    WeightedCrossForm.swapFormEquiv X w hw k l
        (ContinuousLinearMap.adjoint (botCoboundary X w hw k l) φ) =
      ContinuousLinearMap.adjoint
        (topCoboundary X.swap (WeightedCrossForm.swapWeight X w)
          (WeightedCrossForm.isPositiveWeight_swap X w hw) l k)
        (WeightedCrossForm.swapFormEquiv X w hw k (l + 1) φ) :=
  swapFormEquiv_adjoint_intertwine (WeightedCrossForm.swapFormEquiv X w hw k l)
    (WeightedCrossForm.swapFormEquiv X w hw k (l + 1)) (botCoboundary X w hw k l)
    (topCoboundary X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l k)
    (fun ψ ↦ swapFormEquiv_botCoboundary X w hw ψ) φ

/-- `swapFormEquiv` intertwines `(botInCoboundary)†` with `(topInCoboundary)†` on `X.swap`. -/
theorem swapFormEquiv_adjoint_botInCoboundary [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    WeightedCrossForm.swapFormEquiv X w hw k (l - 1)
        (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l) φ) =
      ContinuousLinearMap.adjoint
        (topInCoboundary X.swap (WeightedCrossForm.swapWeight X w)
          (WeightedCrossForm.isPositiveWeight_swap X w hw) l k)
        (WeightedCrossForm.swapFormEquiv X w hw k l φ) :=
  swapFormEquiv_adjoint_intertwine (WeightedCrossForm.swapFormEquiv X w hw k (l - 1))
    (WeightedCrossForm.swapFormEquiv X w hw k l) (botInCoboundary X w hw k l)
    (topInCoboundary X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l k)
    (fun ψ ↦ swapFormEquiv_botInCoboundary X w hw ψ) φ

/-- Explicit weighted adjoint formula for `botCoboundary` (Eq. (7)). -/
theorem adjoint_botCoboundary_apply [LinearOrder V₂] {k l : ℤ}
    [Fintype (X.Cell k (l + 1))] (φ : WeightedCrossForm X w hw k (l + 1)) (a : X.Cell k l) :
    ContinuousLinearMap.adjoint (botCoboundary X w hw k l) φ a =
      ∑ a' : X.Cell k (l + 1),
        (w a' / w a) *
          botBoundaryCell X ℝ a'
            (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm a) * φ a' := by
  have hwa : w a ≠ 0 := (hw a).ne'; apply mul_left_cancel₀ hwa
  rw [← WeightedCrossForm.inner_elemForm_left X w hw a,
    ContinuousLinearMap.adjoint_inner_right, WeightedCrossForm.inner_eq_sum]
  simp only [botCoboundary_elemForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ ↦ by field_simp [hwa]

/-- Explicit weighted adjoint formula for `botInCoboundary`. -/
theorem adjoint_botInCoboundary_apply [LinearOrder V₂] {k l : ℤ}
    [Fintype (X.Cell k l)] (φ : WeightedCrossForm X w hw k l) (d : X.Cell k (l - 1)) :
    ContinuousLinearMap.adjoint (botInCoboundary X w hw k l) φ d =
      ∑ a : X.Cell k l, (w a / w d) * botBoundaryCell X ℝ a d * φ a := by
  have hwd : w d ≠ 0 := (hw d).ne'; apply mul_left_cancel₀ hwd
  rw [← WeightedCrossForm.inner_elemForm_left X w hw d,
    ContinuousLinearMap.adjoint_inner_right, WeightedCrossForm.inner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let := Fintype.ofFinite (X.Cell k (l - 1))
  rw [botInCoboundary_apply, Finset.sum_eq_single d]
  · simp only [WeightedCrossForm.elemForm_apply_self, mul_one]; field_simp [hwd]
  · intro b _ hbd; simp [hbd]
  · simp

/-! #### Cross-Laplacians -/

/-- Top-outer cross-Laplacian `L^{TO}_{k,l} = (δ^{(1)}_{k,l})^* ∘ δ^{(1)}_{k,l}`. -/
def topOutLaplacian [LinearOrder V₁] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k l :=
  (ContinuousLinearMap.adjoint (topCoboundary X w hw k l)).comp (topCoboundary X w hw k l)

/-- Top-inner cross-Laplacian `L^{TI}_{k,l} = δ^{(1)}_{k-1,l} ∘ (δ^{(1)}_{k-1,l})^*`. -/
def topInLaplacian [LinearOrder V₁] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k l :=
  (topInCoboundary X w hw k l).comp (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l))

/-- Top `(k, l)`-cross-Laplacian `L^T_{k,l} = L^{TO}_{k,l} + L^{TI}_{k,l}` as
`ContinuousLinearMap.hodgeLaplacian (topInCoboundary X w hw k l) (topCoboundary X w hw k l)`. -/
def topCrossLaplacian [LinearOrder V₁] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k l :=
  ContinuousLinearMap.hodgeLaplacian (topInCoboundary X w hw k l) (topCoboundary X w hw k l)

/-- Decomposition `L^T_{k,l} = L^{TO}_{k,l} + L^{TI}_{k,l}`. -/
theorem topCrossLaplacian_eq_add [LinearOrder V₁] (k l : ℤ) :
    topCrossLaplacian X w hw k l = topOutLaplacian X w hw k l + topInLaplacian X w hw k l := by
  dsimp only [topCrossLaplacian, topOutLaplacian, topInLaplacian]
  rw [ContinuousLinearMap.hodgeLaplacian_def, add_comm]

/-- `topCrossLaplacian` is a positive operator. -/
theorem isPositive_topCrossLaplacian [LinearOrder V₁] (k l : ℤ) :
    (topCrossLaplacian X w hw k l).IsPositive :=
  ContinuousLinearMap.isPositive_hodgeLaplacian _ _

/-- `topCrossLaplacian` is self-adjoint. -/
theorem isSelfAdjoint_topCrossLaplacian [LinearOrder V₁] (k l : ℤ) :
    IsSelfAdjoint (topCrossLaplacian X w hw k l) :=
  ContinuousLinearMap.isSelfAdjoint_hodgeLaplacian _ _

/-- Quadratic form of `topCrossLaplacian`:
`⟪L^T_{k,l} φ, φ⟫ = ‖(δ^{(1)}_{k-1,l})^* φ‖² + ‖δ^{(1)}_{k,l} φ‖²`. -/
theorem inner_topCrossLaplacian_self [LinearOrder V₁] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    ⟪topCrossLaplacian X w hw k l φ, φ⟫_ℝ =
      ‖ContinuousLinearMap.adjoint (topInCoboundary X w hw k l) φ‖ ^ 2 +
        ‖topCoboundary X w hw k l φ‖ ^ 2 :=
  ContinuousLinearMap.inner_hodgeLaplacian_apply_self
    (topInCoboundary X w hw k l) (topCoboundary X w hw k l) φ

/-- Kernel of `topCrossLaplacian` equals `ker (δ^{(1)}_{k-1,l})^* ⊓ ker δ^{(1)}_{k,l}`. -/
theorem ker_topCrossLaplacian [LinearOrder V₁] (k l : ℤ) :
    (topCrossLaplacian X w hw k l).ker =
      (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l)).ker ⊓
        (topCoboundary X w hw k l).ker :=
  ContinuousLinearMap.ker_hodgeLaplacian _ _

/-- Bottom-outer cross-Laplacian `L^{BO}_{k,l} = (δ^{(2)}_{k,l})^* ∘ δ^{(2)}_{k,l}`. -/
def botOutLaplacian [LinearOrder V₂] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k l :=
  (ContinuousLinearMap.adjoint (botCoboundary X w hw k l)).comp (botCoboundary X w hw k l)

/-- Bottom-inner cross-Laplacian `L^{BI}_{k,l} = δ^{(2)}_{k,l-1} ∘ (δ^{(2)}_{k,l-1})^*`. -/
def botInLaplacian [LinearOrder V₂] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k l :=
  (botInCoboundary X w hw k l).comp (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l))

/-- Bottom `(k, l)`-cross-Laplacian `L^B_{k,l} = L^{BO}_{k,l} + L^{BI}_{k,l}`. -/
def botCrossLaplacian [LinearOrder V₂] (k l : ℤ) :
    WeightedCrossForm X w hw k l →L[ℝ] WeightedCrossForm X w hw k l :=
  ContinuousLinearMap.hodgeLaplacian (botInCoboundary X w hw k l) (botCoboundary X w hw k l)

/-- Decomposition `L^B_{k,l} = L^{BO}_{k,l} + L^{BI}_{k,l}`. -/
theorem botCrossLaplacian_eq_add [LinearOrder V₂] (k l : ℤ) :
    botCrossLaplacian X w hw k l = botOutLaplacian X w hw k l + botInLaplacian X w hw k l := by
  dsimp only [botCrossLaplacian, botOutLaplacian, botInLaplacian]
  rw [ContinuousLinearMap.hodgeLaplacian_def, add_comm]

/-- `swapFormEquiv` intertwines `botOutLaplacian` on `X` with `topOutLaplacian` on `X.swap`. -/
theorem swapFormEquiv_botOutLaplacian [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    WeightedCrossForm.swapFormEquiv X w hw k l (botOutLaplacian X w hw k l φ) =
      topOutLaplacian X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (WeightedCrossForm.swapFormEquiv X w hw k l φ) := by
  dsimp only [botOutLaplacian, topOutLaplacian, ContinuousLinearMap.comp_apply]
  rw [swapFormEquiv_adjoint_botCoboundary, swapFormEquiv_botCoboundary]

/-- `swapFormEquiv` intertwines `botInLaplacian` on `X` with `topInLaplacian` on `X.swap`. -/
theorem swapFormEquiv_botInLaplacian [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    WeightedCrossForm.swapFormEquiv X w hw k l (botInLaplacian X w hw k l φ) =
      topInLaplacian X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (WeightedCrossForm.swapFormEquiv X w hw k l φ) := by
  dsimp only [botInLaplacian, topInLaplacian, ContinuousLinearMap.comp_apply]
  rw [swapFormEquiv_botInCoboundary, swapFormEquiv_adjoint_botInCoboundary]

/-- `swapFormEquiv` intertwines `botCrossLaplacian` on `X` with `topCrossLaplacian` on `X.swap`. -/
theorem swapFormEquiv_botCrossLaplacian [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    WeightedCrossForm.swapFormEquiv X w hw k l (botCrossLaplacian X w hw k l φ) =
      topCrossLaplacian X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (WeightedCrossForm.swapFormEquiv X w hw k l φ) := by
  rw [botCrossLaplacian_eq_add, add_apply, map_add,
    swapFormEquiv_botOutLaplacian, swapFormEquiv_botInLaplacian,
    topCrossLaplacian_eq_add, add_apply]

/-- `botCrossLaplacian` is a positive operator. -/
theorem isPositive_botCrossLaplacian [LinearOrder V₂] (k l : ℤ) :
    (botCrossLaplacian X w hw k l).IsPositive :=
  ContinuousLinearMap.isPositive_hodgeLaplacian _ _

/-- `botCrossLaplacian` is self-adjoint. -/
theorem isSelfAdjoint_botCrossLaplacian [LinearOrder V₂] (k l : ℤ) :
    IsSelfAdjoint (botCrossLaplacian X w hw k l) :=
  ContinuousLinearMap.isSelfAdjoint_hodgeLaplacian _ _

/-- Quadratic form of `botCrossLaplacian`. -/
theorem inner_botCrossLaplacian_self [LinearOrder V₂] {k l : ℤ}
    (φ : WeightedCrossForm X w hw k l) :
    ⟪botCrossLaplacian X w hw k l φ, φ⟫_ℝ =
      ‖ContinuousLinearMap.adjoint (botInCoboundary X w hw k l) φ‖ ^ 2 +
        ‖botCoboundary X w hw k l φ‖ ^ 2 :=
  ContinuousLinearMap.inner_hodgeLaplacian_apply_self
    (botInCoboundary X w hw k l) (botCoboundary X w hw k l) φ

/-- Kernel of `botCrossLaplacian` equals `ker (δ^{(2)}_{k,l-1})^* ⊓ ker δ^{(2)}_{k,l}`. -/
theorem ker_botCrossLaplacian [LinearOrder V₂] (k l : ℤ) :
    (botCrossLaplacian X w hw k l).ker =
      (ContinuousLinearMap.adjoint (botInCoboundary X w hw k l)).ker ⊓
        (botCoboundary X w hw k l).ker :=
  ContinuousLinearMap.ker_hodgeLaplacian _ _

end CoboundariesAndLaplacians

/-! ### 3. Reduction to Eckmann's simplicial Hodge Laplacians on intralayer complexes -/

section SimplicialHodgeReduction

private theorem lp_norm_sq {α : Type*} [Fintype α] (f : lp (fun _ : α ↦ ℝ) 2) :
    ‖f‖ ^ 2 = ∑ c : α, (f c) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (f := f) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- Inverse-weight simplicial weight system on `X.topComplex` induced by `w` on `X_{•,-1}`. -/
def topSimplicialWeight {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (n : ℕ) (c : X.topComplex.RealizationCell n) : ℝ :=
  (w ((cellTopEquiv X n).symm c))⁻¹

/-- Evaluation of `topSimplicialWeight`. -/
@[simp, grind =]
theorem topSimplicialWeight_apply {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (n : ℕ) (c : X.topComplex.RealizationCell n) :
    topSimplicialWeight X w n c = (w ((cellTopEquiv X n).symm c))⁻¹ :=
  rfl

/-- Positivity of `topSimplicialWeight`. -/
theorem isPositiveSimplicialWeight_topSimplicialWeight {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w) :
    X.topComplex.IsPositiveSimplicialWeight (topSimplicialWeight X w) :=
  fun _ _ ↦ inv_pos.mpr (hw _)

/-- For unit weights, `topSimplicialWeight` equals `X.topComplex.unitSimplicialWeight`. -/
@[simp]
theorem topSimplicialWeight_unitWeight {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂) :
    topSimplicialWeight X X.unitWeight = X.topComplex.unitSimplicialWeight := by
  funext n c; simp

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Linear isometric isomorphism `C^{k,-1}(X, w) ≃ₗᵢ[ℝ] X.topComplex.HilbertChain k`. -/
def topHilbertEquiv (k : ℕ) :
    WeightedCrossForm X w hw (k : ℤ) (-1) ≃ₗᵢ[ℝ] X.topComplex.HilbertChain k where
  toFun φ :=
    ⟨fun c ↦ Real.sqrt (w ((cellTopEquiv X k).symm c)) * φ ((cellTopEquiv X k).symm c),
      Memℓp.all _⟩
  invFun x := ⟨fun a ↦ (Real.sqrt (w a))⁻¹ * x (cellTopEquiv X k a)⟩
  left_inv φ := by
    ext a
    change (Real.sqrt (w a))⁻¹ *
        (Real.sqrt (w ((cellTopEquiv X k).symm (cellTopEquiv X k a))) *
          φ ((cellTopEquiv X k).symm (cellTopEquiv X k a))) = φ a
    rw [Equiv.symm_apply_apply]
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hw a)).ne' (φ a)
  right_inv x := by
    ext c
    change Real.sqrt (w ((cellTopEquiv X k).symm c)) *
        ((Real.sqrt (w ((cellTopEquiv X k).symm c)))⁻¹ *
          x (cellTopEquiv X k ((cellTopEquiv X k).symm c))) = x c
    rw [Equiv.apply_symm_apply]
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hw _)).ne' (x c)
  map_add' φ ψ := by
    ext c
    rw [lp.coeFn_add, Pi.add_apply]
    change Real.sqrt (w ((cellTopEquiv X k).symm c)) * (φ + ψ) ((cellTopEquiv X k).symm c) = _
    rw [WeightedCrossForm.add_apply]
    ring
  map_smul' r φ := by
    ext c
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change Real.sqrt (w ((cellTopEquiv X k).symm c)) * (r • φ) ((cellTopEquiv X k).symm c) = _
    rw [WeightedCrossForm.smul_apply, RingHom.id_apply]
    ring
  norm_map' φ := by
    let := Fintype.ofFinite (X.Cell (k : ℤ) (-1))
    let := Fintype.ofFinite (X.topComplex.RealizationCell k)
    let g : X.topComplex.HilbertChain k :=
      ⟨fun c ↦ Real.sqrt (w ((cellTopEquiv X k).symm c)) * φ ((cellTopEquiv X k).symm c),
        Memℓp.all _⟩
    change ‖g‖ = ‖φ‖
    rw [← sq_eq_sq₀ (norm_nonneg g) (norm_nonneg φ), lp_norm_sq, ← real_inner_self_eq_norm_sq,
      WeightedCrossForm.inner_eq_sum, ← Fintype.sum_equiv (cellTopEquiv X k)]
    intro a
    change w a * φ a * φ a =
      (Real.sqrt (w ((cellTopEquiv X k).symm (cellTopEquiv X k a))) *
        φ ((cellTopEquiv X k).symm (cellTopEquiv X k a))) ^ 2
    rw [Equiv.symm_apply_apply, mul_pow, Real.sq_sqrt (hw a).le]
    ring

/-- Coordinate evaluation of `topHilbertEquiv`. -/
@[simp, grind =]
theorem topHilbertEquiv_apply (k : ℕ) (φ : WeightedCrossForm X w hw (k : ℤ) (-1))
    (c : X.topComplex.RealizationCell k) :
    topHilbertEquiv X w hw k φ c =
      Real.sqrt (w ((cellTopEquiv X k).symm c)) * φ ((cellTopEquiv X k).symm c) :=
  rfl

/-- `topHilbertEquiv` sends the orthonormal form `u_a` to `X.topComplex.hilbertBasis k`. -/
@[simp, grind =]
theorem topHilbertEquiv_orthonormalForm [LinearOrder V₁] (k : ℕ) (a : X.Cell (k : ℤ) (-1)) :
    topHilbertEquiv X w hw k (WeightedCrossForm.orthonormalForm X w hw a) =
      X.topComplex.hilbertBasis k (cellTopEquiv X k a) := by
  classical
  ext c
  rw [topHilbertEquiv_apply, WeightedCrossForm.orthonormalForm_apply]
  by_cases h : c = cellTopEquiv X k a
  · subst h; simp [(Real.sqrt_pos.mpr (hw a)).ne']
  · have hne : (cellTopEquiv X k).symm c ≠ a := fun hc ↦ h (by rw [← hc, Equiv.apply_symm_apply])
    simp [hne, h]

private theorem topCoboundary_cast_hilbertEquiv [LinearOrder V₁] (k : ℕ)
    (φ : WeightedCrossForm X w hw (k : ℤ) (-1)) :
    topHilbertEquiv X w hw (k + 1)
        (WeightedCrossForm.castForm X w hw (Nat.cast_succ k).symm rfl
          (topCoboundary X w hw (k : ℤ) (-1) φ)) =
      ContinuousLinearMap.adjoint
        (X.topComplex.weightedBoundary (isPositiveSimplicialWeight_topSimplicialWeight X w hw) k)
        (topHilbertEquiv X w hw k φ) := by
  ext c
  rw [← X.topComplex.inner_hilbertBasis_left (k + 1) c,
    ← X.topComplex.inner_hilbertBasis_left (k + 1) c,
    ContinuousLinearMap.adjoint_inner_right, X.topComplex.weightedBoundary_hilbertBasis,
    X.topComplex.inner_hilbertBasis_left, topHilbertEquiv_apply, WeightedCrossForm.castForm_apply]
  let a : X.Cell ((k + 1 : ℕ) : ℤ) (-1) := (cellTopEquiv X (k + 1)).symm c
  have ha_eq : (topCoboundary X w hw (k : ℤ) (-1) φ)
      (CrossBicomplex.Cell.cast (Nat.cast_succ k) rfl a) =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) *
        φ (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a j)) := by
    rw [topCoboundary_apply_succ]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun d ↦ (-1 : ℝ) ^ (j : ℕ) * φ d) ?_
    apply CrossBicomplex.Cell.ext
    simp [CrossBicomplex.Cell.topFace_val]
  change Real.sqrt (w a) *
      (topCoboundary X w hw (k : ℤ) (-1) φ) (CrossBicomplex.Cell.cast (Nat.cast_succ k) rfl a) =
    ⟪∑ j : Fin (k + 2),
      ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt (topSimplicialWeight X w k (c.face j) /
        topSimplicialWeight X w (k + 1) c)) • X.topComplex.hilbertBasis k (c.face j),
      topHilbertEquiv X w hw k φ⟫_ℝ
  rw [ha_eq, Finset.mul_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, X.topComplex.inner_hilbertBasis_left, topHilbertEquiv_apply]
  let b := (cellTopEquiv X k).symm (c.face j)
  have hb : b = CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace a j) := by
    apply CrossBicomplex.Cell.ext
    have h1 : ⇑c.vertexEmbedding = a.1.1.orderEmbOfFin (by have := a.card_fst; omega) :=
      Finset.orderEmbOfFin_unique _ (fun t ↦ c.vertexEmbedding_mem t)
        (AbstractSimplicialComplex.RealizationCell.strictMono_vertexEmbedding _)
    have h2 : ⇑a.topVertex = a.1.1.orderEmbOfFin (by have := a.card_fst; omega) :=
      Finset.orderEmbOfFin_unique _ (CrossBicomplex.Cell.topVertex_mem a)
        (CrossBicomplex.Cell.strictMono_topVertex a)
    have hve : c.vertexEmbedding j = a.topVertex j := congrFun (h1.trans h2.symm) j
    have ha0 : a.1.2 = ∅ := Finset.card_eq_zero.mp (by have := a.card_snd; omega)
    have hb0 : b.1.2 = ∅ := Finset.card_eq_zero.mp (by have := b.card_snd; omega)
    exact Prod.ext (by change (c.face j).1.1 = _; simp [hve]; rfl) (hb0.trans ha0.symm)
  rw [← hb]
  simp only [topSimplicialWeight_apply]
  change Real.sqrt (w a) * ((-1 : ℝ) ^ (j : ℕ) * φ b) =
    ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt ((w b)⁻¹ / (w a)⁻¹)) * (Real.sqrt (w b) * φ b)
  rw [inv_div_inv, Real.sqrt_div (hw a).le]
  have hne : Real.sqrt (w b) ≠ 0 := (Real.sqrt_pos.mpr (hw b)).ne'
  field_simp [hne]

private theorem lie_adjoint_comp {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℝ] G) (T : E →L[ℝ] F) (x : E) :
    ContinuousLinearMap.adjoint (e.toLinearIsometry.toContinuousLinearMap.comp T) (e (T x)) =
      ContinuousLinearMap.adjoint T (T x) := by
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply]
  exact e.inner_map_map (T y) (T x)

private theorem lie_comp_adjoint {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (e : E ≃ₗᵢ[ℝ] F) (T : F →L[ℝ] G) (y : G) :
    (T.comp e.toLinearIsometry.toContinuousLinearMap)
        (ContinuousLinearMap.adjoint (T.comp e.toLinearIsometry.toContinuousLinearMap) y) =
      T (ContinuousLinearMap.adjoint T y) := by
  rw [ContinuousLinearMap.comp_apply]
  congr 1
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [← e.apply_symm_apply x]
  change ⟪e (e.symm x), e _⟫_ℝ = _
  rw [e.inner_map_map, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]
  change ⟪T (e (e.symm x)), y⟫_ℝ = _
  rw [e.apply_symm_apply]

private theorem topInCoboundary_succ_eq [LinearOrder V₁] (n : ℕ) :
    topInCoboundary X w hw ((n + 1 : ℕ) : ℤ) (-1) =
      (((WeightedCrossForm.castForm X w hw (Nat.cast_succ n).symm rfl).toContinuousLinearMap.comp
        (topCoboundary X w hw (n : ℤ) (-1))).comp
          (WeightedCrossForm.castForm X w hw (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)) rfl
            ).toLinearIsometry.toContinuousLinearMap) := by
  ext φ a
  let := Fintype.ofFinite (X.Cell (((n + 1 : ℕ) : ℤ) - 1) (-1))
  let := Fintype.ofFinite (X.Cell (n : ℤ) (-1))
  change topInCoboundary X w hw ((n + 1 : ℕ) : ℤ) (-1) φ a =
    topCoboundary X w hw (n : ℤ) (-1)
      (WeightedCrossForm.castForm X w hw (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)) rfl φ)
      (CrossBicomplex.Cell.cast (Nat.cast_succ n) rfl a)
  rw [topInCoboundary_apply, topCoboundary_apply]
  refine Fintype.sum_equiv
    (CrossBicomplex.Cell.castEquiv X (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)) rfl) _ _
    fun d ↦ ?_
  change topBoundaryCell X ℝ a d * φ d =
    topBoundaryCell X ℝ (CrossBicomplex.Cell.cast (Nat.cast_succ n) rfl a)
      (CrossBicomplex.Cell.cast (add_sub_cancel_right (n : ℤ) 1).symm rfl
        (CrossBicomplex.Cell.cast (by omega) rfl d)) *
      φ (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.cast (by omega) rfl d))
  rw [topBoundaryCell_cast_apply]
  congr 2

/-- `topHilbertEquiv` intertwines `topCrossLaplacian X w hw (k : ℤ) (-1)` with Eckmann's
simplicial Hodge Laplacian `(X.topComplex).hodgeLaplacian _ k`. -/
theorem topHilbertEquiv_topCrossLaplacian [LinearOrder V₁] (k : ℕ)
    (φ : WeightedCrossForm X w hw (k : ℤ) (-1)) :
    topHilbertEquiv X w hw k (topCrossLaplacian X w hw (k : ℤ) (-1) φ) =
      X.topComplex.hodgeLaplacian (isPositiveSimplicialWeight_topSimplicialWeight X w hw) k
        (topHilbertEquiv X w hw k φ) := by
  let hw_top := isPositiveSimplicialWeight_topSimplicialWeight X w hw
  let E₀ : WeightedCrossForm X w hw ((k : ℤ) + 1) (-1) ≃ₗᵢ[ℝ]
      WeightedCrossForm X w hw ((k + 1 : ℕ) : ℤ) (-1) :=
    WeightedCrossForm.castForm X w hw (Nat.cast_succ k).symm rfl
  let T₀ := E₀.toLinearIsometry.toContinuousLinearMap.comp (topCoboundary X w hw (k : ℤ) (-1))
  have hT₀_comm : ∀ ψ, topHilbertEquiv X w hw (k + 1) (T₀ ψ) =
      ContinuousLinearMap.adjoint (X.topComplex.weightedBoundary hw_top k)
        (topHilbertEquiv X w hw k ψ) :=
    fun ψ ↦ topCoboundary_cast_hilbertEquiv X w hw k ψ
  have hT₀_adj : ∀ ξ, topHilbertEquiv X w hw k (ContinuousLinearMap.adjoint T₀ ξ) =
      X.topComplex.weightedBoundary hw_top k (topHilbertEquiv X w hw (k + 1) ξ) := by
    intro ξ
    have hadj := swapFormEquiv_adjoint_intertwine
      (topHilbertEquiv X w hw k) (topHilbertEquiv X w hw (k + 1)) T₀
      (ContinuousLinearMap.adjoint (X.topComplex.weightedBoundary hw_top k)) hT₀_comm ξ
    simpa [ContinuousLinearMap.adjoint_adjoint] using hadj
  have hout : topHilbertEquiv X w hw k (topOutLaplacian X w hw (k : ℤ) (-1) φ) =
      X.topComplex.weightedBoundary hw_top k
        (ContinuousLinearMap.adjoint (X.topComplex.weightedBoundary hw_top k)
          (topHilbertEquiv X w hw k φ)) := by
    change topHilbertEquiv X w hw k
      (ContinuousLinearMap.adjoint (topCoboundary X w hw (k : ℤ) (-1))
        (topCoboundary X w hw (k : ℤ) (-1) φ)) = _
    rw [← lie_adjoint_comp E₀ (topCoboundary X w hw (k : ℤ) (-1)) φ]
    change topHilbertEquiv X w hw k (ContinuousLinearMap.adjoint T₀ (T₀ φ)) = _
    rw [hT₀_adj, hT₀_comm]
  rw [topCrossLaplacian_eq_add, add_apply, map_add, hout]
  cases k with
  | zero =>
    have hEmpty : IsEmpty (X.Cell (((0 : ℕ) : ℤ) - 1) (-1)) :=
      X.isEmpty_cell_of_le (Or.inl ⟨by omega, rfl⟩)
    have hzero : topInLaplacian X w hw ((0 : ℕ) : ℤ) (-1) φ = 0 := by
      dsimp only [topInLaplacian, ContinuousLinearMap.comp_apply]
      have hadj0 : ContinuousLinearMap.adjoint (topInCoboundary X w hw ((0 : ℕ) : ℤ) (-1)) φ =
          0 := by
        ext a; exact isEmptyElim a
      rw [hadj0, map_zero]
    rw [hzero, map_zero, add_zero, X.topComplex.hodgeLaplacian_zero]
    rfl
  | succ n =>
    have hin : topHilbertEquiv X w hw (n + 1) (topInLaplacian X w hw ((n + 1 : ℕ) : ℤ) (-1) φ) =
        ContinuousLinearMap.adjoint (X.topComplex.weightedBoundary hw_top n)
          (X.topComplex.weightedBoundary hw_top n (topHilbertEquiv X w hw (n + 1) φ)) := by
      let S₀ :=
        (WeightedCrossForm.castForm X w hw (Nat.cast_succ n).symm rfl).toContinuousLinearMap.comp
          (topCoboundary X w hw (n : ℤ) (-1))
      have hS₀_comm : ∀ ψ, topHilbertEquiv X w hw (n + 1) (S₀ ψ) =
          ContinuousLinearMap.adjoint (X.topComplex.weightedBoundary hw_top n)
            (topHilbertEquiv X w hw n ψ) :=
        fun ψ ↦ topCoboundary_cast_hilbertEquiv X w hw n ψ
      have hS₀_adj : ∀ ξ, topHilbertEquiv X w hw n (ContinuousLinearMap.adjoint S₀ ξ) =
          X.topComplex.weightedBoundary hw_top n (topHilbertEquiv X w hw (n + 1) ξ) := by
        intro ξ
        have hadj := swapFormEquiv_adjoint_intertwine
          (topHilbertEquiv X w hw n) (topHilbertEquiv X w hw (n + 1)) S₀
          (ContinuousLinearMap.adjoint (X.topComplex.weightedBoundary hw_top n)) hS₀_comm ξ
        simpa [ContinuousLinearMap.adjoint_adjoint] using hadj
      dsimp only [topInLaplacian, ContinuousLinearMap.comp_apply]
      rw [topInCoboundary_succ_eq X w hw n, lie_comp_adjoint, hS₀_comm, hS₀_adj]
    rw [hin, X.topComplex.hodgeLaplacian_succ]
    rfl

/-- Inverse-weight simplicial weight system on `X.botComplex` induced by `w` on `X_{-1,•}`. -/
def botSimplicialWeight {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (n : ℕ) (c : X.botComplex.RealizationCell n) : ℝ :=
  (w ((cellBotEquiv X n).symm c))⁻¹

/-- Positivity of `botSimplicialWeight`. -/
theorem isPositiveSimplicialWeight_botSimplicialWeight {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w) :
    X.botComplex.IsPositiveSimplicialWeight (botSimplicialWeight X w) :=
  fun _ _ ↦ inv_pos.mpr (hw _)

/-- For unit weights, `botSimplicialWeight` equals `X.botComplex.unitSimplicialWeight`. -/
@[simp]
theorem botSimplicialWeight_unitWeight {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂) :
    botSimplicialWeight X X.unitWeight = X.botComplex.unitSimplicialWeight := by
  funext n c; simp [botSimplicialWeight]

/-- Linear isometric isomorphism `C^{-1,l}(X, w) ≃ₗᵢ[ℝ] X.botComplex.HilbertChain l`. -/
def botHilbertEquiv (l : ℕ) :
    WeightedCrossForm X w hw (-1) (l : ℤ) ≃ₗᵢ[ℝ] X.botComplex.HilbertChain l :=
  (WeightedCrossForm.swapFormEquiv X w hw (-1) (l : ℤ)).trans
    (topHilbertEquiv X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l)

/-- `botHilbertEquiv` sends the orthonormal form `u_a` to `X.botComplex.hilbertBasis l`. -/
@[simp, grind =]
theorem botHilbertEquiv_orthonormalForm [LinearOrder V₂] (l : ℕ) (a : X.Cell (-1) (l : ℤ)) :
    botHilbertEquiv X w hw l (WeightedCrossForm.orthonormalForm X w hw a) =
      X.botComplex.hilbertBasis l (cellBotEquiv X l a) := by
  have hsw : WeightedCrossForm.swapFormEquiv X w hw (-1) (l : ℤ)
      (WeightedCrossForm.orthonormalForm X w hw a) =
      WeightedCrossForm.orthonormalForm X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) (CrossBicomplex.Cell.swap a) := by
    classical
    ext b
    rw [WeightedCrossForm.swapFormEquiv_apply, WeightedCrossForm.orthonormalForm_apply,
      WeightedCrossForm.orthonormalForm_apply]
    have hiff : (CrossBicomplex.Cell.swapEquiv X (-1) (l : ℤ)).symm b = a ↔
        b = CrossBicomplex.Cell.swap a :=
      (CrossBicomplex.Cell.swapEquiv X (-1) (l : ℤ)).symm_apply_eq
    simp [hiff]
  change topHilbertEquiv X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l
      (WeightedCrossForm.swapFormEquiv X w hw (-1) (l : ℤ)
        (WeightedCrossForm.orthonormalForm X w hw a)) = _
  rw [hsw, topHilbertEquiv_orthonormalForm]
  rfl

/-- `botHilbertEquiv` intertwines `botCrossLaplacian X w hw (-1) (l : ℤ)` with Eckmann's
simplicial Hodge Laplacian `(X.botComplex).hodgeLaplacian _ l`. -/
theorem botHilbertEquiv_botCrossLaplacian [LinearOrder V₂] (l : ℕ)
    (φ : WeightedCrossForm X w hw (-1) (l : ℤ)) :
    botHilbertEquiv X w hw l (botCrossLaplacian X w hw (-1) (l : ℤ) φ) =
      X.botComplex.hodgeLaplacian (isPositiveSimplicialWeight_botSimplicialWeight X w hw) l
        (botHilbertEquiv X w hw l φ) := by
  change topHilbertEquiv X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) l
      (WeightedCrossForm.swapFormEquiv X w hw (-1) (l : ℤ)
        (botCrossLaplacian X w hw (-1) (l : ℤ) φ)) = _
  rw [swapFormEquiv_botCrossLaplacian]
  exact topHilbertEquiv_topCrossLaplacian X.swap (WeightedCrossForm.swapWeight X w)
    (WeightedCrossForm.isPositiveWeight_swap X w hw) l _

/-- Diagonal representation of `L^T_{-1,l}` on `C^{-1,l}(X, w)` (`hodge.tex:122`):
`L^T_{-1,l} e_a = w(a)^{-1} deg_{TO}(a, w) • e_a`. -/
theorem topCrossLaplacian_neg_one_elemForm [LinearOrder V₁] {l : ℤ} (a : X.Cell (-1) l) :
    topCrossLaplacian X w hw (-1) l (WeightedCrossForm.elemForm X w hw a) =
      ((w a)⁻¹ * X.degTO w a) • WeightedCrossForm.elemForm X w hw a := by
  classical
  have hl : 0 ≤ l := by
    have ha := a.card_fst
    rcases X.nonempty_of_mem a.2.1 with h1 | h2
    · have := Finset.card_pos.mpr h1; omega
    · have := Finset.card_pos.mpr h2; have := a.card_snd; omega
  have hEmpty : IsEmpty (X.Cell ((-1 : ℤ) - 1) l) :=
    X.isEmpty_cell_of_le (Or.inr (Or.inl (by omega)))
  have hin0 : topInLaplacian X w hw (-1) l (WeightedCrossForm.elemForm X w hw a) = 0 := by
    dsimp only [topInLaplacian, ContinuousLinearMap.comp_apply]
    have hadj0 : ContinuousLinearMap.adjoint (topInCoboundary X w hw (-1) l)
        (WeightedCrossForm.elemForm X w hw a) = 0 := by
      ext c; exact isEmptyElim c
    rw [hadj0, map_zero]
  let := Fintype.ofFinite (X.Cell ((-1 : ℤ) + 1) l)
  let := Fintype.ofFinite (X.Cell (-1) l)
  have hcast : ∀ (c : X.Cell ((-1 : ℤ) + 1) l) (x : X.Cell (-1) l),
      topBoundaryCell X ℝ c
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (-1 : ℤ) 1).symm rfl x) =
        if x.1.2 = c.1.2 then 1 else 0 := by
    intro c x
    let c₀ : X.Cell 0 l := CrossBicomplex.Cell.cast (by omega) rfl c
    have hx1 : x.1.1 = ∅ := Finset.card_eq_zero.mp (by have := x.card_fst; omega)
    conv_lhs => rw [show c = CrossBicomplex.Cell.cast (by omega) rfl c₀ from
      CrossBicomplex.Cell.ext rfl]
    rw [topBoundaryCell_cast_apply, topBoundaryCell_zero_of_nonneg X ℝ hl c₀]
    by_cases h : x.1.2 = c.1.2
    · have hx : CrossBicomplex.Cell.cast (by omega : (-1 : ℤ) = (0 : ℤ) - 1) rfl
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (-1 : ℤ) 1).symm rfl x) =
          CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.botHoriz c₀ hl) :=
        CrossBicomplex.Cell.ext (Prod.ext hx1 h)
      rw [ite_eq_left h, hx, Finsupp.single_eq_same]
    · have hx : CrossBicomplex.Cell.cast (by omega : (-1 : ℤ) = (0 : ℤ) - 1) rfl
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (-1 : ℤ) 1).symm rfl x) ≠
          CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.botHoriz c₀ hl) :=
        fun heq ↦ h (congrArg (fun d ↦ d.1.2) heq)
      rw [ite_eq_right h, Finsupp.single_apply, ite_eq_right hx.symm]
  ext b
  rw [topCrossLaplacian_eq_add, add_apply, hin0, WeightedCrossForm.smul_apply]
  change (ContinuousLinearMap.adjoint (topCoboundary X w hw (-1) l)
      (topCoboundary X w hw (-1) l (WeightedCrossForm.elemForm X w hw a))) b + 0 = _
  rw [add_zero, adjoint_topCoboundary_apply]
  simp only [topCoboundary_elemForm, hcast]
  by_cases hba : b = a
  · rw [hba, WeightedCrossForm.elemForm_apply_self, mul_one, CrossBicomplex.degTO_eq_sum,
      Finset.mul_sum]
    have ha0 : a.1.1 = ∅ := Finset.card_eq_zero.mp (by have := a.card_fst; omega)
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [show (a.1.2 = c.1.2 ∧ a.1.1 ⊆ c.1.1) ↔ a.1.2 = c.1.2 by simp [ha0]]
    split_ifs <;> ring
  · rw [WeightedCrossForm.elemForm_apply_of_ne X w hw hba, mul_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have h1 : b.1.1 = ∅ := Finset.card_eq_zero.mp (by have := b.card_fst; omega)
    have h2 : a.1.1 = ∅ := Finset.card_eq_zero.mp (by have := a.card_fst; omega)
    have hne2 : b.1.2 ≠ a.1.2 :=
      fun h ↦ hba (CrossBicomplex.Cell.ext (Prod.ext (h1.trans h2.symm) h))
    by_cases hb : b.1.2 = c.1.2
    · have ha : a.1.2 ≠ c.1.2 := fun h ↦ hne2 (hb.trans h.symm)
      simp [hb, ha]
    · simp [hb]

/-- Diagonal representation of `L^B_{k,-1}` on `C^{k,-1}(X, w)` (`hodge.tex:122`):
`L^B_{k,-1} e_a = w(a)^{-1} deg_{BO}(a, w) • e_a`. -/
theorem botCrossLaplacian_neg_one_elemForm [LinearOrder V₂] {k : ℤ} (a : X.Cell k (-1)) :
    botCrossLaplacian X w hw k (-1) (WeightedCrossForm.elemForm X w hw a) =
      ((w a)⁻¹ * X.degBO w a) • WeightedCrossForm.elemForm X w hw a := by
  apply (WeightedCrossForm.swapFormEquiv X w hw k (-1)).injective
  rw [swapFormEquiv_botCrossLaplacian, map_smul]
  have hsw : WeightedCrossForm.swapFormEquiv X w hw k (-1)
      (WeightedCrossForm.elemForm X w hw a) =
      WeightedCrossForm.elemForm X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) (CrossBicomplex.Cell.swap a) := by
    classical
    ext b
    rw [WeightedCrossForm.swapFormEquiv_apply, WeightedCrossForm.elemForm_apply,
      WeightedCrossForm.elemForm_apply]
    simp [(CrossBicomplex.Cell.swapEquiv X k (-1)).symm_apply_eq]
  rw [hsw, topCrossLaplacian_neg_one_elemForm, CrossBicomplex.degBO_eq_degTO_swap]
  rfl

end SimplicialHodgeReduction

end Papers.arxiv_2305_05860

end

end
