module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transformer Encoder Combinators and Lemma 1 (`last_pos`)

This module builds a compositional library for constructing Unique Hard Attention Transformers
(`UHAT`) and Average Hard Attention Transformers (`AHAT`) on `EuclideanSpace ℝ (Fin d)`:

- Coordinate constructors (`eVec`), affine-map constructors (`mkLinearMap`, `mkAffineMap`,
  `mkPairAffineMap`), and position-wise affine layers (`UHATLayer.affine`, `AHATLayer.affine`).
- State-preserving right-extension combinators (`UHAT.extendRight`, `AHAT.extendRight`) that run
  an encoder on the first `d` coordinates while preserving `r` auxiliary coordinates unchanged.
- Position-wise ReLU/affine gadgets for `max`, `min`, Boolean `not` and `or` (`main.tex` §3.3),
  and the integer nonnegativity indicator (`main.tex` Appendix, proof of Theorem 2).
- The last-position broadcast gadget and **Lemma 1** (`\label{last_pos}`, `main.tex:392-398`):
  an UHAT (and matching AHAT) transforming `x_0, ..., x_{n-2}, x_{n-1} ↦ x_0, ..., x_{n-2}, 0`
  for `x_i ∈ [0, 1]` using the length-independent positional encoding `(i, 1/(i + 1))`.

All declarations live inside `namespace Papers.arxiv_2310_03817` and are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03817

/-! ### 1. Coordinate Constructors and Affine Maps on `EuclideanSpace ℝ (Fin d)` -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin d)` from a coordinate function `Fin d → ℝ`. -/
noncomputable def eVec {d : ℕ} (f : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm f

/-- Coordinate evaluation of `eVec`. -/
@[simp]
theorem eVec_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) : eVec f i = f i := by
  simp [eVec]

/-- Extensionality for `EuclideanSpace ℝ (Fin d)` via coordinate equality. -/
theorem eVec_ext {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (h : ∀ i : Fin d, x i = y i) :
    x = y := by
  ext i
  exact h i

/-- Inner product on `EuclideanSpace ℝ (Fin d)` as a finite sum `∑ k, x k * y k`. -/
theorem inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ k : Fin d, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Append two vectors `x ∈ ℝ^d` and `y ∈ ℝ^r` into `ℝ^(d + r)`. -/
noncomputable def eAppend {d r : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin (d + r)) :=
  eVec (Fin.addCases (fun i ↦ x i) (fun j ↦ y j))

/-- Left projection `ℝ^(d + r) → ℝ^d`. -/
noncomputable def eTake {d r : ℕ} (v : EuclideanSpace ℝ (Fin (d + r))) :
    EuclideanSpace ℝ (Fin d) :=
  eVec fun i ↦ v (Fin.castAdd r i)

/-- Right projection `ℝ^(d + r) → ℝ^r`. -/
noncomputable def eDrop {d r : ℕ} (v : EuclideanSpace ℝ (Fin (d + r))) :
    EuclideanSpace ℝ (Fin r) :=
  eVec fun j ↦ v (Fin.natAdd d j)

/-- Left coordinates of `eAppend`. -/
@[simp]
theorem eAppend_castAdd {d r : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r))
    (i : Fin d) : eAppend x y (Fin.castAdd r i) = x i := by
  simp [eAppend, Fin.addCases_left]

/-- Right coordinates of `eAppend`. -/
@[simp]
theorem eAppend_natAdd {d r : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r))
    (j : Fin r) : eAppend x y (Fin.natAdd d j) = y j := by
  simp [eAppend, Fin.addCases_right]

/-- `eTake (eAppend x y) = x`. -/
@[simp]
theorem eTake_eAppend {d r : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)) :
    eTake (eAppend x y) = x := by
  apply eVec_ext
  intro i
  simp [eTake]

/-- `eDrop (eAppend x y) = y`. -/
@[simp]
theorem eDrop_eAppend {d r : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)) :
    eDrop (eAppend x y) = y := by
  apply eVec_ext
  intro j
  simp [eDrop]

/-- `eAppend (eTake v) (eDrop v) = v`. -/
@[simp]
theorem eAppend_eTake_eDrop {d r : ℕ} (v : EuclideanSpace ℝ (Fin (d + r))) :
    eAppend (eTake v) (eDrop v) = v := by
  apply eVec_ext
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [eTake]
  · simp [eDrop]

/-- Coordinate of `eTake`. -/
@[simp]
theorem eTake_apply {d r : ℕ} (v : EuclideanSpace ℝ (Fin (d + r))) (i : Fin d) :
    eTake v i = v (Fin.castAdd r i) := by
  simp [eTake]

/-- Coordinate of `eDrop`. -/
@[simp]
theorem eDrop_apply {d r : ℕ} (v : EuclideanSpace ℝ (Fin (d + r))) (j : Fin r) :
    eDrop v j = v (Fin.natAdd d j) := by
  simp [eDrop]

/-- Inner product of appended vectors splits into the sum of left and right inner products. -/
theorem inner_eAppend {d r : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d))
    (y₁ y₂ : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (eAppend x₁ y₁) (eAppend x₂ y₂) = inner ℝ x₁ x₂ + inner ℝ y₁ y₂ := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, Fin.sum_univ_add]
  simp

/-- Linear map `eTakeLin : ℝ^(d + r) →ₗ[ℝ] ℝ^d`. -/
noncomputable def eTakeLin (d r : ℕ) :
    EuclideanSpace ℝ (Fin (d + r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := eTake
  map_add' x y := eVec_ext fun i ↦ by simp [eTake]
  map_smul' c x := eVec_ext fun i ↦ by simp [eTake]

/-- Linear map `eDropLin : ℝ^(d + r) →ₗ[ℝ] ℝ^r`. -/
noncomputable def eDropLin (d r : ℕ) :
    EuclideanSpace ℝ (Fin (d + r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun := eDrop
  map_add' x y := eVec_ext fun j ↦ by simp [eDrop]
  map_smul' c x := eVec_ext fun j ↦ by simp [eDrop]

/-- Linear map `eAppendLin : ℝ^d × ℝ^r →ₗ[ℝ] ℝ^(d + r)`. -/
noncomputable def eAppendLin (d r : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + r)) where
  toFun p := eAppend p.1 p.2
  map_add' p q := eVec_ext fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  map_smul' c p := eVec_ext fun k ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Construct a linear map `ℝ^d →ₗ[ℝ] ℝ^e` from a matrix `M : Fin e → Fin d → ℝ`. -/
noncomputable def mkLinearMap {d e : ℕ} (M : Fin e → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin e) where
  toFun v := eVec fun j ↦ ∑ k : Fin d, M j k * v k
  map_add' x y := eVec_ext fun j ↦ by
    simp only [eVec_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := eVec_ext fun j ↦ by
    simp only [eVec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Coordinate evaluation of `mkLinearMap`. -/
@[simp]
theorem mkLinearMap_apply {d e : ℕ} (M : Fin e → Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin e) :
    mkLinearMap M v j = ∑ k : Fin d, M j k * v k := by
  simp [mkLinearMap]

/-- Construct an affine map `ℝ^d →ᵃ[ℝ] ℝ^e` from a matrix `M` and offset `b`. -/
noncomputable def mkAffineMap {d e : ℕ} (M : Fin e → Fin d → ℝ) (b : Fin e → ℝ) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e) where
  toFun v := mkLinearMap M v + eVec b
  linear := mkLinearMap M
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- Coordinate evaluation of `mkAffineMap`. -/
@[simp]
theorem mkAffineMap_apply {d e : ℕ} (M : Fin e → Fin d → ℝ) (b : Fin e → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin e) :
    mkAffineMap M b v j = (∑ k : Fin d, M j k * v k) + b j := by
  simp [mkAffineMap]

/-- Construct a linear map `ℝ^d × ℝ^d →ₗ[ℝ] ℝ^e` from two matrices `M₁, M₂`. -/
noncomputable def mkPairLinearMap {d e : ℕ} (M₁ M₂ : Fin e → Fin d → ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin e) where
  toFun p := mkLinearMap M₁ p.1 + mkLinearMap M₂ p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

/-- Construct an affine map `ℝ^d × ℝ^d →ᵃ[ℝ] ℝ^e` from two matrices `M₁, M₂` and offset `b`. -/
noncomputable def mkPairAffineMap {d e : ℕ} (M₁ M₂ : Fin e → Fin d → ℝ) (b : Fin e → ℝ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin e) where
  toFun p := mkPairLinearMap M₁ M₂ p + eVec b
  linear := mkPairLinearMap M₁ M₂
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- Coordinate evaluation of `mkPairAffineMap`. -/
@[simp]
theorem mkPairAffineMap_apply {d e : ℕ} (M₁ M₂ : Fin e → Fin d → ℝ) (b : Fin e → ℝ)
    (v a : EuclideanSpace ℝ (Fin d)) (j : Fin e) :
    mkPairAffineMap M₁ M₂ b (v, a) j =
      (∑ k : Fin d, M₁ j k * v k) + (∑ k : Fin d, M₂ j k * a k) + b j := by
  simp [mkPairAffineMap, mkPairLinearMap]

/-- Standard basis vector `e_k` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdBasis {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  eVec fun j ↦ if j = k then 1 else 0

/-- Inner product with `stdBasis k` extracts coordinate `k`. -/
@[simp]
theorem inner_stdBasis_left {d : ℕ} (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (stdBasis k) v = v k := by
  rw [inner_eq_sum]
  simp [stdBasis]

/-! ### 2. Position-Wise Affine Layers and Right-Extension Combinators -/

/-- A standard UHAT layer that ignores attention and applies a position-wise affine map `f`
(`main.tex` §2.1: "standard layers can do arbitrary position-wise affine transformations"). -/
noncomputable def UHATLayer.affine {d e : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)) : UHATLayer d e :=
  .standard (AffineMap.const ℝ _ 0) (AffineMap.const ℝ _ 0)
    (f.comp (LinearMap.fst ℝ _ _).toAffineMap)

/-- Evaluation of `UHATLayer.affine`. -/
@[simp]
theorem UHATLayer.eval_affine {d e n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (UHATLayer.affine f).eval hn v i = f (v i) := by
  simp [UHATLayer.affine, UHATLayer.eval_standard]

/-- A single-layer UHAT applying a position-wise affine map `f`. -/
noncomputable def UHAT.ofAffine {d e : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)) : UHAT d e :=
  .cons (.affine f) .nil

/-- Evaluation of `UHAT.ofAffine`. -/
@[simp]
theorem UHAT.eval_ofAffine {d e n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (UHAT.ofAffine f).eval hn v i = f (v i) := by
  simp [UHAT.ofAffine]

/-- A standard AHAT layer that ignores attention and applies a position-wise affine map `f`. -/
noncomputable def AHATLayer.affine {d e : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)) : AHATLayer d e :=
  .standard false (AffineMap.const ℝ _ 0) (AffineMap.const ℝ _ 0)
    (f.comp (LinearMap.fst ℝ _ _).toAffineMap)

/-- Evaluation of `AHATLayer.affine`. -/
@[simp]
theorem AHATLayer.eval_affine {d e n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (AHATLayer.affine f).eval v i = f (v i) := by
  simp [AHATLayer.affine, AHATLayer.eval_standard]

/-- A single-layer AHAT applying a position-wise affine map `f`. -/
noncomputable def AHAT.ofAffine {d e : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)) : AHAT d e :=
  .cons (.affine f) .nil

/-- Evaluation of `AHAT.ofAffine`. -/
@[simp]
theorem AHAT.eval_ofAffine {d e n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (AHAT.ofAffine f).eval v i = f (v i) := by
  simp [AHAT.ofAffine]

/-- Lift an affine map `f : ℝ^d →ᵃ[ℝ] ℝ^d` to `ℝ^(d + r) →ᵃ[ℝ] ℝ^(d + r)` by applying `f` to
the first `d` coordinates and zeroing the last `r` coordinates. -/
noncomputable def liftLeftZero {d : ℕ} (r : ℕ)
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + r)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + r)) :=
  (eAppendLin d r).toAffineMap.comp
    ((f.comp (eTakeLin d r).toAffineMap).prod (AffineMap.const ℝ _ 0))

/-- Evaluation of `liftLeftZero`. -/
@[simp]
theorem liftLeftZero_apply {d : ℕ} (r : ℕ)
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin (d + r))) :
    liftLeftZero r f v = eAppend (f (eTake v)) 0 := by
  rfl

/-- Lift `C : ℝ^d × ℝ^d →ᵃ[ℝ] ℝ^e` to `ℝ^(d + r) × ℝ^(d + r) →ᵃ[ℝ] ℝ^(e + r)` by applying `C`
to the left `d` coordinates and copying the right `r` coordinates of the first input unchanged. -/
noncomputable def liftPairKeepRight {d e : ℕ} (r : ℕ)
    (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin e)) :
    (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (e + r)) :=
  let projL : (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) →ᵃ[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ((eTakeLin d r).comp (LinearMap.fst ℝ _ _)).toAffineMap.prod
      ((eTakeLin d r).comp (LinearMap.snd ℝ _ _)).toAffineMap
  let projR : (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r) :=
    ((eDropLin d r).comp (LinearMap.fst ℝ _ _)).toAffineMap
  (eAppendLin e r).toAffineMap.comp ((C.comp projL).prod projR)

/-- Evaluation of `liftPairKeepRight`. -/
@[simp]
theorem liftPairKeepRight_apply {d e : ℕ} (r : ℕ)
    (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin e))
    (v a : EuclideanSpace ℝ (Fin (d + r))) :
    liftPairKeepRight r C (v, a) = eAppend (C (eTake v, eTake a)) (eDrop v) := by
  rfl

/-- Extend a single UHAT layer by `r` pass-through coordinates on the right. -/
noncomputable def UHATLayer.extendRight {d e : ℕ} (r : ℕ) :
    UHATLayer d e → UHATLayer (d + r) (e + r)
  | .standard A B C => .standard (liftLeftZero r A) (liftLeftZero r B) (liftPairKeepRight r C)
  | .relu k => .relu (Fin.castAdd r k)

/-- `UHATLayer.extendRight` acts identically on the first `d` coordinates and preserves the last
`r` coordinates. -/
theorem UHATLayer.eval_extendRight {d e n : ℕ} (hn : 0 < n) (r : ℕ) (L : UHATLayer d e)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    (L.extendRight r).eval hn (fun j ↦ eAppend (x j) (y j)) i =
      eAppend (L.eval hn x i) (y i) := by
  cases L with
  | standard A B C =>
    simp only [UHATLayer.extendRight, UHATLayer.eval_standard, liftLeftZero_apply,
      liftPairKeepRight_apply, eTake_eAppend, eDrop_eAppend]
    have hscore : (fun j ↦ inner ℝ (eAppend (A (x i)) (0 : EuclideanSpace ℝ (Fin r)))
        (eAppend (B (x j)) 0)) = (fun j ↦ inner ℝ (A (x i)) (B (x j))) := by
      funext j
      rw [inner_eAppend, inner_zero_left, add_zero]
    simp only [hscore]
  | relu k =>
    apply eVec_ext
    intro m
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
    · simp only [UHATLayer.extendRight, UHATLayer.eval_relu, reluCoord_apply, eAppend_castAdd]
      by_cases h : a = k
      · subst h; simp
      · have hne : Fin.castAdd r a ≠ Fin.castAdd r k :=
          fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
        simp [h, hne]
    · have hne : Fin.natAdd d b ≠ Fin.castAdd r k := by
        intro hc
        have hv := congrArg Fin.val hc
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [UHATLayer.extendRight, UHATLayer.eval_relu, reluCoord_apply, hne]

/-- Extend a UHAT encoder by `r` pass-through coordinates on the right. -/
noncomputable def UHAT.extendRight {d e : ℕ} (r : ℕ) : UHAT d e → UHAT (d + r) (e + r)
  | .nil => .nil
  | .cons L rest => .cons (L.extendRight r) (rest.extendRight r)

/-- `UHAT.extendRight` acts identically on the first `d` coordinates and preserves the last `r`
coordinates. -/
theorem UHAT.eval_extendRight {d e n : ℕ} (hn : 0 < n) (r : ℕ) (T : UHAT d e)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin r)) :
    (T.extendRight r).eval hn (fun j ↦ eAppend (x j) (y j)) =
      fun j ↦ eAppend (T.eval hn x j) (y j) := by
  induction T with
  | nil => simp [UHAT.extendRight]
  | cons L rest ih =>
    simp only [UHAT.extendRight, UHAT.eval_cons]
    have hstep : (L.extendRight r).eval hn (fun j ↦ eAppend (x j) (y j)) =
        fun j ↦ eAppend (L.eval hn x j) (y j) :=
      funext fun j ↦ UHATLayer.eval_extendRight hn r L x y j
    rw [hstep]
    exact ih (L.eval hn x)

/-- Extend a single AHAT layer by `r` pass-through coordinates on the right. -/
noncomputable def AHATLayer.extendRight {d e : ℕ} (r : ℕ) :
    AHATLayer d e → AHATLayer (d + r) (e + r)
  | .standard mask A B C =>
      .standard mask (liftLeftZero r A) (liftLeftZero r B) (liftPairKeepRight r C)
  | .relu k => .relu (Fin.castAdd r k)

/-- `eTake` commutes with finite sums and scalar multiplication. -/
private theorem eTake_smul_sum {d r n : ℕ} (S : Finset (Fin n)) (c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin r)) :
    eTake (c • ∑ j ∈ S, eAppend (x j) (y j)) = c • ∑ j ∈ S, x j := by
  have hlin : eTake (c • ∑ j ∈ S, eAppend (x j) (y j)) =
      eTakeLin d r (c • ∑ j ∈ S, eAppend (x j) (y j)) := rfl
  rw [hlin, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact eTake_eAppend (x j) (y j)

/-- `AHATLayer.extendRight` acts identically on the first `d` coordinates and preserves the last
`r` coordinates. -/
theorem AHATLayer.eval_extendRight {d e n : ℕ} (r : ℕ) (L : AHATLayer d e)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    (L.extendRight r).eval (fun j ↦ eAppend (x j) (y j)) i =
      eAppend (L.eval x i) (y i) := by
  cases L with
  | standard mask A B C =>
    simp only [AHATLayer.extendRight, AHATLayer.eval_standard, liftLeftZero_apply,
      liftPairKeepRight_apply, eTake_eAppend, eDrop_eAppend]
    have hscore : (fun j ↦ inner ℝ (eAppend (A (x i)) (0 : EuclideanSpace ℝ (Fin r)))
        (eAppend (B (x j)) 0)) = (fun j ↦ inner ℝ (A (x i)) (B (x j))) := by
      funext j
      rw [inner_eAppend, inner_zero_left, add_zero]
    simp only [hscore, eTake_smul_sum]
  | relu k =>
    apply eVec_ext
    intro m
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
    · simp only [AHATLayer.extendRight, AHATLayer.eval_relu, reluCoord_apply, eAppend_castAdd]
      by_cases h : a = k
      · subst h; simp
      · have hne : Fin.castAdd r a ≠ Fin.castAdd r k :=
          fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
        simp [h, hne]
    · have hne : Fin.natAdd d b ≠ Fin.castAdd r k := by
        intro hc
        have hv := congrArg Fin.val hc
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [AHATLayer.extendRight, AHATLayer.eval_relu, reluCoord_apply, hne]

/-- Extend an AHAT encoder by `r` pass-through coordinates on the right. -/
noncomputable def AHAT.extendRight {d e : ℕ} (r : ℕ) : AHAT d e → AHAT (d + r) (e + r)
  | .nil => .nil
  | .cons L rest => .cons (L.extendRight r) (rest.extendRight r)

/-- `AHAT.extendRight` acts identically on the first `d` coordinates and preserves the last `r`
coordinates. -/
theorem AHAT.eval_extendRight {d e n : ℕ} (r : ℕ) (T : AHAT d e)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin r)) :
    (T.extendRight r).eval (fun j ↦ eAppend (x j) (y j)) =
      fun j ↦ eAppend (T.eval x j) (y j) := by
  induction T with
  | nil => simp [AHAT.extendRight]
  | cons L rest ih =>
    simp only [AHAT.extendRight, AHAT.eval_cons]
    have hstep : (L.extendRight r).eval (fun j ↦ eAppend (x j) (y j)) =
        fun j ↦ eAppend (L.eval x j) (y j) :=
      funext fun j ↦ AHATLayer.eval_extendRight r L x y j
    rw [hstep]
    exact ih (L.eval x)

/-- Embed a single UHAT layer as an unmasked AHAT layer. -/
def UHATLayer.toAHATLayer {d e : ℕ} : UHATLayer d e → AHATLayer d e
  | .standard A B C => .standard false A B C
  | .relu k => .relu k

/-- `UHATLayer.toAHATLayer` maps `UHATLayer.affine` to `AHATLayer.affine`. -/
@[simp]
theorem UHATLayer.toAHATLayer_affine {d e : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e)) :
    (UHATLayer.affine f).toAHATLayer = AHATLayer.affine f := by
  rfl

/-- `UHATLayer.toAHATLayer` maps `UHATLayer.relu` to `AHATLayer.relu`. -/
@[simp]
theorem UHATLayer.toAHATLayer_relu {d : ℕ} (k : Fin d) :
    (UHATLayer.relu k).toAHATLayer = AHATLayer.relu k := by
  rfl

/-- Embed a UHAT encoder as an unmasked AHAT encoder. -/
def UHAT.toAHAT {d e : ℕ} : UHAT d e → AHAT d e
  | .nil => .nil
  | .cons L rest => .cons L.toAHATLayer rest.toAHAT

/-- A standard AHAT layer with `maskFuture = false` and a unique maximizer `j₀` agrees with
picking `v j₀` directly. -/
theorem AHATLayer.eval_standard_singleton {d e n : ℕ}
    (A B : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (C : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i j₀ : Fin n)
    (hstrict : ∀ j : Fin n, j ≠ j₀ → inner ℝ (A (v i)) (B (v j)) < inner ℝ (A (v i)) (B (v j₀))) :
    (AHATLayer.standard false A B C).eval v i = C (v i, v j₀) := by
  rw [AHATLayer.eval_standard]
  have hS : argmaxSet (attnDomain false i) (attnDomain_nonempty false i)
      (fun j ↦ inner ℝ (A (v i)) (B (v j))) = {j₀} := by
    apply argmaxSet_eq_singleton
    · simp
    · intro j _ hj
      exact hstrict j hj
  simp only [hS, Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]

/-! ### 3. Position-Wise ReLU/Affine Gadgets (Boolean Operations, `max`, `min`, Indicators) -/

/-- UHAT computing `max(x, y) = max(0, x - y) + y` on `ℝ^2 → ℝ^1` (`main.tex` §2.1). -/
noncomputable def maxTwoUHAT : UHAT 2 1 :=
  let step1 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mkAffineMap ![ ![1, -1], ![0, 1] ] ![0, 0]
  let step3 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![1, 1] ] ![0]
  .cons (.affine step1) (.cons (.relu 0) (.cons (.affine step3) .nil))

/-- `maxTwoUHAT` computes `max (v i 0) (v i 1)` position-wise. -/
theorem eval_maxTwoUHAT {n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    maxTwoUHAT.eval hn v i 0 = max (v i 0) (v i 1) := by
  have heq : maxTwoUHAT.eval hn v i 0 = max 0 (v i 0 - v i 1) + v i 1 := by
    simp [maxTwoUHAT, Fin.sum_univ_two, sub_eq_add_neg]
  rw [heq]
  rcases le_total (v i 0) (v i 1) with hle | hle
  · rw [max_eq_left (by linarith), max_eq_right hle]; ring
  · rw [max_eq_right (by linarith), max_eq_left hle]; ring

/-- AHAT computing `max(x, y) = max(0, x - y) + y` on `ℝ^2 → ℝ^1`. -/
noncomputable def maxTwoAHAT : AHAT 2 1 :=
  let step1 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mkAffineMap ![ ![1, -1], ![0, 1] ] ![0, 0]
  let step3 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![1, 1] ] ![0]
  .cons (.affine step1) (.cons (.relu 0) (.cons (.affine step3) .nil))

/-- `maxTwoAHAT` computes `max (v i 0) (v i 1)` position-wise. -/
theorem eval_maxTwoAHAT {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    maxTwoAHAT.eval v i 0 = max (v i 0) (v i 1) := by
  have heq : maxTwoAHAT.eval v i 0 = max 0 (v i 0 - v i 1) + v i 1 := by
    simp [maxTwoAHAT, Fin.sum_univ_two, sub_eq_add_neg]
  rw [heq]
  rcases le_total (v i 0) (v i 1) with hle | hle
  · rw [max_eq_left (by linarith), max_eq_right hle]; ring
  · rw [max_eq_right (by linarith), max_eq_left hle]; ring

/-- AHAT computing `min(x, y) = x - max(0, x - y)` on `ℝ^2 → ℝ^1`. -/
noncomputable def minTwoAHAT : AHAT 2 1 :=
  let step1 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mkAffineMap ![ ![1, -1], ![1, 0] ] ![0, 0]
  let step3 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![-1, 1] ] ![0]
  .cons (.affine step1) (.cons (.relu 0) (.cons (.affine step3) .nil))

/-- `minTwoAHAT` computes `min (v i 0) (v i 1)` position-wise. -/
theorem eval_minTwoAHAT {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    minTwoAHAT.eval v i 0 = min (v i 0) (v i 1) := by
  have heq : minTwoAHAT.eval v i 0 = -max 0 (v i 0 - v i 1) + v i 0 := by
    simp [minTwoAHAT, Fin.sum_univ_two, sub_eq_add_neg]
  rw [heq]
  rcases le_total (v i 0) (v i 1) with hle | hle
  · rw [max_eq_left (by linarith), min_eq_left hle]; ring
  · rw [max_eq_right (by linarith), min_eq_right hle]; ring

/-- UHAT computing Boolean negation `x ↦ 1 - x` (`main.tex:375`). -/
noncomputable def notBitUHAT : UHAT 1 1 :=
  UHAT.ofAffine (mkAffineMap ![ ![-1] ] ![1])

/-- Evaluation of `notBitUHAT`. -/
theorem eval_notBitUHAT {n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    notBitUHAT.eval hn v i 0 = 1 - v i 0 := by
  simp [notBitUHAT]
  ring

/-- AHAT computing Boolean negation `x ↦ 1 - x`. -/
noncomputable def notBitAHAT : AHAT 1 1 :=
  AHAT.ofAffine (mkAffineMap ![ ![-1] ] ![1])

/-- Evaluation of `notBitAHAT`. -/
theorem eval_notBitAHAT {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    notBitAHAT.eval v i 0 = 1 - v i 0 := by
  simp [notBitAHAT]
  ring

/-- UHAT computing Boolean disjunction `(x, y) ↦ (max(2x - 1, 2y - 1) + 1) / 2` (`main.tex:375`). -/
noncomputable def orBitUHAT : UHAT 2 1 :=
  let pre : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mkAffineMap ![ ![2, 0], ![0, 2] ] ![-1, -1]
  let post : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![1 / 2] ] ![1 / 2]
  (UHAT.ofAffine pre).comp (maxTwoUHAT.comp (UHAT.ofAffine post))

/-- `orBitUHAT` evaluates to `(max (2*x - 1) (2*y - 1) + 1) / 2` (= `max x y`, exact OR on
`{0, 1}`). -/
theorem eval_orBitUHAT {n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    orBitUHAT.eval hn v i 0 = max (v i 0) (v i 1) := by
  have heq : orBitUHAT.eval hn v i 0 =
      (1 / 2) * max (2 * v i 0 + -1) (2 * v i 1 + -1) + 1 / 2 := by
    simp [orBitUHAT, eval_maxTwoUHAT, Fin.sum_univ_two]
  rw [heq]
  rcases le_total (v i 0) (v i 1) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

/-- AHAT computing Boolean disjunction `max x y`. -/
noncomputable def orBitAHAT : AHAT 2 1 :=
  let pre : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mkAffineMap ![ ![2, 0], ![0, 2] ] ![-1, -1]
  let post : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![1 / 2] ] ![1 / 2]
  (AHAT.ofAffine pre).comp (maxTwoAHAT.comp (AHAT.ofAffine post))

/-- `orBitAHAT` evaluates to `max (v i 0) (v i 1)`. -/
theorem eval_orBitAHAT {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    orBitAHAT.eval v i 0 = max (v i 0) (v i 1) := by
  have heq : orBitAHAT.eval v i 0 =
      (1 / 2) * max (2 * v i 0 + -1) (2 * v i 1 + -1) + 1 / 2 := by
    simp [orBitAHAT, eval_maxTwoAHAT, Fin.sum_univ_two]
  rw [heq]
  rcases le_total (v i 0) (v i 1) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

/-- AHAT computing `max(min(0, l) + 1, 0) = 𝕀{l ≥ 0}` for integer inputs `l ∈ ℤ`
(`main.tex:756`). -/
noncomputable def nonnegIntIndicatorAHAT : AHAT 1 1 :=
  let neg : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![-1] ] ![0]
  let shift : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![-1] ] ![1]
  .cons (.affine neg) (.cons (.relu 0) (.cons (.affine shift) (.cons (.relu 0) .nil)))

/-- For any integer `z : ℤ`, `nonnegIntIndicatorAHAT` outputs `1` if `0 ≤ z` and `0` if `z < 0`. -/
theorem eval_nonnegIntIndicatorAHAT {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 1)) (i : Fin n)
    (z : ℤ) (hz : v i 0 = (z : ℝ)) :
    nonnegIntIndicatorAHAT.eval v i 0 = if 0 ≤ z then 1 else 0 := by
  have heq : nonnegIntIndicatorAHAT.eval v i 0 = max 0 (-max 0 (-(z : ℝ)) + 1) := by
    simp [nonnegIntIndicatorAHAT, hz]
  rw [heq]
  by_cases h : 0 ≤ z
  · have hzR : (0 : ℝ) ≤ (z : ℝ) := Int.cast_nonneg h
    have hinner : max (0 : ℝ) (-(z : ℝ)) = 0 := max_eq_left (by linarith)
    rw [ite_eq_left_iff.2 (fun hc ↦ absurd h hc), hinner, neg_zero, zero_add]
    exact max_eq_right (by norm_num)
  · have hz1 : z ≤ -1 := by omega
    have hzR : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
    have hinner : max (0 : ℝ) (-(z : ℝ)) = -(z : ℝ) := max_eq_right (by linarith)
    rw [ite_eq_right_iff.2 (fun hc ↦ absurd hc h), hinner]
    exact max_eq_left (by linarith)

/-! ### 4. Broadcast Last Position and Lemma 1 (`\label{last_pos}`, `main.tex:392-398`) -/

/-- Strict uniqueness of the maximum of `-1 / ((i + 1) * (j + 1))` at `j = n - 1`
(`main.tex:639`). -/
theorem neg_inv_mul_strict_max {n : ℕ} (hn : 0 < n) (i j : Fin n)
    (hj : j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    -((1 : ℝ) / ((i.val : ℝ) + 1)) * (1 / ((j.val : ℝ) + 1)) <
      -((1 : ℝ) / ((i.val : ℝ) + 1)) * (1 / ((((n - 1 : ℕ) : ℝ)) + 1)) := by
  have hjlt : j.val < n - 1 := by
    have hle : j.val ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
    exact lt_of_le_of_ne hle (fun h ↦ hj (Fin.ext h))
  have hi_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hj_pos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  have hltR : (j.val : ℝ) + 1 < ((n - 1 : ℕ) : ℝ) + 1 := by
    have : (j.val : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hjlt
    linarith
  have hinv : 1 / (((n - 1 : ℕ) : ℝ) + 1) < 1 / ((j.val : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hj_pos hltR
  have hinv_i : 0 < 1 / ((i.val : ℝ) + 1) := one_div_pos.mpr hi_pos
  nlinarith

/-- Standard UHAT layer broadcasting the last-position value of coordinate `0` (given coordinate `2`
carries `1 / (i + 1)`): maps `(x_i, i, 1/(i+1)) ↦ (x_i, i, 1/(i+1), x_{n-1})`. -/
noncomputable def broadcastLastLayerUHAT : UHATLayer 3 4 :=
  let A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mkAffineMap ![ ![0, 0, -1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0]
  let B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mkAffineMap ![ ![0, 0, 1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0]
  let C : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    mkPairAffineMap
      ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0] ]
      ![ ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0] ]
      ![0, 0, 0, 0]
  .standard A B C

/-- Evaluation of `broadcastLastLayerUHAT` when coordinate `2` holds `1 / (i + 1)`. -/
theorem eval_broadcastLastLayerUHAT {n : ℕ} (hn : 0 < n)
    (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hinv : ∀ i : Fin n, v i 2 = 1 / ((i.val : ℝ) + 1)) (i : Fin n) :
    broadcastLastLayerUHAT.eval hn v i =
      eVec ![v i 0, v i 1, v i 2, v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0] := by
  rw [broadcastLastLayerUHAT, UHATLayer.eval_standard]
  have harg : argmaxMin hn (fun j ↦ inner ℝ
      (mkAffineMap ![ ![0, 0, -1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0] (v i))
      (mkAffineMap ![ ![0, 0, 1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0] (v j))) =
      ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    apply argmaxMin_eq_of_strict hn
    intro j hj
    have hscore : ∀ k : Fin n, inner ℝ
        (mkAffineMap ![ ![0, 0, -1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0] (v i))
        (mkAffineMap ![ ![0, 0, 1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0] (v k)) =
        -((1 : ℝ) / ((i.val : ℝ) + 1)) * (1 / ((k.val : ℝ) + 1)) := by
      intro k
      simp [inner_eq_sum, Fin.sum_univ_three, hinv]
    rw [hscore j, hscore ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    exact neg_inv_mul_strict_max hn i j hj
  rw [harg]
  apply eVec_ext
  intro k
  fin_cases k <;>
    simp [Fin.sum_univ_three, mkPairAffineMap_apply]

/-- Standard AHAT layer broadcasting the last-position value of coordinate `0` (given coordinate `2`
carries `1 / (i + 1)`): maps `(x_i, i, 1/(i+1)) ↦ (x_i, i, 1/(i+1), x_{n-1})`. -/
noncomputable def broadcastLastLayerAHAT : AHATLayer 3 4 :=
  broadcastLastLayerUHAT.toAHATLayer

/-- Evaluation of `broadcastLastLayerAHAT` when coordinate `2` holds `1 / (i + 1)`. -/
theorem eval_broadcastLastLayerAHAT {n : ℕ} (hn : 0 < n)
    (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hinv : ∀ i : Fin n, v i 2 = 1 / ((i.val : ℝ) + 1)) (i : Fin n) :
    broadcastLastLayerAHAT.eval v i =
      eVec ![v i 0, v i 1, v i 2, v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0] := by
  rw [broadcastLastLayerAHAT, broadcastLastLayerUHAT, UHATLayer.toAHATLayer]
  rw [AHATLayer.eval_standard_singleton _ _ _ v i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
  · apply eVec_ext
    intro k
    fin_cases k <;>
      simp [Fin.sum_univ_three, mkPairAffineMap_apply]
  · intro j hj
    have hscore : ∀ k : Fin n, inner ℝ
        (mkAffineMap ![ ![0, 0, -1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0] (v i))
        (mkAffineMap ![ ![0, 0, 1], ![0, 0, 0], ![0, 0, 0] ] ![0, 0, 0] (v k)) =
        -((1 : ℝ) / ((i.val : ℝ) + 1)) * (1 / ((k.val : ℝ) + 1)) := by
      intro k
      simp [inner_eq_sum, Fin.sum_univ_three, hinv]
    rw [hscore j, hscore ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    exact neg_inv_mul_strict_max hn i j hj

/-- UHAT for **Lemma 1** (`\label{last_pos}`, `main.tex:392-398`): given `(x_i, i, 1/(i+1))` with
`x_i ∈ [0, 1]`, broadcasts `n - 1` to every position and computes
`x_i - max(0, x_i + i - (n - 1))`, yielding `x_i` for `i < n - 1` and `0` for `i = n - 1`. -/
noncomputable def lastPosUHAT : UHAT 3 1 :=
  let swap01 : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mkAffineMap ![ ![0, 1, 0], ![1, 0, 0], ![0, 0, 1] ] ![0, 0, 0]
  let prep : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mkAffineMap ![ ![1, 1, 0, -1], ![0, 1, 0, 0] ] ![0, 0]
  let finish : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap ![ ![-1, 1] ] ![0]
  .cons (.affine swap01)
    (.cons broadcastLastLayerUHAT
      (.cons (.affine prep) (.cons (.relu 0) (.cons (.affine finish) .nil))))

/-- Evaluation of `lastPosUHAT` on any sequence `(x_i, i, 1/(i+1))` with `x_i ∈ [0, 1]`. -/
theorem eval_lastPosUHAT {n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hx0 : ∀ i : Fin n, 0 ≤ v i 0) (hx1 : ∀ i : Fin n, v i 0 ≤ 1)
    (hpos : ∀ i : Fin n, v i 1 = (i.val : ℝ))
    (hinv : ∀ i : Fin n, v i 2 = 1 / ((i.val : ℝ) + 1)) (i : Fin n) :
    lastPosUHAT.eval hn v i 0 = if i.val + 1 < n then v i 0 else 0 := by
  let swap01 : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mkAffineMap ![ ![0, 1, 0], ![1, 0, 0], ![0, 0, 1] ] ![0, 0, 0]
  have h1 : ∀ j : Fin n, (UHATLayer.affine swap01).eval hn v j =
      eVec ![v j 1, v j 0, v j 2] := by
    intro j
    apply eVec_ext
    intro k
    fin_cases k <;> simp [swap01, Fin.sum_univ_three]
  have hinv1 : ∀ j : Fin n, (UHATLayer.affine swap01).eval hn v j 2 = 1 / ((j.val : ℝ) + 1) := by
    intro j
    rw [h1 j]
    simpa using hinv j
  have h2 := eval_broadcastLastLayerUHAT hn ((UHATLayer.affine swap01).eval hn v) hinv1 i
  rw [h1 i, h1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩] at h2
  have hval : lastPosUHAT.eval hn v i 0 =
      v i 0 - max 0 (v i 0 + (i.val : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
    simp only [lastPosUHAT, UHAT.eval_cons, UHAT.eval_nil, UHATLayer.eval_affine,
      UHATLayer.eval_relu]
    change (mkAffineMap ![ ![-1, 1] ] ![0]
      (reluCoord 0 (mkAffineMap ![ ![1, 1, 0, -1], ![0, 1, 0, 0] ] ![0, 0]
        (broadcastLastLayerUHAT.eval hn ((UHATLayer.affine swap01).eval hn v) i)))) 0 = _
    rw [h2]
    have h4 : (mkAffineMap ![ ![-1, 1] ] ![0]
        (reluCoord 0 (mkAffineMap ![ ![1, 1, 0, -1], ![0, 1, 0, 0] ] ![0, 0]
          (eVec ![(eVec ![v i 1, v i 0, v i 2]) 0, (eVec ![v i 1, v i 0, v i 2]) 1,
            (eVec ![v i 1, v i 0, v i 2]) 2,
            (eVec ![v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1,
              v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0,
              v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 2]) 0])))) 0 =
        -max 0 (v i 1 + v i 0 + -v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) + v i 0 := by
      simp [Fin.sum_univ_two, Fin.sum_univ_four]
    rw [h4, hpos i, hpos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    have hring : v i 0 + (i.val : ℝ) - ((n - 1 : ℕ) : ℝ) =
        (i.val : ℝ) + v i 0 + -((n - 1 : ℕ) : ℝ) := by ring
    rw [hring]
    ring
  rw [hval]
  have hi0 := hx0 i
  have hi1 := hx1 i
  split_ifs with hlt
  · have hle : (i.val : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : i.val + 1 ≤ n - 1 := by omega
      exact_mod_cast this
    rw [max_eq_left (by linarith)]
    ring
  · have heq : i.val = n - 1 := by omega
    rw [heq]
    have h0 : 0 ≤ v i 0 + ((n - 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) := by linarith
    rw [max_eq_right h0]
    ring

/-- **Lemma 1 (`\label{last_pos}`, `main.tex:392-398`)**: There is an UHAT (using the
length-independent positional encoding `p(i) = (i, 1/(i + 1))`) that transforms every binary
sequence `x_0, ..., x_{n-1} ∈ {0, 1}` into `x_0, ..., x_{n-2}, 0`. -/
theorem lemma_last_pos :
    ∃ (d e : ℕ) (T : UHAT d e) (emb : ℝ → EuclideanSpace ℝ (Fin d))
      (pos : ℕ → EuclideanSpace ℝ (Fin d)) (outCoord : Fin e),
      ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ),
        (∀ i, x i = 0 ∨ x i = 1) →
        ∀ i : Fin n,
          T.eval hn (fun j ↦ emb (x j) + pos j.val) i outCoord =
            if i.val + 1 < n then x i else 0 := by
  refine ⟨3, 1, lastPosUHAT, fun r ↦ eVec ![r, 0, 0],
    fun i ↦ eVec ![0, (i : ℝ), 1 / ((i : ℝ) + 1)], 0, ?_⟩
  intro n hn x hx i
  have hv0 : ∀ j : Fin n, (eVec ![x j, 0, 0] + eVec ![0, (j.val : ℝ), 1 / ((j.val : ℝ) + 1)]) 0 =
      x j := by
    intro j; simp
  have hv1 : ∀ j : Fin n, (eVec ![x j, 0, 0] + eVec ![0, (j.val : ℝ), 1 / ((j.val : ℝ) + 1)]) 1 =
      (j.val : ℝ) := by
    intro j; simp
  have hv2 : ∀ j : Fin n, (eVec ![x j, 0, 0] + eVec ![0, (j.val : ℝ), 1 / ((j.val : ℝ) + 1)]) 2 =
      1 / ((j.val : ℝ) + 1) := by
    intro j; simp
  have hx0 : ∀ j : Fin n, 0 ≤ (eVec ![x j, 0, 0] +
      eVec ![0, (j.val : ℝ), 1 / ((j.val : ℝ) + 1)]) 0 := by
    intro j; rw [hv0 j]; rcases hx j with h | h <;> linarith
  have hx1 : ∀ j : Fin n, (eVec ![x j, 0, 0] +
      eVec ![0, (j.val : ℝ), 1 / ((j.val : ℝ) + 1)]) 0 ≤ 1 := by
    intro j; rw [hv0 j]; rcases hx j with h | h <;> linarith
  simpa [hv0 i] using eval_lastPosUHAT hn _ hx0 hx1 hv1 hv2 i

/-- AHAT counterpart of `lastPosUHAT`: transforms `(x_i, i, 1/(i+1))` with `x_i ∈ [0, 1]` into
`x_i` for `i < n - 1` and `0` for `i = n - 1`. -/
noncomputable def lastPosAHAT : AHAT 3 1 :=
  lastPosUHAT.toAHAT

/-- Evaluation of `lastPosAHAT` on any sequence `(x_i, i, 1/(i+1))` with `x_i ∈ [0, 1]`. -/
theorem eval_lastPosAHAT {n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hx0 : ∀ i : Fin n, 0 ≤ v i 0) (hx1 : ∀ i : Fin n, v i 0 ≤ 1)
    (hpos : ∀ i : Fin n, v i 1 = (i.val : ℝ))
    (hinv : ∀ i : Fin n, v i 2 = 1 / ((i.val : ℝ) + 1)) (i : Fin n) :
    lastPosAHAT.eval v i 0 = if i.val + 1 < n then v i 0 else 0 := by
  let swap01 : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mkAffineMap ![ ![0, 1, 0], ![1, 0, 0], ![0, 0, 1] ] ![0, 0, 0]
  have h1 : ∀ j : Fin n, (AHATLayer.affine swap01).eval v j = eVec ![v j 1, v j 0, v j 2] := by
    intro j
    apply eVec_ext
    intro k
    fin_cases k <;> simp [swap01, Fin.sum_univ_three]
  have hinv1 : ∀ j : Fin n, (AHATLayer.affine swap01).eval v j 2 = 1 / ((j.val : ℝ) + 1) := by
    intro j
    rw [h1 j]
    simpa using hinv j
  have h2 := eval_broadcastLastLayerAHAT hn ((AHATLayer.affine swap01).eval v) hinv1 i
  rw [h1 i, h1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩] at h2
  have hval : lastPosAHAT.eval v i 0 =
      v i 0 - max 0 (v i 0 + (i.val : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
    simp only [lastPosAHAT, lastPosUHAT, UHAT.toAHAT, UHATLayer.toAHATLayer_affine,
      UHATLayer.toAHATLayer_relu, AHAT.eval_cons, AHAT.eval_nil, AHATLayer.eval_affine,
      AHATLayer.eval_relu]
    change (mkAffineMap ![ ![-1, 1] ] ![0]
      (reluCoord 0 (mkAffineMap ![ ![1, 1, 0, -1], ![0, 1, 0, 0] ] ![0, 0]
        (broadcastLastLayerAHAT.eval ((AHATLayer.affine swap01).eval v) i)))) 0 = _
    rw [h2]
    have h4 : (mkAffineMap ![ ![-1, 1] ] ![0]
        (reluCoord 0 (mkAffineMap ![ ![1, 1, 0, -1], ![0, 1, 0, 0] ] ![0, 0]
          (eVec ![(eVec ![v i 1, v i 0, v i 2]) 0, (eVec ![v i 1, v i 0, v i 2]) 1,
            (eVec ![v i 1, v i 0, v i 2]) 2,
            (eVec ![v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1,
              v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0,
              v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 2]) 0])))) 0 =
        -max 0 (v i 1 + v i 0 + -v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) + v i 0 := by
      simp [Fin.sum_univ_two, Fin.sum_univ_four]
    rw [h4, hpos i, hpos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    have hring : v i 0 + (i.val : ℝ) - ((n - 1 : ℕ) : ℝ) =
        (i.val : ℝ) + v i 0 + -((n - 1 : ℕ) : ℝ) := by ring
    rw [hring]
    ring
  rw [hval]
  have hi0 := hx0 i
  have hi1 := hx1 i
  split_ifs with hlt
  · have hle : (i.val : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : i.val + 1 ≤ n - 1 := by omega
      exact_mod_cast this
    rw [max_eq_left (by linarith)]
    ring
  · have heq : i.val = n - 1 := by omega
    rw [heq]
    have h0 : 0 ≤ v i 0 + ((n - 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) := by linarith
    rw [max_eq_right h0]
    ring

end Papers.arxiv_2310_03817
