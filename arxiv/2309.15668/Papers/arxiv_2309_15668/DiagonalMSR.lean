module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghua Li, Maximilien Gadouleau, Jiaojiao
   Wang, Dabin Zheng, "A New Centralized Multi-Node Repair Scheme of MSR codes with
   Error-Correcting Capability", arXiv:2309.15668 (v1), https://arxiv.org/abs/2309.15668.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15668.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Diagonal MSR Codes with the UER $(h, d)$-Optimal Repair Property

This module formalizes Section III (*MSR Codes with the UER $(h, d)$-Optimal Repair Property*) of
Shenghua Li, Maximilien Gadouleau, Jiaojiao Wang, and Dabin Zheng, *"A New Centralized Multi-Node
Repair Scheme of MSR codes with Error-Correcting Capability"* (`arXiv:2309.15668v1`):

* **Block-Vandermonde parity-check codes** (`blockVandermondeMatrix`, `blockVandermondeCode`,
  `mem_blockVandermondeCode_iff`, Eqs. (9)–(10) `\label{array-code}`, `\label{parity-check}`).
* **Lemma 2** (`lemma_Ven`, `\label{Ven}`, Ye & Barg 2017): a square $r \times r$ block
  Vandermonde matrix of pairwise commuting matrices $B_1, \dots, B_r$ is invertible if and only if
  $B_i - B_j$ is invertible for all $i \neq j$, yielding the MDS array code criterion
  `isMDSArrayCode_blockVandermondeCode_of_comm`.
* **Construction 1** (`construction1Matrix`, `construction1Code`, `\label{c1}`, Eqs. (11)–(12)
  `\label{diag}`, `\label{pc1}`) and its MDS array code property (`construction1Code_isMDS`).
* **Theorem 2** (`theorem_orp2`, `\label{orp2}`): UER $(h, d)$-optimal repair property of
  Construction 1 for $k + 2e \le d \le n - h$ and $d \equiv k + 2e \pmod{h}$ with
  $s = (d - 2e - k + h)/h$, together with **Corollary 1** (`corollary_construction1_access`)
  showing that each of the $d$ helper nodes accesses all $s^n$ coordinates ($dl = d s^n$ accessed
  symbols total).
* **Example 1** (`example1_optimal_repair`, `\label{Exam0}`): explicit $(11, 3, 2^{11})$ UER
  $(2, 7)$-optimal MSR code over $\mathbb{F}_{23}$ correcting $e = 1$ helper error.
-/

public section

namespace Papers.arxiv_2309_15668

open TauCeti
open scoped Matrix

/-! ### Block-Vandermonde parity-check codes (Eqs. 9–10) -/

/-- Equation (10) (`\label{parity-check}`): the $r \times \nu$ block Vandermonde parity-check
matrix whose $(t, i)$-block is $A_i^t \in \mathbb{F}^{\alpha \times \alpha}$ for
$t \in \mathrm{Fin}\, r$ and $i \in \nu$. -/
@[expose]
def blockVandermondeMatrix {F ν α : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    (A : ν → Matrix α α F) (r : ℕ) : Matrix (Fin r × α) (ν × α) F :=
  Matrix.of fun p q ↦ (A q.1 ^ (p.1 : ℕ)) p.2 q.2

theorem blockVandermondeMatrix_def {F ν α : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    (A : ν → Matrix α α F) (r : ℕ) :
    blockVandermondeMatrix A r = Matrix.of fun p q ↦ (A q.1 ^ (p.1 : ℕ)) p.2 q.2 := rfl

@[simp]
theorem blockVandermondeMatrix_apply {F ν α : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    (A : ν → Matrix α α F) (r : ℕ) (t : Fin r) (a : α) (i : ν) (b : α) :
    blockVandermondeMatrix A r (t, a) (i, b) = (A i ^ (t : ℕ)) a b := rfl

/-- Equation (9) (`\label{array-code}`): the linear array code over field `F` defined by the
block Vandermonde parity-check matrix `blockVandermondeMatrix A r`. -/
@[expose]
def blockVandermondeCode {F ν α : Type*} [Field F] [Fintype ν] [Fintype α] [DecidableEq α]
    (A : ν → Matrix α α F) (r : ℕ) : LinearArrayCode F ν α :=
  arrayCheckedBy (blockVandermondeMatrix A r)

theorem blockVandermondeCode_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α] [DecidableEq α]
    (A : ν → Matrix α α F) (r : ℕ) :
    blockVandermondeCode A r = arrayCheckedBy (blockVandermondeMatrix A r) := rfl

/-- Equation (9) (`\label{array-code}`): an array $c = (c_i)_{i \in \nu}$ belongs to
`blockVandermondeCode A r` if and only if $\sum_{i \in \nu} A_i^t c_i = 0$ for every
$t \in \mathrm{Fin}\, r$. -/
@[simp]
theorem mem_blockVandermondeCode_iff {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    [DecidableEq α] {A : ν → Matrix α α F} {r : ℕ} {c : ν → (α → F)} :
    c ∈ blockVandermondeCode A r ↔ ∀ t : Fin r, ∑ i : ν, (A i ^ (t : ℕ)) *ᵥ c i = 0 := by
  rw [blockVandermondeCode_def, mem_arrayCheckedBy_iff, funext_iff, Prod.forall]
  refine forall_congr' fun t ↦ ?_; rw [funext_iff]; refine forall_congr' fun a ↦ ?_
  simp only [Matrix.mulVec, dotProduct, blockVandermondeMatrix_apply, arrayFlattenLinearEquiv_apply,
    Fintype.sum_prod_type, Finset.sum_apply, Pi.zero_apply]

/-! ### Lemma 2 (Ye & Barg 2017) and MDS criterion -/

/-- Square $r \times r$ block Vandermonde matrix $M_r$ with $(t, j)$-block $B_j^t$. -/
@[expose]
def blockVandermondeSquare {F α : Type*} [Semiring F] [Fintype α] [DecidableEq α] {r : ℕ}
    (B : Fin r → Matrix α α F) : Matrix (Fin r × α) (Fin r × α) F :=
  blockVandermondeMatrix B r

theorem blockVandermondeSquare_def {F α : Type*} [Semiring F] [Fintype α] [DecidableEq α] {r : ℕ}
    (B : Fin r → Matrix α α F) : blockVandermondeSquare B = blockVandermondeMatrix B r := rfl

@[simp]
theorem blockVandermondeSquare_apply {F α : Type*} [Semiring F] [Fintype α] [DecidableEq α]
    {r : ℕ} (B : Fin r → Matrix α α F) (t : Fin r) (a : α) (j : Fin r) (b : α) :
    blockVandermondeSquare B (t, a) (j, b) = (B j ^ (t : ℕ)) a b := rfl

private theorem pow_mulVec_eq_of_comm {F α : Type*} [Ring F] [Fintype α] [DecidableEq α]
    {X Y : Matrix α α F} (hcomm : X * Y = Y * X) {v : α → F} (hv : X *ᵥ v = Y *ᵥ v) (t : ℕ) :
    (X ^ t) *ᵥ v = (Y ^ t) *ᵥ v := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hcomm_pow : X * Y ^ t = Y ^ t * X := (Commute.pow_right hcomm t).eq
    calc
      (X ^ (t + 1)) *ᵥ v = (X * X ^ t) *ᵥ v := by rw [pow_succ']
      _ = X *ᵥ ((Y ^ t) *ᵥ v) := by rw [← Matrix.mulVec_mulVec, ih]
      _ = (Y ^ t * X) *ᵥ v := by rw [Matrix.mulVec_mulVec, hcomm_pow]
      _ = (Y ^ t) *ᵥ (Y *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hv]
      _ = (Y ^ (t + 1)) *ᵥ v := by rw [Matrix.mulVec_mulVec, ← pow_succ]

private noncomputable def commAdjoinSubalgebra {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    {r : ℕ} (B : Fin r → Matrix α α F) : Subalgebra F (Matrix α α F) :=
  Algebra.adjoin F (Set.range B)

private theorem commAdjoinSubalgebra_comm {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    {r : ℕ} (B : Fin r → Matrix α α F) (hcomm : ∀ i j, B i * B j = B j * B i) :
    ∀ x ∈ commAdjoinSubalgebra B, ∀ y ∈ commAdjoinSubalgebra B, x * y = y * x := by
  have hgen : ∀ j : Fin r, ∀ x ∈ commAdjoinSubalgebra B, x * B j = B j * x := fun j x hx ↦
    Algebra.adjoin_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ hcomm i j) (fun c ↦ Algebra.commutes c (B j))
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [add_mul, ih₁, ih₂, mul_add])
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]) hx
  intro x hx y hy
  refine Algebra.adjoin_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hgen j x hx)
    (fun c ↦ (Algebra.commutes c x).symm)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [mul_add, ih₁, ih₂, add_mul])
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]) hy

private noncomputable def evalCommBlocks {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    {r : ℕ} (B : Fin r → Matrix α α F) (hcomm : ∀ i j, B i * B j = B j * B i) :
    MvPolynomial (Fin r) F →ₐ[F] Matrix α α F :=
  let _instCR : CommRing (commAdjoinSubalgebra B) :=
    { (commAdjoinSubalgebra B).toRing with
      mul_comm := fun x y ↦ Subtype.ext (commAdjoinSubalgebra_comm B hcomm x.1 x.2 y.1 y.2) }
  let _instAlg : Algebra F (commAdjoinSubalgebra B) := (commAdjoinSubalgebra B).algebra
  (commAdjoinSubalgebra B).val.comp (MvPolynomial.aeval fun i : Fin r ↦
    (⟨B i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : commAdjoinSubalgebra B))

private theorem evalCommBlocks_X {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    {r : ℕ} (B : Fin r → Matrix α α F) (hcomm : ∀ i j, B i * B j = B j * B i) (i : Fin r) :
    evalCommBlocks B hcomm (MvPolynomial.X i) = B i := by
  dsimp [evalCommBlocks]; simp

/-- **Lemma 2** (`\label{Ven}`, Ye & Barg 2017): for pairwise commuting square matrices
$B_0, \dots, B_{r-1} \in \mathbb{F}^{\alpha \times \alpha}$, the $r \times r$ block Vandermonde
matrix $M_r$ is invertible if and only if $B_i - B_j$ is invertible for all $i \neq j$. -/
theorem lemma_Ven {F α : Type*} [Field F] [Fintype α] [DecidableEq α] {r : ℕ}
    (B : Fin r → Matrix α α F) (hcomm : ∀ i j, B i * B j = B j * B i) :
    IsUnit (blockVandermondeSquare B) ↔ ∀ i j : Fin r, i ≠ j → IsUnit (B i - B j) := by
  constructor
  · intro hu i j hij; by_contra hnot
    have hnotinj : ¬ Function.Injective (B i - B j).mulVecLin := by
      intro hinj
      let e := LinearEquiv.ofBijective (B i - B j).mulVecLin
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let invB := LinearMap.toMatrix' e.symm.toLinearMap
      have he_mat : LinearMap.toMatrix' e.toLinearMap = B i - B j := by
        ext a b; simp [e, LinearMap.toMatrix'_apply]
      have hleft : invB * (B i - B j) = 1 := by
        rw [← he_mat, ← LinearMap.toMatrix'_mul, show e.symm.toLinearMap * e.toLinearMap =
          LinearMap.id from LinearMap.ext fun v ↦ e.symm_apply_apply v, LinearMap.toMatrix'_id]
      have hright : (B i - B j) * invB = 1 := by
        rw [← he_mat, ← LinearMap.toMatrix'_mul, show e.toLinearMap * e.symm.toLinearMap =
          LinearMap.id from LinearMap.ext fun v ↦ e.apply_symm_apply v, LinearMap.toMatrix'_id]
      exact hnot ⟨⟨B i - B j, invB, hright, hleft⟩, rfl⟩
    rw [injective_iff_map_eq_zero, not_forall] at hnotinj
    obtain ⟨v, hv⟩ := hnotinj; rw [not_imp] at hv; obtain ⟨hv0, hvne⟩ := hv
    have hBiBj : B i *ᵥ v = B j *ᵥ v := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hv0)
    let w : Fin r × α → F := fun p ↦ if p.1 = i then v p.2 else if p.1 = j then -v p.2 else 0
    have hw_ne : w ≠ 0 := fun hw0 ↦ hvne (funext fun a ↦ by simpa [w] using congrFun hw0 (i, a))
    have hMw : blockVandermondeSquare B *ᵥ w = 0 := by
      ext ⟨t, a⟩; simp only [Matrix.mulVec, dotProduct, blockVandermondeSquare_apply,
        Fintype.sum_prod_type, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), ← add_assoc]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ b : α, (B k ^ (t : ℕ)) a b * w (k, b) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun b _ ↦ by
          simp [w, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
      have hi_term : (∑ b : α, (B i ^ (t : ℕ)) a b * w (i, b)) = ((B i ^ (t : ℕ)) *ᵥ v) a := by
        simp [w, Matrix.mulVec, dotProduct]
      have hj_term : (∑ b : α, (B j ^ (t : ℕ)) a b * w (j, b)) = -((B j ^ (t : ℕ)) *ᵥ v) a := by
        simp [w, hij.symm, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [hrest, add_zero, hi_term, hj_term, pow_mulVec_eq_of_comm (hcomm i j) hBiBj (t : ℕ),
        add_neg_cancel]
    obtain ⟨U, hU⟩ := hu; apply hw_ne
    have hUinv : U.inv *ᵥ (U.val *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec]
    rw [hU] at hUinv; rw [← hUinv, hMw, Matrix.mulVec_zero]
  · intro hdiff
    let φ : MvPolynomial (Fin r) F →+* Matrix α α F := (evalCommBlocks B hcomm).toRingHom
    have hφX : ∀ i : Fin r, φ (MvPolynomial.X i) = B i := evalCommBlocks_X B hcomm
    let V : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) F) :=
      (Matrix.vandermonde fun j : Fin r ↦ MvPolynomial.X j)ᵀ
    have hV_det : V.det =
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
    let D : Matrix α α F := φ V.det
    have huD : IsUnit D := by
      rw [show D = φ V.det from rfl, hV_det]
      refine Finset.prod_induction _ (p := fun q ↦ IsUnit (φ q))
        (fun p q hp hq ↦ by rw [map_mul]; exact hp.mul hq) (by rw [map_one]; exact isUnit_one)
        fun i _ ↦ Finset.prod_induction _ (p := fun q ↦ IsUnit (φ q))
          (fun p q hp hq ↦ by rw [map_mul]; exact hp.mul hq) (by rw [map_one]; exact isUnit_one)
          fun j hj ↦ ?_
      rw [map_sub, hφX, hφX]; exact hdiff j i (ne_of_gt (Finset.mem_Ioi.mp hj))
    let uD : (Matrix α α F)ˣ := huD.unit
    have huD_val : (uD : Matrix α α F) = D := huD.unit_spec
    have huD_inv_comm : ∀ p : MvPolynomial (Fin r) F,
        (uD⁻¹ : (Matrix α α F)ˣ).val * φ p = φ p * (uD⁻¹ : (Matrix α α F)ˣ).val := by
      intro p; have hcommD : D * φ p = φ p * D := by rw [← map_mul, mul_comm V.det p, map_mul]
      calc
        (uD⁻¹ : (Matrix α α F)ˣ).val * φ p
            = (uD⁻¹ : (Matrix α α F)ˣ).val * (φ p * (D * (uD⁻¹ : (Matrix α α F)ˣ).val)) := by
              rw [← huD_val, Units.mul_inv uD, mul_one]
        _ = ((uD⁻¹ : (Matrix α α F)ˣ).val * D) * (φ p * (uD⁻¹ : (Matrix α α F)ˣ).val) := by
            rw [← mul_assoc (φ p), ← hcommD]; simp only [mul_assoc]
        _ = φ p * (uD⁻¹ : (Matrix α α F)ˣ).val := by rw [← huD_val, Units.inv_mul uD, one_mul]
    let InvM : Matrix (Fin r × α) (Fin r × α) F :=
      Matrix.of fun p q ↦ (φ (V.adjugate p.1 q.1) * (uD⁻¹ : (Matrix α α F)ˣ).val) p.2 q.2
    have hV_apply : ∀ (t j : Fin r), φ (V t j) = B j ^ (t : ℕ) := fun t j ↦ by
      simp [V, Matrix.vandermonde_apply, map_pow, hφX]
    have hleft : blockVandermondeSquare B * InvM = 1 := by
      ext ⟨t, a⟩ ⟨s, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [blockVandermondeSquare_apply, InvM, Matrix.of_apply]
      have hrow : (∑ k : Fin r, ∑ c : α, (B k ^ (t : ℕ)) a c *
          (φ (V.adjugate k s) * (uD⁻¹ : (Matrix α α F)ˣ).val) c b) =
          ((∑ k : Fin r, φ (V t k) * φ (V.adjugate k s)) *
            (uD⁻¹ : (Matrix α α F)ˣ).val) a b := by
        simp_rw [← hV_apply t, ← Matrix.mul_apply, ← mul_assoc]
        simp only [← Matrix.sum_apply, ← Finset.sum_mul]
      rw [hrow]
      have hadj : (∑ k : Fin r, φ (V t k) * φ (V.adjugate k s)) = if t = s then D else 0 := by
        have hφ := congrArg φ (congrFun (congrFun (Matrix.mul_adjugate V) t) s)
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, map_sum, map_mul] at hφ
        rw [hφ]; split_ifs with hts <;> simp [D]
      rw [hadj]; split_ifs with hts
      · subst hts; simp [← huD_val, Matrix.one_apply]
      · simp [hts]
    have hright : InvM * blockVandermondeSquare B = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [blockVandermondeSquare_apply, InvM, Matrix.of_apply]
      have hrow : (∑ t : Fin r, ∑ c : α,
          (φ (V.adjugate i t) * (uD⁻¹ : (Matrix α α F)ˣ).val) a c *
            (B j ^ (t : ℕ)) c b) =
          ((∑ t : Fin r, φ (V.adjugate i t) * φ (V t j)) *
            (uD⁻¹ : (Matrix α α F)ˣ).val) a b := by
        simp_rw [← hV_apply _ j, ← Matrix.mul_apply, mul_assoc, huD_inv_comm (V _ j), ← mul_assoc]
        simp only [← Matrix.sum_apply, ← Finset.sum_mul]
      rw [hrow]
      have hadj : (∑ t : Fin r, φ (V.adjugate i t) * φ (V t j)) = if i = j then D else 0 := by
        have hφ := congrArg φ (congrFun (congrFun (Matrix.adjugate_mul V) i) j)
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, map_sum, map_mul] at hφ
        rw [hφ]; split_ifs with hij <;> simp [D]
      rw [hadj]; split_ifs with hij
      · subst hij; simp [← huD_val, Matrix.one_apply]
      · simp [hij]
    exact ⟨⟨blockVandermondeSquare B, InvM, hleft, hright⟩, rfl⟩

/-- If $A_i$ ($i \in \nu$) commute pairwise and $A_i - A_j$ is invertible for all $i \neq j$, then
`blockVandermondeCode A r` is a `(Fintype.card ν, k)` MDS array code whenever
`k + r = Fintype.card ν`. -/
theorem isMDSArrayCode_blockVandermondeCode_of_comm {F ν α : Type*} [Field F] [Fintype ν]
    [Fintype α] [DecidableEq α] {A : ν → Matrix α α F} {r k : ℕ}
    (hcomm : ∀ i j, A i * A j = A j * A i)
    (hdiff : ∀ i j, i ≠ j → IsUnit (A i - A j))
    (hkr : k + r = Fintype.card ν) :
    IsMDSArrayCode (blockVandermondeCode A r) k := by
  classical
  have hk : k ≤ Fintype.card ν := by omega
  have hρ : Fintype.card (Fin r × α) = (Fintype.card ν - k) * Fintype.card α := by
    rw [Fintype.card_prod, Fintype.card_fin]; congr 1; omega
  rw [blockVandermondeCode_def, isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective _ k hk hρ]
  intro Fset hF
  have hF_r : Fintype.card Fset = r := by rw [Fintype.card_coe, hF]; omega
  let eF : Fin r ≃ Fset := (Fintype.equivFinOfCardEq hF_r).symm
  let B : Fin r → Matrix α α F := fun j ↦ A (eF j).1
  obtain ⟨U, hU⟩ := (lemma_Ven B (fun i j ↦ hcomm _ _)).mpr fun i j hij ↦
    hdiff _ _ (fun hval ↦ hij (eF.injective (Subtype.ext hval)))
  let eCol : (Fset × α) ≃ (Fin r × α) := eF.symm.prodCongr (Equiv.refl α)
  have hsub_eq :
      (blockVandermondeMatrix A r).submatrix id (fun p : Fset × α ↦ (p.1.1, p.2)) =
        (blockVandermondeSquare B).submatrix id eCol := by ext ⟨t, a⟩ ⟨x, b⟩; simp [B, eCol]
  rw [hsub_eq, injective_iff_map_eq_zero]; intro v hv
  have hBv : blockVandermondeSquare B *ᵥ (v ∘ eCol.symm) = 0 := by
    ext p; have hp := congrFun hv p; simp only [Matrix.mulVecLin_apply, Pi.zero_apply] at hp
    simpa [Matrix.submatrix_mulVec_equiv] using hp
  have hvsymm : v ∘ eCol.symm = 0 := by
    have hinv : U.inv *ᵥ (U.val *ᵥ (v ∘ eCol.symm)) = v ∘ eCol.symm := by
      rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec]
    rw [hU, hBv, Matrix.mulVec_zero] at hinv; exact hinv.symm
  ext q; simpa using congrFun hvsymm (eCol q)

/-! ### Construction 1 (Eqs. 11–12) and MDS property -/

/-- Equation (11) (`\label{diag}`): diagonal $s^n \times s^n$ matrix
$A_i = \sum_{a \in \mathbb{Z}_s^n} \lambda_{i, a_i} e_a e_a^T$ for node $i \in \mathrm{Fin}\, n$. -/
@[expose]
def construction1Matrix {F : Type*} [Semiring F] {n s : ℕ}
    (lam : Fin n → ZMod s → F) (i : Fin n) :
    Matrix (SubpacketCoord n s) (SubpacketCoord n s) F :=
  Matrix.diagonal fun a : SubpacketCoord n s ↦ lam i (a i)

theorem construction1Matrix_def {F : Type*} [Semiring F] {n s : ℕ}
    (lam : Fin n → ZMod s → F) (i : Fin n) :
    construction1Matrix lam i = Matrix.diagonal fun a : SubpacketCoord n s ↦ lam i (a i) := rfl

@[simp]
theorem construction1Matrix_apply {F : Type*} [Semiring F] {n s : ℕ}
    (lam : Fin n → ZMod s → F) (i : Fin n) (a b : SubpacketCoord n s) :
    construction1Matrix lam i a b = if a = b then lam i (a i) else 0 := by
  rw [construction1Matrix_def, Matrix.diagonal_apply]

/-- Construction 1 (`\label{c1}`): the $(n, k, s^n)$ array code defined by the block Vandermonde
parity-check matrix of the diagonal matrices `construction1Matrix lam`. -/
@[expose]
def construction1Code {F : Type*} [Field F] {n s : ℕ} [NeZero s]
    (lam : Fin n → ZMod s → F) (r : ℕ) : LinearArrayCode F (Fin n) (SubpacketCoord n s) :=
  blockVandermondeCode (construction1Matrix lam) r

theorem construction1Code_def {F : Type*} [Field F] {n s : ℕ} [NeZero s]
    (lam : Fin n → ZMod s → F) (r : ℕ) :
    construction1Code lam r = blockVandermondeCode (construction1Matrix lam) r := rfl

/-- Equation (12) (`\label{pc1}`): coordinatewise parity-check characterization of Construction 1:
$c \in \mathcal{C}$ if and only if $\sum_{i \in \mathrm{Fin}\, n} \lambda_{i, a_i}^t c_{i, a} = 0$
for all $t \in \mathrm{Fin}\, r$ and $a \in \mathbb{Z}_s^n$. -/
@[simp]
theorem mem_construction1Code_iff {F : Type*} [Field F] {n s : ℕ} [NeZero s]
    {lam : Fin n → ZMod s → F} {r : ℕ} {c : Fin n → SubpacketCoord n s → F} :
    c ∈ construction1Code lam r ↔
      ∀ (t : Fin r) (a : SubpacketCoord n s), ∑ i : Fin n, lam i (a i) ^ (t : ℕ) * c i a = 0 := by
  classical rw [construction1Code_def, mem_blockVandermondeCode_iff]
  refine forall_congr' fun t ↦ ?_; rw [funext_iff]; refine forall_congr' fun a ↦ ?_
  simp [construction1Matrix_def, Matrix.diagonal_pow, Matrix.mulVec_diagonal]

/-- Construction 1 yields an $(n, k, s^n)$ MDS array code whenever $\{\lambda_{i, u}\}$ are
$s n$ distinct elements of `F` and $k \le n$. -/
theorem construction1Code_isMDS {F : Type*} [Field F] {n k s : ℕ} [NeZero s]
    {lam : Fin n → ZMod s → F} (hlam : Function.Injective (Function.uncurry lam))
    (hk : k ≤ n) : IsMDSArrayCode (construction1Code lam (n - k)) k := by
  classical rw [construction1Code_def]
  refine isMDSArrayCode_blockVandermondeCode_of_comm ?_ ?_ (by simp; omega)
  · intro i j; rw [construction1Matrix_def, construction1Matrix_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]; congr 1; ext a; exact mul_comm _ _
  · intro i j hij
    have hsub : construction1Matrix lam i - construction1Matrix lam j =
        Matrix.diagonal fun a : SubpacketCoord n s ↦ lam i (a i) - lam j (a j) := by
      ext a b; simp only [Matrix.sub_apply, construction1Matrix_def, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hsub, Matrix.isUnit_diagonal, Pi.isUnit_iff]; intro a
    refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hij ?_)
    exact congrArg Prod.fst (@hlam (i, a i) (j, a j) heq)

/-! ### Theorem 2 and Corollary 1: UER $(h, d)$-optimal repair and access -/

private lemma isMDSArrayCode_map_emb {F ν₁ ν₂ α₁ α₂ : Type*} [Field F] [Fintype ν₁] [Fintype ν₂]
    {C : LinearArrayCode F ν₁ α₁} {K : ℕ}
    (hMDS : IsMDSArrayCode C K) (emb : ν₂ ↪ ν₁) (eα : α₁ ≃ α₂) (hK : K ≤ Fintype.card ν₂) :
    IsMDSArrayCode (C.map ({
      toFun := fun c r idx ↦ c (emb r) (eα.symm idx)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by ext r idx; rfl } : (ν₁ → α₁ → F) →ₗ[F] (ν₂ → α₂ → F))) K := by
  let φ : (ν₁ → α₁ → F) →ₗ[F] (ν₂ → α₂ → F) := {
    toFun := fun c r idx ↦ c (emb r) (eα.symm idx)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ by ext r idx; rfl }
  refine ⟨hK, fun U hU ↦ ?_⟩
  let V : Set ν₁ := emb '' U
  have hV : V.ncard = K := by rw [Set.ncard_image_of_injective _ emb.injective, hU]
  constructor
  · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    rcases Submodule.mem_map.mp hy₁ with ⟨c₁, hc₁, rfl⟩
    rcases Submodule.mem_map.mp hy₂ with ⟨c₂, hc₂, rfl⟩
    have hc_eq : (⟨c₁, hc₁⟩ : C) = ⟨c₂, hc₂⟩ := (hMDS.bijective_restrict hV).1 <| by
      ext v a; rcases v.2 with ⟨r, hrU, hrv⟩
      have hr := congrFun (congrFun heq ⟨r, hrU⟩) (eα a)
      change c₁ (emb r) (eα.symm (eα a)) = c₂ (emb r) (eα.symm (eα a)) at hr
      rw [eα.symm_apply_apply, hrv] at hr; exact hr
    exact Subtype.ext (congrArg φ (congrArg Subtype.val hc_eq))
  · intro w
    let v : V → α₁ → F := fun x a ↦ w ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩ (eα a)
    obtain ⟨⟨c, hc⟩, hcv⟩ := (hMDS.bijective_restrict hV).2 v
    refine ⟨⟨φ c, Submodule.mem_map_of_mem hc⟩, ?_⟩
    ext ⟨r, hrU⟩ idx
    have hv_mem : emb r ∈ V := ⟨r, hrU, rfl⟩
    have hv_eq := congrFun (congrFun hcv ⟨emb r, hv_mem⟩) (eα.symm idx)
    change c (emb r) (eα.symm idx) = v ⟨emb r, hv_mem⟩ (eα.symm idx) at hv_eq
    have hpair : (⟨Classical.choose hv_mem, (Classical.choose_spec hv_mem).1⟩ : U) = ⟨r, hrU⟩ :=
      Subtype.ext (emb.injective (Classical.choose_spec hv_mem).2)
    dsimp only [v] at hv_eq; rw [hpair, eα.apply_symm_apply] at hv_eq; exact hv_eq

private lemma unique_of_emb_eq {F ν₁ ν₂ α₁ α₂ : Type*} [Field F] [Fintype ν₁] [Fintype ν₂]
    {C : LinearArrayCode F ν₁ α₁} {K : ℕ}
    (hMDS : IsMDSArrayCode C K) (emb : ν₂ ↪ ν₁) (eα : α₁ ≃ α₂) (hK : K ≤ Fintype.card ν₂)
    {c₁ c₂ : ν₁ → α₁ → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : (fun r idx ↦ c₁ (emb r) (eα.symm idx)) = fun r idx ↦ c₂ (emb r) (eα.symm idx)) :
    c₁ = c₂ := by
  have hK' : K ≤ (Set.univ : Set ν₂).ncard := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hK
  obtain ⟨U, -, hU⟩ := Set.exists_subset_card_eq hK'
  let V : Set ν₁ := emb '' U
  have hV : V.ncard = K := by rw [Set.ncard_image_of_injective _ emb.injective, hU]
  have hsub : (⟨c₁, hc₁⟩ : C) = ⟨c₂, hc₂⟩ := (hMDS.bijective_restrict hV).1 <| by
    ext v a; rcases v.2 with ⟨r, _, hrv⟩
    have hr := congrFun (congrFun heq r) (eα a)
    rw [eα.symm_apply_apply, hrv] at hr; exact hr
  exact congrArg Subtype.val hsub

private noncomputable def combineCoord {n s h : ℕ} (Efin : Finset (Fin n)) (hE : Efin.card = h)
    (hRest : (Finset.univ \ Efin : Finset (Fin n)).card = n - h) (a' : SubpacketCoord (n - h) s)
    (w : Fin h → ZMod s) : SubpacketCoord n s :=
  let ιE : Fin h ≃o Efin := Efin.orderIsoOfFin hE
  let ιRest : Fin (n - h) ≃o (Finset.univ \ Efin : Finset (Fin n)) :=
    (Finset.univ \ Efin : Finset (Fin n)).orderIsoOfFin hRest
  fun i : Fin n ↦ if hi : i ∈ Efin then w (ιE.symm ⟨i, hi⟩)
    else a' (ιRest.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)

private lemma combineCoord_apply_ιE {n s h : ℕ} (Efin : Finset (Fin n)) (hE : Efin.card = h)
    (hRest : (Finset.univ \ Efin : Finset (Fin n)).card = n - h) (a' : SubpacketCoord (n - h) s)
    (w : Fin h → ZMod s) (m : Fin h) :
    combineCoord Efin hE hRest a' w ((Efin.orderIsoOfFin hE m).1) = w m := by
  dsimp only [combineCoord]; split_ifs with hi
  · exact congrArg w ((Efin.orderIsoOfFin hE).symm_apply_apply m)
  · exact absurd (Efin.orderIsoOfFin hE m).2 hi

private lemma combineCoord_apply_ιRest {n s h : ℕ} (Efin : Finset (Fin n)) (hE : Efin.card = h)
    (hRest : (Finset.univ \ Efin : Finset (Fin n)).card = n - h) (a' : SubpacketCoord (n - h) s)
    (w : Fin h → ZMod s) (q : Fin (n - h)) :
    combineCoord Efin hE hRest a' w
      (((Finset.univ \ Efin : Finset (Fin n)).orderIsoOfFin hRest q).1) = a' q := by
  dsimp only [combineCoord]; split_ifs with hi
  · exact absurd hi
      (Finset.mem_sdiff.mp ((Finset.univ \ Efin : Finset (Fin n)).orderIsoOfFin hRest q).2).2
  · exact congrArg a'
      (((Finset.univ \ Efin : Finset (Fin n)).orderIsoOfFin hRest).symm_apply_apply q)

private noncomputable def combineCoordEquiv {n s h : ℕ} (Efin : Finset (Fin n)) (hE : Efin.card = h)
    (hRest : (Finset.univ \ Efin : Finset (Fin n)).card = n - h) :
    SubpacketCoord (n - h) s × (Fin h → ZMod s) ≃ SubpacketCoord n s where
  toFun p := combineCoord Efin hE hRest p.1 p.2
  invFun a := (fun q : Fin (n - h) ↦
    a ((Finset.univ \ Efin : Finset (Fin n)).orderIsoOfFin hRest q).1,
    fun m : Fin h ↦ a (Efin.orderIsoOfFin hE m).1)
  left_inv p := by
    ext q
    · exact combineCoord_apply_ιRest _ _ _ _ _ q
    · exact combineCoord_apply_ιE _ _ _ _ _ q
  right_inv a := by
    ext i; dsimp only [combineCoord]; split_ifs with hi
    · rw [congrArg Subtype.val ((Efin.orderIsoOfFin hE).apply_symm_apply ⟨i, hi⟩)]
    · rw [congrArg Subtype.val
        (((Finset.univ \ Efin : Finset (Fin n)).orderIsoOfFin hRest).apply_symm_apply _)]

private def shiftVec {s h : ℕ} (hh : 1 ≤ h) (b : Fin (h - 1) → ZMod s) (u : ZMod s) :
    Fin h → ZMod s := fun m : Fin h ↦ if hm : m.1 = 0 then u else u + b ⟨m.1 - 1, by omega⟩

private def shiftVecEquiv {s h : ℕ} (hh : 1 ≤ h) :
    (Fin (h - 1) → ZMod s) × ZMod s ≃ (Fin h → ZMod s) where
  toFun p := shiftVec hh p.1 p.2
  invFun w := (fun j : Fin (h - 1) ↦ w ⟨j.1 + 1, by omega⟩ - w ⟨0, by omega⟩, w ⟨0, by omega⟩)
  left_inv p := by ext j <;> simp [shiftVec]
  right_inv w := by
    ext m; dsimp only [shiftVec]; split_ifs with hm
    · congr 1; ext; exact hm.symm
    · have hm_eq : (⟨m.1 - 1 + 1, by omega⟩ : Fin h) = m := by ext; dsimp; omega
      rw [hm_eq, add_sub_cancel]

/-- Explicit bijection between `(Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) × ZMod s` and
`SubpacketCoord n s` indexing all helper coordinates accessed during Construction 1 repair of
failed node set `E`. -/
noncomputable def construction1AccessedCoord {n s h : ℕ} [NeZero s] (hh : 1 ≤ h)
    (E : Set (Fin n)) (hE : E.ncard = h) :
    (Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) × ZMod s ≃ SubpacketCoord n s := by
  classical
  have hEfin : E.toFinset.card = h := by simpa [Set.ncard_eq_toFinset_card'] using hE
  have hRestfin : (Finset.univ \ E.toFinset).card = n - h := by simp [Finset.card_sdiff, hEfin]
  let eAlpha' := Fintype.equivFinOfCardEq (card_subpacketCoord (n - h) s)
  let eComb := combineCoordEquiv (s := s) E.toFinset hEfin hRestfin
  exact
    { toFun := fun p ↦ eComb (eAlpha'.symm p.2.1, shiftVec hh p.1 p.2.2)
      invFun := fun a ↦
        let q := eComb.symm a; let r := (shiftVecEquiv hh).symm q.2; (r.1, eAlpha' q.1, r.2)
      left_inv := fun p ↦ by
        rcases p with ⟨b, idx, u⟩
        have h1 : eComb.symm (eComb (eAlpha'.symm idx, shiftVec hh b u)) = _ :=
          eComb.symm_apply_apply _
        have h2 : (shiftVecEquiv hh).symm (shiftVec hh b u) = (b, u) :=
          (shiftVecEquiv hh).symm_apply_apply (b, u)
        dsimp only; rw [h1]; dsimp only; rw [h2]; simp
      right_inv := fun a ↦ by
        have hshift : shiftVec hh ((shiftVecEquiv hh).symm (eComb.symm a).2).1
            ((shiftVecEquiv hh).symm (eComb.symm a).2).2 = (eComb.symm a).2 :=
          (shiftVecEquiv hh).apply_symm_apply (eComb.symm a).2
        dsimp only; rw [hshift, Equiv.symm_apply_apply]; exact eComb.apply_symm_apply a }

/-- Explicit grouped centralized multi-node repair scheme (`CentralizedRepairScheme`, Definition 1)
for Construction 1 repairing failed nodes `E` from helper nodes `R`. -/
noncomputable def construction1RepairScheme {F : Type*} [Field F] {n k h d e s : ℕ} [NeZero s]
    {lam : Fin n → ZMod s → F} (hlam : Function.Injective (Function.uncurry lam))
    (hh : 1 ≤ h) (hkd : k + 2 * e ≤ d) (hdh : d + h ≤ n)
    (hs_mul : h * s = d - 2 * e - k + h)
    (E R : Set (Fin n)) [Fintype R] (hE : E.ncard = h) (hR : R.ncard = d) (hdisj : Disjoint E R) :
    CentralizedRepairScheme (construction1Code lam (n - k)) E R e := by
  classical
  have hEfin : E.toFinset.card = h := by simpa [Set.ncard_eq_toFinset_card'] using hE
  let Restfin : Finset (Fin n) := Finset.univ \ E.toFinset
  have hRestfin : Restfin.card = n - h := by simp [Restfin, Finset.card_sdiff, hEfin]
  let ιE : Fin h ≃o E.toFinset := E.toFinset.orderIsoOfFin hEfin
  let ιRest : Fin (n - h) ≃o Restfin := Restfin.orderIsoOfFin hRestfin
  let eAlpha' := Fintype.equivFinOfCardEq (card_subpacketCoord (n - h) s)
  let eComb := combineCoordEquiv (s := s) E.toFinset hEfin hRestfin
  let GroupIdx := Fin (h - 1) → ZMod s
  let GroupCoord := SubpacketCoord (n - h) s × ZMod s
  let gEquiv : GroupIdx × GroupCoord ≃ SubpacketCoord n s :=
    { toFun := fun p ↦ eComb (p.2.1, shiftVec hh p.1 p.2.2)
      invFun := fun a ↦
        let q := eComb.symm a; let r := (shiftVecEquiv hh).symm q.2; (r.1, q.1, r.2)
      left_inv := fun p ↦ by
        rcases p with ⟨b, a', u⟩
        have h1 : eComb.symm (eComb (a', shiftVec hh b u)) = _ := eComb.symm_apply_apply _
        have h2 : (shiftVecEquiv hh).symm (shiftVec hh b u) = (b, u) :=
          (shiftVecEquiv hh).symm_apply_apply (b, u)
        dsimp only; rw [h1]; dsimp only; rw [h2]
      right_inv := fun a ↦ by
        have hshift : shiftVec hh ((shiftVecEquiv hh).symm (eComb.symm a).2).1
            ((shiftVecEquiv hh).symm (eComb.symm a).2).2 = (eComb.symm a).2 :=
          (shiftVecEquiv hh).apply_symm_apply (eComb.symm a).2
        dsimp only; rw [hshift]; exact eComb.apply_symm_apply a }
  let Node' := (Fin h × ZMod s) ⊕ Fin (n - h)
  let A' : GroupIdx → Node' → Matrix (SubpacketCoord (n - h) s) (SubpacketCoord (n - h) s) F :=
    fun b x ↦ match x with
      | Sum.inl (m, u) => Matrix.diagonal fun _ ↦ lam (ιE m).1 (shiftVec hh b u m)
      | Sum.inr q => Matrix.diagonal fun a' ↦ lam (ιRest q).1 (a' q)
  let C' : GroupIdx → LinearArrayCode F Node' (SubpacketCoord (n - h) s) :=
    fun b ↦ blockVandermondeCode (A' b) (n - k)
  have hC'_MDS : ∀ b : GroupIdx, IsMDSArrayCode (C' b) (d - 2 * e) := by
    intro b; refine isMDSArrayCode_blockVandermondeCode_of_comm ?_ ?_ ?_
    · intro x y; cases x <;> cases y <;>
        (dsimp only [A']; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal];
         congr 1; ext a'; exact mul_comm _ _)
    · intro x y hxy
      have hsub : A' b x - A' b y = Matrix.diagonal fun a' : SubpacketCoord (n - h) s ↦
          A' b x a' a' - A' b y a' a' := by
        ext a' b'; cases x <;> cases y <;>
          simp only [Matrix.sub_apply, A', Matrix.diagonal_apply] <;> split_ifs <;> simp
      rw [hsub, Matrix.isUnit_diagonal, Pi.isUnit_iff]; intro a'
      refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hxy ?_)
      cases x with
      | inl p₁ =>
        rcases p₁ with ⟨m₁, u₁⟩
        cases y with
        | inl p₂ =>
          rcases p₂ with ⟨m₂, u₂⟩
          have hp := @hlam ((ιE m₁).1, shiftVec hh b u₁ m₁) ((ιE m₂).1, shiftVec hh b u₂ m₂)
            (by simpa [A'] using heq)
          have hm : m₁ = m₂ := ιE.injective (Subtype.ext (congrArg Prod.fst hp))
          subst hm; have hu_eq : shiftVec hh b u₁ m₁ = shiftVec hh b u₂ m₁ := congrArg Prod.snd hp
          dsimp only [shiftVec] at hu_eq; split_ifs at hu_eq with hm0
          · rw [hu_eq]
          · rw [add_right_cancel hu_eq]
        | inr q₂ =>
          have hp := @hlam ((ιE m₁).1, shiftVec hh b u₁ m₁) ((ιRest q₂).1, _)
            (by simpa [A'] using heq)
          have hf : (ιE m₁).1 = (ιRest q₂).1 := congrArg Prod.fst hp
          exact absurd (hf ▸ (ιE m₁).2) (Finset.mem_sdiff.mp (ιRest q₂).2).2
      | inr q₁ =>
        cases y with
        | inl p₂ =>
          rcases p₂ with ⟨m₂, u₂⟩
          have hp := @hlam ((ιRest q₁).1, _) ((ιE m₂).1, shiftVec hh b u₂ m₂)
            (by simpa [A'] using heq)
          have hf : (ιRest q₁).1 = (ιE m₂).1 := congrArg Prod.fst hp
          exact absurd (hf.symm ▸ (ιE m₂).2) (Finset.mem_sdiff.mp (ιRest q₁).2).2
        | inr q₂ =>
          have hp := @hlam ((ιRest q₁).1, _) ((ιRest q₂).1, _) (by simpa [A'] using heq)
          exact congrArg Sum.inr (ιRest.injective (Subtype.ext (congrArg Prod.fst hp)))
    · simp only [Node', Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]; omega
  have hr_Rest : ∀ r : R, r.1 ∈ Restfin := fun r ↦ Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ r.1, fun hmem ↦ Set.disjoint_right.mp hdisj r.2 (Set.mem_toFinset.mp hmem)⟩
  let embFun : R → Node' := fun r ↦ Sum.inr (ιRest.symm ⟨r.1, hr_Rest r⟩)
  have hembFun : Function.Injective embFun := fun r₁ r₂ h ↦ Subtype.ext <| by
    simpa only [OrderIso.apply_symm_apply] using congrArg (fun q ↦ (ιRest q).1) (Sum.inr.inj h)
  let embR : R ↪ Node' := ⟨embFun, hembFun⟩
  let puncture : (Node' → SubpacketCoord (n - h) s → F) →ₗ[F] (R → Fin (s ^ (n - h)) → F) :=
    { toFun := fun c' r idx ↦ c' (embFun r) (eAlpha'.symm idx)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ by ext r idx; rfl }
  have hcardR : Fintype.card R = d := by rwa [Set.fintypeCard_eq_ncard]
  have hK_le : d - 2 * e ≤ Fintype.card R := by omega
  let liftC : GroupIdx → (Fin n → SubpacketCoord n s → F) → Node' → SubpacketCoord (n - h) s → F :=
    fun b c x a' ↦ match x with
      | Sum.inl (m, u) => c (ιE m).1 (combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u))
      | Sum.inr q =>
        ∑ u : ZMod s, c (ιRest q).1 (combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u))
  have hlift_mem : ∀ c ∈ construction1Code lam (n - k), ∀ b : GroupIdx, liftC b c ∈ C' b := by
    intro c hc b; rw [mem_blockVandermondeCode_iff]; intro t; ext a'; dsimp only [Node']
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_apply, Pi.zero_apply,
      A', liftC, Matrix.diagonal_pow, Pi.pow_apply, Matrix.mulVec_diagonal]
    have h1 : (∑ m : Fin h, ∑ u : ZMod s, lam (ιE m).1 (shiftVec hh b u m) ^ (t : ℕ) *
        c (ιE m).1 (combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u))) =
        ∑ u : ZMod s, ∑ m : Fin h, lam (ιE m).1 (shiftVec hh b u m) ^ (t : ℕ) *
          c (ιE m).1 (combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u)) :=
      Finset.sum_comm
    have h2 : (∑ q : Fin (n - h), lam (ιRest q).1 (a' q) ^ (t : ℕ) * ∑ u : ZMod s,
        c (ιRest q).1 (combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u))) =
        ∑ u : ZMod s, ∑ q : Fin (n - h), lam (ιRest q).1 (a' q) ^ (t : ℕ) *
          c (ιRest q).1 (combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    let a := combineCoord E.toFinset hEfin hRestfin a' (shiftVec hh b u)
    have hsplit : (∑ i : Fin n, lam i (a i) ^ (t : ℕ) * c i a) =
        (∑ i ∈ E.toFinset, lam i (a i) ^ (t : ℕ) * c i a) +
          ∑ i ∈ Restfin, lam i (a i) ^ (t : ℕ) * c i a := by
      rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ E.toFinset)).symm
    have hsumE : (∑ m : Fin h, lam (ιE m).1 (shiftVec hh b u m) ^ (t : ℕ) * c (ιE m).1 a) =
        ∑ i ∈ E.toFinset, lam i (a i) ^ (t : ℕ) * c i a := by
      rw [← Finset.sum_coe_sort E.toFinset]; refine Fintype.sum_equiv ιE _ _ fun m ↦ ?_
      rw [← combineCoord_apply_ιE E.toFinset hEfin hRestfin a' (shiftVec hh b u) m]; rfl
    have hsumR : (∑ q : Fin (n - h), lam (ιRest q).1 (a' q) ^ (t : ℕ) * c (ιRest q).1 a) =
        ∑ i ∈ Restfin, lam i (a i) ^ (t : ℕ) * c i a := by
      rw [← Finset.sum_coe_sort Restfin]; refine Fintype.sum_equiv ιRest _ _ fun q ↦ ?_
      rw [← combineCoord_apply_ιRest E.toFinset hEfin hRestfin a' (shiftVec hh b u) q]; rfl
    rw [hsumE, hsumR, ← hsplit]; exact mem_construction1Code_iff.mp hc t a
  exact
    { GroupIdx := GroupIdx, GroupCoord := GroupCoord, dlWidth := fun _ ↦ s ^ (n - h)
      groupCoordEquiv := fun _ ↦ gEquiv
      f := fun _ b v idx ↦ ∑ u : ZMod s,
        v (combineCoord E.toFinset hEfin hRestfin (eAlpha'.symm idx) (shiftVec hh b u))
      helperCode := fun b ↦ (C' b).map puncture
      helperCode_isMDS := fun b ↦
        hcardR ▸ isMDSArrayCode_map_emb (hC'_MDS b) embR eAlpha' hK_le
      f_mem_helperCode := fun c hc b ↦
        ⟨liftC b c, hlift_mem c hc b, by ext r idx; simp [puncture, embFun, liftC]⟩
      g := fun b y i x ↦ if hy : ∃ c' ∈ C' b, puncture c' = y then
        hy.choose (Sum.inl (ιE.symm ⟨i.1, Set.mem_toFinset.mpr i.2⟩, x.2)) x.1 else 0
      g_recover := fun c hc b i x ↦ by
        have hex : ∃ c' ∈ C' b, puncture c' = fun r : R ↦ fun idx ↦ ∑ u : ZMod s, c r.1
            (combineCoord E.toFinset hEfin hRestfin (eAlpha'.symm idx) (shiftVec hh b u)) :=
          ⟨liftC b c, hlift_mem c hc b, by ext r idx; simp [puncture, embFun, liftC]⟩
        simp only [hex, ↓reduceDIte]
        have hch_eq : hex.choose = liftC b c :=
          unique_of_emb_eq (hC'_MDS b) embR eAlpha' hK_le hex.choose_spec.1 (hlift_mem c hc b)
            (by ext r idx; simpa [puncture, embR, embFun, liftC] using
                  congrFun (congrFun hex.choose_spec.2 r) idx)
        rw [hch_eq]; simp [liftC, gEquiv, eComb, combineCoordEquiv] }

/-- **Theorem 2** (`\label{orp2}`): the $(n, k, s^n)$ array code given by Construction 1 has the
UER $(h, d)$-optimal repair property for $1 \le h$, $k + 2e \le d \le n - h$, and
$d \equiv k + 2e \pmod{h}$ with $s = (d - 2e - k + h)/h$. -/
theorem theorem_orp2 {F : Type*} [Field F] {n k h d e s : ℕ} [NeZero s]
    {lam : Fin n → ZMod s → F} (hlam : Function.Injective (Function.uncurry lam))
    (hh : 1 ≤ h) (hkd : k + 2 * e ≤ d) (hdh : d + h ≤ n)
    (hmod : d ≡ k + 2 * e [MOD h]) (hs : s = (d - 2 * e - k + h) / h) :
    HasUEROptimalRepairProperty (construction1Code lam (n - k)) k h d e := by
  have hk : k ≤ n := by omega
  have hdiv : h ∣ (d - 2 * e - k + h) := by
    have hdvd : h ∣ (d - (k + 2 * e)) := (Nat.modEq_iff_dvd' hkd).mp hmod.symm
    rw [show d - 2 * e - k + h = (d - (k + 2 * e)) + h by omega]
    exact dvd_add hdvd dvd_rfl
  have hs_mul : h * s = d - 2 * e - k + h := by rw [hs]; exact Nat.mul_div_cancel' hdiv
  refine ⟨construction1Code_isMDS hlam hk, hh, hkd, by simpa using hdh, ?_⟩
  intro E R _ hE hR hdisj
  let S := construction1RepairScheme hlam hh hkd hdh hs_mul E R hE hR hdisj
  obtain ⟨β, hβ_eq, hrep⟩ := S.hasUERMultiNodeRepair hdisj
  refine ⟨β, hrep, ?_⟩
  have hcardR : Fintype.card R = d := by rwa [Set.fintypeCard_eq_ncard]
  have hcardGrp : (@Finset.univ S.GroupIdx S.instFintypeGroup).card = s ^ (h - 1) := by
    rw [@Finset.card_univ S.GroupIdx S.instFintypeGroup,
      Subsingleton.elim S.instFintypeGroup
        (by dsimp [S, construction1RepairScheme]; infer_instance)]
    simp [S, construction1RepairScheme]
  have hsum_β : (∑ i : R, β i) = d * (s ^ (h - 1) * s ^ (n - h)) := by
    have hβ_val : ∀ i : R, β i = s ^ (h - 1) * s ^ (n - h) := fun i ↦ by
      let _ : Fintype S.GroupIdx := S.instFintypeGroup
      rw [hβ_eq]; change ∑ _j : S.GroupIdx, S.dlWidth _j = s ^ (h - 1) * s ^ (n - h)
      simp only [S, construction1RepairScheme, Finset.sum_const, smul_eq_mul]
      exact congrArg (· * s ^ (n - h)) hcardGrp
    simp [hβ_val, hcardR]
  have hpow : s ^ (h - 1) * s ^ (n - h) * s = s ^ n := by rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hsum_β, card_subpacketCoord, ← hs_mul]
  calc h * s * (d * (s ^ (h - 1) * s ^ (n - h)))
      = d * h * (s ^ (h - 1) * s ^ (n - h) * s) := by ring
    _ = d * h * s ^ n := by rw [hpow]

/-- **Corollary 1**: for the $(n, k, s^n)$ code given by Construction 1 repairing $h$ failed nodes
`E` from $d$ helper nodes `R` with up to $e$ erroneous helper nodes, each downloaded symbol is the
sum of $s$ coordinates of the helper node, every helper node accesses every coordinate of
$\mathbb{Z}_s^n$ exactly once (`construction1AccessedCoord` is bijective), and the total number
of symbols accessed across all $d$ helper nodes is $dl = d s^n$. -/
theorem corollary_construction1_access {F : Type*} [Field F] {n k h d e s : ℕ} [NeZero s]
    {lam : Fin n → ZMod s → F} (hlam : Function.Injective (Function.uncurry lam))
    (hh : 1 ≤ h) (hkd : k + 2 * e ≤ d) (hdh : d + h ≤ n)
    (hmod : d ≡ k + 2 * e [MOD h]) (hs : s = (d - 2 * e - k + h) / h)
    (E R : Set (Fin n)) [Fintype R] (hE : E.ncard = h) (hR : R.ncard = d)
    (hdisj : Disjoint E R) :
    ∃ (download : ∀ _ : R, (SubpacketCoord n s → F) →
        ((Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) → F))
      (recover : (∀ _ : R, ((Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) → F)) →
        (E → SubpacketCoord n s → F)),
      (∀ (r : R) (v : SubpacketCoord n s → F) (b : Fin (h - 1) → ZMod s)
          (idx : Fin (s ^ (n - h))),
        download r v (b, idx) =
          ∑ u : ZMod s, v (construction1AccessedCoord (s := s) hh E hE (b, idx, u))) ∧
      (∀ c ∈ construction1Code lam (n - k),
        ∀ err : ∀ _ : R, ((Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) → F),
          {r : R | err r ≠ 0}.ncard ≤ e →
            recover (fun r ↦ download r (c r.1) + err r) = fun i : E ↦ c i.1) ∧
      Function.Bijective (construction1AccessedCoord (s := s) hh E hE) ∧
      (∑ _r : R, Fintype.card ((Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) × ZMod s)) =
        d * Fintype.card (SubpacketCoord n s) := by
  classical
  have hdiv : h ∣ (d - 2 * e - k + h) := by
    have hdvd : h ∣ (d - (k + 2 * e)) := (Nat.modEq_iff_dvd' hkd).mp hmod.symm
    rw [show d - 2 * e - k + h = (d - (k + 2 * e)) + h by omega]
    exact dvd_add hdvd dvd_rfl
  have hs_mul : h * s = d - 2 * e - k + h := by rw [hs]; exact Nat.mul_div_cancel' hdiv
  let S := construction1RepairScheme hlam hh hkd hdh hs_mul E R hE hR hdisj
  let decodeGroup : ∀ b : S.GroupIdx, (R → Fin (S.dlWidth b) → F) → (R → Fin (S.dlWidth b) → F) :=
    fun b recVec ↦
      if hex : ∃ y ∈ S.helperCode b, {r : R | recVec r ≠ y r}.ncard ≤ e then hex.choose else recVec
  let download : ∀ _ : R, (SubpacketCoord n s → F) →
      ((Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) → F) :=
    fun r v p ↦ S.f r p.1 v p.2
  let recover : (∀ _ : R, ((Fin (h - 1) → ZMod s) × Fin (s ^ (n - h)) → F)) →
      (E → SubpacketCoord n s → F) :=
    fun recAll i a ↦
      let p := (S.groupCoordEquiv i).symm a
      S.g p.1 (decodeGroup p.1 (fun r idx ↦ recAll r (p.1, idx))) i p.2
  refine ⟨download, recover, ?_, ?_, (construction1AccessedCoord (s := s) hh E hE).bijective, ?_⟩
  · intro r v b idx
    rfl
  · intro c hc err herr
    ext i a
    let p := (S.groupCoordEquiv i).symm a
    have hp : S.groupCoordEquiv i p = a := (S.groupCoordEquiv i).apply_symm_apply a
    let b : S.GroupIdx := p.1
    let x : S.GroupCoord := p.2
    let yTrue : R → Fin (S.dlWidth b) → F := fun r ↦ S.f r b (c r.1)
    let errB : R → Fin (S.dlWidth b) → F := fun r idx ↦ err r (b, idx)
    let recB : R → Fin (S.dlWidth b) → F := fun r idx ↦ (download r (c r.1) + err r) (b, idx)
    have hrecB_eq : recB = yTrue + errB := by ext r idx; rfl
    have hyTrue_mem : yTrue ∈ S.helperCode b := S.f_mem_helperCode c hc b
    have herrB_sub : {r : R | recB r ≠ yTrue r} ⊆ {r : R | err r ≠ 0} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, hrecB_eq] at hr ⊢
      intro herr0
      apply hr
      ext idx
      have herrB0 : errB r idx = 0 := by change err r (b, idx) = 0; rw [herr0]; rfl
      simp [herrB0]
    have herrB_le : {r : R | recB r ≠ yTrue r}.ncard ≤ e :=
      (Set.ncard_le_ncard herrB_sub (Set.toFinite _)).trans herr
    have hex : ∃ y ∈ S.helperCode b, {r : R | recB r ≠ y r}.ncard ≤ e :=
      ⟨yTrue, hyTrue_mem, herrB_le⟩
    have hchoose_eq : decodeGroup b recB = yTrue := by
      simp only [decodeGroup, hex, ↓reduceDIte]
      let errChosen : R → Fin (S.dlWidth b) → F := recB - hex.choose
      have hChosen_le : {r : R | errChosen r ≠ 0}.ncard ≤ e := by
        have hsub : {r : R | errChosen r ≠ 0} = {r : R | recB r ≠ hex.choose r} := by
          ext r; simp [errChosen, sub_ne_zero]
        rw [hsub]; exact hex.choose_spec.2
      have herrB_le' : {r : R | errB r ≠ 0}.ncard ≤ e := by
        have hsub : {r : R | errB r ≠ 0} = {r : R | recB r ≠ yTrue r} := by
          ext r; simp [hrecB_eq]
        rwa [hsub]
      have hsum_eq : hex.choose + errChosen = yTrue + errB := by
        ext r idx; simp [errChosen, hrecB_eq]
      exact mds_unique_of_error_le (S.helperCode_isMDS b) hex.choose_spec.1 hyTrue_mem
        hChosen_le herrB_le' hsum_eq
    change S.g b (decodeGroup b recB) i x = c i.1 a
    rw [hchoose_eq, S.g_recover c hc b i x]
    exact congrArg (c i.1) hp
  · simp [show Fintype.card R = d by rwa [Set.fintypeCard_eq_ncard],
      Fintype.card_congr (construction1AccessedCoord (s := s) hh E hE)]

/-! ### Example 1 (`\label{Exam0}`): $(11, 3, 2^{11})$ UER $(2, 7)$-optimal MSR code over
$\mathbb{F}_{23}$ -/

/-- Explicit injective nonzero evaluation table $\lambda_{i, u} = 2i + u + 1 \in \mathbb{F}_{23}$
for $i \in \mathrm{Fin}\, 11$ and $u \in \mathbb{Z}_2$ in Example 1 (`\label{Exam0}`). -/
@[expose]
def example1Lam : Fin 11 → ZMod 2 → ZMod 23 :=
  fun i u ↦ ((2 * (i : ℕ) + u.val + 1 : ℕ) : ZMod 23)

theorem example1Lam_def : example1Lam =
    fun (i : Fin 11) (u : ZMod 2) ↦ ((2 * (i : ℕ) + u.val + 1 : ℕ) : ZMod 23) := rfl

@[simp]
theorem example1Lam_apply (i : Fin 11) (u : ZMod 2) :
    example1Lam i u = ((2 * (i : ℕ) + u.val + 1 : ℕ) : ZMod 23) := rfl

theorem example1Lam_injective : Function.Injective (Function.uncurry example1Lam) := by
  rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
  simp only [Function.uncurry_apply_pair, example1Lam_apply] at h
  have hlt₁ : 2 * (i₁ : ℕ) + u₁.val + 1 < 23 := by have := i₁.isLt; have := u₁.val_lt; omega
  have hlt₂ : 2 * (i₂ : ℕ) + u₂.val + 1 < 23 := by have := i₂.isLt; have := u₂.val_lt; omega
  have hnat : 2 * (i₁ : ℕ) + u₁.val + 1 = 2 * (i₂ : ℕ) + u₂.val + 1 := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have := u₁.val_lt; have := u₂.val_lt
  have hi_eq : i₁ = i₂ := Fin.ext (by omega)
  exact Prod.ext hi_eq (Fin.ext (by change u₁.val = u₂.val; omega))

/-- **Example 1** (`\label{Exam0}`): the $(11, 3, 2^{11})$ Construction 1 code over
$\mathbb{F}_{23}$ has the UER $(2, 7)$-optimal repair property tolerating $e = 1$ erroneous
helper node. -/
theorem example1_optimal_repair :
    let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
    HasUEROptimalRepairProperty (construction1Code example1Lam 8) 3 2 7 1 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact theorem_orp2 (n := 11) (k := 3) (h := 2) (d := 7) (e := 1) (s := 2)
    example1Lam_injective (by omega) (by omega) (by omega) (by decide) (by omega)

end Papers.arxiv_2309_15668
