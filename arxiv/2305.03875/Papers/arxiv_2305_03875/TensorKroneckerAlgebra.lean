module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.TensorPreliminaries

/-!
# Algebraic, Mixed-Product, Norm, Fiber, and Slice Properties of Tensor Kronecker Products

Formalization of Section 2.3 (`main.tex`, lines 355–454,
Properties 2.1–2.8) of Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`).

## Main declarations

- **Property 2.1 (Kronecker product algebra, `main.tex:359–377`)**:
  `tensorKronecker_add`, `add_tensorKronecker`, `smul_tensorKronecker`, `tensorKronecker_smul`,
  `tensorKronecker_assoc`, `finTensorKronecker_assoc`.
- **Property 2.2 (Mixed tensor-matrix multiplication, `main.tex:381–389`)**:
  `updateProdIdx`, `tensorModeMul_tensorKronecker`, `modeProd_finTensorKronecker`,
  `multilinearContract_tensorKronecker`, `multilinearContract_finTensorKronecker`.
- **Property 2.3 (Mixed tensor inner product, `main.tex:393–402`)**:
  `frobeniusInner_tensorKronecker`, `frobeniusInner_finTensorKronecker`.
- **Property 2.4 (Mixed tensor outer product, `main.tex:404–411`)**:
  `addCasesProd`, `tensorOuterProd_tensorKronecker`, `finTensorOuterProd_finTensorKronecker`.
- **Property 2.5 (Mixed Einstein product, `main.tex:413–420`)**:
  `einsteinProd_tensorKronecker`.
- **Property 2.6 (Separable $\ell_1$ and Frobenius norms, `main.tex:424–431`)**:
  `tensorL1Norm_tensorKronecker`, `frobeniusNorm_tensorKronecker`,
  `tensorL1Norm_finTensorKronecker`, `frobeniusNorm_finTensorKronecker`.
- **Property 2.7 (Fiber structure, `main.tex:435–447`)**:
  `tensorFiber_tensorKronecker`, `tensorFiber_finTensorKronecker`.
- **Property 2.8 (Slice and sub-tensor structure, `main.tex:449–453`)**:
  `tensorSlice_tensorKronecker`, `subtensor_tensorKronecker`,
  `finSubtensor_finTensorKronecker`.
-/

public section

universe u v w z

open Matrix Hypermatrix
open scoped Finset Kronecker

namespace Papers.arxiv_2305_03875

private theorem finProdFinEquiv_symm_cast {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (x : Fin (a₁ * b₁)) :
    finProdFinEquiv.symm (Fin.cast (by rw [ha, hb]) x) =
      (Fin.cast ha (finProdFinEquiv.symm x).1, Fin.cast hb (finProdFinEquiv.symm x).2) := by
  subst ha; subst hb; rfl

/-! ### Property 2.1: Kronecker product algebra (`main.tex:359–377`) -/

/-- **Property 2.1 (Kronecker product algebra — left distributivity)** (`main.tex:359–367`,
`\label{prop: kronecker product algebra}`):
$\mathsf{B} \otimes (\mathsf{C} + \mathsf{D}) = \mathsf{B} \otimes \mathsf{C} +
\mathsf{B} \otimes \mathsf{D}$. -/
theorem tensorKronecker_add {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [Distrib R]
    (B : ((p : ι) → Θ₁ p) → R) (C D : ((p : ι) → Θ₂ p) → R) :
    tensorKronecker B (C + D) = tensorKronecker B C + tensorKronecker B D := by
  funext _; simp [mul_add]

/-- **Property 2.1 (Kronecker product algebra — right distributivity)** (`main.tex:359–367`):
$(\mathsf{B} + \mathsf{C}) \otimes \mathsf{D} = \mathsf{B} \otimes \mathsf{D} +
\mathsf{C} \otimes \mathsf{D}$. -/
theorem add_tensorKronecker {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [Distrib R]
    (B C : ((p : ι) → Θ₁ p) → R) (D : ((p : ι) → Θ₂ p) → R) :
    tensorKronecker (B + C) D = tensorKronecker B D + tensorKronecker C D := by
  funext _; simp [add_mul]

/-- **Property 2.1 (Kronecker product algebra — left scalar commutation)** (`main.tex:368–371`):
$(\alpha \mathsf{B}) \otimes \mathsf{C} = \alpha (\mathsf{B} \otimes \mathsf{C})$. -/
theorem smul_tensorKronecker {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {S R : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (α : S) (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) :
    tensorKronecker (α • B) C = α • tensorKronecker B C := by
  funext _; simp [smul_mul_assoc]

/-- **Property 2.1 (Kronecker product algebra — right scalar commutation)** (`main.tex:368–371`):
$\mathsf{B} \otimes (\alpha \mathsf{C}) = \alpha (\mathsf{B} \otimes \mathsf{C})$. -/
theorem tensorKronecker_smul {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {S R : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (α : S) (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) :
    tensorKronecker B (α • C) = α • tensorKronecker B C := by
  funext _; simp [mul_smul_comm]

/-- **Property 2.1 (Kronecker product algebra — associativity)** (`main.tex:372–376`):
$(\mathsf{B} \otimes \mathsf{C}) \otimes \mathsf{D}$ and
$\mathsf{B} \otimes (\mathsf{C} \otimes \mathsf{D})$ agree under coordinate reassociation. -/
theorem tensorKronecker_assoc {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {Θ₃ : ι → Type w}
    {R : Type*} [Semigroup R]
    (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) (D : ((p : ι) → Θ₃ p) → R)
    (m : (p : ι) → (Θ₁ p × Θ₂ p) × Θ₃ p) :
    tensorKronecker (tensorKronecker B C) D m =
      tensorKronecker B (tensorKronecker C D) (fun p ↦ Equiv.prodAssoc _ _ _ (m p)) := by
  simp [mul_assoc]

/-- `Fin`-dimensioned associativity of `finTensorKronecker` under `Nat.mul_assoc`
(`main.tex:374`). -/
theorem finTensorKronecker_assoc {ι : Type*} {n m l : ι → ℕ} {R : Type*} [Semigroup R]
    (B : ((p : ι) → Fin (n p)) → R) (C : ((p : ι) → Fin (m p)) → R)
    (D : ((p : ι) → Fin (l p)) → R) (idx : (p : ι) → Fin (n p * (m p * l p))) :
    finTensorKronecker B (finTensorKronecker C D) idx =
      finTensorKronecker (finTensorKronecker B C) D
        (fun p ↦ Fin.cast (Nat.mul_assoc (n p) (m p) (l p)).symm (idx p)) := by
  have hcast : ∀ {a b c : ℕ} (x : Fin a) (y : Fin b) (z : Fin c),
      Fin.cast (Nat.mul_assoc a b c).symm
        (finProdFinEquiv (x, finProdFinEquiv (y, z))) =
        finProdFinEquiv (finProdFinEquiv (x, y), z) := by
    intro a b c x y z
    ext
    simp only [Fin.val_cast, val_finProdFinEquiv_eq_mul_add]
    ring
  let x : (p : ι) → Fin (n p) := fun p ↦ (finProdFinEquiv.symm (idx p)).1
  let yz : (p : ι) → Fin (m p * l p) := fun p ↦ (finProdFinEquiv.symm (idx p)).2
  let y : (p : ι) → Fin (m p) := fun p ↦ (finProdFinEquiv.symm (yz p)).1
  let z : (p : ι) → Fin (l p) := fun p ↦ (finProdFinEquiv.symm (yz p)).2
  have hidx : idx = fun p ↦ finProdFinEquiv (x p, finProdFinEquiv (y p, z p)) := by
    funext p
    have h2 : yz p = finProdFinEquiv (y p, z p) := (finProdFinEquiv.apply_symm_apply (yz p)).symm
    rw [← h2]
    exact (finProdFinEquiv.apply_symm_apply (idx p)).symm
  rw [hidx]
  simp_rw [hcast]
  simp only [finTensorKronecker_rowMajor_index]
  exact (mul_assoc _ _ _).symm

/-! ### Property 2.2: Mixed tensor-matrix multiplication (`main.tex:381–389`) -/

/-- Coordinate identification between `Function.update (fun q ↦ Θ₁ q × Θ₂ q) p (Φ₁ × Φ₂) q` and
`Function.update Θ₁ p Φ₁ q × Function.update Θ₂ p Φ₂ q`. -/
def updateProdIdx {ι : Type*} [DecidableEq ι] {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    (p : ι) {Φ₁ : Type u} {Φ₂ : Type v}
    (idx : (q : ι) → Function.update (fun q ↦ Θ₁ q × Θ₂ q) p (Φ₁ × Φ₂) q) (q : ι) :
    Function.update Θ₁ p Φ₁ q × Function.update Θ₂ p Φ₂ q :=
  if hq : q = p then
    let ab : Φ₁ × Φ₂ := cast (by rw [hq, Function.update_self]) (idx q)
    (cast (by rw [hq, Function.update_self]) ab.1,
     cast (by rw [hq, Function.update_self]) ab.2)
  else
    let ab : Θ₁ q × Θ₂ q := cast (Function.update_of_ne hq _ _) (idx q)
    (cast (Function.update_of_ne hq _ _).symm ab.1,
     cast (Function.update_of_ne hq _ _).symm ab.2)

/-- **Property 2.2 (Mixed tensor-matrix multiplication — general modes)** (`main.tex:381–389`,
`\label{prop: mixed product tensor matrix}`):
$(\mathsf{B} \otimes \mathsf{C}) \times_p (\mathbf{X} \otimes \mathbf{Y}) =
(\mathsf{B} \times_p \mathbf{X}) \otimes (\mathsf{C} \times_p \mathbf{Y})$. -/
theorem tensorModeMul_tensorKronecker {ι : Type*} [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} (p : ι)
    [Fintype (Θ₁ p)] [Fintype (Θ₂ p)] {Φ₁ : Type u} {Φ₂ : Type v} {R : Type*} [CommSemiring R]
    (B : ((q : ι) → Θ₁ q) → R) (C : ((q : ι) → Θ₂ q) → R)
    (X : Matrix Φ₁ (Θ₁ p) R) (Y : Matrix Φ₂ (Θ₂ p) R)
    (idx : (q : ι) → Function.update (fun q ↦ Θ₁ q × Θ₂ q) p (Φ₁ × Φ₂) q) :
    tensorModeMul p (tensorKronecker B C) (X ⊗ₖ Y) idx =
      tensorKronecker (tensorModeMul p B X) (tensorModeMul p C Y)
        (updateProdIdx p idx) := by
  simp only [tensorModeMul_apply, tensorKronecker_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hB : (fun q ↦ (if hq : q = p then (hq ▸ (j₁, j₂) : Θ₁ q × Θ₂ q)
      else cast (Function.update_of_ne hq (Φ₁ × Φ₂) (fun q ↦ Θ₁ q × Θ₂ q)) (idx q)).1) =
      fun q ↦ if hq : q = p then hq ▸ j₁ else
        cast (Function.update_of_ne hq Φ₁ Θ₁) (updateProdIdx p idx q).1 := by
    funext q
    by_cases hq : q = p
    · cases hq; simp
    · simp [updateProdIdx, hq]
  have hC : (fun q ↦ (if hq : q = p then (hq ▸ (j₁, j₂) : Θ₁ q × Θ₂ q)
      else cast (Function.update_of_ne hq (Φ₁ × Φ₂) (fun q ↦ Θ₁ q × Θ₂ q)) (idx q)).2) =
      fun q ↦ if hq : q = p then hq ▸ j₂ else
        cast (Function.update_of_ne hq Φ₂ Θ₂) (updateProdIdx p idx q).2 := by
    funext q
    by_cases hq : q = p
    · cases hq; simp
    · simp [updateProdIdx, hq]
  have hp1 : (cast (Function.update_self p (Φ₁ × Φ₂) (fun q ↦ Θ₁ q × Θ₂ q)) (idx p)).1 =
      cast (Function.update_self p Φ₁ Θ₁) (updateProdIdx p idx p).1 := by
    simp [updateProdIdx]
  have hp2 : (cast (Function.update_self p (Φ₁ × Φ₂) (fun q ↦ Θ₁ q × Θ₂ q)) (idx p)).2 =
      cast (Function.update_self p Φ₂ Θ₂) (updateProdIdx p idx p).2 := by
    simp [updateProdIdx]
  rw [hB, hC, hp1, hp2]
  ring

/-- **Property 2.2 (`Fin`-indexed `Matrix.modeProd` form)** (`main.tex:381–389`,
`\label{prop: mixed product tensor matrix}`):
$(\mathsf{B} \otimes \mathsf{C}) \times_p (\mathbf{X} \otimes \mathbf{Y}) =
(\mathsf{B} \times_p \mathbf{X}) \otimes (\mathsf{C} \times_p \mathbf{Y})$. -/
theorem modeProd_finTensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ι → ℕ} (p : ι)
    {r h : ℕ} {R : Type*} [CommSemiring R]
    (B : ((q : ι) → Fin (n q)) → R) (C : ((q : ι) → Fin (m q)) → R)
    (X : Matrix (Fin r) (Fin (n p)) R) (Y : Matrix (Fin h) (Fin (m p)) R) :
    Matrix.modeProd p (finMatrixKronecker X Y) (finTensorKronecker B C) =
      Matrix.castDimTensor (by
          funext q; by_cases hq : q = p <;> simp [Function.update, hq] :
          (fun d ↦ Function.update n p r d * Function.update m p h d) =
            Function.update (fun d ↦ n d * m d) p (r * h))
        (finTensorKronecker (Matrix.modeProd p X B) (Matrix.modeProd p Y C)) := by
  funext idx
  simp only [Matrix.modeProd_apply, Matrix.castDimTensor_apply, finTensorKronecker_apply,
    finMatrixKronecker_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  let idx' : (d : ι) → Fin (Function.update n p r d * Function.update m p h d) :=
    fun q ↦ Fin.cast (by by_cases hq : q = p <;> simp [Function.update, hq]) (idx q)
  have hcast_p : finProdFinEquiv.symm
      (Fin.cast (Function.update_self p (r * h) (fun q ↦ n q * m q)) (idx p)) =
      (Fin.cast (Function.update_self p r n) (finProdFinEquiv.symm (idx' p)).1,
       Fin.cast (Function.update_self p h m) (finProdFinEquiv.symm (idx' p)).2) := by
    have hp := finProdFinEquiv_symm_cast (Function.update_self p r n)
      (Function.update_self p h m) (idx' p)
    simpa [idx'] using hp
  have hB_idx : (fun q ↦ (finProdFinEquiv.symm
      (Matrix.updateModeIndex p idx (finProdFinEquiv (j₁, j₂)) q)).1) =
      Matrix.updateModeIndex p (fun q ↦ (finProdFinEquiv.symm (idx' q)).1) j₁ := by
    funext q
    by_cases hq : q = p
    · cases hq; simp [Matrix.updateModeIndex_same]
    · simp only [Matrix.updateModeIndex_ne hq]
      have hne := finProdFinEquiv_symm_cast (Function.update_of_ne hq r n)
        (Function.update_of_ne hq h m) (idx' q)
      have h1 := congr_arg Prod.fst hne
      simpa [idx'] using h1
  have hC_idx : (fun q ↦ (finProdFinEquiv.symm
      (Matrix.updateModeIndex p idx (finProdFinEquiv (j₁, j₂)) q)).2) =
      Matrix.updateModeIndex p (fun q ↦ (finProdFinEquiv.symm (idx' q)).2) j₂ := by
    funext q
    by_cases hq : q = p
    · cases hq; simp [Matrix.updateModeIndex_same]
    · simp only [Matrix.updateModeIndex_ne hq]
      have hne := finProdFinEquiv_symm_cast (Function.update_of_ne hq r n)
        (Function.update_of_ne hq h m) (idx' q)
      have h2 := congr_arg Prod.snd hne
      simpa [idx'] using h2
  rw [hcast_p, hB_idx, hC_idx]
  ring

/-- Multi-mode mixed product for `Matrix.multilinearContract` on product mode types. -/
theorem multilinearContract_tensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {Ω₁ : ι → Type w} {Ω₂ : ι → Type z}
    [∀ p, Fintype (Θ₁ p)] [∀ p, Fintype (Θ₂ p)]
    {R : Type*} [CommSemiring R]
    (U : (p : ι) → Matrix (Ω₁ p) (Θ₁ p) R) (V : (p : ι) → Matrix (Ω₂ p) (Θ₂ p) R)
    (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) :
    Matrix.multilinearContract (fun p ↦ U p ⊗ₖ V p) (tensorKronecker B C) =
      tensorKronecker (Matrix.multilinearContract U B) (Matrix.multilinearContract V C) := by
  funext ω
  simp only [Matrix.multilinearContract_apply, tensorKronecker_apply, Matrix.kroneckerMap_apply]
  rw [← Equiv.sum_comp (piProdEquiv Θ₁ Θ₂).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
  simp only [piProdEquiv_symm_apply, Finset.prod_mul_distrib]
  ring

/-- Multi-mode mixed product for `Matrix.multilinearContract` on `Fin`-dimensioned tensors. -/
theorem multilinearContract_finTensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n₁ m₁ n₂ m₂ : ι → ℕ} {R : Type*} [CommSemiring R]
    (U : (p : ι) → Matrix (Fin (n₁ p)) (Fin (m₁ p)) R)
    (V : (p : ι) → Matrix (Fin (n₂ p)) (Fin (m₂ p)) R)
    (S : ((p : ι) → Fin (m₁ p)) → R) (R_core : ((p : ι) → Fin (m₂ p)) → R) :
    Matrix.multilinearContract (fun p ↦ finMatrixKronecker (U p) (V p))
        (finTensorKronecker S R_core) =
      finTensorKronecker (Matrix.multilinearContract U S)
        (Matrix.multilinearContract V R_core) := by
  funext ω
  let e : (((p : ι) → Fin (m₁ p)) × ((p : ι) → Fin (m₂ p))) ≃
      ((p : ι) → Fin (m₁ p * m₂ p)) :=
    (piProdEquiv (fun p ↦ Fin (m₁ p)) (fun p ↦ Fin (m₂ p))).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  simp only [Matrix.multilinearContract_apply, finTensorKronecker_apply, finMatrixKronecker_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun θ₁ _ ↦ Finset.sum_congr rfl fun θ₂ _ ↦ ?_
  have he1 (p : ι) : (finProdFinEquiv.symm (e (θ₁, θ₂) p)).1 = θ₁ p := by simp [e]
  have he2 (p : ι) : (finProdFinEquiv.symm (e (θ₁, θ₂) p)).2 = θ₂ p := by simp [e]
  simp_rw [he1, he2, Finset.prod_mul_distrib]
  ring

/-! ### Property 2.3: Mixed tensor inner product (`main.tex:393–402`) -/

/-- **Property 2.3 (Mixed tensor inner product)** (`main.tex:393–402`,
`\label{prop: mixed tensor inner product}`):
$\langle \mathsf{B} \otimes \mathsf{C}, \mathsf{X} \otimes \mathsf{Y} \rangle =
\langle \mathsf{B}, \mathsf{X} \rangle \langle \mathsf{C}, \mathsf{Y} \rangle$. -/
theorem frobeniusInner_tensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    [∀ p, Fintype (Θ₁ p)] [∀ p, Fintype (Θ₂ p)]
    (B X : ((p : ι) → Θ₁ p) → ℝ) (C Y : ((p : ι) → Θ₂ p) → ℝ) :
    Matrix.frobeniusInner (tensorKronecker B C) (tensorKronecker X Y) =
      Matrix.frobeniusInner B X * Matrix.frobeniusInner C Y := by
  simp only [Matrix.frobeniusInner_def, tensorKronecker_apply]
  rw [← Equiv.sum_comp (piProdEquiv Θ₁ Θ₂).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [piProdEquiv_symm_apply]; ring

/-- `Fin`-dimensioned mixed tensor inner product (`main.tex:396–399`). -/
theorem frobeniusInner_finTensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ι → ℕ}
    (B X : ((p : ι) → Fin (n p)) → ℝ) (C Y : ((p : ι) → Fin (m p)) → ℝ) :
    Matrix.frobeniusInner (finTensorKronecker B C) (finTensorKronecker X Y) =
      Matrix.frobeniusInner B X * Matrix.frobeniusInner C Y := by
  let e : (((p : ι) → Fin (n p)) × ((p : ι) → Fin (m p))) ≃
      ((p : ι) → Fin (n p * m p)) :=
    (piProdEquiv (fun p ↦ Fin (n p)) (fun p ↦ Fin (m p))).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  simp only [Matrix.frobeniusInner_def, finTensorKronecker_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he1 (p : ι) : (finProdFinEquiv.symm (e (i, j) p)).1 = i p := by simp [e]
  have he2 (p : ι) : (finProdFinEquiv.symm (e (i, j) p)).2 = j p := by simp [e]
  simp_rw [he1, he2]; ring

/-! ### Property 2.4: Mixed tensor outer product (`main.tex:404–411`) -/

/-- Coordinate reindexing identifying `Fin.addCases Θ₁ Φ₁ c × Fin.addCases Θ₂ Φ₂ c` with
`Fin.addCases (fun a ↦ Θ₁ a × Θ₂ a) (fun b ↦ Φ₁ b × Φ₂ b) c`. -/
def addCasesProd {k₁ k₂ : ℕ}
    {Θ₁ : Fin k₁ → Type u} {Θ₂ : Fin k₁ → Type v}
    {Φ₁ : Fin k₂ → Type u} {Φ₂ : Fin k₂ → Type v}
    (idx : (c : Fin (k₁ + k₂)) → Fin.addCases Θ₁ Φ₁ c × Fin.addCases Θ₂ Φ₂ c)
    (c : Fin (k₁ + k₂)) :
    Fin.addCases (fun a ↦ Θ₁ a × Θ₂ a) (fun b ↦ Φ₁ b × Φ₂ b) c :=
  Fin.addCases
    (motive := fun c ↦ Fin.addCases (fun a ↦ Θ₁ a × Θ₂ a) (fun b ↦ Φ₁ b × Φ₂ b) c)
    (fun a ↦ cast (Fin.addCases_left (motive := fun _ ↦ Type (max u v))
        (left := fun a ↦ Θ₁ a × Θ₂ a) (right := fun b ↦ Φ₁ b × Φ₂ b) a).symm
      (cast (Fin.addCases_left (motive := fun _ ↦ Type u) (left := Θ₁) (right := Φ₁) a)
         (idx (Fin.castAdd k₂ a)).1,
       cast (Fin.addCases_left (motive := fun _ ↦ Type v) (left := Θ₂) (right := Φ₂) a)
         (idx (Fin.castAdd k₂ a)).2))
    (fun b ↦ cast (Fin.addCases_right (motive := fun _ ↦ Type (max u v))
        (left := fun a ↦ Θ₁ a × Θ₂ a) (right := fun b ↦ Φ₁ b × Φ₂ b) b).symm
      (cast (Fin.addCases_right (motive := fun _ ↦ Type u) (left := Θ₁) (right := Φ₁) b)
         (idx (Fin.natAdd k₁ b)).1,
       cast (Fin.addCases_right (motive := fun _ ↦ Type v) (left := Θ₂) (right := Φ₂) b)
         (idx (Fin.natAdd k₁ b)).2)) c

/-- **Property 2.4 (Mixed tensor outer product)** (`main.tex:404–411`,
`\label{prop: mixed outer product}`):
$(\mathsf{B} \otimes \mathsf{C}) \circ (\mathsf{X} \otimes \mathsf{Y}) =
(\mathsf{B} \circ \mathsf{X}) \otimes (\mathsf{C} \circ \mathsf{Y})$. -/
theorem tensorOuterProd_tensorKronecker {k₁ k₂ : ℕ}
    {Θ₁ : Fin k₁ → Type u} {Θ₂ : Fin k₁ → Type v}
    {Φ₁ : Fin k₂ → Type u} {Φ₂ : Fin k₂ → Type v}
    {R : Type*} [CommSemigroup R]
    (B : ((a : Fin k₁) → Θ₁ a) → R) (C : ((a : Fin k₁) → Θ₂ a) → R)
    (X : ((b : Fin k₂) → Φ₁ b) → R) (Y : ((b : Fin k₂) → Φ₂ b) → R)
    (idx : (c : Fin (k₁ + k₂)) → Fin.addCases Θ₁ Φ₁ c × Fin.addCases Θ₂ Φ₂ c) :
    tensorKronecker (tensorOuterProd B X) (tensorOuterProd C Y) idx =
      tensorOuterProd (tensorKronecker B C) (tensorKronecker X Y) (addCasesProd idx) := by
  simp only [tensorKronecker_apply, tensorOuterProd_apply]
  have h1 (a : Fin k₁) :
      cast (Fin.addCases_left (motive := fun _ ↦ Type (max u v))
        (left := fun a ↦ Θ₁ a × Θ₂ a) (right := fun b ↦ Φ₁ b × Φ₂ b) a)
        (addCasesProd idx (Fin.castAdd k₂ a)) =
      (cast (Fin.addCases_left (motive := fun _ ↦ Type u) (left := Θ₁) (right := Φ₁) a)
         (idx (Fin.castAdd k₂ a)).1,
       cast (Fin.addCases_left (motive := fun _ ↦ Type v) (left := Θ₂) (right := Φ₂) a)
         (idx (Fin.castAdd k₂ a)).2) := by
    simp [addCasesProd]
  have h2 (b : Fin k₂) :
      cast (Fin.addCases_right (motive := fun _ ↦ Type (max u v))
        (left := fun a ↦ Θ₁ a × Θ₂ a) (right := fun b ↦ Φ₁ b × Φ₂ b) b)
        (addCasesProd idx (Fin.natAdd k₁ b)) =
      (cast (Fin.addCases_right (motive := fun _ ↦ Type u) (left := Θ₁) (right := Φ₁) b)
         (idx (Fin.natAdd k₁ b)).1,
       cast (Fin.addCases_right (motive := fun _ ↦ Type v) (left := Θ₂) (right := Φ₂) b)
         (idx (Fin.natAdd k₁ b)).2) := by
    simp [addCasesProd]
  simp_rw [h1, h2]
  exact mul_mul_mul_comm _ _ _ _

/-- `Fin`-dimensioned mixed tensor outer product (`main.tex:404–411`). -/
theorem finTensorOuterProd_finTensorKronecker {k₁ k₂ : ℕ}
    {n₁ m₁ : Fin k₁ → ℕ} {n₂ m₂ : Fin k₂ → ℕ} {R : Type*} [CommSemigroup R]
    (B : ((a : Fin k₁) → Fin (n₁ a)) → R) (C : ((a : Fin k₁) → Fin (m₁ a)) → R)
    (X : ((b : Fin k₂) → Fin (n₂ b)) → R) (Y : ((b : Fin k₂) → Fin (m₂ b)) → R) :
    finTensorOuterProd (finTensorKronecker B C) (finTensorKronecker X Y) =
      Matrix.castDimTensor (by
          funext c
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) c
          · simp [Fin.append_left]
          · simp [Fin.append_right] :
          (fun d ↦ Fin.append n₁ n₂ d * Fin.append m₁ m₂ d) =
            Fin.append (fun a ↦ n₁ a * m₁ a) (fun b ↦ n₂ b * m₂ b))
        (finTensorKronecker (finTensorOuterProd B X) (finTensorOuterProd C Y)) := by
  funext idx
  simp only [finTensorOuterProd_apply, Matrix.castDimTensor_apply, finTensorKronecker_apply]
  let idx' : (d : Fin (k₁ + k₂)) → Fin (Fin.append n₁ n₂ d * Fin.append m₁ m₂ d) :=
    fun c ↦ Fin.cast (by
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) c <;>
        simp [Fin.append_left, Fin.append_right]) (idx c)
  have hL (a : Fin k₁) :
      finProdFinEquiv.symm (Fin.cast (Fin.append_left (fun a ↦ n₁ a * m₁ a)
        (fun b ↦ n₂ b * m₂ b) a) (idx (Fin.castAdd k₂ a))) =
      (Fin.cast (Fin.append_left n₁ n₂ a) (finProdFinEquiv.symm (idx' (Fin.castAdd k₂ a))).1,
       Fin.cast (Fin.append_left m₁ m₂ a) (finProdFinEquiv.symm (idx' (Fin.castAdd k₂ a))).2) := by
    have h := finProdFinEquiv_symm_cast (Fin.append_left n₁ n₂ a) (Fin.append_left m₁ m₂ a)
      (idx' (Fin.castAdd k₂ a))
    simpa [idx'] using h
  have hR (b : Fin k₂) :
      finProdFinEquiv.symm (Fin.cast (Fin.append_right (fun a ↦ n₁ a * m₁ a)
        (fun b ↦ n₂ b * m₂ b) b) (idx (Fin.natAdd k₁ b))) =
      (Fin.cast (Fin.append_right n₁ n₂ b) (finProdFinEquiv.symm (idx' (Fin.natAdd k₁ b))).1,
       Fin.cast (Fin.append_right m₁ m₂ b) (finProdFinEquiv.symm (idx' (Fin.natAdd k₁ b))).2) := by
    have h := finProdFinEquiv_symm_cast (Fin.append_right n₁ n₂ b) (Fin.append_right m₁ m₂ b)
      (idx' (Fin.natAdd k₁ b))
    simpa [idx'] using h
  simp_rw [hL, hR]
  exact mul_mul_mul_comm _ _ _ _

/-! ### Property 2.5: Mixed Einstein product (`main.tex:413–420`) -/

/-- **Property 2.5 (Mixed Einstein product)** (`main.tex:413–420`,
`\label{prop: mixed product Einstein}`):
$(\mathsf{B} \otimes \mathsf{C}) * (\mathsf{X} \otimes \mathsf{Y}) =
(\mathsf{B} * \mathsf{X}) \otimes (\mathsf{C} * \mathsf{Y})$. -/
theorem einsteinProd_tensorKronecker {k : ℕ}
    {N₁ M₁ : Fin k → Type u} {N₂ M₂ : Fin k → Type v}
    [∀ q, Fintype (M₁ q)] [∀ q, Fintype (M₂ q)] {R : Type*} [CommSemiring R]
    (B : ((r : Fin (2 * k)) → EvenModeFamily N₁ M₁ r) → R)
    (C : ((r : Fin (2 * k)) → EvenModeFamily N₂ M₂ r) → R)
    (X : ((q : Fin k) → M₁ q) → R) (Y : ((q : Fin k) → M₂ q) → R) :
    einsteinProd (fun m ↦ tensorKronecker B C (fun r ↦ evenModeProdEquiv N₁ M₁ N₂ M₂ r (m r)))
        (tensorKronecker X Y) =
      tensorKronecker (einsteinProd B X) (einsteinProd C Y) := by
  funext j
  simp only [einsteinProd_apply, tensorKronecker_apply]
  rw [← Equiv.sum_comp (piProdEquiv M₁ M₂).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  have hi : (piProdEquiv M₁ M₂).symm (i₁, i₂) = fun q ↦ (i₁ q, i₂ q) := by
    funext q; simp
  rw [hi]
  simp only [evenModeProdEquiv_interleaveEvenIdx_fst, evenModeProdEquiv_interleaveEvenIdx_snd]
  ring

/-! ### Property 2.6: Separable norms (`main.tex:424–431`) -/

/-- **Property 2.6 (Separable $\ell_1$-norm)** (`main.tex:424–431`,
`\label{prop: separable norms}`):
$\|\mathsf{B} \otimes \mathsf{C}\|_1 = \|\mathsf{B}\|_1 \|\mathsf{C}\|_1$. -/
theorem tensorL1Norm_tensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    [∀ p, Fintype (Θ₁ p)] [∀ p, Fintype (Θ₂ p)]
    (B : ((p : ι) → Θ₁ p) → ℝ) (C : ((p : ι) → Θ₂ p) → ℝ) :
    tensorL1Norm (tensorKronecker B C) = tensorL1Norm B * tensorL1Norm C := by
  simp only [tensorL1Norm_def, tensorKronecker_apply, abs_mul]
  rw [← Equiv.sum_comp (piProdEquiv Θ₁ Θ₂).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [piProdEquiv_symm_apply]

/-- **Property 2.6 (Separable Frobenius norm)** (`main.tex:424–431`,
`\label{prop: separable norms}`):
$\|\mathsf{B} \otimes \mathsf{C}\|_F = \|\mathsf{B}\|_F \|\mathsf{C}\|_F$. -/
theorem frobeniusNorm_tensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    [∀ p, Fintype (Θ₁ p)] [∀ p, Fintype (Θ₂ p)]
    (B : ((p : ι) → Θ₁ p) → ℝ) (C : ((p : ι) → Θ₂ p) → ℝ) :
    Matrix.frobeniusNorm (tensorKronecker B C) =
      Matrix.frobeniusNorm B * Matrix.frobeniusNorm C := by
  rw [Matrix.frobeniusNorm_def, Matrix.frobeniusNorm_def, Matrix.frobeniusNorm_def,
    frobeniusInner_tensorKronecker, Real.sqrt_mul (Matrix.frobeniusInner_self_nonneg B)]

/-- `Fin`-dimensioned separable $\ell_1$-norm (`main.tex:427`). -/
theorem tensorL1Norm_finTensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ι → ℕ}
    (B : ((p : ι) → Fin (n p)) → ℝ) (C : ((p : ι) → Fin (m p)) → ℝ) :
    tensorL1Norm (finTensorKronecker B C) = tensorL1Norm B * tensorL1Norm C := by
  let e : (((p : ι) → Fin (n p)) × ((p : ι) → Fin (m p))) ≃
      ((p : ι) → Fin (n p * m p)) :=
    (piProdEquiv (fun p ↦ Fin (n p)) (fun p ↦ Fin (m p))).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  simp only [tensorL1Norm_def, finTensorKronecker_apply, abs_mul]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he1 (p : ι) : (finProdFinEquiv.symm (e (i, j) p)).1 = i p := by simp [e]
  have he2 (p : ι) : (finProdFinEquiv.symm (e (i, j) p)).2 = j p := by simp [e]
  simp_rw [he1, he2]

/-- `Fin`-dimensioned separable Frobenius norm (`main.tex:427`). -/
theorem frobeniusNorm_finTensorKronecker {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ι → ℕ}
    (B : ((p : ι) → Fin (n p)) → ℝ) (C : ((p : ι) → Fin (m p)) → ℝ) :
    Matrix.frobeniusNorm (finTensorKronecker B C) =
      Matrix.frobeniusNorm B * Matrix.frobeniusNorm C := by
  rw [Matrix.frobeniusNorm_def, Matrix.frobeniusNorm_def, Matrix.frobeniusNorm_def,
    frobeniusInner_finTensorKronecker, Real.sqrt_mul (Matrix.frobeniusInner_self_nonneg B)]

/-! ### Property 2.7 & 2.8: Fiber, slice, and sub-tensor structure (`main.tex:435–453`) -/

/-- **Property 2.7 (Fiber structure)** (`main.tex:435–447`, `\label{prop: kronecker fibers}`):
the Kronecker product of mode-$p$ fibers of $\mathsf{B}$ and $\mathsf{C}$ is the mode-$p$ fiber
of $\mathsf{B} \otimes \mathsf{C}$. -/
theorem tensorFiber_tensorKronecker {ι : Type*} [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [Mul R] (B : ((q : ι) → Θ₁ q) → R) (C : ((q : ι) → Θ₂ q) → R) (p : ι)
    (i : (q : ι) → Θ₁ q) (j : (q : ι) → Θ₂ q) :
    tensorFiber (tensorKronecker B C) p (fun q ↦ (i q, j q)) =
      Hypermatrix.kroneckerVec (tensorFiber B p i) (tensorFiber C p j) := by
  funext ⟨a₁, a₂⟩
  simp only [tensorFiber_apply, tensorKronecker_apply, Hypermatrix.kroneckerVec_apply]
  congr 2 <;> {
    funext q
    by_cases hq : q = p
    · cases hq; simp
    · simp [hq]
  }

/-- `Fin`-dimensioned fiber Kronecker identity via `Matrix.vecKronecker` (`main.tex:441–446`). -/
theorem tensorFiber_finTensorKronecker {ι : Type*} [DecidableEq ι] {n m : ι → ℕ}
    {R : Type*} [Mul R] (B : ((q : ι) → Fin (n q)) → R) (C : ((q : ι) → Fin (m q)) → R) (p : ι)
    (i : (q : ι) → Fin (n q)) (j : (q : ι) → Fin (m q)) :
    tensorFiber (finTensorKronecker B C) p (fun q ↦ finProdFinEquiv (i q, j q)) =
      Matrix.vecKronecker (tensorFiber B p i) (tensorFiber C p j) := by
  funext ab
  simp only [tensorFiber_apply, finTensorKronecker_apply, Matrix.vecKronecker_apply]
  congr 2 <;> {
    funext q
    by_cases hq : q = p
    · cases hq; simp
    · simp [hq]
  }

/-- **Property 2.8 (Slice structure)** (`main.tex:449–451`, `\label{prop: kronecker slices}`):
the matrix Kronecker product of $(p_1, p_2)$-mode slices of $\mathsf{B}$ and $\mathsf{C}$ is the
$(p_1, p_2)$-mode slice of $\mathsf{B} \otimes \mathsf{C}$. -/
theorem tensorSlice_tensorKronecker {ι : Type*} [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [Mul R] (B : ((q : ι) → Θ₁ q) → R) (C : ((q : ι) → Θ₂ q) → R) (p₁ p₂ : ι)
    (i : (q : ι) → Θ₁ q) (j : (q : ι) → Θ₂ q) :
    tensorSlice (tensorKronecker B C) p₁ p₂ (fun q ↦ (i q, j q)) =
      tensorSlice B p₁ p₂ i ⊗ₖ tensorSlice C p₁ p₂ j := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [tensorSlice_apply, tensorKronecker_apply, Matrix.kroneckerMap_apply]
  congr 2 <;> {
    funext q
    by_cases h₂ : q = p₂
    · cases h₂; simp
    · by_cases h₁ : q = p₁
      · cases h₁; simp [h₂]
      · simp [h₁, h₂]
  }

/-- **Property 2.8 (Sub-tensor structure)** (`main.tex:449–451`, `\label{prop: kronecker slices}`):
$(\mathsf{B} \otimes \mathsf{C})_{j_p = (\alpha, \beta)} =
\mathsf{B}_{j_p = \alpha} \otimes \mathsf{C}_{j_p = \beta}$. -/
theorem subtensor_tensorKronecker {ι : Type*} [DecidableEq ι]
    {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [Mul R] (B : ((q : ι) → Θ₁ q) → R) (C : ((q : ι) → Θ₂ q) → R) (p : ι)
    (α : Θ₁ p) (β : Θ₂ p) :
    subtensor (tensorKronecker B C) p (α, β) =
      tensorKronecker (subtensor B p α) (subtensor C p β) := by
  funext rem
  simp only [subtensor_apply, tensorKronecker_apply]
  congr 2 <;> {
    funext q
    by_cases hq : q = p
    · cases hq; simp [Equiv.piSplitAt]
    · simp [Equiv.piSplitAt, hq]
  }

/-- `Fin`-dimensioned sub-tensor Kronecker identity:
$(\mathsf{B} \otimes \mathsf{C})_{j_p = \alpha m_p + \beta} =
\mathsf{B}_{j_p = \alpha} \otimes \mathsf{C}_{j_p = \beta}$ (`main.tex:450–451`). -/
theorem finSubtensor_finTensorKronecker {k : ℕ} {n m : Fin (k + 1) → ℕ} {R : Type*} [Mul R]
    (B : ((q : Fin (k + 1)) → Fin (n q)) → R) (C : ((q : Fin (k + 1)) → Fin (m q)) → R)
    (p : Fin (k + 1)) (α : Fin (n p)) (β : Fin (m p)) :
    finSubtensor (finTensorKronecker B C) p (finProdFinEquiv (α, β)) =
      finTensorKronecker (finSubtensor B p α) (finSubtensor C p β) := by
  funext rem
  simp only [finSubtensor_apply, finTensorKronecker_apply]
  congr 2 <;> {
    funext q
    refine p.succAboveCases ?_ (fun r ↦ ?_) q
    · simp
    · simp
  }

end Papers.arxiv_2305_03875
