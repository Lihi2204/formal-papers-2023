module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.Fourier
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `FinProbVect` PROP Category and Generating Morphisms

This module formalizes Section 3.1 (`main.tex:293-383`) of Vittorio Zaccaria,
*The propagation game: on simulatability, correlation matrices, and probing security*
(`arXiv:2303.00580`).

## Main definitions

* `Papers.arxiv_2303_00580.DistSpace`, `distSpaceTensorEquiv`, `distSpacePiTensorEquiv`:
  the vector spaces $\mathcal{D}(\mathbb{F}_2^n) = \mathbb{R}^{\mathbb{F}_2^n}$ and their tensor
  product factorizations (`eq:prop1`, `main.tex:306`).
* `Papers.arxiv_2303_00580.FinProbVect`: the symmetric monoidal PROP category of deterministic
  correlation matrices (`Category`, `MonoidalCategory`, `SymmetricCategory`) together with the
  faithful embedding `finProbVectToFGModule : FinProbVect ⥤ FGModuleCat ℝ`.
* `xorGate`, `andGate`, `falseGate`, `trueGate`, `dupGate`, `eraseGate`: the six generating
  morphisms $\Sigma = \{W_\oplus, W_\wedge, W_1, W_0, W_\Delta, W_!\}$ of `FinProbVect`.

## Main results

* `distSpaceTensorEquiv_indepProdDist`: the tensor factorization sends independent product
  distributions `indepProdDist p q` to pure tensors `p ⊗ₜ[ℝ] q`.
* `falseGate_mat`, `trueGate_mat`, `dupGate_mat`, `eraseGate_mat`, `xorGate_mat`, `andGate_mat`:
  exact matrix entries of all generators matching `main.tex:327, 397, 413`.
* `exampleEncode_decomp`: exact 4-layer PROP decomposition of `eq:example1` (`main.tex:347`).
* `xorGate_false_right`, `xorGate_false_left`, `andGate_true_right`, `andGate_true_left`,
  `dup_erase_right`, `dup_erase_left`, `xor_erase`, `and_erase`: algebraic equations of
  `FinProbVect` (`main.tex:359, 365-380`).
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  Cslib Cslib.BitString Finset Matrix
open scoped BigOperators TensorProduct

/-! ### Vector spaces $\mathcal{D}(\mathbb{F}_2^n)$ and tensor factorization (`eq:prop1`) -/

/-- The real vector space $\mathcal{D}(\mathbb{F}_2^n) = \mathbb{R}^{\mathbb{F}_2^n}$ of
pseudo-Boolean functions / bit-vector distributions (`main.tex:230, 301`). -/
abbrev DistSpace (n : ℕ) : Type := BitString n → ℝ

/-- Binary tensor factorization
$\mathcal{D}(\mathbb{F}_2^{n+m}) \simeq_{\mathbb{R}}
\mathcal{D}(\mathbb{F}_2^n) \otimes_{\mathbb{R}} \mathcal{D}(\mathbb{F}_2^m)$
(`eq:prop1`, `main.tex:306`). -/
noncomputable def distSpaceTensorEquiv (n m : ℕ) :
    DistSpace (n + m) ≃ₗ[ℝ] (DistSpace n ⊗[ℝ] DistSpace m) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (bitSplitEquiv n m).symm).trans
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (BitString n × BitString m)).symm).trans
    (((Pi.basisFun ℝ (BitString n)).tensorProduct (Pi.basisFun ℝ (BitString m))).repr.symm)

theorem distSpaceTensorEquiv_indepProdDist {n m : ℕ}
    (p : DistSpace n) (q : DistSpace m) :
    distSpaceTensorEquiv n m (indepProdDist p q) = p ⊗ₜ[ℝ] q := by
  apply ((Pi.basisFun ℝ (BitString n)).tensorProduct (Pi.basisFun ℝ (BitString m))).repr.injective
  ext ⟨x, y⟩
  simp only [distSpaceTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.funCongrLeft_apply, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr,
    smul_eq_mul, mul_comm]
  change indepProdDist p q ((bitSplitEquiv n m).symm (x, y)) = p x * q y
  rw [bitSplitEquiv_symm_apply, indepProdDist_apply, bitLeft_bitAppend, bitRight_bitAppend]

/-- $n$-fold tensor factorization
$\mathcal{D}(\mathbb{F}_2^n) \simeq_{\mathbb{R}} \bigotimes_{i : \mathrm{Fin}\, n}
\mathcal{D}(\mathbb{F}_2^1)$ (`eq:prop1`, `main.tex:306`). -/
noncomputable def distSpacePiTensorEquiv (n : ℕ) :
    DistSpace n ≃ₗ[ℝ] (⨂[ℝ] (_ : Fin n), DistSpace 1) :=
  let e : BitString n ≃ (Fin n → BitString 1) :=
    { toFun := fun x i _ ↦ x i
      invFun := fun f i ↦ f i 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ funext fun j ↦ by fin_cases j; rfl }
  ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).trans
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n → BitString 1)).symm).trans
    ((Basis.piTensorProduct (fun _ : Fin n ↦ Pi.basisFun ℝ (BitString 1))).repr.symm)

/-! ### Bit-string wire-routing helpers for PROP coherence -/

/-- Reindex a bit-string along a natural-number equality `n = m`. -/
def bitCast {n m : ℕ} (h : n = m) (x : BitString n) : BitString m :=
  fun i ↦ x (Fin.cast h.symm i)

theorem bitCast_apply {n m : ℕ} (h : n = m) (x : BitString n) (i : Fin m) :
    bitCast h x i = x (Fin.cast h.symm i) := by
  rfl

@[simp]
theorem bitCast_rfl {n : ℕ} (x : BitString n) : bitCast rfl x = x := by
  rfl

@[simp]
theorem bitCast_bitCast {n m k : ℕ} (h₁ : n = m) (h₂ : m = k) (x : BitString n) :
    bitCast h₂ (bitCast h₁ x) = bitCast (h₁.trans h₂) x := by
  rfl

/-- Swap the first `n` wires and the last `m` wires. -/
def bitSwap (n m : ℕ) (z : BitString (n + m)) : BitString (m + n) :=
  bitAppend (bitRight z) (bitLeft z)

theorem bitSwap_apply {n m : ℕ} (z : BitString (n + m)) :
    bitSwap n m z = bitAppend (bitRight z) (bitLeft z) := by
  rfl

@[simp]
theorem bitSwap_bitAppend {n m : ℕ} (x : BitString n) (y : BitString m) :
    bitSwap n m (bitAppend x y) = bitAppend y x := by
  simp [bitSwap]

@[simp]
theorem bitSwap_bitSwap {n m : ℕ} (z : BitString (n + m)) :
    bitSwap m n (bitSwap n m z) = z := by
  simp [bitSwap]

/-! ### The `FinProbVect` PROP category (§3.1) -/

/-- Objects of the PROP category `FinProbVect`: natural numbers representing wire counts
(`main.tex:302-316`). -/
@[ext]
structure FinProbVect where
  /-- Number of bit-wires. -/
  wires : ℕ
  deriving DecidableEq, Inhabited

/-- Morphisms in `FinProbVect`: correlation matrices of deterministic vectorial Boolean functions
$f : \mathbb{F}_2^n \to \mathbb{F}_2^m$. -/
@[ext]
structure FinProbVect.Hom (X Y : FinProbVect) where
  /-- Underlying $2^m \times 2^n$ correlation matrix. -/
  mat : Matrix (BitString Y.wires) (BitString X.wires) ℝ
  /-- Witness that `mat` is the correlation matrix of some Boolean function. -/
  exists_fun : ∃ f : BitString X.wires → BitString Y.wires, mat = corrMatrix f

/-- Construct a `FinProbVect` morphism directly from a vectorial Boolean function. -/
noncomputable def FinProbVect.ofFun {n m : ℕ} (f : BitString n → BitString m) :
    FinProbVect.Hom ⟨n⟩ ⟨m⟩ where
  mat := corrMatrix f
  exists_fun := ⟨f, rfl⟩

/-- Extract the unique Boolean function underlying a `FinProbVect` morphism. -/
noncomputable def FinProbVect.Hom.toFun {X Y : FinProbVect} (g : FinProbVect.Hom X Y) :
    BitString X.wires → BitString Y.wires :=
  g.exists_fun.choose

theorem FinProbVect.Hom.mat_eq_corrMatrix {X Y : FinProbVect} (g : FinProbVect.Hom X Y) :
    g.mat = corrMatrix g.toFun :=
  g.exists_fun.choose_spec

theorem FinProbVect.ofFun_toFun {n m : ℕ} (f : BitString n → BitString m) :
    (FinProbVect.ofFun f).toFun = f :=
  corrMatrix_injective (FinProbVect.Hom.mat_eq_corrMatrix _).symm

theorem FinProbVect.ofFun_inj {n m : ℕ} {f g : BitString n → BitString m} :
    FinProbVect.ofFun f = FinProbVect.ofFun g ↔ f = g :=
  ⟨fun h ↦ corrMatrix_injective (congrArg FinProbVect.Hom.mat h), fun h ↦ h ▸ rfl⟩

noncomputable instance : Category FinProbVect where
  Hom := FinProbVect.Hom
  id X := FinProbVect.ofFun id
  comp f g :=
    ⟨g.mat * f.mat, ⟨g.toFun ∘ f.toFun, by
      rw [corrMatrix_comp, ← g.mat_eq_corrMatrix, ← f.mat_eq_corrMatrix]⟩⟩
  id_comp f := by
    apply FinProbVect.Hom.ext
    change f.mat * corrMatrix id = f.mat
    rw [corrMatrix_id, Matrix.mul_one]
  comp_id f := by
    apply FinProbVect.Hom.ext
    change corrMatrix id * f.mat = f.mat
    rw [corrMatrix_id, Matrix.one_mul]
  assoc f g h := by
    apply FinProbVect.Hom.ext
    change h.mat * (g.mat * f.mat) = (h.mat * g.mat) * f.mat
    rw [Matrix.mul_assoc]

theorem FinProbVect.id_mat (X : FinProbVect) :
    (𝟙 X : X ⟶ X).mat = 1 :=
  corrMatrix_id X.wires

theorem FinProbVect.comp_mat {X Y Z : FinProbVect} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := by
  rfl

theorem FinProbVect.ofFun_comp {n m k : ℕ}
    (f : BitString n → BitString m) (g : BitString m → BitString k) :
    (FinProbVect.ofFun f ≫ FinProbVect.ofFun g : (⟨n⟩ : FinProbVect) ⟶ ⟨k⟩) =
      FinProbVect.ofFun (g ∘ f) := by
  apply FinProbVect.Hom.ext
  change corrMatrix g * corrMatrix f = corrMatrix (g ∘ f)
  exact (corrMatrix_comp g f).symm

theorem FinProbVect.hom_ext_toFun {X Y : FinProbVect} {f g : X ⟶ Y}
    (h : f.toFun = g.toFun) : f = g := by
  apply FinProbVect.Hom.ext
  rw [f.mat_eq_corrMatrix, g.mat_eq_corrMatrix, h]

theorem FinProbVect.comp_toFun {X Y Z : FinProbVect} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := by
  apply corrMatrix_injective
  rw [← (f ≫ g).mat_eq_corrMatrix, FinProbVect.comp_mat, corrMatrix_comp,
    ← f.mat_eq_corrMatrix, ← g.mat_eq_corrMatrix]

theorem FinProbVect.id_toFun (X : FinProbVect) :
    (𝟙 X : X ⟶ X).toFun = id :=
  FinProbVect.ofFun_toFun id

/-- Tensor product of morphisms in `FinProbVect` (Kronecker product of correlation matrices). -/
noncomputable def FinProbVect.tensorHom {X₁ Y₁ X₂ Y₂ : FinProbVect}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    FinProbVect.Hom ⟨X₁.wires + X₂.wires⟩ ⟨Y₁.wires + Y₂.wires⟩ :=
  FinProbVect.ofFun (bitProdMap f.toFun g.toFun)

theorem FinProbVect.tensorHom_toFun {X₁ Y₁ X₂ Y₂ : FinProbVect}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (FinProbVect.tensorHom f g).toFun = bitProdMap f.toFun g.toFun :=
  FinProbVect.ofFun_toFun _

/-- Canonical isomorphism induced by a wire-count equality in `FinProbVect`. -/
noncomputable def FinProbVect.castIso {n m : ℕ} (h : n = m) :
    (⟨n⟩ : FinProbVect) ≅ ⟨m⟩ where
  hom := FinProbVect.ofFun (bitCast h)
  inv := FinProbVect.ofFun (bitCast h.symm)
  hom_inv_id := by
    rw [FinProbVect.ofFun_comp]
    apply FinProbVect.hom_ext_toFun
    rw [FinProbVect.ofFun_toFun, FinProbVect.id_toFun]
    funext x
    simp
  inv_hom_id := by
    rw [FinProbVect.ofFun_comp]
    apply FinProbVect.hom_ext_toFun
    rw [FinProbVect.ofFun_toFun, FinProbVect.id_toFun]
    funext x
    simp

theorem FinProbVect.castIso_hom_toFun {n m : ℕ} (h : n = m) :
    (FinProbVect.castIso h).hom.toFun = bitCast h :=
  FinProbVect.ofFun_toFun _

noncomputable instance : MonoidalCategoryStruct FinProbVect where
  tensorObj X Y := ⟨X.wires + Y.wires⟩
  whiskerLeft X _ _ f := FinProbVect.tensorHom (𝟙 X) f
  whiskerRight f Y := FinProbVect.tensorHom f (𝟙 Y)
  tensorHom := FinProbVect.tensorHom
  tensorUnit := ⟨0⟩
  associator X Y Z := FinProbVect.castIso (Nat.add_assoc X.wires Y.wires Z.wires)
  leftUnitor X := FinProbVect.castIso (Nat.zero_add X.wires)
  rightUnitor X := FinProbVect.castIso (Nat.add_zero X.wires)

/-- PROP object property: tensor product is wire-count addition (`main.tex:312`). -/
@[simp]
theorem FinProbVect.tensorObj_wires (X Y : FinProbVect) :
    (X ⊗ Y).wires = X.wires + Y.wires := by
  rfl

/-- PROP unit property: the monoidal unit has `0` wires (`main.tex:312`). -/
@[simp]
theorem FinProbVect.tensorUnit_wires :
    (𝟙_ FinProbVect).wires = 0 := by
  rfl

theorem FinProbVect.tensorHom_eq_toFun {X₁ Y₁ X₂ Y₂ : FinProbVect}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toFun = bitProdMap f.toFun g.toFun :=
  FinProbVect.ofFun_toFun _

theorem FinProbVect.whiskerLeft_toFun (X : FinProbVect) {Y₁ Y₂ : FinProbVect} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).toFun = bitProdMap id f.toFun := by
  change (FinProbVect.tensorHom (𝟙 X) f).toFun = bitProdMap id f.toFun
  rw [FinProbVect.tensorHom_toFun, FinProbVect.id_toFun]

theorem FinProbVect.whiskerRight_toFun {X₁ X₂ : FinProbVect} (f : X₁ ⟶ X₂) (Y : FinProbVect) :
    (f ▷ Y).toFun = bitProdMap f.toFun id := by
  change (FinProbVect.tensorHom f (𝟙 Y)).toFun = bitProdMap f.toFun id
  rw [FinProbVect.tensorHom_toFun, FinProbVect.id_toFun]

theorem FinProbVect.associator_hom_toFun (X Y Z : FinProbVect) :
    (α_ X Y Z).hom.toFun = bitCast (Nat.add_assoc X.wires Y.wires Z.wires) :=
  FinProbVect.ofFun_toFun _

theorem FinProbVect.associator_inv_toFun (X Y Z : FinProbVect) :
    (α_ X Y Z).inv.toFun = bitCast (Nat.add_assoc X.wires Y.wires Z.wires).symm :=
  FinProbVect.ofFun_toFun _

theorem FinProbVect.leftUnitor_hom_toFun (X : FinProbVect) :
    (λ_ X).hom.toFun = bitCast (Nat.zero_add X.wires) :=
  FinProbVect.ofFun_toFun _

theorem FinProbVect.leftUnitor_inv_toFun (X : FinProbVect) :
    (λ_ X).inv.toFun = bitCast (Nat.zero_add X.wires).symm :=
  FinProbVect.ofFun_toFun _

theorem FinProbVect.rightUnitor_hom_toFun (X : FinProbVect) :
    (ρ_ X).hom.toFun = bitCast (Nat.add_zero X.wires) :=
  FinProbVect.ofFun_toFun _

theorem FinProbVect.rightUnitor_inv_toFun (X : FinProbVect) :
    (ρ_ X).inv.toFun = bitCast (Nat.add_zero X.wires).symm :=
  FinProbVect.ofFun_toFun _

noncomputable instance : MonoidalCategory FinProbVect :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      apply FinProbVect.hom_ext_toFun
      rw [FinProbVect.tensorHom_eq_toFun, FinProbVect.id_toFun, FinProbVect.id_toFun,
        FinProbVect.id_toFun]
      funext z
      simp [bitProdMap_apply])
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      apply FinProbVect.hom_ext_toFun
      simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun]
      funext z
      simp [bitProdMap_apply])
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      apply FinProbVect.hom_ext_toFun
      simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
        FinProbVect.associator_hom_toFun]
      funext z i
      simp only [Function.comp_apply, bitCast_apply, bitProdMap_apply, bitAppend_apply,
        Fin.val_cast, FinProbVect.tensorObj_wires]
      split_ifs <;> first
        | omega
        | (refine (congrFun (congrArg _ (funext fun j ↦ ?_)) _).trans (congrArg _ (Fin.ext ?_))
           · simp only [bitLeft_apply, bitRight_apply, bitCast_apply]
             apply congrArg z
             ext
             first
               | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                    FinProbVect.tensorObj_wires]; done)
               | (simp only [Fin.val_cast, Fin.val_natAdd,
                    FinProbVect.tensorObj_wires]; omega)
           · first
               | (dsimp only; done)
               | (dsimp only; omega)))
    (leftUnitor_naturality := fun f ↦ by
      apply FinProbVect.hom_ext_toFun
      simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun, FinProbVect.id_toFun,
        FinProbVect.leftUnitor_hom_toFun]
      funext z i
      simp only [Function.comp_apply, bitCast_apply, bitProdMap_apply, bitAppend_apply,
        Fin.val_cast, FinProbVect.tensorUnit_wires]
      split_ifs <;> first
        | omega
        | (refine (congrFun (congrArg _ (funext fun j ↦ ?_)) _).trans (congrArg _ (Fin.ext ?_))
           · simp only [bitRight_apply, bitCast_apply]
             apply congrArg z
             ext
             simp only [Fin.val_cast, Fin.val_natAdd, FinProbVect.tensorUnit_wires]
             omega
           · dsimp only
             omega))
    (rightUnitor_naturality := fun f ↦ by
      apply FinProbVect.hom_ext_toFun
      simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun, FinProbVect.id_toFun,
        FinProbVect.rightUnitor_hom_toFun]
      funext z i
      simp only [Function.comp_apply, bitCast_apply, bitProdMap_apply, bitAppend_apply,
        Fin.val_cast]
      split_ifs <;> first
        | omega
        | (refine (congrFun (congrArg _ (funext fun j ↦ ?_)) _).trans (congrArg _ (Fin.ext ?_))
           · simp only [bitLeft_apply, bitCast_apply]
             apply congrArg z
             ext
             simp only [Fin.val_cast, Fin.val_castAdd]
           · dsimp only))
    (pentagon := fun W X Y Z ↦ by
      apply FinProbVect.hom_ext_toFun
      simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun, FinProbVect.id_toFun,
        FinProbVect.associator_hom_toFun]
      funext z i
      simp only [Function.comp_apply, id_eq, bitCast_apply, bitProdMap_apply, bitAppend_apply,
        bitLeft_apply, bitRight_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        FinProbVect.tensorObj_wires]
      split_ifs <;> first
        | omega
        | (apply congrArg z; ext
           first
             | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                  FinProbVect.tensorObj_wires]; done)
             | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                  FinProbVect.tensorObj_wires]; omega)))
    (triangle := fun X Y ↦ by
      apply FinProbVect.hom_ext_toFun
      simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun, FinProbVect.id_toFun,
        FinProbVect.associator_hom_toFun, FinProbVect.leftUnitor_hom_toFun,
        FinProbVect.rightUnitor_hom_toFun]
      funext z i
      simp only [Function.comp_apply, id_eq, bitCast_apply, bitProdMap_apply, bitAppend_apply,
        bitLeft_apply, bitRight_apply]
      split_ifs <;> first
        | omega
        | (apply congrArg z; ext
           first
             | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                  FinProbVect.tensorObj_wires, FinProbVect.tensorUnit_wires]; done)
             | (simp only [Fin.val_cast, Fin.val_natAdd,
                  FinProbVect.tensorObj_wires, FinProbVect.tensorUnit_wires]; omega)))

/-- Wire-swap braiding isomorphism in `FinProbVect`. -/
noncomputable def FinProbVect.braidIso (X Y : FinProbVect) : X ⊗ Y ≅ Y ⊗ X where
  hom := FinProbVect.ofFun (bitSwap X.wires Y.wires)
  inv := FinProbVect.ofFun (bitSwap Y.wires X.wires)
  hom_inv_id := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.ofFun_toFun, FinProbVect.id_toFun]
    funext z
    exact bitSwap_bitSwap z
  inv_hom_id := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.ofFun_toFun, FinProbVect.id_toFun]
    funext z
    exact bitSwap_bitSwap z

noncomputable instance : BraidedCategory FinProbVect where
  braiding := FinProbVect.braidIso
  braiding_naturality_left f Z := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.whiskerRight_toFun,
      FinProbVect.whiskerLeft_toFun, FinProbVect.braidIso, FinProbVect.ofFun_toFun]
    funext z
    simp [bitProdMap_apply, bitSwap_apply]
  braiding_naturality_right X {_ _} f := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.whiskerLeft_toFun,
      FinProbVect.whiskerRight_toFun, FinProbVect.braidIso, FinProbVect.ofFun_toFun]
    funext z
    simp [bitProdMap_apply, bitSwap_apply]
  hexagon_forward X Y Z := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.whiskerRight_toFun,
      FinProbVect.whiskerLeft_toFun, FinProbVect.associator_hom_toFun, FinProbVect.braidIso,
      FinProbVect.ofFun_toFun]
    funext w i
    simp only [Function.comp_apply, id_eq, bitCast_apply, bitProdMap_apply, bitSwap_apply,
      bitAppend_apply, bitLeft_apply, bitRight_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
      FinProbVect.tensorObj_wires]
    split_ifs <;> first
      | omega
      | (apply congrArg w; ext
         first
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVect.tensorObj_wires]; done)
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVect.tensorObj_wires]; omega))
  hexagon_reverse X Y Z := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.whiskerLeft_toFun,
      FinProbVect.whiskerRight_toFun, FinProbVect.associator_inv_toFun, FinProbVect.braidIso,
      FinProbVect.ofFun_toFun]
    funext w i
    simp only [Function.comp_apply, id_eq, bitCast_apply, bitProdMap_apply, bitSwap_apply,
      bitAppend_apply, bitLeft_apply, bitRight_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
      FinProbVect.tensorObj_wires]
    split_ifs <;> first
      | omega
      | (apply congrArg w; ext
         first
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVect.tensorObj_wires]; done)
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVect.tensorObj_wires]; omega))

noncomputable instance : SymmetricCategory FinProbVect where
  symmetry X Y := by
    apply FinProbVect.hom_ext_toFun
    simp only [FinProbVect.comp_toFun, FinProbVect.id_toFun]
    change (FinProbVect.ofFun (bitSwap Y.wires X.wires)).toFun ∘
        (FinProbVect.ofFun (bitSwap X.wires Y.wires)).toFun = id
    rw [FinProbVect.ofFun_toFun, FinProbVect.ofFun_toFun]
    funext z
    exact bitSwap_bitSwap z

/-- Faithful embedding `FinProbVect ⥤ FGModuleCat ℝ` (`FinProbVect ⊆ FinVect`, `main.tex:302`). -/
noncomputable def finProbVectToFGModule : FinProbVect ⥤ FGModuleCat ℝ where
  obj X := FGModuleCat.of ℝ (DistSpace X.wires)
  map f := FGModuleCat.ofHom (Matrix.mulVecLin f.mat)
  map_id X := by
    apply FGModuleCat.hom_ext
    change Matrix.mulVecLin (𝟙 X : X ⟶ X).mat = LinearMap.id
    rw [FinProbVect.id_mat, Matrix.mulVecLin_one]
  map_comp f g := by
    apply FGModuleCat.hom_ext
    change Matrix.mulVecLin (f ≫ g).mat =
      (Matrix.mulVecLin g.mat).comp (Matrix.mulVecLin f.mat)
    rw [FinProbVect.comp_mat, Matrix.mulVecLin_mul]

/-- The embedding `FinProbVect ⥤ FGModuleCat ℝ` is faithful (`main.tex:302`). -/
instance : finProbVectToFGModule.Faithful where
  map_injective {X Y} f g h := by
    have hlin : Matrix.mulVecLin f.mat = Matrix.mulVecLin g.mat :=
      congrArg (fun φ ↦ φ.hom.hom) h
    have hmat : f.mat = g.mat := by
      ext ω α
      have hα := congrFun (congrArg (fun φ ↦ φ (Pi.single α 1)) hlin) ω
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hα
    exact FinProbVect.Hom.ext hmat

/-- Monoidal compatibility: `distSpaceTensorEquiv` intertwines `f ⊗ₘ g` in `FinProbVect` with
`TensorProduct.map` on `DistSpace` (`main.tex:306-310`). -/
theorem distSpaceTensorEquiv_tensorHom {X₁ Y₁ X₂ Y₂ : FinProbVect}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (p : DistSpace X₁.wires) (q : DistSpace X₂.wires) :
    distSpaceTensorEquiv Y₁.wires Y₂.wires ((f ⊗ₘ g).mat *ᵥ indepProdDist p q) =
      (f.mat *ᵥ p) ⊗ₜ[ℝ] (g.mat *ᵥ q) := by
  rw [← distSpaceTensorEquiv_indepProdDist]
  congr 1
  funext ω
  have hmat : ∀ (ω₁ : BitString Y₁.wires) (ω₂ : BitString Y₂.wires)
      (α₁ : BitString X₁.wires) (α₂ : BitString X₂.wires),
      (f ⊗ₘ g).mat (bitAppend ω₁ ω₂) (bitAppend α₁ α₂) = f.mat ω₁ α₁ * g.mat ω₂ α₂ := by
    intro ω₁ ω₂ α₁ α₂
    change corrMatrix (bitProdMap f.toFun g.toFun) (bitAppend ω₁ ω₂) (bitAppend α₁ α₂) = _
    rw [corrMatrix_bitProdMap, ← f.mat_eq_corrMatrix, ← g.mat_eq_corrMatrix]
  rw [← bitAppend_bitLeft_bitRight ω]
  simp only [Matrix.mulVec, dotProduct, indepProdDist_apply, bitLeft_bitAppend, bitRight_bitAppend]
  change ∑ α : BitString (X₁.wires + X₂.wires),
      (f ⊗ₘ g).mat (bitAppend (bitLeft ω) (bitRight ω)) α * (p (bitLeft α) * q (bitRight α)) = _
  rw [Fintype.sum_equiv (bitSplitEquiv X₁.wires X₂.wires) _
    (fun u ↦ (f.mat (bitLeft ω) u.1 * p u.1) * (g.mat (bitRight ω) u.2 * q u.2))]
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  · intro α
    simp only [bitSplitEquiv_apply]
    conv_lhs => rw [← bitAppend_bitLeft_bitRight α, hmat]
    rw [bitLeft_bitAppend, bitRight_bitAppend]
    ring

/-! ### Generating morphisms $\Sigma$ of `FinProbVect` and equations (§3.1) -/

/-- Boolean XOR function `(x₀, x₁) ↦ x₀ ⊕ x₁`. -/
def xorFun (x : BitString 2) : BitString 1 := fun _ ↦ x 0 ^^ x 1

/-- Boolean AND function `(x₀, x₁) ↦ x₀ ∧ x₁`. -/
def andFun (x : BitString 2) : BitString 1 := fun _ ↦ x 0 && x 1

/-- Constant `false` (`0`) function `() ↦ 0`. -/
def falseFun (_ : BitString 0) : BitString 1 := fun _ ↦ false

/-- Constant `true` (`1`) function `() ↦ 1`. -/
def trueFun (_ : BitString 0) : BitString 1 := fun _ ↦ true

/-- Copy / duplication function `x ↦ (x, x)` ($\Delta$). -/
def dupFun (x : BitString 1) : BitString 2 := fun _ ↦ x 0

/-- Erase / discard function `x ↦ ()` ($!$). -/
def eraseFun (_ : BitString 1) : BitString 0 := Fin.elim0

theorem xorFun_apply (x : BitString 2) (i : Fin 1) : xorFun x i = (x 0 ^^ x 1) := by rfl
theorem andFun_apply (x : BitString 2) (i : Fin 1) : andFun x i = (x 0 && x 1) := by rfl
theorem falseFun_apply (x : BitString 0) (i : Fin 1) : falseFun x i = false := by rfl
theorem trueFun_apply (x : BitString 0) (i : Fin 1) : trueFun x i = true := by rfl
theorem dupFun_apply (x : BitString 1) (i : Fin 2) : dupFun x i = x 0 := by rfl

/-- Generator $W_\oplus : 2 \to 1$ in `FinProbVect` (`main.tex:326`). -/
noncomputable def xorGate : (⟨2⟩ : FinProbVect) ⟶ ⟨1⟩ := FinProbVect.ofFun xorFun

/-- Generator $W_\wedge : 2 \to 1$ in `FinProbVect` (`main.tex:326`). -/
noncomputable def andGate : (⟨2⟩ : FinProbVect) ⟶ ⟨1⟩ := FinProbVect.ofFun andFun

/-- Generator $W_0 : 0 \to 1$ in `FinProbVect` (`main.tex:326-327`). -/
noncomputable def falseGate : (⟨0⟩ : FinProbVect) ⟶ ⟨1⟩ := FinProbVect.ofFun falseFun

/-- Generator $W_1 : 0 \to 1$ in `FinProbVect` (`main.tex:326-327`). -/
noncomputable def trueGate : (⟨0⟩ : FinProbVect) ⟶ ⟨1⟩ := FinProbVect.ofFun trueFun

/-- Generator $W_\Delta : 1 \to 2$ in `FinProbVect` (`main.tex:326-327`). -/
noncomputable def dupGate : (⟨1⟩ : FinProbVect) ⟶ ⟨2⟩ := FinProbVect.ofFun dupFun

/-- Generator $W_! : 1 \to 0$ in `FinProbVect` (`main.tex:326-327`). -/
noncomputable def eraseGate : (⟨1⟩ : FinProbVect) ⟶ ⟨0⟩ := FinProbVect.ofFun eraseFun

theorem xorGate_toFun : xorGate.toFun = xorFun := FinProbVect.ofFun_toFun _
theorem andGate_toFun : andGate.toFun = andFun := FinProbVect.ofFun_toFun _
theorem falseGate_toFun : falseGate.toFun = falseFun := FinProbVect.ofFun_toFun _
theorem trueGate_toFun : trueGate.toFun = trueFun := FinProbVect.ofFun_toFun _
theorem dupGate_toFun : dupGate.toFun = dupFun := FinProbVect.ofFun_toFun _
theorem eraseGate_toFun : eraseGate.toFun = eraseFun := FinProbVect.ofFun_toFun _

/-- Exact matrix entries of $W_0 = [1, 1]^\intercal$ (`main.tex:327`). -/
theorem falseGate_mat (ω : BitString 1) (α : BitString 0) :
    falseGate.mat ω α = 1 := by
  change corrMatrix falseFun ω α = 1
  rw [corrMatrix_apply]
  have hsum : ∑ x : BitString 0, parityChar ω (falseFun x) * parityChar α x =
      parityChar ω (falseFun Fin.elim0) * parityChar α Fin.elim0 := by
    rw [Fintype.sum_equiv bitZeroEquiv _ (fun _ ↦
      parityChar ω (falseFun Fin.elim0) * parityChar α Fin.elim0)]
    · simp
    · intro x
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [hx]
  rw [hsum]
  have hzero : falseFun Fin.elim0 = 0 := funext fun i ↦ by fin_cases i; rfl
  have hα : α = 0 := funext fun i ↦ Fin.elim0 i
  rw [hzero, hα, parityChar_zero_right, parityChar_zero_left]
  norm_num

/-- Exact matrix entries of $W_1 = [1, -1]^\intercal$ (`main.tex:327`). -/
theorem trueGate_mat (ω : BitString 1) (α : BitString 0) :
    trueGate.mat ω α = if ω 0 = false then 1 else -1 := by
  change corrMatrix trueFun ω α = _
  rw [corrMatrix_apply]
  have hsum : ∑ x : BitString 0, parityChar ω (trueFun x) * parityChar α x =
      parityChar ω (trueFun Fin.elim0) * parityChar α Fin.elim0 := by
    rw [Fintype.sum_equiv bitZeroEquiv _ (fun _ ↦
      parityChar ω (trueFun Fin.elim0) * parityChar α Fin.elim0)]
    · simp
    · intro x
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [hx]
  rw [hsum]
  have hα : α = 0 := funext fun i ↦ Fin.elim0 i
  rw [hα, parityChar_zero_left, mul_one, parityChar_eq_ite]
  cases h : ω 0 <;> simp [trueFun, dotProduct, h, Bool.mul_eq_and]

/-- Exact matrix entries of $W_\Delta = \begin{bmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 1 \\ 1 & 0
\end{bmatrix}$ (`main.tex:327`). -/
theorem dupGate_mat (ω : BitString 2) (α : BitString 1) :
    dupGate.mat ω α = if (ω 0 ^^ ω 1) = α 0 then 1 else 0 := by
  change corrMatrix dupFun ω α = _
  let M : Matrix (Fin 2) (Fin 1) Bool := Matrix.of fun _ _ ↦ true
  have hf : dupFun = fun x ↦ M *ᵥ x := by
    funext x i
    fin_cases i <;> simp [dupFun, M, Matrix.mulVec, dotProduct, Bool.mul_eq_and]
  rw [hf, corrMatrix_mulVec]
  have hiff : Mᵀ *ᵥ ω = α ↔ (ω 0 ^^ ω 1) = α 0 := by
    constructor
    · intro h
      have h0 := congrFun h 0
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Bool.add_eq_xor,
        Bool.mul_eq_and] using h0
    · intro h
      funext i
      fin_cases i
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Bool.add_eq_xor,
        Bool.mul_eq_and] using h
  simp only [hiff]

/-- Exact matrix entries of $W_! = \begin{bmatrix} 1 & 0 \end{bmatrix} = \bra{0}$
(`main.tex:327`). -/
theorem eraseGate_mat (ω : BitString 0) (α : BitString 1) :
    eraseGate.mat ω α = if α 0 = false then 1 else 0 := by
  change corrMatrix eraseFun ω α = _
  have hω : ω = 0 := funext fun i ↦ Fin.elim0 i
  rw [hω, corrMatrix_zero_row]
  have hiff : α = 0 ↔ α 0 = false := by
    constructor
    · intro h; simp [h, Bool.zero_eq_false]
    · intro h; funext i; fin_cases i; exact h
  simp only [hiff]

/-- Exact matrix entries of $W_\oplus = \begin{bmatrix} 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1
\end{bmatrix}$ (`main.tex:397-398`). -/
theorem xorGate_mat (ω : BitString 1) (α : BitString 2) :
    xorGate.mat ω α = if α 0 = ω 0 ∧ α 1 = ω 0 then 1 else 0 := by
  change corrMatrix xorFun ω α = _
  let M : Matrix (Fin 1) (Fin 2) Bool := Matrix.of fun _ _ ↦ true
  have hf : xorFun = fun x ↦ M *ᵥ x := by
    funext x i
    fin_cases i
    simp [xorFun, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Bool.add_eq_xor,
      Bool.mul_eq_and]
  rw [hf, corrMatrix_mulVec]
  have hiff : Mᵀ *ᵥ ω = α ↔ α 0 = ω 0 ∧ α 1 = ω 0 := by
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.of_apply, Bool.mul_eq_and, Bool.true_and] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i <;>
        simp [M, Matrix.mulVec, dotProduct, Bool.mul_eq_and, h0, h1]
  simp only [hiff]

/-- Exact matrix entries of $W_\wedge = \begin{bmatrix} 1 & 0 & 0 & 0 \\ 1/2 & 1/2 & 1/2 & -1/2
\end{bmatrix}$ (`main.tex:413`). -/
theorem andGate_mat (ω : BitString 1) (α : BitString 2) :
    andGate.mat ω α =
      if ω 0 = false then (if α 0 = false ∧ α 1 = false then 1 else 0)
      else if α 0 = true ∧ α 1 = true then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by
  change corrMatrix andFun ω α = _
  rw [corrMatrix_apply]
  let e : BitString 2 ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦
    parityChar ω (andFun ![p.1, p.2]) * parityChar α ![p.1, p.2])
    (fun x ↦ by
      have hx : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
      change parityChar ω (andFun x) * parityChar α x =
        parityChar ω (andFun ![x 0, x 1]) * parityChar α ![x 0, x 1]
      rw [hx])]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, parityChar_eq_ite, andFun, dotProduct, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.add_eq_xor, Bool.mul_eq_and]
  cases hω : ω 0 <;> cases hα0 : α 0 <;> cases hα1 : α 1 <;> norm_num

theorem FinProbVect.braiding_hom_toFun (X Y : FinProbVect) :
    (β_ X Y).hom.toFun = bitSwap X.wires Y.wires :=
  FinProbVect.ofFun_toFun _

/-! ### Equations of `FinProbVect` (`main.tex:347, 359-380`) -/

/-- Unit law: `W_⊕ ∘ (I ⊗ W_0) = I` (`main.tex:359`). -/
theorem xorGate_false_right :
    (ρ_ (⟨1⟩ : FinProbVect)).inv ≫ (𝟙 (⟨1⟩ : FinProbVect) ⊗ₘ falseGate) ≫ xorGate =
      𝟙 (⟨1⟩ : FinProbVect) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
    FinProbVect.rightUnitor_inv_toFun, FinProbVect.id_toFun, xorGate_toFun, falseGate_toFun]
  funext x i
  fin_cases i
  simp [xorFun, bitProdMap_apply, falseFun, bitAppend_apply, bitLeft_apply, Fin.eq_zero]

/-- Unit law: `W_⊕ ∘ (W_0 ⊗ I) = I` (`main.tex:359`). -/
theorem xorGate_false_left :
    (λ_ (⟨1⟩ : FinProbVect)).inv ≫ (falseGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect)) ≫ xorGate =
      𝟙 (⟨1⟩ : FinProbVect) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
    FinProbVect.leftUnitor_inv_toFun, FinProbVect.id_toFun, xorGate_toFun, falseGate_toFun]
  funext x i
  fin_cases i
  simp [xorFun, bitProdMap_apply, falseFun, bitAppend_apply, bitRight_apply, Fin.eq_zero]

/-- Unit law: `W_∧ ∘ (I ⊗ W_1) = I` (`main.tex:359`). -/
theorem andGate_true_right :
    (ρ_ (⟨1⟩ : FinProbVect)).inv ≫ (𝟙 (⟨1⟩ : FinProbVect) ⊗ₘ trueGate) ≫ andGate =
      𝟙 (⟨1⟩ : FinProbVect) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
    FinProbVect.rightUnitor_inv_toFun, FinProbVect.id_toFun, andGate_toFun, trueGate_toFun]
  funext x i
  fin_cases i
  simp [andFun, bitProdMap_apply, trueFun, bitAppend_apply, bitLeft_apply, Fin.eq_zero]

/-- Unit law: `W_∧ ∘ (W_1 ⊗ I) = I` (`main.tex:359`). -/
theorem andGate_true_left :
    (λ_ (⟨1⟩ : FinProbVect)).inv ≫ (trueGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect)) ≫ andGate =
      𝟙 (⟨1⟩ : FinProbVect) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
    FinProbVect.leftUnitor_inv_toFun, FinProbVect.id_toFun, andGate_toFun, trueGate_toFun]
  funext x i
  fin_cases i
  simp [andFun, bitProdMap_apply, trueFun, bitAppend_apply, bitRight_apply, Fin.eq_zero]

/-- Erase-duplication law: `(I ⊗ W_!) ∘ W_Δ = I` (`eq:erase-a`, `main.tex:365-375`). -/
theorem dup_erase_right :
    dupGate ≫ (𝟙 (⟨1⟩ : FinProbVect) ⊗ₘ eraseGate) ≫ (ρ_ (⟨1⟩ : FinProbVect)).hom =
      𝟙 (⟨1⟩ : FinProbVect) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
    FinProbVect.rightUnitor_hom_toFun, FinProbVect.id_toFun, dupGate_toFun, eraseGate_toFun]
  funext x i
  fin_cases i
  simp [dupFun, bitProdMap_apply, eraseFun, bitAppend_apply, bitLeft_apply, bitCast_apply]

/-- Erase-duplication law: `(W_! ⊗ I) ∘ W_Δ = I` (`eq:erase-a`, `main.tex:365-375`). -/
theorem dup_erase_left :
    dupGate ≫ (eraseGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect)) ≫ (λ_ (⟨1⟩ : FinProbVect)).hom =
      𝟙 (⟨1⟩ : FinProbVect) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun,
    FinProbVect.leftUnitor_hom_toFun, FinProbVect.id_toFun, dupGate_toFun, eraseGate_toFun]
  funext x i
  fin_cases i
  simp [dupFun, bitProdMap_apply, eraseFun, bitAppend_apply, bitRight_apply, bitCast_apply]

/-- Erase propagation through XOR: `W_! ∘ W_⊕ = W_! ⊗ W_!` (`eq:erase-b`, `main.tex:379`). -/
theorem xor_erase :
    xorGate ≫ eraseGate = eraseGate ⊗ₘ eraseGate := by
  apply FinProbVect.hom_ext_toFun
  funext x i
  exact Fin.elim0 i

/-- Erase propagation through AND: `W_! ∘ W_∧ = W_! ⊗ W_!` (`eq:erase-b`, `main.tex:379`). -/
theorem and_erase :
    andGate ≫ eraseGate = eraseGate ⊗ₘ eraseGate := by
  apply FinProbVect.hom_ext_toFun
  funext x i
  exact Fin.elim0 i

/-- Example (`main.tex:343-354`): exact 4-layer PROP decomposition of the 3-share encoder
`exampleEncode` from `eq:example1`:
$W_f = (W_\oplus \otimes I \otimes I)(I \otimes \sigma \otimes I)
(W_\oplus \otimes I \otimes W_\Delta)(I \otimes W_\Delta \otimes I)$. -/
theorem exampleEncode_decomp :
    FinProbVect.ofFun exampleEncode =
      ((𝟙 (⟨1⟩ : FinProbVect) ⊗ₘ dupGate) ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect) :
        (⟨3⟩ : FinProbVect) ⟶ ⟨4⟩) ≫
      ((xorGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect)) ⊗ₘ dupGate : (⟨4⟩ : FinProbVect) ⟶ ⟨4⟩) ≫
      ((𝟙 (⟨1⟩ : FinProbVect) ⊗ₘ (β_ (⟨1⟩ : FinProbVect) ⟨1⟩).hom) ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect) :
        (⟨4⟩ : FinProbVect) ⟶ ⟨4⟩) ≫
      ((xorGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect)) ⊗ₘ 𝟙 (⟨1⟩ : FinProbVect) :
        (⟨4⟩ : FinProbVect) ⟶ ⟨3⟩) := by
  apply FinProbVect.hom_ext_toFun
  simp only [FinProbVect.comp_toFun, FinProbVect.tensorHom_eq_toFun, FinProbVect.ofFun_toFun,
    FinProbVect.id_toFun, FinProbVect.braiding_hom_toFun, xorGate_toFun, dupGate_toFun]
  funext x i
  fin_cases i <;>
    simp [exampleEncode_apply, bitProdMap_apply, xorFun, dupFun, bitSwap_apply,
      bitAppend_apply, bitLeft_apply, bitRight_apply] <;>
    rfl

end Papers.arxiv_2303_00580
