module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Mo, "The structure of simply colored
   coalgebras", arXiv:2301.08462, https://arxiv.org/abs/2301.08462. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Coalgebra.Basic
public import PaperLib.Algebra.Coalgebra.Cotensor.Cofree
public import PaperLib.Algebra.Coalgebra.LeftComodule
public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Basic

import PaperLib.Algebra.Bialgebra.Quotient
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Coalgebra Retractions, Iterated Tensor Powers, and Tensor-Product Conilpotency

General coalgebra-retraction machinery supporting Section 2.2 of Yang Mo, *The structure of simply
colored coalgebras* (`arXiv:2301.08462`), over an arbitrary commutative ring `R`, building directly
on the shared `PaperLib` retraction and right-nested tensor-power carriers
`Coalgebra.CoalgRetraction` and `Coalgebra.RetractionIterTensor`.

## Main declarations

- `IterTensor`, `iterTensorMap`, `iterMap`, `iterComul`: transparent aliases for the shared
  `Coalgebra.RetractionIterTensor*` API, together with `iterPure`, `iterMul`,
  `convPow_succ_eq_iterMul`, `iterTensorShuffle`, and `iterComul_tensor_tmul`.
- `CoalgebraRetraction`: transparent alias for `Coalgebra.CoalgRetraction`, together with its
  `R`-module splitting `splitEquiv : C ≃ₗ[R] S × coideal`, `(S, S)`-bicomodule structures on `C`
  and `coideal` (`leftComodule`, `rightComodule`, `isBicomodule`, `coidealLeftComodule`,
  `coidealRightComodule`, `isBicomodule_coideal`), Proposition `\label{3}`
  (`tensorPowMap_coidealProj_iterReducedComul`), `mapTarget`, `tensor`, `coideal_tensor`, and
  `tensor_conilpotent`.

## Source correspondence

- `main.tex` (Section 2.2, `arXiv:2301.08462`):
  - Prop (L486–L503) parts (1) & (3), Remark (L504–L506): `CoalgebraRetraction.isCoideal_coideal`,
    `CoalgebraRetraction.reducedComul_mem_coideal_tensor`, `CoalgebraRetraction.isBicomodule`,
    `CoalgebraRetraction.isBicomodule_coideal`, `CoalgebraRetraction.tensor`,
    `CoalgebraRetraction.coideal_tensor`, `CoalgebraRetraction.tensor_conilpotent`.
  - Prop `\label{3}` (L560–L565): `CoalgebraRetraction.tensorPowMap_coidealProj_iterReducedComul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08462

open scoped TensorProduct
open WithConv

universe u v w z w₁ w₂

/-! ### 1. Right-nested tensor powers and iterated comultiplication -/

section IterTensor

/-- Transparent alias for `Coalgebra.RetractionIterTensorMod`. -/
abbrev IterTensorMod := Coalgebra.RetractionIterTensorMod

/-- Transparent alias for `Coalgebra.retractionIterTensorMod`. -/
noncomputable abbrev iterTensorMod (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] : ℕ → IterTensorMod.{u, v} R :=
  Coalgebra.retractionIterTensorMod R M

/-- Transparent alias for `Coalgebra.RetractionIterTensor`. -/
noncomputable abbrev IterTensor (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) : Type v :=
  Coalgebra.RetractionIterTensor R M n

variable {R : Type u} [CommRing R]

/-- Transparent alias for `Coalgebra.retractionIterTensorMap`. -/
noncomputable abbrev iterTensorMap {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) : IterTensor R M n →ₗ[R] IterTensor R N n :=
  Coalgebra.retractionIterTensorMap f n

theorem iterTensorMap_zero {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : iterTensorMap f 0 = f :=
  Coalgebra.retractionIterTensorMap_zero f

theorem iterTensorMap_succ {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) :
    iterTensorMap f (n + 1) = TensorProduct.map f (iterTensorMap f n) :=
  Coalgebra.retractionIterTensorMap_succ f n

theorem iterTensorMap_id {M : Type v} [AddCommGroup M] [Module R M] (n : ℕ) :
    iterTensorMap (LinearMap.id : M →ₗ[R] M) n = LinearMap.id :=
  Coalgebra.retractionIterTensorMap_id n

theorem iterTensorMap_zero_map {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) : iterTensorMap (0 : M →ₗ[R] N) n = 0 :=
  Coalgebra.retractionIterTensorMap_zero_map n

theorem iterTensorMap_comp {M : Type v} {N : Type w} {P : Type z}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (n : ℕ) :
    iterTensorMap (g ∘ₗ f) n = iterTensorMap g n ∘ₗ iterTensorMap f n :=
  Coalgebra.retractionIterTensorMap_comp g f n

/-- `(n + 1)`-fold pure tensor `m ⊗ₜ m ⊗ₜ ... ⊗ₜ m` in `IterTensor R M n`. -/
noncomputable def iterPure {M : Type v} [AddCommGroup M] [Module R M] (m : M) :
    ∀ n : ℕ, IterTensor R M n
  | 0 => m
  | n + 1 => m ⊗ₜ[R] iterPure m n

@[simp] theorem iterPure_zero {M : Type v} [AddCommGroup M] [Module R M] (m : M) :
    iterPure (R := R) m 0 = m := (rfl)
@[simp] theorem iterPure_succ {M : Type v} [AddCommGroup M] [Module R M] (m : M) (n : ℕ) :
    iterPure (R := R) m (n + 1) = m ⊗ₜ[R] iterPure (R := R) m n := (rfl)
@[simp] theorem iterTensorMap_iterPure {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (m : M) :
    ∀ n : ℕ, iterTensorMap f n (iterPure (R := R) m n) = iterPure (R := R) (f m) n
  | 0 => by simp
  | n + 1 => by
      rw [iterTensorMap_succ, iterPure_succ]
      exact congrArg (f m ⊗ₜ[R] ·) (iterTensorMap_iterPure f m n)

/-- Transparent alias for `Coalgebra.retractionIterMap`. -/
noncomputable abbrev iterMap {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) (n : ℕ) : M →ₗ[R] IterTensor R M n :=
  Coalgebra.retractionIterMap d n

theorem iterMap_zero {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) : iterMap d 0 = LinearMap.id := Coalgebra.retractionIterMap_zero d
theorem iterMap_succ {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M ⊗[R] M) (n : ℕ) : iterMap d (n + 1) = (iterMap d n).lTensor M ∘ₗ d :=
  Coalgebra.retractionIterMap_succ d n
theorem iterMap_one {M : Type v} [AddCommGroup M] [Module R M] (d : M →ₗ[R] M ⊗[R] M) :
    iterMap d 1 = d := Coalgebra.retractionIterMap_one d

variable (R) in
/-- Transparent alias for `Coalgebra.retractionIterComul`. -/
noncomputable abbrev iterComul {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] (n : ℕ) :
    C →ₗ[R] IterTensor R C n := Coalgebra.retractionIterComul R n

variable (R) in
theorem iterComul_def {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] (n : ℕ) :
    iterComul R (C := C) n = iterMap (Coalgebra.comul (R := R) (A := C)) n :=
  Coalgebra.retractionIterComul_def n
theorem iterComul_zero {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] :
    iterComul R (C := C) 0 = LinearMap.id := Coalgebra.retractionIterComul_zero
theorem iterComul_succ {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] (n : ℕ) :
    iterComul R (C := C) (n + 1) = (iterComul R (C := C) n).lTensor C ∘ₗ Coalgebra.comul :=
  Coalgebra.retractionIterComul_succ n
theorem iterComul_one {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C] :
    iterComul R (C := C) 1 = Coalgebra.comul := Coalgebra.retractionIterComul_one

/-- Any coalgebra homomorphism intertwines `iterComul`. -/
theorem iterComul_map_coalgHom {C : Type v} {D : Type w} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [AddCommGroup D] [Module R D] [Coalgebra R D] (f : C →ₗc[R] D) (n : ℕ)
    (c : C) : iterComul R n (f c) = iterTensorMap f.toLinearMap n (iterComul R n c) :=
  Coalgebra.retractionIterComul_map_coalgHom f n c

/-- On a group-like element `g`, `iterComul R n g = iterPure g n`. -/
theorem iterComul_of_isGroupLikeElem {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
    {g : C} (hg : IsGroupLikeElem R g) : ∀ n : ℕ, iterComul R n g = iterPure (R := R) g n
  | 0 => by simp
  | n + 1 => by
      rw [iterComul_succ, LinearMap.comp_apply, hg.comul_eq_tmul_self, LinearMap.lTensor_tmul,
        iterComul_of_isGroupLikeElem hg n, iterPure_succ]

variable (R) in
/-- Iterated multiplication `iterMul R n : IterTensor R A n →ₗ[R] A` in an `R`-algebra `A`. -/
noncomputable def iterMul {A : Type w} [Ring A] [Algebra R A] :
    ∀ n : ℕ, IterTensor R A n →ₗ[R] A
  | 0 => LinearMap.id
  | n + 1 => LinearMap.mul' R A ∘ₗ (iterMul n).lTensor A

@[simp] theorem iterMul_zero {A : Type w} [Ring A] [Algebra R A] :
    iterMul R (A := A) 0 = LinearMap.id := (rfl)
@[simp] theorem iterMul_succ {A : Type w} [Ring A] [Algebra R A] (n : ℕ) :
    iterMul R (A := A) (n + 1) = LinearMap.mul' R A ∘ₗ (iterMul R (A := A) n).lTensor A := (rfl)

/-- Convolution power `f ^ (n + 1)` in `WithConv (C →ₗ[R] A)` factors as
`iterMul n ∘ iterTensorMap f n ∘ iterComul n`. -/
theorem convPow_succ_eq_iterMul {C : Type v} {A : Type w} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [Ring A] [Algebra R A] (f : C →ₗ[R] A) :
    ∀ n : ℕ, ((toConv f) ^ (n + 1)).ofConv =
      iterMul R (A := A) n ∘ₗ iterTensorMap f n ∘ₗ iterComul R (C := C) n
  | 0 => by ext c; simp
  | n + 1 => by
      rw [pow_succ']; ext c
      change (toConv f * (toConv f) ^ (n + 1)).ofConv c = _
      rw [LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply,
        convPow_succ_eq_iterMul f n]
      simp only [iterMul_succ, iterTensorMap_succ, iterComul_succ, LinearMap.comp_apply]
      have hmap : (iterMul R (A := A) n).lTensor A ∘ₗ TensorProduct.map f (iterTensorMap f n) ∘ₗ
            (iterComul R (C := C) n).lTensor C =
          TensorProduct.map f (iterMul R (A := A) n ∘ₗ iterTensorMap f n ∘ₗ
            iterComul R (C := C) n) := by apply TensorProduct.ext'; intro _ _; rfl
      exact congrArg (LinearMap.mul' R A) (LinearMap.congr_fun hmap (Coalgebra.comul c)).symm

/-- Canonical shuffle isomorphism
`(IterTensor R C n) ⊗[R] (IterTensor R D n) ≃ₗ[R] IterTensor R (C ⊗[R] D) n`. -/
noncomputable def iterTensorShuffle {C : Type v} {D : Type w} [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] :
    ∀ n : ℕ, IterTensor R C n ⊗[R] IterTensor R D n ≃ₗ[R] IterTensor R (C ⊗[R] D) n
  | 0 => LinearEquiv.refl R (C ⊗[R] D)
  | n + 1 =>
      (TensorProduct.tensorTensorTensorComm R C (IterTensor R C n) D (IterTensor R D n)).trans
        (TensorProduct.congr (LinearEquiv.refl R (C ⊗[R] D)) (iterTensorShuffle n))

@[simp] theorem iterTensorShuffle_zero {C : Type v} {D : Type w} [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] :
    iterTensorShuffle (R := R) (C := C) (D := D) 0 = LinearEquiv.refl R (C ⊗[R] D) := (rfl)

@[simp] theorem iterTensorShuffle_succ_tmul {C : Type v} {D : Type w} [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] (n : ℕ) (c : C) (cs : IterTensor R C n)
    (d : D) (ds : IterTensor R D n) :
    iterTensorShuffle (R := R) (n + 1) ((c ⊗ₜ[R] cs) ⊗ₜ[R] (d ⊗ₜ[R] ds)) =
      (c ⊗ₜ[R] d) ⊗ₜ[R] iterTensorShuffle (R := R) n (cs ⊗ₜ[R] ds) := (rfl)

/-- Iterated comultiplication on a tensor product `C ⊗[R] D` is given by shuffling
`iterComul R n c ⊗ₜ iterComul R n d`. -/
theorem iterComul_tensor_tmul {C : Type v} {D : Type w} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [AddCommGroup D] [Module R D] [Coalgebra R D] (c : C) (d : D) :
    ∀ n : ℕ, iterComul R (C := C ⊗[R] D) n (c ⊗ₜ[R] d) =
      iterTensorShuffle (R := R) n (iterComul R n c ⊗ₜ[R] iterComul R n d)
  | 0 => by simp; rfl
  | n + 1 => by
      simp only [iterComul_succ, LinearMap.comp_apply, TensorProduct.comul_tmul]
      let rC := Coalgebra.Repr.arbitrary R c; let rD := Coalgebra.Repr.arbitrary R d
      rw [← rC.eq, ← rD.eq]
      simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change (rC.left i ⊗ₜ[R] rD.left j) ⊗ₜ[R]
          iterComul R (C := C ⊗[R] D) n (rC.right i ⊗ₜ[R] rD.right j) =
        iterTensorShuffle (R := R) (n + 1)
          ((rC.left i ⊗ₜ[R] iterComul R n (rC.right i)) ⊗ₜ[R]
            (rD.left j ⊗ₜ[R] iterComul R n (rD.right j)))
      rw [iterComul_tensor_tmul (rC.right i) (rD.right j) n, iterTensorShuffle_succ_tmul]

/-- Monotonicity of vanishing of `iterTensorMap π n (iterComul R n c)` for any linear projection
`π = id - ι ∘ p` with `ι : F₀ →ₗc[R] C` a coalgebra homomorphism and `p ∘ ι = id`. -/
theorem iterTensorMap_iterComul_eq_zero_of_le {C : Type v} {F₀ : Type w}
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup F₀] [Module R F₀] [Coalgebra R F₀]
    (ι : F₀ →ₗc[R] C) (p : C →ₗ[R] F₀) (hp : p ∘ₗ ι.toLinearMap = LinearMap.id) :
    let π : C →ₗ[R] C := LinearMap.id - ι.toLinearMap ∘ₗ p
    ∀ {n m : ℕ}, n ≤ m → ∀ {c : C},
      iterTensorMap π n (iterComul R n c) = 0 →
      iterTensorMap π m (iterComul R m c) = 0 :=
  Coalgebra.retractionIterTensorMap_retractionIterComul_eq_zero_of_le ι p hp

end IterTensor

/-! ### 2. Coalgebra retractions, coideal splittings, and Proposition `\label{3}` -/

/-- Transparent alias for the shared `PaperLib` split coalgebra retraction
`Coalgebra.CoalgRetraction`. -/
abbrev CoalgebraRetraction := Coalgebra.CoalgRetraction

namespace CoalgebraRetraction

section Basic

variable {R : Type u} {C : Type v} {S : Type w} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup S] [Module R S] [Coalgebra R S]
variable (r : CoalgebraRetraction R C S)

theorem ext {r₁ r₂ : CoalgebraRetraction R C S} (hι : r₁.ι = r₂.ι) (hδ : r₁.δ = r₂.δ) :
    r₁ = r₂ := Coalgebra.CoalgRetraction.ext hι hδ
theorem idem_apply (c : C) : r.idem c = r.ι (r.δ c) := Coalgebra.CoalgRetraction.idem_apply r c
theorem idem_idem (c : C) : r.idem (r.idem c) = r.idem c := Coalgebra.CoalgRetraction.idem_idem r c
theorem coideal_def : r.coideal = LinearMap.ker (r.δ : C →ₗ[R] S) :=
  Coalgebra.CoalgRetraction.coideal_def r
theorem mem_coideal_iff {c : C} : c ∈ r.coideal ↔ r.δ c = 0 :=
  Coalgebra.CoalgRetraction.mem_coideal_iff r
theorem isCoideal_coideal : r.coideal.IsCoideal := Coalgebra.CoalgRetraction.isCoideal_coideal r
theorem coidealProjEnd_apply (c : C) : r.coidealProjEnd c = c - r.ι (r.δ c) :=
  Coalgebra.CoalgRetraction.coidealProjEnd_apply r c
theorem coe_coidealProj_apply (c : C) : (r.coidealProj c : C) = c - r.ι (r.δ c) :=
  Coalgebra.CoalgRetraction.coe_coidealProj_apply r c

theorem ker_coidealProj : LinearMap.ker r.coidealProj = LinearMap.range r.ι.toLinearMap := by
  ext c
  simp only [LinearMap.mem_ker, Subtype.ext_iff, Coalgebra.CoalgRetraction.coe_coidealProj_apply,
    ZeroMemClass.coe_zero, sub_eq_zero, LinearMap.mem_range, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass]
  exact ⟨fun h ↦ ⟨r.δ c, h.symm⟩, fun ⟨s, hs⟩ ↦ by subst hs; simp⟩

/-- Canonical `R`-module splitting `C ≃ₗ[R] S × r.coideal` sending `c` to `(δ c, π c)`. -/
def splitEquiv : C ≃ₗ[R] S × r.coideal where
  toFun c := (r.δ c, r.coidealProj c)
  map_add' x y := Prod.ext (map_add r.δ x y) (map_add r.coidealProj x y)
  map_smul' a x := Prod.ext (map_smul r.δ a x) (map_smul r.coidealProj a x)
  invFun p := r.ι p.1 + (p.2 : C)
  left_inv c := by simp
  right_inv := fun ⟨s, ⟨x, hx⟩⟩ ↦ by
    have hx0 : r.δ x = 0 := r.mem_coideal_iff.mp hx
    ext <;> simp [hx0]

@[simp] theorem splitEquiv_apply (c : C) : r.splitEquiv c = (r.δ c, r.coidealProj c) := (rfl)
@[simp] theorem splitEquiv_symm_apply (p : S × r.coideal) :
    r.splitEquiv.symm p = r.ι p.1 + (p.2 : C) := (rfl)
theorem iterTensorMap_coidealProj_comp_subtype (n : ℕ) :
    iterTensorMap r.coidealProj n ∘ₗ iterTensorMap r.coideal.subtype n = LinearMap.id := by
  rw [← iterTensorMap_comp, r.coidealProj_comp_subtype, iterTensorMap_id]
theorem iterTensorMap_subtype_injective (n : ℕ) :
    Function.Injective (iterTensorMap r.coideal.subtype n) :=
  Function.LeftInverse.injective (LinearMap.congr_fun (r.iterTensorMap_coidealProj_comp_subtype n))

/-! #### Induced `(S, S)`-bicomodule structure on `C` and `r.coideal` -/

theorem leftCoact_def : r.leftCoact = r.δ.toLinearMap.rTensor C ∘ₗ Coalgebra.comul :=
  Coalgebra.CoalgRetraction.leftCoact_def r
theorem rightCoact_def : r.rightCoact = r.δ.toLinearMap.lTensor C ∘ₗ Coalgebra.comul :=
  Coalgebra.CoalgRetraction.rightCoact_def r

/-- `C` is a left `S`-comodule via `r.leftCoact`. -/
@[instance_reducible] noncomputable def leftComodule : Coalgebra.LeftComodule R S C where
  lcoact := r.leftCoact
  lcoassoc := by
    ext c
    have h2 := congrArg (TensorProduct.map r.δ.toLinearMap
      (TensorProduct.map r.δ.toLinearMap LinearMap.id)) (Coalgebra.coassoc_apply (R := R) c)
    have hL : TensorProduct.map r.δ.toLinearMap (TensorProduct.map r.δ.toLinearMap LinearMap.id) ∘ₗ
          (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := C)).rTensor C =
        (TensorProduct.assoc R S S C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := S)).rTensor C ∘ₗ r.δ.toLinearMap.rTensor C := by
      apply TensorProduct.ext'; intro x y; let rx := Coalgebra.Repr.arbitrary R x
      change TensorProduct.map r.δ.toLinearMap (TensorProduct.map r.δ.toLinearMap LinearMap.id)
          (TensorProduct.assoc R C C C (Coalgebra.comul x ⊗ₜ[R] y)) =
        TensorProduct.assoc R S S C (Coalgebra.comul (r.δ x) ⊗ₜ[R] y)
      have hδ : Coalgebra.comul (R := R) (r.δ x) =
          TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap (Coalgebra.comul x) :=
        (LinearMap.congr_fun r.δ.map_comp_comul x).symm
      rw [hδ, ← rx.eq]
      simp [TensorProduct.sum_tmul, map_sum]
    have hR : TensorProduct.map r.δ.toLinearMap (TensorProduct.map r.δ.toLinearMap LinearMap.id) ∘ₗ
          (Coalgebra.comul (R := R) (A := C)).lTensor C =
        (r.δ.toLinearMap.rTensor C ∘ₗ Coalgebra.comul).lTensor S ∘ₗ r.δ.toLinearMap.rTensor C := by
      apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul]
      congr 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [leftCoact_def]
    exact (LinearMap.congr_fun hL (Coalgebra.comul c)).symm.trans
      (h2.trans (LinearMap.congr_fun hR (Coalgebra.comul c)))
  lcounit := by
    ext c
    rw [LinearMap.comp_apply, leftCoact_def, LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, r.δ.counit_comp, Coalgebra.rTensor_counit_comul]
    rfl

/-- `C` is a right `S`-comodule via `r.rightCoact`. -/
@[instance_reducible] noncomputable def rightComodule : TauCeti.Comodule R S C where
  coact := r.rightCoact
  coassoc := by
    ext c
    have h2 := congrArg (TensorProduct.map LinearMap.id
      (TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap)) (Coalgebra.coassoc_apply (R := R) c)
    have hL : TensorProduct.map LinearMap.id (TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap) ∘ₗ
          (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := C)).rTensor C =
        (TensorProduct.assoc R C S S).toLinearMap ∘ₗ
          (r.δ.toLinearMap.lTensor C ∘ₗ Coalgebra.comul).rTensor S ∘ₗ
          r.δ.toLinearMap.lTensor C := by
      apply TensorProduct.ext'; intro x y; let rx := Coalgebra.Repr.arbitrary R x
      change TensorProduct.map LinearMap.id (TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap)
          (TensorProduct.assoc R C C C (Coalgebra.comul x ⊗ₜ[R] y)) =
        TensorProduct.assoc R C S S ((r.δ.toLinearMap.lTensor C (Coalgebra.comul x)) ⊗ₜ[R] r.δ y)
      rw [← rx.eq]; simp [TensorProduct.sum_tmul, map_sum]
    have hR : TensorProduct.map LinearMap.id (TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap) ∘ₗ
          (Coalgebra.comul (R := R) (A := C)).lTensor C =
        (Coalgebra.comul (R := R) (A := S)).lTensor C ∘ₗ r.δ.toLinearMap.lTensor C := by
      apply TensorProduct.ext'; intro x y
      exact congrArg (x ⊗ₜ[R] ·) (LinearMap.congr_fun r.δ.map_comp_comul y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [rightCoact_def]
    exact (LinearMap.congr_fun hL (Coalgebra.comul c)).symm.trans
      (h2.trans (LinearMap.congr_fun hR (Coalgebra.comul c)))
  lTensor_counit_comp_coact := by
    ext c
    rw [LinearMap.comp_apply, rightCoact_def, LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, r.δ.counit_comp, Coalgebra.lTensor_counit_comul]
    rfl

/-- Bundled `Coalgebra.Bicomodule R S S C` instance induced by `r`. -/
theorem isBicomodule :
    let _ := r.leftComodule; let _ := r.rightComodule; Coalgebra.Bicomodule R S S C := by
  let _ := r.leftComodule; let _ := r.rightComodule; exact ⟨r.bicomodule_compat⟩

/-- `r.coideal` is stable under `r.leftCoact` (Proposition, Section 2.2, part 1). -/
theorem leftCoact_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    r.leftCoact x = r.coideal.subtype.lTensor S (r.coidealProj.lTensor S (r.leftCoact x)) := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, r.subtype_comp_coidealProj,
    Coalgebra.CoalgRetraction.coidealProjEnd_def, LinearMap.lTensor_sub, LinearMap.lTensor_id,
    LinearMap.sub_apply, LinearMap.id_apply]
  have hcomp : r.idem.toLinearMap.lTensor S ∘ₗ r.δ.toLinearMap.rTensor C =
      r.ι.toLinearMap.lTensor S ∘ₗ TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap := by
    apply TensorProduct.ext'; intro a b; simp [TensorProduct.map_tmul]
  have h0 : r.idem.toLinearMap.lTensor S (r.leftCoact x) = 0 := by
    rw [leftCoact_def, LinearMap.comp_apply, ← LinearMap.comp_apply, hcomp, LinearMap.comp_apply,
      r.map_δ_δ_comul_of_mem_coideal hx, map_zero]
  rw [h0, sub_zero]

/-- `r.coideal` is stable under `r.rightCoact` (Proposition, Section 2.2, part 1). -/
theorem rightCoact_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    r.rightCoact x = r.coideal.subtype.rTensor S (r.coidealProj.rTensor S (r.rightCoact x)) := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, r.subtype_comp_coidealProj,
    Coalgebra.CoalgRetraction.coidealProjEnd_def, LinearMap.rTensor_sub, LinearMap.rTensor_id,
    LinearMap.sub_apply, LinearMap.id_apply]
  have hcomp : r.idem.toLinearMap.rTensor S ∘ₗ r.δ.toLinearMap.lTensor C =
      r.ι.toLinearMap.rTensor S ∘ₗ TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap := by
    apply TensorProduct.ext'; intro a b; simp [TensorProduct.map_tmul]
  have h0 : r.idem.toLinearMap.rTensor S (r.rightCoact x) = 0 := by
    rw [rightCoact_def, LinearMap.comp_apply, ← LinearMap.comp_apply, hcomp, LinearMap.comp_apply,
      r.map_δ_δ_comul_of_mem_coideal hx, map_zero]
  rw [h0, sub_zero]

/-- Left `S`-comodule structure on `r.coideal` making it a left `S`-subcomodule of `C`. -/
@[instance_reducible] noncomputable def coidealLeftComodule :
    Coalgebra.LeftComodule R S r.coideal where
  lcoact := r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype
  lcoassoc := by
    have hinj : Function.Injective ((r.coideal.subtype.lTensor S).lTensor S) :=
      Function.LeftInverse.injective (g := (r.coidealProj.lTensor S).lTensor S) fun t ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
          r.coidealProj_comp_subtype, LinearMap.lTensor_id, LinearMap.lTensor_id,
          LinearMap.id_apply]
    ext ⟨x, hx⟩; apply hinj
    have hL : ((r.coideal.subtype.lTensor S).lTensor S)
        ((TensorProduct.assoc R S S r.coideal)
          (Coalgebra.comul.rTensor r.coideal (r.coidealProj.lTensor S (r.leftCoact x)))) =
        TensorProduct.assoc R S S C (Coalgebra.comul.rTensor C (r.leftCoact x)) := by
      have hcomm : (r.coideal.subtype.lTensor S).lTensor S ∘ₗ
            (TensorProduct.assoc R S S r.coideal).toLinearMap ∘ₗ
            (Coalgebra.comul (R := R) (A := S)).rTensor r.coideal =
          (TensorProduct.assoc R S S C).toLinearMap ∘ₗ
            (Coalgebra.comul (R := R) (A := S)).rTensor C ∘ₗ r.coideal.subtype.lTensor S := by
        apply TensorProduct.ext'; intro s y; let rs := Coalgebra.Repr.arbitrary R s
        change ((r.coideal.subtype.lTensor S).lTensor S)
            (TensorProduct.assoc R S S r.coideal (Coalgebra.comul s ⊗ₜ[R] y)) =
          TensorProduct.assoc R S S C (Coalgebra.comul s ⊗ₜ[R] (y : C))
        rw [← rs.eq]; simp [TensorProduct.sum_tmul, map_sum]
      have h' := LinearMap.congr_fun hcomm (r.coidealProj.lTensor S (r.leftCoact x))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h'
      rw [h', ← r.leftCoact_mem_coideal hx]
    have hR : ((r.coideal.subtype.lTensor S).lTensor S)
        ((r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype).lTensor S
          (r.coidealProj.lTensor S (r.leftCoact x))) = r.leftCoact.lTensor S (r.leftCoact x) := by
      have hstep : r.coideal.subtype.lTensor S ∘ₗ
            (r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype) =
          r.leftCoact ∘ₗ r.coideal.subtype := by
        ext ⟨y, hy⟩; exact (r.leftCoact_mem_coideal hy).symm
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hstep, LinearMap.lTensor_comp,
        LinearMap.comp_apply, ← r.leftCoact_mem_coideal hx]
    exact hL.trans ((LinearMap.congr_fun r.leftComodule.lcoassoc x).trans hR.symm)
  lcounit := by
    have hinj : Function.Injective (r.coideal.subtype.lTensor R) :=
      Function.LeftInverse.injective (g := r.coidealProj.lTensor R) fun t ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, r.coidealProj_comp_subtype,
          LinearMap.lTensor_id, LinearMap.id_apply]
    ext ⟨x, hx⟩; apply hinj
    have hcomm : r.coideal.subtype.lTensor R ∘ₗ
          (Coalgebra.counit (R := R) (A := S)).rTensor r.coideal =
        (Coalgebra.counit (R := R) (A := S)).rTensor C ∘ₗ r.coideal.subtype.lTensor S := by
      apply TensorProduct.ext'; intro _ _; simp
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [← LinearMap.comp_apply (f := r.coideal.subtype.lTensor R), hcomm, LinearMap.comp_apply,
      ← r.leftCoact_mem_coideal hx]
    exact LinearMap.congr_fun r.leftComodule.lcounit x

/-- Right `S`-comodule structure on `r.coideal` making it a right `S`-subcomodule of `C`. -/
@[instance_reducible] noncomputable def coidealRightComodule :
    TauCeti.Comodule R S r.coideal where
  coact := r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype
  coassoc := by
    have hinj : Function.Injective (r.coideal.subtype.rTensor (S ⊗[R] S)) :=
      Function.LeftInverse.injective (g := r.coidealProj.rTensor (S ⊗[R] S)) fun t ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, r.coidealProj_comp_subtype,
          LinearMap.rTensor_id, LinearMap.id_apply]
    ext ⟨x, hx⟩; apply hinj
    have hL : r.coideal.subtype.rTensor (S ⊗[R] S)
        ((TensorProduct.assoc R r.coideal S S)
          ((r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype).rTensor S
            (r.coidealProj.rTensor S (r.rightCoact x)))) =
        TensorProduct.assoc R C S S (r.rightCoact.rTensor S (r.rightCoact x)) := by
      have hstep : r.coideal.subtype.rTensor S ∘ₗ
            (r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype) =
          r.rightCoact ∘ₗ r.coideal.subtype := by
        ext ⟨y, hy⟩; exact (r.rightCoact_mem_coideal hy).symm
      have hlin : r.coideal.subtype.rTensor (S ⊗[R] S) ∘ₗ
            (TensorProduct.assoc R r.coideal S S).toLinearMap =
          (TensorProduct.assoc R C S S).toLinearMap ∘ₗ (r.coideal.subtype.rTensor S).rTensor S := by
        apply TensorProduct.ext'; intro p s₂
        induction p using TensorProduct.inductionOn with
        | tmul y s₁ => simp
        | add a b ha hb => simp [TensorProduct.add_tmul, map_add, ha, hb]
      have hcomm := LinearMap.congr_fun hlin
        ((r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype).rTensor S
          (r.coidealProj.rTensor S (r.rightCoact x)))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomm
      rw [hcomm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hstep, LinearMap.rTensor_comp,
        LinearMap.comp_apply, ← r.rightCoact_mem_coideal hx]
    have hR : r.coideal.subtype.rTensor (S ⊗[R] S)
        (Coalgebra.comul.lTensor r.coideal (r.coidealProj.rTensor S (r.rightCoact x))) =
        Coalgebra.comul.lTensor C (r.rightCoact x) := by
      have hcomm : r.coideal.subtype.rTensor (S ⊗[R] S) ∘ₗ
            (Coalgebra.comul (R := R) (A := S)).lTensor r.coideal =
          (Coalgebra.comul (R := R) (A := S)).lTensor C ∘ₗ r.coideal.subtype.rTensor S := by
        apply TensorProduct.ext'; intro _ _; simp
      rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, ← r.rightCoact_mem_coideal hx]
    exact hL.trans ((LinearMap.congr_fun r.rightComodule.coassoc x).trans hR.symm)
  lTensor_counit_comp_coact := by
    have hinj : Function.Injective (r.coideal.subtype.rTensor R) :=
      Function.LeftInverse.injective (g := r.coidealProj.rTensor R) fun t ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, r.coidealProj_comp_subtype,
          LinearMap.rTensor_id, LinearMap.id_apply]
    ext ⟨x, hx⟩; apply hinj
    have hcomm : r.coideal.subtype.rTensor R ∘ₗ
          (Coalgebra.counit (R := R) (A := S)).lTensor r.coideal =
        (Coalgebra.counit (R := R) (A := S)).lTensor C ∘ₗ r.coideal.subtype.rTensor S := by
      apply TensorProduct.ext'; intro _ _; simp
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    rw [← LinearMap.comp_apply (f := r.coideal.subtype.rTensor R), hcomm, LinearMap.comp_apply,
      ← r.rightCoact_mem_coideal hx]
    exact LinearMap.congr_fun r.rightComodule.lTensor_counit_comp_coact x

/-- `r.coideal` is an `(S, S)`-subbicomodule of `C` (Proposition, Section 2.2, part 1). -/
theorem isBicomodule_coideal :
    let _ := r.coidealLeftComodule
    let _ := r.coidealRightComodule
    Coalgebra.Bicomodule R S S r.coideal := by
  let _ := r.coidealLeftComodule; let _ := r.coidealRightComodule; refine ⟨?_⟩
  have hinj : Function.Injective ((r.coideal.subtype.rTensor S).lTensor S) :=
    Function.LeftInverse.injective (g := (r.coidealProj.rTensor S).lTensor S) fun t ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.rTensor_comp,
        r.coidealProj_comp_subtype, LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.id_apply]
  ext ⟨x, hx⟩; apply hinj
  have hL : (r.coideal.subtype.rTensor S).lTensor S
      (TensorProduct.assoc R S r.coideal S
        ((r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype).rTensor S
          (r.coidealProj.rTensor S (r.rightCoact x)))) =
      TensorProduct.assoc R S C S (r.leftCoact.rTensor S (r.rightCoact x)) := by
    have hstep : r.coideal.subtype.lTensor S ∘ₗ
          (r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype) =
        r.leftCoact ∘ₗ r.coideal.subtype := by ext ⟨y, hy⟩; exact (r.leftCoact_mem_coideal hy).symm
    have hlin : (r.coideal.subtype.rTensor S).lTensor S ∘ₗ
          (TensorProduct.assoc R S r.coideal S).toLinearMap =
        (TensorProduct.assoc R S C S).toLinearMap ∘ₗ (r.coideal.subtype.lTensor S).rTensor S := by
      apply TensorProduct.ext'; intro p s₂
      induction p using TensorProduct.inductionOn with
      | tmul s₁ y => simp
      | add a b ha hb => simp [TensorProduct.add_tmul, map_add, ha, hb]
    have hcomm := LinearMap.congr_fun hlin
      ((r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype).rTensor S
        (r.coidealProj.rTensor S (r.rightCoact x)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcomm
    rw [hcomm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hstep, LinearMap.rTensor_comp,
      LinearMap.comp_apply, ← r.rightCoact_mem_coideal hx]
  have hR : (r.coideal.subtype.rTensor S).lTensor S
      ((r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype).lTensor S
        (r.coidealProj.lTensor S (r.leftCoact x))) = r.rightCoact.lTensor S (r.leftCoact x) := by
    have hstep : r.coideal.subtype.rTensor S ∘ₗ
          (r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype) =
        r.rightCoact ∘ₗ r.coideal.subtype := by
      ext ⟨y, hy⟩; exact (r.rightCoact_mem_coideal hy).symm
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hstep, LinearMap.lTensor_comp,
      LinearMap.comp_apply, ← r.leftCoact_mem_coideal hx]
  have hlcoact : Coalgebra.LeftComodule.lcoact (R := R) (C := S) (M := r.coideal) =
      r.coidealProj.lTensor S ∘ₗ r.leftCoact ∘ₗ r.coideal.subtype := rfl
  have hrcoact : TauCeti.Comodule.coact (R := R) (C := S) (M := r.coideal) =
      r.coidealProj.rTensor S ∘ₗ r.rightCoact ∘ₗ r.coideal.subtype := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hlcoact, hrcoact,
    Submodule.coe_subtype]
  exact hL.trans ((LinearMap.congr_fun r.bicomodule_compat x).trans hR.symm)

/-! #### Reduced comultiplication, iterated reduced comultiplication, and Proposition `\label{3}` -/

/-- Left idempotent-projected comultiplication `ω_l^idem = (idem ⊗ id) ∘ Δ : C →ₗ[R] C ⊗[R] C`. -/
noncomputable def omegaLIdem : C →ₗ[R] C ⊗[R] C := r.idem.toLinearMap.rTensor C ∘ₗ Coalgebra.comul
/-- Right idempotent-projected comultiplication `ω_r^idem = (id ⊗ idem) ∘ Δ : C →ₗ[R] C ⊗[R] C`. -/
noncomputable def omegaRIdem : C →ₗ[R] C ⊗[R] C := r.idem.toLinearMap.lTensor C ∘ₗ Coalgebra.comul

theorem reducedComul_apply (c : C) :
    r.reducedComul c = Coalgebra.comul c - r.idem.toLinearMap.lTensor C (Coalgebra.comul c) -
      r.idem.toLinearMap.rTensor C (Coalgebra.comul c) :=
  Coalgebra.CoalgRetraction.reducedComul_apply r c

/-- `r.reducedComul` maps `r.coideal` into the image of `I ⊗ I → C ⊗ C`
(Proposition, Section 2.2, part 1). -/
theorem reducedComul_mem_coideal_tensor {x : C} (hx : x ∈ r.coideal) :
    r.reducedComul x ∈
      LinearMap.range (TensorProduct.map r.coideal.subtype r.coideal.subtype) :=
  Coalgebra.CoalgRetraction.reducedComul_mem_coideal_tensor r hx

theorem reducedComul_ι (s : S) :
    r.reducedComul (r.ι s) =
      -TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap (Coalgebra.comul s) := by
  have hι : Coalgebra.comul (R := R) (r.ι s) =
      TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap (Coalgebra.comul s) :=
    (LinearMap.congr_fun r.ι.map_comp_comul s).symm
  rw [reducedComul_apply, hι]
  have hL : r.idem.toLinearMap.lTensor C ∘ₗ TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap =
      TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap := by
    apply TensorProduct.ext'; intro _ _; simp
  have hR : r.idem.toLinearMap.rTensor C ∘ₗ TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap =
      TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap := by
    apply TensorProduct.ext'; intro _ _; simp
  rw [← LinearMap.comp_apply (f := r.idem.toLinearMap.lTensor C), hL,
    ← LinearMap.comp_apply (f := r.idem.toLinearMap.rTensor C), hR, sub_self, zero_sub]

theorem map_coidealProj_comp_reducedComul :
    TensorProduct.map r.coidealProj r.coidealProj ∘ₗ r.reducedComul =
      TensorProduct.map r.coidealProj r.coidealProj ∘ₗ Coalgebra.comul := by
  ext c; rw [LinearMap.comp_apply, LinearMap.comp_apply, reducedComul_apply, map_sub, map_sub]
  have h1 : TensorProduct.map r.coidealProj r.coidealProj ∘ₗ r.idem.toLinearMap.lTensor C = 0 := by
    apply TensorProduct.ext'; intro _ _; simp
  have h2 : TensorProduct.map r.coidealProj r.coidealProj ∘ₗ r.idem.toLinearMap.rTensor C = 0 := by
    apply TensorProduct.ext'; intro _ _; simp
  rw [← LinearMap.comp_apply (g := r.idem.toLinearMap.lTensor C), h1,
    ← LinearMap.comp_apply (g := r.idem.toLinearMap.rTensor C), h2, LinearMap.zero_apply, sub_zero,
    sub_zero]

theorem iterReducedComul_def (n : ℕ) : r.iterReducedComul n = iterMap r.reducedComul n :=
  Coalgebra.CoalgRetraction.iterReducedComul_def r n
theorem iterReducedComul_succ (n : ℕ) :
    r.iterReducedComul (n + 1) = (r.iterReducedComul n).lTensor C ∘ₗ r.reducedComul :=
  Coalgebra.CoalgRetraction.iterReducedComul_succ r n
theorem iterReducedComul_one : r.iterReducedComul 1 = r.reducedComul :=
  Coalgebra.CoalgRetraction.iterReducedComul_one r

/-- **Proposition `\label{3}`** (`main.tex` L560–L565): for every `c : C` and every `n : ℕ`,
`π^{\otimes (n+1)} (Δ̄^{(n)} c) = π^{\otimes (n+1)} (Δ^{(n)} c)` where `π = r.coidealProj`. -/
theorem tensorPowMap_coidealProj_iterReducedComul (n : ℕ) (c : C) :
    iterTensorMap r.coidealProj n (r.iterReducedComul n c) =
      iterTensorMap r.coidealProj n (iterComul R n c) :=
  Coalgebra.CoalgRetraction.tensorPowMap_coidealProj_iterReducedComul r n c

theorem iterTensorMap_coidealProj_iterComul_eq_zero_of_le {n m : ℕ} (hnm : n ≤ m) {c : C}
    (hc : iterTensorMap r.coidealProj n (iterComul R n c) = 0) :
    iterTensorMap r.coidealProj m (iterComul R m c) = 0 := by
  have hp : r.δ.toLinearMap ∘ₗ r.ι.toLinearMap = LinearMap.id := by ext s; exact r.δ_ι s
  have hcomp : (r.ι.comp r.δ).toLinearMap = r.ι.toLinearMap ∘ₗ r.δ.toLinearMap := by ext x; rfl
  have hend : iterTensorMap (LinearMap.id - r.ι.toLinearMap ∘ₗ r.δ.toLinearMap) n
      (iterComul R n c) = 0 := by
    have h0 : iterTensorMap r.coidealProjEnd n (iterComul R n c) = 0 := by
      rw [← r.subtype_comp_coidealProj, iterTensorMap_comp, LinearMap.comp_apply, hc, map_zero]
    rwa [Coalgebra.CoalgRetraction.coidealProjEnd_def, Coalgebra.CoalgRetraction.idem_def,
      hcomp] at h0
  apply r.iterTensorMap_subtype_injective m
  rw [map_zero, ← LinearMap.comp_apply, ← iterTensorMap_comp, r.subtype_comp_coidealProj]
  have hres := iterTensorMap_iterComul_eq_zero_of_le r.ι r.δ.toLinearMap hp hnm hend
  rwa [Coalgebra.CoalgRetraction.coidealProjEnd_def, Coalgebra.CoalgRetraction.idem_def, hcomp]

theorem isConilpotent_def :
    r.IsConilpotent ↔ ∀ x ∈ r.coideal, ∃ n : ℕ, r.iterReducedComul n x = 0 :=
  Coalgebra.CoalgRetraction.isConilpotent_def r

theorem isConilpotent_iff_forall_iterComul :
    r.IsConilpotent ↔ ∀ c : C, ∃ n : ℕ, iterTensorMap r.coidealProj n (iterComul R n c) = 0 :=
  Coalgebra.CoalgRetraction.isConilpotent_iff_forall_iterComul r

/-! ### 3. Transport along target equivalences -/

section MapTarget

variable {S' : Type z} [AddCommGroup S'] [Module R S'] [Coalgebra R S']

/-- Transport a coalgebra retraction along a coalgebra equivalence `e : S ≃ₗc[R] S'`. -/
def mapTarget (e : S ≃ₗc[R] S') : CoalgebraRetraction R C S' where
  ι := r.ι.comp e.symm.toCoalgHom
  δ := e.toCoalgHom.comp r.δ
  retract := by ext s'; simp [CoalgHom.comp_apply]

@[simp] theorem mapTarget_ι (e : S ≃ₗc[R] S') :
    (r.mapTarget e).ι = r.ι.comp e.symm.toCoalgHom := (rfl)
@[simp] theorem mapTarget_δ (e : S ≃ₗc[R] S') :
    (r.mapTarget e).δ = e.toCoalgHom.comp r.δ := (rfl)
@[simp] theorem mapTarget_idem (e : S ≃ₗc[R] S') : (r.mapTarget e).idem = r.idem := by
  ext c; simp [mapTarget]
@[simp] theorem mapTarget_coideal (e : S ≃ₗc[R] S') : (r.mapTarget e).coideal = r.coideal := by
  ext c; simp [mapTarget, CoalgHom.comp_apply]
@[simp] theorem mapTarget_reducedComul (e : S ≃ₗc[R] S') :
    (r.mapTarget e).reducedComul = r.reducedComul := by
  simp [Coalgebra.CoalgRetraction.reducedComul_def, mapTarget_idem]
@[simp] theorem mapTarget_iterReducedComul (e : S ≃ₗc[R] S') (n : ℕ) :
    (r.mapTarget e).iterReducedComul n = r.iterReducedComul n := by
  simp [Coalgebra.CoalgRetraction.iterReducedComul_def, mapTarget_reducedComul]
theorem mapTarget_isConilpotent_iff (e : S ≃ₗc[R] S') :
    (r.mapTarget e).IsConilpotent ↔ r.IsConilpotent := by
  simp [Coalgebra.CoalgRetraction.isConilpotent_def, mapTarget_coideal, mapTarget_iterReducedComul]

end MapTarget

/-! ### 4. Mask projections, three retraction identities, and tensor-product conilpotency -/

private noncomputable def slotOp (b : Bool) : C →ₗ[R] C :=
  if b then r.coidealProjEnd else r.idem.toLinearMap

private lemma slotOp_false : r.slotOp false = r.idem.toLinearMap := rfl
private lemma slotOp_true : r.slotOp true = r.coidealProjEnd := rfl
private lemma slotOp_false_add_true : r.slotOp false + r.slotOp true = LinearMap.id := by
  ext c; simp [slotOp]

private noncomputable def maskProj :
    ∀ (n : ℕ), (Fin (n + 1) → Bool) → IterTensor R C n →ₗ[R] IterTensor R C n
  | 0, m => r.slotOp (m 0)
  | n + 1, m => TensorProduct.map (r.slotOp (m 0)) (maskProj n (m ∘ Fin.succ))

private lemma sum_maskProj : ∀ (n : ℕ), ∑ m : Fin (n + 1) → Bool, r.maskProj n m = LinearMap.id
  | 0 => by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
        (fun m : Fin 1 → Bool ↦ r.maskProj 0 m) (fun b : Bool ↦ r.slotOp b) (fun _ ↦ rfl),
        Fintype.sum_bool, add_comm]
      exact r.slotOp_false_add_true
  | n + 1 => by
      let e : (Bool × (Fin (n + 1) → Bool)) ≃ (Fin (n + 2) → Bool) :=
        { toFun := fun p ↦ Fin.cases p.1 p.2
          invFun := fun m ↦ (m 0, m ∘ Fin.succ)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
          right_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
      rw [← Fintype.sum_equiv e (fun p ↦ r.maskProj (n + 1) (e p))
        (fun m ↦ r.maskProj (n + 1) m) (fun _ ↦ rfl), Fintype.sum_prod_type]
      have hterm : ∀ b : Bool, ∑ t : Fin (n + 1) → Bool, r.maskProj (n + 1) (e (b, t)) =
          TensorProduct.map (r.slotOp b) LinearMap.id := fun b ↦ by
        have hsum : ∀ s : Finset (Fin (n + 1) → Bool),
            ∑ t ∈ s, TensorProduct.map (r.slotOp b) (r.maskProj n t) =
              TensorProduct.map (r.slotOp b) (∑ t ∈ s, r.maskProj n t) := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, TensorProduct.map_add_right]
        change ∑ t : Fin (n + 1) → Bool, TensorProduct.map (r.slotOp b) (r.maskProj n t) = _
        rw [hsum, sum_maskProj n]
      simp_rw [hterm]
      rw [Fintype.sum_bool, ← TensorProduct.map_add_left, add_comm (r.slotOp true),
        r.slotOp_false_add_true, TensorProduct.map_id]

private lemma map_idem_proj_comp_comul :
    TensorProduct.map r.idem.toLinearMap r.coidealProjEnd ∘ₗ Coalgebra.comul =
      r.omegaLIdem ∘ₗ r.coidealProjEnd := by
  ext c
  have h1 : TensorProduct.map r.idem.toLinearMap r.coidealProjEnd =
      r.idem.toLinearMap.rTensor C - TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
    apply TensorProduct.ext'; intro _ _; simp [TensorProduct.tmul_sub]
  have hid : TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap (Coalgebra.comul c) =
      Coalgebra.comul (r.idem c) := LinearMap.congr_fun r.idem.map_comp_comul c
  have h2 : r.omegaLIdem (r.idem c) = Coalgebra.comul (r.idem c) := by
    rw [omegaLIdem, LinearMap.comp_apply, ← hid, ← LinearMap.comp_apply]
    have hsub : r.idem.toLinearMap.rTensor C ∘ₗ
          TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap =
        TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
      apply TensorProduct.ext'; intro _ _; simp
    exact LinearMap.congr_fun hsub (Coalgebra.comul c)
  rw [LinearMap.comp_apply, h1, LinearMap.sub_apply, hid, LinearMap.comp_apply,
    Coalgebra.CoalgRetraction.coidealProjEnd_apply, ← Coalgebra.CoalgRetraction.idem_apply,
    map_sub, h2]; rfl

private lemma map_proj_idem_comp_comul :
    TensorProduct.map r.coidealProjEnd r.idem.toLinearMap ∘ₗ Coalgebra.comul =
      r.omegaRIdem ∘ₗ r.coidealProjEnd := by
  ext c
  have h1 : TensorProduct.map r.coidealProjEnd r.idem.toLinearMap =
      r.idem.toLinearMap.lTensor C - TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
    apply TensorProduct.ext'; intro _ _; simp [TensorProduct.sub_tmul]
  have hid : TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap (Coalgebra.comul c) =
      Coalgebra.comul (r.idem c) := LinearMap.congr_fun r.idem.map_comp_comul c
  have h2 : r.omegaRIdem (r.idem c) = Coalgebra.comul (r.idem c) := by
    rw [omegaRIdem, LinearMap.comp_apply, ← hid, ← LinearMap.comp_apply]
    have hsub : r.idem.toLinearMap.lTensor C ∘ₗ
          TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap =
        TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
      apply TensorProduct.ext'; intro _ _; simp
    exact LinearMap.congr_fun hsub (Coalgebra.comul c)
  rw [LinearMap.comp_apply, h1, LinearMap.sub_apply, hid, LinearMap.comp_apply,
    Coalgebra.CoalgRetraction.coidealProjEnd_apply, ← Coalgebra.CoalgRetraction.idem_apply,
    map_sub, h2]; rfl

private lemma maskProj_allFalse_comp_iterComul :
    ∀ n : ℕ, r.maskProj n (fun _ ↦ false) ∘ₗ iterComul R n = iterComul R n ∘ₗ r.idem.toLinearMap
  | 0 => by ext c; simp [maskProj, slotOp]
  | n + 1 => by
      ext c; rw [iterComul_succ, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      have hcomp : r.maskProj (n + 1) (fun _ ↦ false) ∘ₗ (iterComul R (C := C) n).lTensor C =
          (iterComul R (C := C) n).lTensor C ∘ₗ
            TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
        apply TensorProduct.ext'; intro a b
        exact congrArg (r.idem a ⊗ₜ[R] ·)
          (LinearMap.congr_fun (maskProj_allFalse_comp_iterComul n) b)
      have hid : TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap (Coalgebra.comul c) =
          Coalgebra.comul (r.idem c) := LinearMap.congr_fun r.idem.map_comp_comul c
      rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, hid]; rfl

private lemma exists_map_idem_G_comp_comul (d : ℕ) :
    ∃ K : IterTensor R C d →ₗ[R] C ⊗[R] IterTensor R C d,
      TensorProduct.map r.idem.toLinearMap (iterTensorMap r.coidealProjEnd d ∘ₗ iterComul R d) ∘ₗ
          Coalgebra.comul =
        K ∘ₗ (iterTensorMap r.coidealProjEnd d ∘ₗ iterComul R d) := by
  cases d with
  | zero => refine ⟨r.omegaLIdem, ?_⟩; simpa using r.map_idem_proj_comp_comul
  | succ d =>
      let Gd : C →ₗ[R] IterTensor R C d := iterTensorMap r.coidealProjEnd d ∘ₗ iterComul R d
      refine ⟨(TensorProduct.assoc R C C (IterTensor R C d)).toLinearMap ∘ₗ
          r.omegaLIdem.rTensor (IterTensor R C d), ?_⟩
      ext c
      have hsub : iterTensorMap r.coidealProjEnd (d + 1) ∘ₗ (iterComul R (C := C) d).lTensor C =
          TensorProduct.map r.coidealProjEnd Gd := by
        rw [iterTensorMap_succ]
        apply TensorProduct.ext'; intro a b; rfl
      have hL : TensorProduct.map r.idem.toLinearMap
            (iterTensorMap r.coidealProjEnd (d + 1) ∘ₗ iterComul R (d + 1)) =
          TensorProduct.map r.idem.toLinearMap (TensorProduct.map r.coidealProjEnd Gd) ∘ₗ
            (Coalgebra.comul (R := R) (A := C)).lTensor C := by
        apply TensorProduct.ext'; intro a b
        change r.idem a ⊗ₜ[R] iterTensorMap r.coidealProjEnd (d + 1) (iterComul R (d + 1) b) =
          r.idem a ⊗ₜ[R] TensorProduct.map r.coidealProjEnd Gd (Coalgebra.comul b)
        rw [iterComul_succ, LinearMap.comp_apply, ← LinearMap.comp_apply (f := iterTensorMap _ _),
          hsub]
      have hassoc : TensorProduct.map r.idem.toLinearMap (TensorProduct.map r.coidealProjEnd Gd) ∘ₗ
            (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
            (Coalgebra.comul (R := R) (A := C)).rTensor C =
          (TensorProduct.assoc R C C (IterTensor R C d)).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map r.idem.toLinearMap r.coidealProjEnd ∘ₗ
              Coalgebra.comul) Gd := by
        apply TensorProduct.ext'; intro a b; let ra := Coalgebra.Repr.arbitrary R a
        change TensorProduct.map r.idem.toLinearMap (TensorProduct.map r.coidealProjEnd Gd)
            (TensorProduct.assoc R C C C (Coalgebra.comul a ⊗ₜ[R] b)) =
          TensorProduct.assoc R C C (IterTensor R C d)
            (TensorProduct.map r.idem.toLinearMap r.coidealProjEnd (Coalgebra.comul a) ⊗ₜ[R] Gd b)
        rw [← ra.eq]; simp [TensorProduct.sum_tmul, map_sum]
      have hR : r.omegaLIdem.rTensor (IterTensor R C d) ∘ₗ
            iterTensorMap r.coidealProjEnd (d + 1) ∘ₗ (iterComul R (C := C) d).lTensor C =
          TensorProduct.map (r.omegaLIdem ∘ₗ r.coidealProjEnd) Gd := by
        rw [iterTensorMap_succ]
        apply TensorProduct.ext'; intro a b; rfl
      simp only [LinearMap.comp_apply]
      calc _ = TensorProduct.map r.idem.toLinearMap (TensorProduct.map r.coidealProjEnd Gd)
                (Coalgebra.comul.lTensor C (Coalgebra.comul c)) :=
              LinearMap.congr_fun hL (Coalgebra.comul c)
        _ = TensorProduct.map r.idem.toLinearMap (TensorProduct.map r.coidealProjEnd Gd)
              (TensorProduct.assoc R C C C (Coalgebra.comul.rTensor C (Coalgebra.comul c))) := by
              rw [Coalgebra.coassoc_apply]
        _ = TensorProduct.assoc R C C (IterTensor R C d)
              (TensorProduct.map (r.omegaLIdem ∘ₗ r.coidealProjEnd) Gd (Coalgebra.comul c)) := by
              rw [← r.map_idem_proj_comp_comul]
              exact LinearMap.congr_fun hassoc (Coalgebra.comul c)
        _ = _ := by
              rw [iterComul_succ]
              exact congrArg (TensorProduct.assoc R C C (IterTensor R C d))
                (LinearMap.congr_fun hR (Coalgebra.comul c)).symm

private def countTrue (n : ℕ) (m : Fin (n + 1) → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ m i = true).card

private lemma countTrue_succ (n : ℕ) (m : Fin (n + 2) → Bool) :
    countTrue (n + 1) m = (if m 0 = true then 1 else 0) + countTrue n (m ∘ Fin.succ) := by
  unfold countTrue; rw [Fin.card_filter_univ_succ]
  cases hm : m 0 <;> simp [Function.comp, add_comm]

private lemma exists_factor_maskProj_comp_iterComul :
    ∀ (N : ℕ) (m : Fin (N + 1) → Bool) (d : ℕ), countTrue N m = d + 1 →
      ∃ L : IterTensor R C d →ₗ[R] IterTensor R C N,
        r.maskProj N m ∘ₗ iterComul R N = L ∘ₗ (iterTensorMap r.coidealProjEnd d ∘ₗ iterComul R d)
  | 0, m, d, hcard => by
      have hle : countTrue 0 m ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < countTrue 0 m)
      rw [Finset.mem_filter, Fin.eq_zero i] at hi
      refine ⟨LinearMap.id, ?_⟩; ext c; simp [maskProj, hi.2, slotOp]
  | N + 1, m, d, hcard => by
      have hsplit := countTrue_succ N m; rw [hcard] at hsplit
      cases hm0 : m 0
      · rw [hm0] at hsplit; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hsplit
        obtain ⟨L₀, hL₀⟩ := exists_factor_maskProj_comp_iterComul N (m ∘ Fin.succ) d hsplit.symm
        obtain ⟨Kd, hKd⟩ := r.exists_map_idem_G_comp_comul d
        refine ⟨L₀.lTensor C ∘ₗ Kd, ?_⟩
        have hcomp : r.maskProj (N + 1) m ∘ₗ iterComul R (N + 1) =
            L₀.lTensor C ∘ₗ (TensorProduct.map r.idem.toLinearMap
              (iterTensorMap r.coidealProjEnd d ∘ₗ iterComul R d) ∘ₗ Coalgebra.comul) := by
          ext c; rw [iterComul_succ, LinearMap.comp_apply, LinearMap.comp_apply]
          have h1 : r.maskProj (N + 1) m ∘ₗ (iterComul R (C := C) N).lTensor C =
              L₀.lTensor C ∘ₗ TensorProduct.map r.idem.toLinearMap
                (iterTensorMap r.coidealProjEnd d ∘ₗ iterComul R d) := by
            apply TensorProduct.ext'; intro a b
            change r.slotOp (m 0) a ⊗ₜ[R] r.maskProj N (m ∘ Fin.succ) (iterComul R N b) =
              r.idem a ⊗ₜ[R] L₀ (iterTensorMap r.coidealProjEnd d (iterComul R d b))
            rw [hm0, slotOp_false]; exact congrArg (r.idem a ⊗ₜ[R] ·) (LinearMap.congr_fun hL₀ b)
          exact LinearMap.congr_fun h1 (Coalgebra.comul c)
        rw [hcomp, hKd, LinearMap.comp_assoc]
      · rw [hm0] at hsplit; simp only [↓reduceIte] at hsplit
        cases d with
        | zero =>
            have htail0 : countTrue N (m ∘ Fin.succ) = 0 := by omega
            have htail : m ∘ Fin.succ = fun _ ↦ false := by
              funext i; unfold countTrue at htail0
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at htail0
              have hi := htail0 (Finset.mem_univ i)
              cases hmi : (m ∘ Fin.succ) i <;> simp_all
            refine ⟨(iterComul R (C := C) N).lTensor C ∘ₗ r.omegaRIdem, ?_⟩
            ext c; rw [iterComul_succ, LinearMap.comp_apply, LinearMap.comp_apply]
            have h1 : r.maskProj (N + 1) m ∘ₗ (iterComul R (C := C) N).lTensor C =
                (iterComul R (C := C) N).lTensor C ∘ₗ
                  TensorProduct.map r.coidealProjEnd r.idem.toLinearMap := by
              apply TensorProduct.ext'; intro a b
              change r.slotOp (m 0) a ⊗ₜ[R] r.maskProj N (m ∘ Fin.succ) (iterComul R N b) =
                r.coidealProjEnd a ⊗ₜ[R] iterComul R N (r.idem b)
              rw [hm0, htail, slotOp_true]
              exact congrArg (r.coidealProjEnd a ⊗ₜ[R] ·)
                (LinearMap.congr_fun (r.maskProj_allFalse_comp_iterComul N) b)
            have hproj : TensorProduct.map r.coidealProjEnd r.idem.toLinearMap (Coalgebra.comul c) =
                r.omegaRIdem (r.coidealProjEnd c) :=
              LinearMap.congr_fun r.map_proj_idem_comp_comul c
            rw [← LinearMap.comp_apply, h1, LinearMap.comp_apply, hproj]; simp
        | succ d' =>
            obtain ⟨L₀, hL₀⟩ := exists_factor_maskProj_comp_iterComul N (m ∘ Fin.succ) d' (by omega)
            refine ⟨L₀.lTensor C, ?_⟩
            ext c; rw [iterComul_succ, LinearMap.comp_apply, LinearMap.comp_apply]
            have h1 : r.maskProj (N + 1) m ∘ₗ (iterComul R (C := C) N).lTensor C =
                L₀.lTensor C ∘ₗ iterTensorMap r.coidealProjEnd (d' + 1) ∘ₗ
                  (iterComul R (C := C) d').lTensor C := by
              rw [iterTensorMap_succ]
              apply TensorProduct.ext'; intro a b
              change r.slotOp (m 0) a ⊗ₜ[R] r.maskProj N (m ∘ Fin.succ) (iterComul R N b) =
                r.coidealProjEnd a ⊗ₜ[R] L₀ (iterTensorMap r.coidealProjEnd d' (iterComul R d' b))
              rw [hm0, slotOp_true]
              exact congrArg (r.coidealProjEnd a ⊗ₜ[R] ·) (LinearMap.congr_fun hL₀ b)
            rw [iterComul_succ, ← LinearMap.comp_apply]
            exact LinearMap.congr_fun h1 (Coalgebra.comul c)

private lemma maskProj_iterComul_eq_zero_of_le {N n : ℕ} {m : Fin (N + 1) → Bool} {c : C}
    (hc : iterTensorMap r.coidealProj n (iterComul R n c) = 0)
    (hcnt : n + 1 ≤ countTrue N m) : r.maskProj N m (iterComul R N c) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, countTrue N m = d + 1 := ⟨countTrue N m - 1, by omega⟩
  obtain ⟨L, hL⟩ := r.exists_factor_maskProj_comp_iterComul N m d hd
  have hGd : iterTensorMap r.coidealProjEnd d (iterComul R d c) = 0 := by
    have hproj := r.iterTensorMap_coidealProj_iterComul_eq_zero_of_le (by omega : n ≤ d) hc
    rw [← r.subtype_comp_coidealProj, iterTensorMap_comp, LinearMap.comp_apply, hproj, map_zero]
  have happ := LinearMap.congr_fun hL c
  simp only [LinearMap.comp_apply] at happ; rw [happ, hGd, map_zero]

end Basic

section Tensor

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
variable {D : Type w} [AddCommGroup D] [Module R D] [Coalgebra R D]
variable {S₁ : Type w₁} [AddCommGroup S₁] [Module R S₁] [Coalgebra R S₁]
variable {S₂ : Type w₂} [AddCommGroup S₂] [Module R S₂] [Coalgebra R S₂]
variable (r₁ : CoalgebraRetraction R C S₁) (r₂ : CoalgebraRetraction R D S₂)

/-- Tensor product of two arbitrary coalgebra retractions (Proposition part 3 and Remark,
`main.tex` L486–L506). -/
noncomputable def tensor : CoalgebraRetraction R (C ⊗[R] D) (S₁ ⊗[R] S₂) where
  ι := Coalgebra.TensorProduct.map r₁.ι r₂.ι
  δ := Coalgebra.TensorProduct.map r₁.δ r₂.δ
  retract := by
    apply CoalgHom.ext; intro t
    induction t using TensorProduct.inductionOn with
    | tmul s₁ s₂ =>
        change (r₁.δ (r₁.ι s₁)) ⊗ₜ[R] (r₂.δ (r₂.ι s₂)) = s₁ ⊗ₜ[R] s₂; rw [r₁.δ_ι, r₂.δ_ι]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

@[simp] theorem tensor_ι : (r₁.tensor r₂).ι = Coalgebra.TensorProduct.map r₁.ι r₂.ι := (rfl)
@[simp] theorem tensor_δ : (r₁.tensor r₂).δ = Coalgebra.TensorProduct.map r₁.δ r₂.δ := (rfl)
theorem tensor_idem_tmul (c : C) (d : D) :
    (r₁.tensor r₂).idem (c ⊗ₜ[R] d) = r₁.idem c ⊗ₜ[R] r₂.idem d := by
  simp [tensor, Coalgebra.TensorProduct.map_tmul]

/-- The coideal of `r₁.tensor r₂` equals `C ⊗ J + I ⊗ D` (`main.tex` L501). -/
theorem coideal_tensor :
    (r₁.tensor r₂).coideal =
      LinearMap.range (r₂.coideal.subtype.lTensor C) ⊔
        LinearMap.range (r₁.coideal.subtype.rTensor D) := by
  apply le_antisymm
  · intro z hz
    have hsplit : z = TensorProduct.map r₁.idem.toLinearMap r₂.idem.toLinearMap z +
        TensorProduct.map r₁.idem.toLinearMap r₂.coidealProjEnd z +
        r₁.coidealProjEnd.rTensor D z := by
      have hcomp : TensorProduct.map r₁.idem.toLinearMap r₂.idem.toLinearMap +
            TensorProduct.map r₁.idem.toLinearMap r₂.coidealProjEnd +
            r₁.coidealProjEnd.rTensor D = LinearMap.id := by
        apply TensorProduct.ext'; intro _ _; simp [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
      exact (LinearMap.congr_fun hcomp z).symm
    have hidem : TensorProduct.map r₁.idem.toLinearMap r₂.idem.toLinearMap z = 0 := by
      have hcomp : TensorProduct.map r₁.idem.toLinearMap r₂.idem.toLinearMap =
          (r₁.tensor r₂).idem.toLinearMap := by
        apply TensorProduct.ext'; intro a b; exact (r₁.tensor_idem_tmul r₂ a b).symm
      rw [hcomp]
      change (r₁.tensor r₂).idem z = 0
      rw [idem_apply, (r₁.tensor r₂).mem_coideal_iff.mp hz, map_zero]
    rw [hsplit, hidem, zero_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · refine ⟨TensorProduct.map r₁.idem.toLinearMap r₂.coidealProj z, ?_⟩
      have hsub : r₂.coideal.subtype.lTensor C ∘ₗ
            TensorProduct.map r₁.idem.toLinearMap r₂.coidealProj =
          TensorProduct.map r₁.idem.toLinearMap r₂.coidealProjEnd := by
        apply TensorProduct.ext'; intro _ _; simp
      exact LinearMap.congr_fun hsub z
    · refine ⟨r₁.coidealProj.rTensor D z, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, r₁.subtype_comp_coidealProj]
  · refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩; rw [mem_coideal_iff]
      have hcomp : (r₁.tensor r₂).δ.toLinearMap ∘ₗ r₂.coideal.subtype.lTensor C = 0 := by
        apply TensorProduct.ext'; intro c ⟨y, hy⟩
        change r₁.δ c ⊗ₜ[R] r₂.δ y = 0; rw [r₂.mem_coideal_iff.mp hy, TensorProduct.tmul_zero]
      exact LinearMap.congr_fun hcomp t
    · rintro _ ⟨t, rfl⟩; rw [mem_coideal_iff]
      have hcomp : (r₁.tensor r₂).δ.toLinearMap ∘ₗ r₁.coideal.subtype.rTensor D = 0 := by
        apply TensorProduct.ext'; intro ⟨x, hx⟩ d
        change r₁.δ x ⊗ₜ[R] r₂.δ d = 0; rw [r₁.mem_coideal_iff.mp hx, TensorProduct.zero_tmul]
      exact LinearMap.congr_fun hcomp t

private lemma iterTensorMap_coidealProj_shuffle_maskProj_eq_zero :
    ∀ (N : ℕ) (m₁ m₂ : Fin (N + 1) → Bool), (∃ j : Fin (N + 1), m₁ j = false ∧ m₂ j = false) →
      iterTensorMap (r₁.tensor r₂).coidealProj N ∘ₗ (iterTensorShuffle (R := R) N).toLinearMap ∘ₗ
          TensorProduct.map (r₁.maskProj N m₁) (r₂.maskProj N m₂) = 0
  | 0, m₁, m₂, ⟨j, hj₁, hj₂⟩ => by
      have hj0 : j = 0 := Fin.eq_zero j; subst hj0
      apply TensorProduct.ext'; intro c d
      simp only [LinearMap.comp_apply, maskProj, hj₁, hj₂, slotOp_false, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, iterTensorShuffle_zero, iterTensorMap_zero,
        LinearMap.zero_apply]
      have h0 : (r₁.tensor r₂).coidealProj
          (r₁.idem.toLinearMap c ⊗ₜ[R] r₂.idem.toLinearMap d) = 0 := by
        simpa [← tensor_idem_tmul] using (r₁.tensor r₂).coidealProj_idem (c ⊗ₜ[R] d)
      exact h0
  | N + 1, m₁, m₂, ⟨j, hj₁, hj₂⟩ => by
      apply TensorProduct.ext'; intro u v
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ =>
          simp only [TensorProduct.add_tmul, map_add, LinearMap.zero_apply] at hu₁ hu₂ ⊢
          rw [hu₁, hu₂, add_zero]
      | tmul c cs =>
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ hv₁ hv₂ =>
              simp only [TensorProduct.tmul_add, map_add, LinearMap.zero_apply] at hv₁ hv₂ ⊢
              rw [hv₁, hv₂, add_zero]
          | tmul d ds =>
              simp only [LinearMap.comp_apply, maskProj, LinearEquiv.coe_toLinearMap,
                LinearMap.zero_apply]
              rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
                iterTensorShuffle_succ_tmul, iterTensorMap_succ]
              change (r₁.tensor r₂).coidealProj (r₁.slotOp (m₁ 0) c ⊗ₜ[R] r₂.slotOp (m₂ 0) d) ⊗ₜ[R]
                  iterTensorMap (r₁.tensor r₂).coidealProj N (iterTensorShuffle (R := R) N
                    (r₁.maskProj N (m₁ ∘ Fin.succ) cs ⊗ₜ[R] r₂.maskProj N (m₂ ∘ Fin.succ) ds)) = 0
              refine Fin.cases ?_ ?_ j hj₁ hj₂
              · intro h0₁ h0₂; rw [h0₁, h0₂, slotOp_false, slotOp_false]
                have h0 : (r₁.tensor r₂).coidealProj
                    (r₁.idem.toLinearMap c ⊗ₜ[R] r₂.idem.toLinearMap d) = 0 := by
                  simpa [← tensor_idem_tmul] using
                    (r₁.tensor r₂).coidealProj_idem (c ⊗ₜ[R] d)
                rw [h0, TensorProduct.zero_tmul]
              · intro j' hj'₁ hj'₂
                have happ := LinearMap.congr_fun
                  (iterTensorMap_coidealProj_shuffle_maskProj_eq_zero N
                    (m₁ ∘ Fin.succ) (m₂ ∘ Fin.succ) ⟨j', hj'₁, hj'₂⟩) (cs ⊗ₜ[R] ds)
                simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
                  LinearEquiv.coe_toLinearMap, LinearMap.zero_apply] at happ
                rw [happ, TensorProduct.tmul_zero]

/-- **Unconditional tensor-product conilpotency** (Proposition part 3 and Remark,
`main.tex` L490–L506): over any commutative ring `R`, the tensor product of two conilpotent
coalgebra retractions is conilpotent. -/
theorem tensor_conilpotent (h₁ : r₁.IsConilpotent) (h₂ : r₂.IsConilpotent) :
    (r₁.tensor r₂).IsConilpotent := by
  rw [isConilpotent_iff_forall_iterComul]; intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ =>
      obtain ⟨N₁, hN₁⟩ := ht₁; obtain ⟨N₂, hN₂⟩ := ht₂; refine ⟨max N₁ N₂, ?_⟩
      rw [map_add, map_add,
        (r₁.tensor r₂).iterTensorMap_coidealProj_iterComul_eq_zero_of_le (le_max_left N₁ N₂) hN₁,
        (r₁.tensor r₂).iterTensorMap_coidealProj_iterComul_eq_zero_of_le (le_max_right N₁ N₂) hN₂,
        add_zero]
  | tmul c d =>
      obtain ⟨a, ha⟩ := r₁.isConilpotent_iff_forall_iterComul.mp h₁ c
      obtain ⟨b, hb⟩ := r₂.isConilpotent_iff_forall_iterComul.mp h₂ d
      refine ⟨a + b, ?_⟩; rw [iterComul_tensor_tmul]; set N := a + b
      have hcSum : iterComul R N c =
          ∑ m₁ : Fin (N + 1) → Bool, r₁.maskProj N m₁ (iterComul R N c) := by
        simpa [LinearMap.sum_apply] using (LinearMap.congr_fun (r₁.sum_maskProj N) _).symm
      have hdSum : iterComul R N d =
          ∑ m₂ : Fin (N + 1) → Bool, r₂.maskProj N m₂ (iterComul R N d) := by
        simpa [LinearMap.sum_apply] using (LinearMap.congr_fun (r₂.sum_maskProj N) _).symm
      rw [hcSum, hdSum, TensorProduct.sum_tmul]; simp only [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
      by_cases hA : a + 1 ≤ countTrue N m₁
      · rw [r₁.maskProj_iterComul_eq_zero_of_le ha hA, TensorProduct.zero_tmul, map_zero, map_zero]
      · by_cases hB : b + 1 ≤ countTrue N m₂
        · rw [r₂.maskProj_iterComul_eq_zero_of_le hb hB, TensorProduct.tmul_zero, map_zero,
            map_zero]
        · let A : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ m₁ i = true
          let B : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ m₂ i = true
          have hcard : (A ∪ B).card < (Finset.univ : Finset (Fin (N + 1))).card := by
            have hA' : A.card ≤ a := by change countTrue N m₁ ≤ a; omega
            have hB' : B.card ≤ b := by change countTrue N m₂ ≤ b; omega
            have hU := Finset.card_union_le A B
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨j, hj⟩ := (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
            not_lt_of_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)) hcard)
          rw [Finset.mem_sdiff] at hj
          have hj₁ : m₁ j = false := by
            have hnot : j ∉ A := fun h ↦ hj.2 (Finset.mem_union_left B h)
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            cases h : m₁ j <;> simp_all
          have hj₂ : m₂ j = false := by
            have hnot : j ∉ B := fun h ↦ hj.2 (Finset.mem_union_right A h)
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            cases h : m₂ j <;> simp_all
          simpa [LinearMap.comp_apply, TensorProduct.map_tmul] using LinearMap.congr_fun
            (iterTensorMap_coidealProj_shuffle_maskProj_eq_zero r₁ r₂ N m₁ m₂ ⟨j, hj₁, hj₂⟩)
            (iterComul R N c ⊗ₜ[R] iterComul R N d)

end Tensor
end CoalgebraRetraction
end Papers.arxiv_2301_08462
