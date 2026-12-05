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

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Annulus Coordinate Operators and Sequence Spaces

Formalizes the coordinate Hilbert space `ℓ²(ℤ, ℂ)`, bilateral shift, label operator, and
sequence algebras from Section 3.1 of *Implementations of Derivations on the Quantum Annulus*
(`arXiv:2301.08655`):

* Canonical orthonormal basis `{E_l}_{l ∈ ℤ}` of `ℓ²(ℤ, ℂ)`, bilateral right-shift unitary `V`
  (`V E_l = E_{l+1}`), integer powers `V^n` (`shiftPow n`), unbounded label operator `L`
  (`L E_l = l E_l`, satisfying `L V = V (L + I)`), and bounded diagonal operators `a(L)`.
* The dense subspace `c₀₀(ℤ) ⊆ ℓ²(ℤ, ℂ)` of finitely supported vectors (`c00Submodule`).
* Sequence spaces `c(ℤ)` (`IsConvergentSeq`), `c₀₀⁺⁺(ℤ)` (`IsEventuallyConst`), and `c₀₀(ℤ)`
  (`IsEventuallyZero`), together with the codimension-2 decomposition `c₀₀⁺⁺ = c₀₀ ⊕ ℂχ₊ ⊕ ℂχ₋`.

## Main declarations

* `Papers.«arxiv-2301.08655».L2Z`
* `Papers.«arxiv-2301.08655».basisE`
* `Papers.«arxiv-2301.08655».hilbertBasisL2Z`
* `Papers.«arxiv-2301.08655».shiftV`
* `Papers.«arxiv-2301.08655».shiftPow`
* `Papers.«arxiv-2301.08655».labelOp`
* `Papers.«arxiv-2301.08655».labelOp_shiftV`
* `Papers.«arxiv-2301.08655».diagOp`
* `Papers.«arxiv-2301.08655».c00Submodule`
* `Papers.«arxiv-2301.08655».dense_c00Submodule`
* `Papers.«arxiv-2301.08655».IsConvergentSeq`
* `Papers.«arxiv-2301.08655».IsEventuallyConst`
* `Papers.«arxiv-2301.08655».IsEventuallyZero`

## Source correspondence

* `Implem_Der_Annulus.tex` (Section 3.1, lines 212–230):
  * Basis, bilateral shift `V`, label operator `L`, commutation `LV = V(L+I)` (lines 213–228):
    `L2Z`, `basisE`, `shiftV`, `shiftPow`, `labelOp`, `labelOp_shiftV`, `diagOp`.
  * Sequence spaces `c(ℤ)`, `c₀₀⁺⁺(ℤ)`, and `c₀₀(ℤ)` (lines 229–230):
    `IsConvergentSeq`, `IsEventuallyConst`, `IsEventuallyZero`, `c00Submodule`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for Section 3–4 items.
-/

public section

open Complex ContinuousLinearMap Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2301_08655

section ShiftAndLabel

/-- Underlying Hilbert space `ℓ²(ℤ, ℂ)`. -/
abbrev L2Z : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- The canonical `l`-th standard basis vector `E_l` in `ℓ²(ℤ, ℂ)`. -/
noncomputable def basisE (l : ℤ) : L2Z :=
  lp.single 2 l (1 : ℂ)

/-- Definitional formula for `basisE`. -/
theorem basisE_def (l : ℤ) : basisE l = lp.single 2 l (1 : ℂ) := by
  rfl

/-- Canonical `HilbertBasis` `{E_l}_{l ∈ ℤ}` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def hilbertBasisL2Z : HilbertBasis ℤ ℂ L2Z :=
  default

/-- Evaluation of `hilbertBasisL2Z` at index `l` equals `basisE l`. -/
@[simp]
theorem hilbertBasisL2Z_apply (l : ℤ) : hilbertBasisL2Z l = basisE l :=
  (hilbertBasisL2Z.repr_symm_single l).symm

/-- `basisE l` has norm `1`. -/
@[simp]
theorem norm_basisE (l : ℤ) : ‖basisE l‖ = 1 := by
  rw [basisE_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- Inner product of two basis vectors `E_m` and `E_l` is `1` if `m = l` and `0` otherwise. -/
@[simp]
theorem inner_basisE (m l : ℤ) :
    ⟪basisE m, basisE l⟫_ℂ = if m = l then (1 : ℂ) else 0 := by
  rw [basisE_def, basisE_def, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  simp

/-- Coordinate evaluation `(basisE l) k = if l = k then 1 else 0`. -/
@[simp]
theorem basisE_apply (l k : ℤ) : basisE l k = if l = k then (1 : ℂ) else 0 := by
  rw [basisE_def, lp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- Two bounded linear operators on `ℓ²(ℤ, ℂ)` agreeing on every basis vector `E_l` are equal. -/
theorem ext_basisE {T S : L2Z →L[ℂ] L2Z} (h : ∀ l : ℤ, T (basisE l) = S (basisE l)) :
    T = S := by
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) (f := T) (g := S) fun l ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  have hsingle : lp.single 2 l x = x • basisE l := by
    ext k
    simp only [basisE_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]
    by_cases hkl : k = l <;> simp [hkl]
  rw [hsingle, map_smul, map_smul, h l]

/-- The unitary bilateral right-shift equivalence `(V ψ)_n = ψ_{n - 1}` on `ℓ²(ℤ, ℂ)`,
constructed as the inverse of `JacobiOperator.bilateralShift`. -/
noncomputable def shiftVEquiv : L2Z ≃ₗᵢ[ℂ] L2Z :=
  JacobiOperator.bilateralShift.symm

/-- Coordinate evaluation `(shiftVEquiv ψ) n = ψ (n - 1)`. -/
@[simp]
theorem shiftVEquiv_apply (ψ : L2Z) (n : ℤ) : shiftVEquiv ψ n = ψ (n - 1) := by
  simp [shiftVEquiv]

/-- The bilateral right-shift unitary operator `V` on `ℓ²(ℤ, ℂ)` with `V E_l = E_{l+1}`. -/
noncomputable def shiftV : L2Z →L[ℂ] L2Z :=
  shiftVEquiv.toLinearIsometry.toContinuousLinearMap

/-- Coordinate evaluation `(shiftV ψ) n = ψ (n - 1)`. -/
@[simp]
theorem shiftV_apply (ψ : L2Z) (n : ℤ) : shiftV ψ n = ψ (n - 1) := by
  simp [shiftV]

/-- Action of `V` on `lp.single 2 l c`: `V (c • E_l) = c • E_{l+1}`. -/
@[simp]
theorem shiftV_single (l : ℤ) (c : ℂ) :
    shiftV (lp.single 2 l c) = lp.single 2 (l + 1) c := by
  ext n
  rw [shiftV_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- `V E_l = E_{l+1}` (line 215). -/
@[simp]
theorem shiftV_basisE (l : ℤ) : shiftV (basisE l) = basisE (l + 1) :=
  shiftV_single l 1

private lemma memℓp_shiftZ (ψ : L2Z) (d : ℤ) : Memℓp (fun n : ℤ ↦ ψ (n + d)) 2 := by
  have h := Memℓp.indicator_comp (lp.memℓp ψ) (s := Set.univ) (g := fun n : ℤ ↦ n + d)
    fun _ _ _ _ h ↦ add_right_cancel h
  rwa [Set.indicator_univ] at h

private lemma norm_shiftSub_le (n : ℤ) (ψ : L2Z) :
    ‖(⟨fun k ↦ ψ (k - n), by
      change Memℓp (fun k : ℤ ↦ ψ (k - n)) 2
      simpa only [sub_eq_add_neg] using memℓp_shiftZ ψ (-n)⟩ : L2Z)‖ ≤ ‖ψ‖ := by
  refine le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp ?_)
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (⟨fun k ↦ ψ (k - n), by
      change Memℓp (fun k : ℤ ↦ ψ (k - n)) 2
      simpa only [sub_eq_add_neg] using memℓp_shiftZ ψ (-n)⟩ : L2Z)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  exact (Equiv.subRight n).tsum_eq (fun k : ℤ ↦ ‖ψ k‖ ^ 2)

private lemma norm_shiftAdd_le (n : ℤ) (ψ : L2Z) :
    ‖(⟨fun k ↦ ψ (k + n), memℓp_shiftZ ψ n⟩ : L2Z)‖ ≤ ‖ψ‖ := by
  refine le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp ?_)
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (⟨fun k ↦ ψ (k + n), memℓp_shiftZ ψ n⟩ : L2Z)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  exact (Equiv.addRight n).tsum_eq (fun k : ℤ ↦ ‖ψ k‖ ^ 2)

/-- Integer-power shift equivalence `V^n` (`(V^n ψ)_k = ψ_{k - n}`) as a linear isometry
equivalence on `ℓ²(ℤ, ℂ)`. -/
noncomputable def shiftPowEquiv (n : ℤ) : L2Z ≃ₗᵢ[ℂ] L2Z :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ ↦ ⟨fun k ↦ ψ (k - n), by
        change Memℓp (fun k : ℤ ↦ ψ (k - n)) 2
        simpa only [sub_eq_add_neg] using memℓp_shiftZ ψ (-n)⟩
      invFun := fun ψ ↦ ⟨fun k ↦ ψ (k + n), memℓp_shiftZ ψ n⟩
      left_inv := fun ψ ↦ by ext k; simp
      right_inv := fun ψ ↦ by ext k; simp
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    (norm_shiftSub_le n) (norm_shiftAdd_le n)

/-- Integer power `V^n` (`n : ℤ`) as a bounded operator on `ℓ²(ℤ, ℂ)`. -/
noncomputable def shiftPow (n : ℤ) : L2Z →L[ℂ] L2Z :=
  (shiftPowEquiv n).toLinearIsometry.toContinuousLinearMap

/-- Coordinate evaluation `(shiftPow n ψ) k = ψ (k - n)`. -/
@[simp]
theorem shiftPow_apply (n : ℤ) (ψ : L2Z) (k : ℤ) : shiftPow n ψ k = ψ (k - n) := by
  rfl

/-- `shiftPow 0 = 1`. -/
@[simp]
theorem shiftPow_zero : shiftPow 0 = 1 := by
  ext ψ k; simp

/-- `shiftPow 1 = shiftV`. -/
@[simp]
theorem shiftPow_one : shiftPow 1 = shiftV := by
  ext ψ k; simp

/-- `shiftPow (m + n) = shiftPow m * shiftPow n`. -/
@[simp]
theorem shiftPow_add (m n : ℤ) : shiftPow (m + n) = shiftPow m * shiftPow n := by
  ext ψ k
  change ψ (k - (m + n)) = shiftPow m (shiftPow n ψ) k
  simp [sub_sub]

/-- Adjoint of `shiftPow n` is `shiftPow (-n)`. -/
@[simp]
theorem shiftPow_adjoint (n : ℤ) : (shiftPow n).adjoint = shiftPow (-n) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  have h1 : shiftPowEquiv n (shiftPow (-n) ϕ) = ϕ := by
    ext k
    change (shiftPow (-n) ϕ) (k - n) = ϕ k
    rw [shiftPow_apply]
    simp
  rw [← (shiftPowEquiv n).inner_map_map (shiftPow (-n) ϕ) ψ, h1]
  rfl

/-- Star of `shiftPow n` is `shiftPow (-n)`. -/
@[simp]
theorem shiftPow_star (n : ℤ) : star (shiftPow n) = shiftPow (-n) := by
  rw [ContinuousLinearMap.star_eq_adjoint, shiftPow_adjoint]

/-- `shiftPow (-1) = star shiftV`. -/
@[simp]
theorem shiftPow_neg_one : shiftPow (-1) = star shiftV := by
  rw [← shiftPow_one, shiftPow_star]

/-- `shiftPow` is unitary: `shiftV * star shiftV = 1`. -/
theorem shiftV_mul_star : shiftV * star shiftV = 1 := by
  rw [← shiftPow_one, shiftPow_star, ← shiftPow_add, add_neg_cancel, shiftPow_zero]

/-- `star shiftV * shiftV = 1`. -/
theorem star_mul_shiftV : star shiftV * shiftV = 1 := by
  rw [← shiftPow_one, shiftPow_star, ← shiftPow_add, neg_add_cancel, shiftPow_zero]

/-- `shiftPow n (lp.single 2 l c) = lp.single 2 (l + n) c`. -/
@[simp]
theorem shiftPow_single (n l : ℤ) (c : ℂ) :
    shiftPow n (lp.single 2 l c) = lp.single 2 (l + n) c := by
  ext k
  rw [shiftPow_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- `shiftPow n (basisE l) = basisE (l + n)`. -/
@[simp]
theorem shiftPow_basisE (n l : ℤ) : shiftPow n (basisE l) = basisE (l + n) :=
  shiftPow_single n l 1

private lemma labelOp_mem_zero : Memℓp (fun l : ℤ ↦ (l : ℂ) * (0 : L2Z) l) 2 := by
  have hz : (fun l : ℤ ↦ (l : ℂ) * (0 : L2Z) l) = 0 := by
    ext l; simp
  rw [hz]
  exact zero_mem (lp (fun _ : ℤ ↦ ℂ) 2)

private lemma labelOp_mem_add {x y : L2Z}
    (hx : Memℓp (fun l : ℤ ↦ (l : ℂ) * x l) 2)
    (hy : Memℓp (fun l : ℤ ↦ (l : ℂ) * y l) 2) :
    Memℓp (fun l : ℤ ↦ (l : ℂ) * (x + y) l) 2 := by
  have heq : (fun l : ℤ ↦ (l : ℂ) * (x + y) l) =
      (fun l : ℤ ↦ (l : ℂ) * x l) + (fun l : ℤ ↦ (l : ℂ) * y l) := by
    ext l
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  rw [heq]
  exact hx.add hy

private lemma labelOp_mem_smul (c : ℂ) {x : L2Z}
    (hx : Memℓp (fun l : ℤ ↦ (l : ℂ) * x l) 2) :
    Memℓp (fun l : ℤ ↦ (l : ℂ) * (c • x) l) 2 := by
  have heq : (fun l : ℤ ↦ (l : ℂ) * (c • x) l) =
      c • (fun l : ℤ ↦ (l : ℂ) * x l) := by
    ext l
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [heq]
  exact hx.const_smul c

private noncomputable def labelOpDomain : Submodule ℂ L2Z where
  carrier := {ψ : L2Z | Memℓp (fun l : ℤ ↦ (l : ℂ) * ψ l) 2}
  zero_mem' := labelOp_mem_zero
  add_mem' := labelOp_mem_add
  smul_mem' := labelOp_mem_smul

/-- The unbounded diagonal label operator `L` on `ℓ²(ℤ, ℂ)` defined by `(L ψ)_l = l ψ_l`
on the dense domain `{ψ ∈ ℓ²(ℤ) | (l ψ_l) ∈ ℓ²(ℤ)}` (lines 217–220). -/
noncomputable def labelOp : L2Z →ₗ.[ℂ] L2Z where
  domain := labelOpDomain
  toFun :=
    { toFun ψ := ⟨fun l : ℤ ↦ (l : ℂ) * ψ.1 l, ψ.2⟩
      map_add' x y := by
        ext l
        change (l : ℂ) * (x.1 + y.1) l = _
        rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
        dsimp only
        rw [mul_add]
      map_smul' c x := by
        ext l
        change (l : ℂ) * (c • x.1) l = _
        rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        dsimp only
        simp only [RingHom.id_apply]
        ring }

/-- Membership in `labelOp.domain`. -/
@[simp]
theorem mem_labelOp_domain_iff (ψ : L2Z) :
    ψ ∈ labelOp.domain ↔ Memℓp (fun l : ℤ ↦ (l : ℂ) * ψ l) 2 := by
  rfl

/-- Every basis vector `E_l` lies in `labelOp.domain`. -/
theorem basisE_mem_labelOp_domain (l : ℤ) : basisE l ∈ labelOp.domain := by
  rw [mem_labelOp_domain_iff]
  let v : L2Z := lp.single 2 l (l : ℂ)
  have heq : (fun k : ℤ ↦ (k : ℂ) * basisE l k) = fun k ↦ v k := by
    ext k
    by_cases hkl : l = k
    · subst hkl; simp [v, basisE_apply]
    · simp [v, basisE_apply, hkl]
  rw [heq]
  exact lp.memℓp v

/-- Coordinate evaluation `(labelOp x) l = (l : ℂ) * x.1 l`. -/
@[simp]
theorem labelOp_apply_coord (x : labelOp.domain) (l : ℤ) :
    labelOp x l = (l : ℂ) * x.1 l := by
  rfl

/-- Eigenvalue equation `L E_l = l E_l` (line 219). -/
theorem labelOp_basisE (l : ℤ) :
    labelOp ⟨basisE l, basisE_mem_labelOp_domain l⟩ = (l : ℂ) • basisE l := by
  ext k
  simp only [labelOp_apply_coord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisE_apply]
  by_cases hkl : l = k
  · subst hkl; simp
  · simp [hkl]

/-- Commutation relation `L V = V (L + I)` on `dom(L)` (line 227): `V` maps `dom(L)` into
`dom(L)` and `L (V x) = V (L x + x)`. -/
theorem labelOp_shiftV (x : labelOp.domain) :
    ∃ hx : shiftV (x : L2Z) ∈ labelOp.domain,
      labelOp ⟨shiftV (x : L2Z), hx⟩ = shiftV (labelOp x + (x : L2Z)) := by
  have h1 : Memℓp (fun k : ℤ ↦ ((k - 1 : ℤ) : ℂ) * x.1 (k - 1)) 2 := by
    have hshift := (mem_labelOp_domain_iff x.1).mp x.2
    have h := Memℓp.indicator_comp hshift (s := Set.univ) (g := fun k : ℤ ↦ k - 1)
      fun _ _ _ _ h ↦ sub_left_inj.mp h
    have heq : Set.indicator Set.univ ((fun l : ℤ ↦ (l : ℂ) * x.1 l) ∘ fun k : ℤ ↦ k - 1) =
        fun k : ℤ ↦ ((k - 1 : ℤ) : ℂ) * x.1 (k - 1) := by
      ext k; simp
    rwa [heq] at h
  have h2 : Memℓp (fun k : ℤ ↦ x.1 (k - 1)) 2 := by
    simpa [sub_eq_add_neg] using memℓp_shiftZ x.1 (-1)
  have hx : shiftV (x : L2Z) ∈ labelOp.domain := by
    rw [mem_labelOp_domain_iff]
    have heq : (fun k : ℤ ↦ (k : ℂ) * shiftV (x : L2Z) k) =
        (fun k : ℤ ↦ ((k - 1 : ℤ) : ℂ) * x.1 (k - 1)) + fun k : ℤ ↦ x.1 (k - 1) := by
      ext k
      simp only [shiftV_apply, Pi.add_apply, Int.cast_sub, Int.cast_one]
      ring
    rw [heq]
    exact h1.add h2
  refine ⟨hx, ?_⟩
  ext k
  simp only [labelOp_apply_coord, shiftV_apply, lp.coeFn_add, Pi.add_apply, Int.cast_sub,
    Int.cast_one]
  ring

/-- Wrap a uniformly bounded sequence `a : ℤ → ℂ` as an element of `ℓ^∞(ℤ, ℂ)`. -/
noncomputable def bddSeqOf (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) :
    lp (fun _ : ℤ ↦ ℂ) ∞ :=
  ⟨a, memℓp_infty ⟨ha.choose, by rintro _ ⟨l, rfl⟩; exact ha.choose_spec l⟩⟩

/-- Coordinate evaluation of `bddSeqOf`. -/
@[simp]
theorem bddSeqOf_apply (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (l : ℤ) :
    bddSeqOf a ha l = a l := by
  rfl

/-- Diagonal multiplication operator `a(L)` on `ℓ²(ℤ, ℂ)` for any bounded sequence `a : ℤ → ℂ`. -/
noncomputable def diagOp (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) : L2Z →L[ℂ] L2Z :=
  lp.diagonalCLM (p := 2) (bddSeqOf a ha)

/-- Coordinate evaluation `(a(L) ψ) l = a(l) * ψ(l)`. -/
@[simp]
theorem diagOp_apply (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (ψ : L2Z) (l : ℤ) :
    diagOp a ha ψ l = a l * ψ l := by
  rw [diagOp, lp.diagonalCLM_apply, bddSeqOf_apply]

/-- Action of `a(L)` on `lp.single 2 l c`. -/
@[simp]
theorem diagOp_single (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (l : ℤ) (c : ℂ) :
    diagOp a ha (lp.single 2 l c) = (a l * c) • basisE l := by
  ext k
  rw [diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisE_def, lp.single_apply,
    lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hkl : k = l <;> simp [hkl]

/-- Eigenvalue equation `a(L) E_l = a(l) E_l` (line 223). -/
@[simp]
theorem diagOp_basisE (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (l : ℤ) :
    diagOp a ha (basisE l) = a l • basisE l := by
  simp [basisE_def]

/-- Operator-norm bound `‖a(L)‖ ≤ C` whenever `∀ l, ‖a l‖ ≤ C` and `0 ≤ C`. -/
theorem norm_diagOp_le {a : ℤ → ℂ} (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ l : ℤ, ‖a l‖ ≤ C) : ‖diagOp a ha‖ ≤ C := by
  rw [diagOp, lp.norm_diagonalCLM]
  exact lp.norm_le_of_forall_le hC hle

/-- Pointwise equality of sequences yields equality of diagonal operators `a(L)`. -/
theorem diagOp_congr {a b : ℤ → ℂ} {ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C}
    {hb : ∃ C : ℝ, ∀ l : ℤ, ‖b l‖ ≤ C} (h : ∀ l, a l = b l) :
    diagOp a ha = diagOp b hb := by
  ext ψ l
  simp [h l]

/-- `diagOp` of constant `1` is the identity operator `1`. -/
@[simp]
theorem diagOp_one :
    diagOp (fun _ ↦ (1 : ℂ)) ⟨1, fun _ ↦ by norm_num⟩ = 1 := by
  ext ψ l; simp

/-- `diagOp` commutes with subtraction. -/
theorem diagOp_sub {a b : ℤ → ℂ} (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C)
    (hb : ∃ C : ℝ, ∀ l : ℤ, ‖b l‖ ≤ C) (hab : ∃ C : ℝ, ∀ l : ℤ, ‖a l - b l‖ ≤ C) :
    diagOp (fun l ↦ a l - b l) hab = diagOp a ha - diagOp b hb := by
  ext ψ l; simp [sub_mul]

/-- Commutation relation `a(L) V^n = V^n a(L + n)` (lines 225–228). -/
theorem diagOp_mul_shiftPow (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (n : ℤ)
    (ha_shift : ∃ C : ℝ, ∀ l : ℤ, ‖a (l + n)‖ ≤ C) :
    diagOp a ha * shiftPow n = shiftPow n * diagOp (fun l ↦ a (l + n)) ha_shift := by
  ext ψ k
  change diagOp a ha (shiftPow n ψ) k = shiftPow n (diagOp (fun l ↦ a (l + n)) ha_shift ψ) k
  simp [sub_add_cancel]

/-- Star of `diagOp a ha` is `diagOp (fun l ↦ star (a l))`. -/
@[simp]
theorem diagOp_star (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) :
    star (diagOp a ha) = diagOp (fun l ↦ star (a l))
      ⟨ha.choose, fun l ↦ by simpa using ha.choose_spec l⟩ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  simp only [lp.inner_eq_tsum, diagOp_apply, RCLike.inner_apply, RCLike.star_def, map_mul,
    starRingEnd_self_apply]
  refine tsum_congr fun i ↦ ?_
  ring

/-- A bounded operator `T` diagonal on `{E_l}` (`∀ l, T E_l = a(l) • E_l`) is `diagOp a`. -/
theorem eq_diagOp_of_apply_basisE (T : L2Z →L[ℂ] L2Z) (a : ℤ → ℂ)
    (hT : ∀ l : ℤ, T (basisE l) = a l • basisE l) :
    ∃ ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C, T = diagOp a ha := by
  have ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C := ⟨‖T‖, fun l ↦ by
    have hle := T.le_opNorm (basisE l)
    simp only [hT l, norm_smul, norm_basisE, mul_one] at hle
    exact hle⟩
  refine ⟨ha, ext_basisE fun l ↦ ?_⟩
  rw [hT l, diagOp_basisE]

end ShiftAndLabel

section SequenceSpaces

/-- `c(ℤ)`: sequences `a : ℤ → ℂ` convergent as `l → +∞` and as `l → -∞` (line 229). -/
def IsConvergentSeq (a : ℤ → ℂ) : Prop :=
  (∃ Lpos : ℂ, Tendsto a atTop (𝓝 Lpos)) ∧ (∃ Lneg : ℂ, Tendsto a atBot (𝓝 Lneg))

/-- Definitional characterization of `IsConvergentSeq`. -/
theorem isConvergentSeq_def (a : ℤ → ℂ) :
    IsConvergentSeq a ↔
      (∃ Lpos : ℂ, Tendsto a atTop (𝓝 Lpos)) ∧ (∃ Lneg : ℂ, Tendsto a atBot (𝓝 Lneg)) := by
  rfl

/-- Constant sequences lie in `c(ℤ)`. -/
theorem isConvergentSeq_const (c : ℂ) : IsConvergentSeq (fun _ : ℤ ↦ c) :=
  ⟨⟨c, tendsto_const_nhds⟩, ⟨c, tendsto_const_nhds⟩⟩

/-- `c(ℤ)` is closed under addition. -/
theorem IsConvergentSeq.add {a b : ℤ → ℂ} (ha : IsConvergentSeq a) (hb : IsConvergentSeq b) :
    IsConvergentSeq (fun l ↦ a l + b l) := by
  obtain ⟨⟨Lpa, hpa⟩, ⟨Lna, hna⟩⟩ := ha
  obtain ⟨⟨Lpb, hpb⟩, ⟨Lnb, hnb⟩⟩ := hb
  exact ⟨⟨Lpa + Lpb, hpa.add hpb⟩, ⟨Lna + Lnb, hna.add hnb⟩⟩

/-- `c(ℤ)` is closed under negation. -/
theorem IsConvergentSeq.neg {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    IsConvergentSeq (fun l ↦ -a l) := by
  obtain ⟨⟨Lp, hp⟩, ⟨Ln, hn⟩⟩ := ha
  exact ⟨⟨-Lp, hp.neg⟩, ⟨-Ln, hn.neg⟩⟩

/-- `c(ℤ)` is closed under subtraction. -/
theorem IsConvergentSeq.sub {a b : ℤ → ℂ} (ha : IsConvergentSeq a) (hb : IsConvergentSeq b) :
    IsConvergentSeq (fun l ↦ a l - b l) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- `c(ℤ)` is closed under scalar multiplication. -/
theorem IsConvergentSeq.smul (c : ℂ) {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    IsConvergentSeq (fun l ↦ c * a l) := by
  obtain ⟨⟨Lp, hp⟩, ⟨Ln, hn⟩⟩ := ha
  exact ⟨⟨c * Lp, tendsto_const_nhds.mul hp⟩, ⟨c * Ln, tendsto_const_nhds.mul hn⟩⟩

/-- `c(ℤ)` is closed under pointwise multiplication. -/
theorem IsConvergentSeq.mul {a b : ℤ → ℂ} (ha : IsConvergentSeq a) (hb : IsConvergentSeq b) :
    IsConvergentSeq (fun l ↦ a l * b l) := by
  obtain ⟨⟨Lpa, hpa⟩, ⟨Lna, hna⟩⟩ := ha
  obtain ⟨⟨Lpb, hpb⟩, ⟨Lnb, hnb⟩⟩ := hb
  exact ⟨⟨Lpa * Lpb, hpa.mul hpb⟩, ⟨Lna * Lnb, hna.mul hnb⟩⟩

/-- `c(ℤ)` is closed under complex conjugation. -/
theorem IsConvergentSeq.star {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    IsConvergentSeq (fun l ↦ Star.star (a l)) := by
  obtain ⟨⟨Lp, hp⟩, ⟨Ln, hn⟩⟩ := ha
  exact ⟨⟨Star.star Lp, hp.star⟩, ⟨Star.star Ln, hn.star⟩⟩

/-- `c(ℤ)` is invariant under integer translations `l ↦ a (l + n)`. -/
theorem IsConvergentSeq.shift {a : ℤ → ℂ} (ha : IsConvergentSeq a) (n : ℤ) :
    IsConvergentSeq (fun l ↦ a (l + n)) := by
  obtain ⟨⟨Lp, hp⟩, ⟨Ln, hn⟩⟩ := ha
  have htop : Tendsto (fun l : ℤ ↦ l + n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b - n, fun _ hl ↦ by omega⟩
  have hbot : Tendsto (fun l : ℤ ↦ l + n) atBot atBot :=
    tendsto_atBot_atBot.mpr fun b ↦ ⟨b - n, fun _ hl ↦ by omega⟩
  exact ⟨⟨Lp, hp.comp htop⟩, ⟨Ln, hn.comp hbot⟩⟩

/-- Every sequence in `c(ℤ)` is uniformly bounded. -/
theorem IsConvergentSeq.bounded {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C := by
  obtain ⟨⟨Lp, hp⟩, ⟨Ln, hn⟩⟩ := ha
  have hp1 : ∀ᶠ l in atTop, ‖a l - Lp‖ < 1 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hp) 1 zero_lt_one
  have hn1 : ∀ᶠ l in atBot, ‖a l - Ln‖ < 1 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hn) 1 zero_lt_one
  obtain ⟨Npos, hNpos⟩ := eventually_atTop.mp hp1
  obtain ⟨Nneg, hNneg⟩ := eventually_atBot.mp hn1
  let B := ∑ l ∈ Finset.Icc Nneg Npos, ‖a l‖
  refine ⟨max (‖Lp‖ + 1) (max (‖Ln‖ + 1) B), fun l ↦ ?_⟩
  by_cases h1 : Npos ≤ l
  · have htri : ‖a l‖ ≤ ‖a l - Lp‖ + ‖Lp‖ := by
      simpa [sub_add_cancel] using norm_add_le (a l - Lp) Lp
    have hlt := hNpos l h1
    exact le_trans (by linarith) (le_max_left _ _)
  · by_cases h2 : l ≤ Nneg
    · have htri : ‖a l‖ ≤ ‖a l - Ln‖ + ‖Ln‖ := by
        simpa [sub_add_cancel] using norm_add_le (a l - Ln) Ln
      have hlt := hNneg l h2
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hmem : l ∈ Finset.Icc Nneg Npos := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : ‖a l‖ ≤ B :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (a k)) hmem
      exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))

/-- `c₀₀⁺⁺(ℤ)`: eventually constant sequences on both `l → +∞` and `l → -∞` (line 229). -/
def IsEventuallyConst (a : ℤ → ℂ) : Prop :=
  ∃ (l₀ : ℕ) (cpos cneg : ℂ),
    (∀ l : ℤ, (l₀ : ℤ) ≤ l → a l = cpos) ∧ (∀ l : ℤ, l ≤ -(l₀ : ℤ) → a l = cneg)

/-- Definitional characterization of `IsEventuallyConst`. -/
theorem isEventuallyConst_def (a : ℤ → ℂ) :
    IsEventuallyConst a ↔ ∃ (l₀ : ℕ) (cpos cneg : ℂ),
      (∀ l : ℤ, (l₀ : ℤ) ≤ l → a l = cpos) ∧ (∀ l : ℤ, l ≤ -(l₀ : ℤ) → a l = cneg) := by
  rfl

/-- Constant sequences belong to `c₀₀⁺⁺(ℤ)`. -/
theorem isEventuallyConst_const (c : ℂ) : IsEventuallyConst (fun _ : ℤ ↦ c) :=
  ⟨0, c, c, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every eventually constant sequence is convergent (`c₀₀⁺⁺(ℤ) ⊆ c(ℤ)`). -/
theorem IsEventuallyConst.isConvergentSeq {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    IsConvergentSeq a := by
  obtain ⟨l₀, cpos, cneg, hpos, hneg⟩ := ha
  refine ⟨⟨cpos, ?_⟩, ⟨cneg, ?_⟩⟩
  · exact tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨(l₀ : ℤ), fun l hl ↦ (hpos l hl).symm⟩)
  · exact tendsto_const_nhds.congr'
      (eventually_atBot.mpr ⟨-(l₀ : ℤ), fun l hl ↦ (hneg l hl).symm⟩)

/-- Every eventually constant sequence is bounded. -/
theorem IsEventuallyConst.bounded {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C :=
  ha.isConvergentSeq.bounded

/-- `c₀₀⁺⁺(ℤ)` is closed under addition. -/
theorem IsEventuallyConst.add {a b : ℤ → ℂ} (ha : IsEventuallyConst a)
    (hb : IsEventuallyConst b) : IsEventuallyConst (fun l ↦ a l + b l) := by
  obtain ⟨la, cpa, cna, hpa, hna⟩ := ha
  obtain ⟨lb, cpb, cnb, hpb, hnb⟩ := hb
  refine ⟨max la lb, cpa + cpb, cna + cnb, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · change a l + b l = cpa + cpb
    rw [hpa l (le_trans (by exact_mod_cast le_max_left la lb) hl),
      hpb l (le_trans (by exact_mod_cast le_max_right la lb) hl)]
  · change a l + b l = cna + cnb
    rw [hna l (le_trans hl (neg_le_neg (by exact_mod_cast le_max_left la lb))),
      hnb l (le_trans hl (neg_le_neg (by exact_mod_cast le_max_right la lb)))]

/-- `c₀₀⁺⁺(ℤ)` is closed under negation. -/
theorem IsEventuallyConst.neg {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    IsEventuallyConst (fun l ↦ -a l) := by
  obtain ⟨l₀, cpos, cneg, hpos, hneg⟩ := ha
  exact ⟨l₀, -cpos, -cneg,
    fun l hl ↦ by change -a l = -cpos; rw [hpos l hl],
    fun l hl ↦ by change -a l = -cneg; rw [hneg l hl]⟩

/-- `c₀₀⁺⁺(ℤ)` is closed under scalar multiplication. -/
theorem IsEventuallyConst.smul (c : ℂ) {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    IsEventuallyConst (fun l ↦ c * a l) := by
  obtain ⟨l₀, cpos, cneg, hpos, hneg⟩ := ha
  exact ⟨l₀, c * cpos, c * cneg,
    fun l hl ↦ by change c * a l = c * cpos; rw [hpos l hl],
    fun l hl ↦ by change c * a l = c * cneg; rw [hneg l hl]⟩

/-- `c₀₀⁺⁺(ℤ)` is closed under pointwise multiplication. -/
theorem IsEventuallyConst.mul {a b : ℤ → ℂ} (ha : IsEventuallyConst a)
    (hb : IsEventuallyConst b) : IsEventuallyConst (fun l ↦ a l * b l) := by
  obtain ⟨la, cpa, cna, hpa, hna⟩ := ha
  obtain ⟨lb, cpb, cnb, hpb, hnb⟩ := hb
  refine ⟨max la lb, cpa * cpb, cna * cnb, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · change a l * b l = cpa * cpb
    rw [hpa l (le_trans (by exact_mod_cast le_max_left la lb) hl),
      hpb l (le_trans (by exact_mod_cast le_max_right la lb) hl)]
  · change a l * b l = cna * cnb
    rw [hna l (le_trans hl (neg_le_neg (by exact_mod_cast le_max_left la lb))),
      hnb l (le_trans hl (neg_le_neg (by exact_mod_cast le_max_right la lb)))]

/-- `c₀₀⁺⁺(ℤ)` is closed under complex conjugation. -/
theorem IsEventuallyConst.star {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    IsEventuallyConst (fun l ↦ Star.star (a l)) := by
  obtain ⟨l₀, cpos, cneg, hpos, hneg⟩ := ha
  exact ⟨l₀, Star.star cpos, Star.star cneg,
    fun l hl ↦ by change Star.star (a l) = Star.star cpos; rw [hpos l hl],
    fun l hl ↦ by change Star.star (a l) = Star.star cneg; rw [hneg l hl]⟩

/-- `c₀₀⁺⁺(ℤ)` is invariant under integer translations `l ↦ a (l + n)`. -/
theorem IsEventuallyConst.shift {a : ℤ → ℂ} (ha : IsEventuallyConst a) (n : ℤ) :
    IsEventuallyConst (fun l ↦ a (l + n)) := by
  obtain ⟨l₀, cpos, cneg, hpos, hneg⟩ := ha
  refine ⟨l₀ + n.natAbs, cpos, cneg, fun l hl ↦ hpos (l + n) ?_, fun l hl ↦ hneg (l + n) ?_⟩ <;>
    omega

/-- `c₀₀(ℤ)`: finitely supported sequences on `ℤ`. -/
def IsEventuallyZero (a : ℤ → ℂ) : Prop :=
  ∃ l₀ : ℕ, ∀ l : ℤ, (l₀ : ℤ) ≤ |l| → a l = 0

/-- Definitional characterization of `IsEventuallyZero`. -/
theorem isEventuallyZero_def (a : ℤ → ℂ) :
    IsEventuallyZero a ↔ ∃ l₀ : ℕ, ∀ l : ℤ, (l₀ : ℤ) ≤ |l| → a l = 0 := by
  rfl

/-- Every finitely supported sequence is eventually constant (`c₀₀(ℤ) ⊆ c₀₀⁺⁺(ℤ)`). -/
theorem IsEventuallyZero.isEventuallyConst {a : ℤ → ℂ} (ha : IsEventuallyZero a) :
    IsEventuallyConst a := by
  obtain ⟨l₀, hl₀⟩ := ha
  refine ⟨l₀, 0, 0, fun l hl ↦ hl₀ l ?_, fun l hl ↦ hl₀ l ?_⟩
  · exact le_trans hl (le_abs_self l)
  · exact le_trans (by omega) (neg_le_abs l)

/-- `c₀₀(ℤ)` is closed under addition. -/
theorem IsEventuallyZero.add {a b : ℤ → ℂ} (ha : IsEventuallyZero a) (hb : IsEventuallyZero b) :
    IsEventuallyZero (fun l ↦ a l + b l) := by
  obtain ⟨la, hla⟩ := ha
  obtain ⟨lb, hlb⟩ := hb
  refine ⟨max la lb, fun l hl ↦ ?_⟩
  change a l + b l = 0
  rw [hla l (le_trans (by exact_mod_cast le_max_left la lb) hl),
    hlb l (le_trans (by exact_mod_cast le_max_right la lb) hl), add_zero]

/-- `c₀₀(ℤ)` is closed under scalar multiplication. -/
theorem IsEventuallyZero.smul (c : ℂ) {a : ℤ → ℂ} (ha : IsEventuallyZero a) :
    IsEventuallyZero (fun l ↦ c * a l) := by
  obtain ⟨l₀, hl₀⟩ := ha
  exact ⟨l₀, fun l hl ↦ by change c * a l = 0; rw [hl₀ l hl, mul_zero]⟩

/-- `c₀₀(ℤ)` is invariant under integer shifts `l ↦ a (l + n)`. -/
theorem IsEventuallyZero.shift {a : ℤ → ℂ} (ha : IsEventuallyZero a) (n : ℤ) :
    IsEventuallyZero (fun l ↦ a (l + n)) := by
  obtain ⟨l₀, hl₀⟩ := ha
  refine ⟨l₀ + n.natAbs, fun l hl ↦ hl₀ (l + n) ?_⟩
  have hnat : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
  have h2 : |l| ≤ |l + n| + |n| := by
    simpa [add_sub_cancel_right] using abs_sub_le l (-n) 0
  omega

/-- Indicator of `ℤ_{\ge 0}` (`χ₊`). -/
def indicatorNonneg (l : ℤ) : ℂ :=
  if 0 ≤ l then 1 else 0

/-- Indicator of `ℤ_{< 0}` (`χ₋`). -/
def indicatorNeg (l : ℤ) : ℂ :=
  if l < 0 then 1 else 0

/-- `indicatorNonneg` belongs to `c₀₀⁺⁺(ℤ)`. -/
theorem isEventuallyConst_indicatorNonneg : IsEventuallyConst indicatorNonneg :=
  ⟨1, 1, 0, fun l hl ↦ by simp [indicatorNonneg, show 0 ≤ l by omega],
    fun l hl ↦ by simp [indicatorNonneg, show ¬ 0 ≤ l by omega]⟩

/-- `indicatorNeg` belongs to `c₀₀⁺⁺(ℤ)`. -/
theorem isEventuallyConst_indicatorNeg : IsEventuallyConst indicatorNeg :=
  ⟨1, 0, 1, fun l hl ↦ by simp [indicatorNeg, show ¬ l < 0 by omega],
    fun l hl ↦ by simp [indicatorNeg, show l < 0 by omega]⟩

/-- Every `a ∈ c₀₀⁺⁺(ℤ)` decomposes as `a = a₀ + cpos χ₊ + cneg χ₋` with `a₀ ∈ c₀₀(ℤ)`
(supporting the codimension-2 argument on line 371). -/
theorem IsEventuallyConst.exists_eventuallyZero_add (a : ℤ → ℂ) (ha : IsEventuallyConst a) :
    ∃ (a₀ : ℤ → ℂ) (cpos cneg : ℂ), IsEventuallyZero a₀ ∧
      ∀ l : ℤ, a l = a₀ l + cpos * indicatorNonneg l + cneg * indicatorNeg l := by
  obtain ⟨l₀, cpos, cneg, hpos, hneg⟩ := ha
  let a₀ : ℤ → ℂ := fun l ↦ a l - cpos * indicatorNonneg l - cneg * indicatorNeg l
  refine ⟨a₀, cpos, cneg, ⟨l₀ + 1, fun l hl ↦ ?_⟩, fun l ↦ by dsimp [a₀]; ring⟩
  by_cases hnonneg : 0 ≤ l
  · have hlpos : (l₀ : ℤ) ≤ l := by
      have : |l| = l := abs_of_nonneg hnonneg
      omega
    simp [a₀, indicatorNonneg, indicatorNeg, hnonneg, hpos l hlpos, show ¬ l < 0 by omega]
  · have hlneg : l ≤ -(l₀ : ℤ) := by
      have : |l| = -l := abs_of_nonpos (by omega)
      omega
    simp [a₀, indicatorNonneg, indicatorNeg, hnonneg, hneg l hlneg, show l < 0 by omega]

/-- Subspace `c₀₀(ℤ) ⊆ ℓ²(ℤ, ℂ)` of finitely supported sequences. -/
noncomputable def c00Submodule : Submodule ℂ L2Z where
  carrier := {ψ : L2Z | IsEventuallyZero (fun l : ℤ ↦ ψ l)}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply] using hx.add hy
  smul_mem' c {x} hx := by
    simpa only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hx.smul c

/-- Membership characterization for `c00Submodule`. -/
@[simp]
theorem mem_c00Submodule_iff (ψ : L2Z) :
    ψ ∈ c00Submodule ↔ IsEventuallyZero (fun l : ℤ ↦ ψ l) := by
  rfl

/-- Every basis vector `E_l` lies in `c00Submodule`. -/
theorem basisE_mem_c00Submodule (l : ℤ) : basisE l ∈ c00Submodule := by
  refine ⟨l.natAbs + 1, fun k hk ↦ ?_⟩
  change basisE l k = 0
  rw [basisE_apply]
  have hne : l ≠ k := by
    rcases le_total 0 k with hk0 | hk0
    · rw [abs_of_nonneg hk0] at hk; omega
    · rw [abs_of_nonpos hk0] at hk; omega
  simp [hne]

/-- `shiftPow n` preserves `c00Submodule`. -/
theorem shiftPow_mem_c00Submodule (n : ℤ) {ψ : L2Z} (hψ : ψ ∈ c00Submodule) :
    shiftPow n ψ ∈ c00Submodule := by
  simpa only [mem_c00Submodule_iff, shiftPow_apply, sub_eq_add_neg] using hψ.shift (-n)

/-- `diagOp a ha` preserves `c00Submodule`. -/
theorem diagOp_mem_c00Submodule (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C)
    {ψ : L2Z} (hψ : ψ ∈ c00Submodule) : diagOp a ha ψ ∈ c00Submodule := by
  rw [mem_c00Submodule_iff] at hψ ⊢
  obtain ⟨l₀, hl₀⟩ := hψ
  refine ⟨l₀, fun l hl ↦ ?_⟩
  dsimp only at hl₀ ⊢
  rw [diagOp_apply, hl₀ l hl, mul_zero]

/-- `c₀₀(ℤ)` is dense in `ℓ²(ℤ, ℂ)`. -/
theorem dense_c00Submodule : Dense (c00Submodule : Set L2Z) := by
  rw [Metric.dense_iff]
  intro ψ ε hε
  have hsum : HasSum (fun l : ℤ ↦ hilbertBasisL2Z.repr ψ l • hilbertBasisL2Z l) ψ :=
    hilbertBasisL2Z.hasSum_repr ψ
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum ε hε).exists
  refine ⟨∑ l ∈ s, hilbertBasisL2Z.repr ψ l • hilbertBasisL2Z l, ?_, ?_⟩
  · simpa [dist_comm] using hs
  · exact c00Submodule.sum_mem fun l _ ↦
      c00Submodule.smul_mem _ (by rw [hilbertBasisL2Z_apply]; exact basisE_mem_c00Submodule l)

end SequenceSpaces

end Papers.arxiv_2301_08655
