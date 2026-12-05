module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultiprojectiveElimination
public import Papers.arxiv_2303_00368.Tower

import PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Projective Closure, Elimination, and Missing-Point Bounds

This module formalizes Section 5 (items 1–4 and Remark `\label{rem:cota1}`) of
`main.tex`:

1. **Fiber homogenization and projective closure `\overline{D_P}`**:
   - `DPFiberVar m` (`z, t, Δ_i`), `DPHomogVar m` (`w, z, t, Δ_i`), fiber homogenization
     `fiberHomogenize` and dehomogenization `fiberDehomogenize`, homogenized incidence ideal
     `RadicalParam.dpIdealHomog` (`I^h`), projective closure `RadicalParam.DPBar`,
     affine chart embedding `dpToProj`, and locus at infinity `RadicalParam.DPBarInf`.
   - `dpToProj_mem_DPBar_iff`: `P.DPBar ∩ {w ≠ 0}` is exactly `dpToProj '' P.DP`.
   - `vanishing_DPBar_iff_vanishing_DP` (Cox–Little–O'Shea §8.5 Prop. 8): a fiber-homogeneous
     polynomial vanishes on `P.DPBar` iff it vanishes on `dpToProj '' P.DP`.
   - `proj_DPBar_eq_XPBar` (Cox–Little–O'Shea §8.5 Cor. 9): the projection of `P.DPBar` to `ℂ^n`
     equals `P.XPBar`, proved via multiprojective elimination
     (`Projectivization.isMultiprojClosed_image_comp_some`).
   - `missingPoints_subset_proj_DPBarInf`: `P.missingPoints ⊆ Prod.snd '' P.DPBarInf`.

2. **Principal generator of `I(AP) ∩ ℂ[x_i, t]` and leading-coefficient bound (`rem:cota1`)**:
   - `apXiTEmbed`, `RadicalParam.apXiTIdeal`, and `exists_principal_generator_apXiTIdeal`:
     for every `i : Fin n`, `P.apXiTIdeal i = Ideal.span {F}` for a nonzero
     `F : Polynomial (Polynomial ℂ)`.
   - `XPBar_diff_projAP_subset_zeroLocus_leadingCoeff`,
     `finite_XPBar_diff_projAP_of_apXiTIdeal`,
     `ncard_XPBar_diff_projAP_le_prod_natDegree`, and
     `exists_principal_generators_rem_cota1`: every point of `\overline{X(P)} \setminus \pi(AP)`
     annihilates the leading coefficients `c_{\alpha_i}(x_i)`, yielding the finite bound
     `∏ i, deg(c_{\alpha_i})`.

## Main declarations

* `Papers.«arxiv-2303.00368».DPFiberVar`, `Papers.«arxiv-2303.00368».DPHomogVar`,
  `Papers.«arxiv-2303.00368».fiberSplitEquiv`, `Papers.«arxiv-2303.00368».fiberHomogenize`,
  `Papers.«arxiv-2303.00368».fiberDehomogenize`, `Papers.«arxiv-2303.00368».dpToProj`.
* `Papers.«arxiv-2303.00368».RadicalParam.dpIdealHomog`,
  `Papers.«arxiv-2303.00368».RadicalParam.DPBar`,
  `Papers.«arxiv-2303.00368».RadicalParam.DPBarInf`.
* `Papers.«arxiv-2303.00368».RadicalParam.dpToProj_mem_DPBar_iff`,
  `Papers.«arxiv-2303.00368».RadicalParam.vanishing_DPBar_iff_vanishing_DP`,
  `Papers.«arxiv-2303.00368».RadicalParam.proj_DPBar_eq_XPBar`,
  `Papers.«arxiv-2303.00368».RadicalParam.missingPoints_subset_proj_DPBarInf`.
* `Papers.«arxiv-2303.00368».apXiTEmbed`, `Papers.«arxiv-2303.00368».RadicalParam.apXiTIdeal`,
  `Papers.«arxiv-2303.00368».RadicalParam.exists_principal_generator_apXiTIdeal`,
  `Papers.«arxiv-2303.00368».RadicalParam.XPBar_diff_projAP_subset_zeroLocus_leadingCoeff`,
  `Papers.«arxiv-2303.00368».RadicalParam.finite_XPBar_diff_projAP_of_apXiTIdeal`,
  `Papers.«arxiv-2303.00368».RadicalParam.ncard_XPBar_diff_projAP_le_prod_natDegree`,
  `Papers.«arxiv-2303.00368».RadicalParam.exists_principal_generators_rem_cota1`.

## Source correspondence

* Section 5 (`\label{sec-miss}`), items 1–4: `RadicalParam.dpIdealHomog`, `RadicalParam.DPBar`,
  `RadicalParam.DPBarInf`, `dpToProj_mem_DPBar_iff`, `vanishing_DPBar_iff_vanishing_DP`,
  `proj_DPBar_eq_XPBar`, `missingPoints_subset_proj_DPBarInf`.
* Section 5, Remark `\label{rem:cota1}`: `apXiTEmbed`, `RadicalParam.apXiTIdeal`,
  `exists_principal_generator_apXiTIdeal`, `XPBar_diff_projAP_subset_zeroLocus_leadingCoeff`,
  `finite_XPBar_diff_projAP_of_apXiTIdeal`, `ncard_XPBar_diff_projAP_le_prod_natDegree`,
  `exists_principal_generators_rem_cota1`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial
open scoped LinearAlgebra.Projectivization

public section

/-! ### 1. Fiber variables, homogenization, and dehomogenization -/

/-- Fiber variables `(z, t, Δ₀, …, Δ_{m-1})` of `DP`: `none` is `z` and `some v` is `v : TowerVar m`
(cardinality `m + 2`). -/
abbrev DPFiberVar (m : ℕ) : Type := Option (TowerVar m)

/-- Projective fiber variables `(w, z, t, Δ₀, …, Δ_{m-1})` of `ℙ^{m+2}(ℂ)`: `none` is `w` and
`some u` is `u : DPFiberVar m` (cardinality `m + 3`). -/
abbrev DPHomogVar (m : ℕ) : Type := Option (DPFiberVar m)

/-- Bijection `DPVar m n ≃ DPFiberVar m ⊕ Fin n` separating fiber variables `(z, t, Δ)` from base
coordinates `x : Fin n`. -/
@[expose]
def dpVarSplitEquiv (m n : ℕ) : DPVar m n ≃ DPFiberVar m ⊕ Fin n where
  toFun
    | none => Sum.inl none
    | some (Sum.inl v) => Sum.inl (some v)
    | some (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl none => none
    | Sum.inl (some v) => some (Sum.inl v)
    | Sum.inr j => some (Sum.inr j)
  left_inv | none => rfl | some (Sum.inl _) => rfl | some (Sum.inr _) => rfl
  right_inv | Sum.inl none => rfl | Sum.inl (some _) => rfl | Sum.inr _ => rfl

@[simp] theorem dpVarSplitEquiv_none (m n : ℕ) :
    dpVarSplitEquiv m n none = Sum.inl none := rfl
@[simp] theorem dpVarSplitEquiv_some_inl (m n : ℕ) (v : TowerVar m) :
    dpVarSplitEquiv m n (some (Sum.inl v)) = Sum.inl (some v) := rfl
@[simp] theorem dpVarSplitEquiv_some_inr (m n : ℕ) (j : Fin n) :
    dpVarSplitEquiv m n (some (Sum.inr j)) = Sum.inr j := rfl
@[simp] theorem dpVarSplitEquiv_symm_inl_none (m n : ℕ) :
    (dpVarSplitEquiv m n).symm (Sum.inl none) = none := rfl
@[simp] theorem dpVarSplitEquiv_symm_inl_some (m n : ℕ) (v : TowerVar m) :
    (dpVarSplitEquiv m n).symm (Sum.inl (some v)) = some (Sum.inl v) := rfl
@[simp] theorem dpVarSplitEquiv_symm_inr (m n : ℕ) (j : Fin n) :
    (dpVarSplitEquiv m n).symm (Sum.inr j) = some (Sum.inr j) := rfl

/-- Canonical `ℂ`-algebra isomorphism `ℂ[z, t, Δ, x] ≃ₐ[ℂ] ℂ[x][z, t, Δ]`. -/
@[expose]
noncomputable def fiberSplitEquiv (m n : ℕ) :
    MvPolynomial (DPVar m n) ℂ ≃ₐ[ℂ] MvPolynomial (DPFiberVar m) (MvPolynomial (Fin n) ℂ) :=
  (renameEquiv ℂ (dpVarSplitEquiv m n)).trans (sumAlgEquiv ℂ (DPFiberVar m) (Fin n))

theorem fiberSplitEquiv_def (m n : ℕ) :
    fiberSplitEquiv m n =
      (renameEquiv ℂ (dpVarSplitEquiv m n)).trans (sumAlgEquiv ℂ (DPFiberVar m) (Fin n)) := rfl

@[simp] theorem fiberSplitEquiv_C (m n : ℕ) (c : ℂ) :
    fiberSplitEquiv m n (C c) = C (C c) := by simp [fiberSplitEquiv_def]
@[simp] theorem fiberSplitEquiv_X_none (m n : ℕ) :
    fiberSplitEquiv m n (X (none : DPVar m n)) = X (none : DPFiberVar m) := by
  simp [fiberSplitEquiv_def]
@[simp] theorem fiberSplitEquiv_X_some_inl (m n : ℕ) (v : TowerVar m) :
    fiberSplitEquiv m n (X (some (Sum.inl v) : DPVar m n)) = X (some v : DPFiberVar m) := by
  simp [fiberSplitEquiv_def]
@[simp] theorem fiberSplitEquiv_X_some_inr (m n : ℕ) (j : Fin n) :
    fiberSplitEquiv m n (X (some (Sum.inr j) : DPVar m n)) = C (X j) := by
  simp [fiberSplitEquiv_def]

/-- Evaluates `F ∈ ℂ[x][w, z, t, Δ]` at `(v, x) ∈ (DPHomogVar m → ℂ) × ℂ^n`. -/
@[expose]
noncomputable def evalFiber {m n : ℕ} (v : DPHomogVar m → ℂ) (x : Fin n → ℂ)
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) : ℂ :=
  eval₂ (eval x) v F

theorem evalFiber_def {m n : ℕ} (v : DPHomogVar m → ℂ) (x : Fin n → ℂ)
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :
    evalFiber v x F = eval₂ (eval x) v F := rfl

/-- Bundled ring homomorphism version of `evalFiber`. -/
@[expose]
noncomputable def evalFiberHom {m n : ℕ} (v : DPHomogVar m → ℂ) (x : Fin n → ℂ) :
    MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ) →+* ℂ :=
  eval₂Hom (eval x) v

@[simp] theorem evalFiberHom_apply {m n : ℕ} (v : DPHomogVar m → ℂ) (x : Fin n → ℂ)
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :
    evalFiberHom v x F = evalFiber v x F := rfl

theorem evalFiber_eq_eval_map {m n : ℕ} (v : DPHomogVar m → ℂ) (x : Fin n → ℂ)
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :
    evalFiber v x F = eval v (map (eval x) F) := by
  rw [evalFiber_def, eval_map]

theorem evalFiber_smul {m n d : ℕ} {F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)}
    (hF : F.IsHomogeneous d) (c : ℂ) (v : DPHomogVar m → ℂ) (x : Fin n → ℂ) :
    evalFiber (c • v) x F = c ^ d * evalFiber v x F := by
  rw [evalFiber_eq_eval_map, evalFiber_eq_eval_map]
  simpa [smul_eq_mul] using (hF.map (eval x)).eval_smul c v

/-- Homogenizes `f ∈ ℂ[z, t, Δ, x]` in the fiber variables `(z, t, Δ)` using `w = none` to its
fiber total degree, producing a homogeneous polynomial in `ℂ[x][w, z, t, Δ]`. -/
@[expose]
noncomputable def fiberHomogenize {m n : ℕ} (f : MvPolynomial (DPVar m n) ℂ) :
    MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ) :=
  let g := fiberSplitEquiv m n f
  let d := g.totalDegree
  ∑ j ∈ Finset.range (d + 1), homogeneousComponent j (rename Option.some g) * X none ^ (d - j)

theorem fiberHomogenize_def {m n : ℕ} (f : MvPolynomial (DPVar m n) ℂ) :
    fiberHomogenize f =
      ∑ j ∈ Finset.range ((fiberSplitEquiv m n f).totalDegree + 1),
        homogeneousComponent j (rename Option.some (fiberSplitEquiv m n f)) *
          X (none : DPHomogVar m) ^ ((fiberSplitEquiv m n f).totalDegree - j) := rfl

/-- `fiberHomogenize f` is homogeneous in `(w, z, t, Δ)` of degree
`(fiberSplitEquiv m n f).totalDegree`. -/
theorem isHomogeneous_fiberHomogenize {m n : ℕ} (f : MvPolynomial (DPVar m n) ℂ) :
    (fiberHomogenize f).IsHomogeneous (fiberSplitEquiv m n f).totalDegree := by
  rw [fiberHomogenize_def]
  set d := (fiberSplitEquiv m n f).totalDegree
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have h := (homogeneousComponent_isHomogeneous j
    (rename Option.some (fiberSplitEquiv m n f))).mul
      (isHomogeneous_X_pow (R := MvPolynomial (Fin n) ℂ) (none : DPHomogVar m) (d - j))
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at h

/-- Dehomogenization `ℂ[x][w, z, t, Δ] →+* ℂ[z, t, Δ, x]` setting `w ↦ 1`. -/
@[expose]
noncomputable def fiberDehomogenize (m n : ℕ) :
    MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ) →+* MvPolynomial (DPVar m n) ℂ :=
  (fiberSplitEquiv m n).symm.toRingHom.comp
    (aeval (Option.elim' (1 : MvPolynomial (DPFiberVar m) (MvPolynomial (Fin n) ℂ)) X)).toRingHom

theorem fiberDehomogenize_def (m n : ℕ)
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :
    fiberDehomogenize m n F =
      (fiberSplitEquiv m n).symm
        (aeval (Option.elim' (1 : MvPolynomial (DPFiberVar m) (MvPolynomial (Fin n) ℂ)) X) F) :=
  rfl

@[simp] theorem fiberDehomogenize_X_none (m n : ℕ) :
    fiberDehomogenize m n (X (none : DPHomogVar m)) = 1 := by simp [fiberDehomogenize_def]
@[simp] theorem fiberDehomogenize_X_some_none (m n : ℕ) :
    fiberDehomogenize m n (X (some none : DPHomogVar m)) = X (none : DPVar m n) := by
  rw [fiberDehomogenize_def, aeval_X]; exact (fiberSplitEquiv m n).injective (by simp)
@[simp] theorem fiberDehomogenize_X_some_some (m n : ℕ) (v : TowerVar m) :
    fiberDehomogenize m n (X (some (some v) : DPHomogVar m)) =
      X (some (Sum.inl v) : DPVar m n) := by
  rw [fiberDehomogenize_def, aeval_X]; exact (fiberSplitEquiv m n).injective (by simp)
@[simp] theorem fiberDehomogenize_C_X (m n : ℕ) (j : Fin n) :
    fiberDehomogenize m n (C (X j)) = X (some (Sum.inr j) : DPVar m n) := by
  rw [fiberDehomogenize_def, aeval_C]; exact (fiberSplitEquiv m n).injective (by simp)
@[simp] theorem fiberDehomogenize_C_C (m n : ℕ) (c : ℂ) :
    fiberDehomogenize m n (C (C c)) = C c := by
  rw [fiberDehomogenize_def, aeval_C]; exact (fiberSplitEquiv m n).injective (by simp)

/-- Dehomogenizing `fiberHomogenize f` recovers `f`. -/
@[simp]
theorem fiberDehomogenize_fiberHomogenize {m n : ℕ} (f : MvPolynomial (DPVar m n) ℂ) :
    fiberDehomogenize m n (fiberHomogenize f) = f := by
  rw [fiberDehomogenize_def, fiberHomogenize_def]
  set g := fiberSplitEquiv m n f
  set d := g.totalDegree
  have hdeg : (rename Option.some g).totalDegree ≤ d := totalDegree_rename_le _ _
  have haev : aeval (Option.elim' (1 : MvPolynomial (DPFiberVar m) (MvPolynomial (Fin n) ℂ)) X)
      (∑ j ∈ Finset.range (d + 1),
        homogeneousComponent j (rename Option.some g) * X (none : DPHomogVar m) ^ (d - j)) = g := by
    simp only [map_sum, map_mul, map_pow, aeval_X, Option.elim'_none, one_pow, mul_one]
    rw [← map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hdeg)),
      sum_homogeneousComponent, aeval_rename]
    · exact aeval_X_left_apply g
    · intro j _ hj
      exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)
  rw [haev]; exact (fiberSplitEquiv m n).symm_apply_apply f

/-- Any fiber-homogeneous polynomial `F` of degree `d` equals `w^k * fiberHomogenize (dehom F)`. -/
theorem eq_X_none_pow_mul_fiberHomogenize {m n d : ℕ}
    {F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)} (hF : F.IsHomogeneous d) :
    ∃ k : ℕ, F = X (none : DPHomogVar m) ^ k * fiberHomogenize (fiberDehomogenize m n F) := by
  classical
  let eFib : DPFiberVar m ≃ Fin (m + 2) :=
    (Equiv.optionCongr (TowerVar.toFinEquiv m)).trans (finSuccEquiv (m + 1)).symm
  let eHom : DPHomogVar m ≃ Fin (m + 3) :=
    (Equiv.optionCongr eFib).trans (finSuccEquiv (m + 2)).symm
  let dehom : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ) →ₐ[MvPolynomial (Fin n) ℂ]
      MvPolynomial (DPFiberVar m) (MvPolynomial (Fin n) ℂ) := aeval (Option.elim' 1 X)
  have hdehom_eq : fiberSplitEquiv m n (fiberDehomogenize m n F) = dehom F := by
    rw [fiberDehomogenize_def]; exact (fiberSplitEquiv m n).apply_symm_apply _
  have hdehom_deg : (dehom F).totalDegree ≤ d := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hdeg_s : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs)
    have hmon : dehom (monomial s (F.coeff s)) =
        monomial (s.comapDomain Option.some (Option.some_injective _).injOn) (F.coeff s) := by
      rw [monomial_eq, monomial_eq, map_mul, algHom_C, Finsupp.prod_fintype _ _ (by simp),
        Finsupp.prod_fintype _ _ (by simp), map_prod, Fintype.prod_option]
      simp [dehom]
    rw [hmon]
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [← hdeg_s, Finsupp.degree_eq_sum]
    rw [Finsupp.sum_fintype (s.comapDomain Option.some (Option.some_injective _).injOn) _ (by simp)]
    have hrhs : ∑ i : DPHomogVar m, s i = s none + ∑ i : DPFiberVar m, s (some i) :=
      Fintype.sum_option (fun i : DPHomogVar m ↦ s i)
    change ∑ i : DPFiberVar m, s (some i) ≤ ∑ i : DPHomogVar m, s i
    rw [hrhs]
    exact Nat.le_add_left _ _
  let k := d - (dehom F).totalDegree
  refine ⟨k, ?_⟩
  have hR_hom : (X (none : DPHomogVar m) ^ k *
      fiberHomogenize (fiberDehomogenize m n F)).IsHomogeneous d := by
    have h1 := (isHomogeneous_X_pow (R := MvPolynomial (Fin n) ℂ) (none : DPHomogVar m) k).mul
      (isHomogeneous_fiberHomogenize (fiberDehomogenize m n F))
    rw [hdehom_eq] at h1; rwa [Nat.sub_add_cancel hdehom_deg] at h1
  have hdehom_comm : ∀ G : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ),
      TauCeti.dehomogenize (0 : Fin (m + 3)) (rename eHom G) = rename eFib (dehom G) := fun G ↦ by
    have hcomp : (TauCeti.dehomogenize (R := MvPolynomial (Fin n) ℂ) (0 : Fin (m + 3))).comp
        (rename eHom) = (rename eFib).comp dehom := by
      ext (_ | v) <;> simp [eHom, dehom]
    exact AlgHom.congr_fun hcomp G
  refine rename_injective eHom eHom.injective ?_
  refine TauCeti.dehomogenize_injOn (0 : Fin (m + 3)) d hF.rename_isHomogeneous
    hR_hom.rename_isHomogeneous ?_
  rw [hdehom_comm, hdehom_comm]
  congr 1
  rw [map_mul, map_pow, show dehom (X (none : DPHomogVar m)) = 1 by simp [dehom], one_pow, one_mul,
    ← hdehom_eq]
  have hfg : dehom (fiberHomogenize (fiberDehomogenize m n F)) =
      fiberSplitEquiv m n (fiberDehomogenize m n (fiberHomogenize (fiberDehomogenize m n F))) := by
    rw [fiberDehomogenize_def]; exact ((fiberSplitEquiv m n).apply_symm_apply _).symm
  rw [hfg, fiberDehomogenize_fiberHomogenize]

/-- Extracts affine fiber coordinates `(z, t, Δ)` from `pt : DPVar m n → ℂ`. -/
@[expose]
def dpFiberCoord {m n : ℕ} (pt : DPVar m n → ℂ) : DPFiberVar m → ℂ
  | none => pt none
  | some v => pt (some (Sum.inl v))

@[simp] theorem dpFiberCoord_none {m n : ℕ} (pt : DPVar m n → ℂ) :
    dpFiberCoord pt none = pt none := rfl
@[simp] theorem dpFiberCoord_some {m n : ℕ} (pt : DPVar m n → ℂ) (v : TowerVar m) :
    dpFiberCoord pt (some v) = pt (some (Sum.inl v)) := rfl

/-- Homogeneous fiber vector `(1, z, t, Δ)` attached to `pt : DPVar m n → ℂ`. -/
@[expose]
def dpHomogVec {m n : ℕ} (pt : DPVar m n → ℂ) : DPHomogVar m → ℂ :=
  Option.elim' 1 (dpFiberCoord pt)

@[simp] theorem dpHomogVec_none {m n : ℕ} (pt : DPVar m n → ℂ) : dpHomogVec pt none = 1 := rfl
@[simp] theorem dpHomogVec_some {m n : ℕ} (pt : DPVar m n → ℂ) (u : DPFiberVar m) :
    dpHomogVec pt (some u) = dpFiberCoord pt u := rfl

theorem dpHomogVec_ne_zero {m n : ℕ} (pt : DPVar m n → ℂ) :
    dpHomogVec pt ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)

/-- Canonical affine chart inclusion `dpToProj : ℂ^{m+n+2} → ℙ^{m+2}(ℂ) × ℂ^n`, sending
`(z, t, Δ, x) ↦ ([1 : z : t : Δ], x)`. -/
@[expose]
noncomputable def dpToProj {m n : ℕ} (pt : DPVar m n → ℂ) :
    ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ) :=
  (Projectivization.mk ℂ (dpHomogVec pt) (dpHomogVec_ne_zero pt),
    fun j ↦ pt (some (Sum.inr j)))

theorem dpToProj_def {m n : ℕ} (pt : DPVar m n → ℂ) :
    dpToProj pt = (Projectivization.mk ℂ (dpHomogVec pt) (dpHomogVec_ne_zero pt),
      fun j ↦ pt (some (Sum.inr j))) := rfl

@[simp] theorem dpToProj_snd {m n : ℕ} (pt : DPVar m n → ℂ) (j : Fin n) :
    (dpToProj pt).2 j = pt (some (Sum.inr j)) := rfl

/-- Evaluation of `fiberDehomogenize m n F` at `pt` equals `evalFiber (dpHomogVec pt) x F`. -/
theorem eval_fiberDehomogenize {m n : ℕ} (pt : DPVar m n → ℂ)
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :
    eval pt (fiberDehomogenize m n F) =
      evalFiber (dpHomogVec pt) (fun j ↦ pt (some (Sum.inr j))) F := by
  let lhs : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ) →+* ℂ :=
    (eval pt).comp (fiberDehomogenize m n)
  let rhs : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ) →+* ℂ :=
    evalFiberHom (dpHomogVec pt) (fun j ↦ pt (some (Sum.inr j)))
  change lhs F = rhs F
  suffices h : lhs = rhs from RingHom.congr_fun h F
  apply MvPolynomial.ringHom_ext
  · intro g
    suffices hC : lhs.comp C = rhs.comp C from RingHom.congr_fun hC g
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lhs, rhs, evalFiberHom]
    · intro j; simp [lhs, rhs, evalFiberHom]
  · rintro (_ | (_ | v)) <;> simp [lhs, rhs, evalFiberHom]

/-- Evaluating `fiberHomogenize f` at `(dpHomogVec pt, x)` recovers `eval pt f`. -/
theorem evalFiber_fiberHomogenize_dpHomogVec {m n : ℕ} (pt : DPVar m n → ℂ)
    (f : MvPolynomial (DPVar m n) ℂ) :
    evalFiber (dpHomogVec pt) (fun j ↦ pt (some (Sum.inr j))) (fiberHomogenize f) = eval pt f := by
  rw [← eval_fiberDehomogenize, fiberDehomogenize_fiberHomogenize]

/-! ### 2. Projective closure `DPBar`, vanishing theorem, and projective elimination -/

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

/-- The fiber-homogenized incidence ideal `I^h ⊆ ℂ[x][w, z, t, Δ]` generated by
`{fiberHomogenize f | f ∈ P.dpIdeal}` (Section 5, item 2). -/
@[expose]
noncomputable def dpIdealHomog (P : RadicalParam T n) :
    Ideal (MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :=
  Ideal.span (fiberHomogenize '' (P.dpIdeal : Set (MvPolynomial (DPVar m n) ℂ)))

theorem dpIdealHomog_def (P : RadicalParam T n) :
    P.dpIdealHomog =
      Ideal.span (fiberHomogenize '' (P.dpIdeal : Set (MvPolynomial (DPVar m n) ℂ))) := rfl

/-- The projective closure `\overline{D_P} = V(I^h)` in `ℙ^{m+2}(ℂ) × ℂ^n`
of the incidence variety `DP` (Section 5, item 3). -/
@[expose]
noncomputable def DPBar (P : RadicalParam T n) :
    Set (ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :=
  {p | ∀ f ∈ P.dpIdeal, evalFiber p.1.rep p.2 (fiberHomogenize f) = 0}

theorem DPBar_def (P : RadicalParam T n) :
    P.DPBar = {p | ∀ f ∈ P.dpIdeal, evalFiber p.1.rep p.2 (fiberHomogenize f) = 0} := rfl

@[simp]
theorem mem_DPBar_iff (P : RadicalParam T n)
    (p : ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :
    p ∈ P.DPBar ↔ ∀ f ∈ P.dpIdeal, evalFiber p.1.rep p.2 (fiberHomogenize f) = 0 := Iff.rfl

/-- Membership of `([v], x)` in `P.DPBar` is independent of the choice of nonzero representative
`v`. -/
theorem mk_mem_DPBar_iff (P : RadicalParam T n) (v : DPHomogVar m → ℂ) (hv : v ≠ 0)
    (x : Fin n → ℂ) :
    (Projectivization.mk ℂ v hv, x) ∈ P.DPBar ↔
      ∀ f ∈ P.dpIdeal, evalFiber v x (fiberHomogenize f) = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [mem_DPBar_iff]
  refine forall₂_congr fun f _ ↦ ?_
  rw [← hc, Units.smul_def, evalFiber_smul (isHomogeneous_fiberHomogenize f), mul_eq_zero,
    or_iff_right (pow_ne_zero _ c.ne_zero)]

/-- A point `(q, x)` lies in `P.DPBar` iff every polynomial `F ∈ P.dpIdealHomog` vanishes at
`(q.rep, x)`. -/
theorem mem_DPBar_iff_forall_mem_dpIdealHomog (P : RadicalParam T n)
    (p : ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :
    p ∈ P.DPBar ↔ ∀ F ∈ P.dpIdealHomog, evalFiber p.1.rep p.2 F = 0 := by
  refine ⟨fun hp F hF ↦ ?_, fun h f hf ↦ h _ (Ideal.subset_span ⟨f, hf, rfl⟩)⟩
  have hker : P.dpIdealHomog ≤ RingHom.ker (evalFiberHom p.1.rep p.2) := by
    rw [dpIdealHomog_def, Ideal.span_le]; rintro _ ⟨f, hf, rfl⟩; exact hp f hf
  exact hker hF

/-- A point `(q, x)` lies in `P.DPBar` iff every fiber-homogeneous `F ∈ P.dpIdealHomog` vanishes
at `(q.rep, x)`. -/
theorem mem_DPBar_iff_forall_isHomogeneous_mem_dpIdealHomog (P : RadicalParam T n)
    (p : ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :
    p ∈ P.DPBar ↔
      ∀ F ∈ P.dpIdealHomog, (∃ d, F.IsHomogeneous d) → evalFiber p.1.rep p.2 F = 0 :=
  ⟨fun hp F hF _ ↦ (mem_DPBar_iff_forall_mem_dpIdealHomog P p).mp hp F hF,
    fun h f hf ↦ h _ (Ideal.subset_span ⟨f, hf, rfl⟩) ⟨_, isHomogeneous_fiberHomogenize f⟩⟩

/-- The locus at infinity `\overline{D_P} \cap V(w)` (Section 5, item 4). -/
@[expose]
noncomputable def DPBarInf (P : RadicalParam T n) :
    Set (ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :=
  {p ∈ P.DPBar | p.1.rep none = 0}

theorem DPBarInf_def (P : RadicalParam T n) :
    P.DPBarInf = {p ∈ P.DPBar | p.1.rep none = 0} := rfl

@[simp]
theorem mem_DPBarInf_iff (P : RadicalParam T n)
    (p : ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :
    p ∈ P.DPBarInf ↔ p ∈ P.DPBar ∧ p.1.rep none = 0 := Iff.rfl

/-- Well-definedness of `p.1.rep none = 0` independent of homogeneous representative. -/
theorem mk_rep_none_eq_zero_iff (v : DPHomogVar m → ℂ) (hv : v ≠ 0) :
    (Projectivization.mk ℂ v hv).rep none = 0 ↔ v none = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← hc, Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right c.ne_zero]

/-- Representative-independent characterization of membership in `P.DPBarInf`. -/
theorem mk_mem_DPBarInf_iff (P : RadicalParam T n) (v : DPHomogVar m → ℂ) (hv : v ≠ 0)
    (x : Fin n → ℂ) :
    (Projectivization.mk ℂ v hv, x) ∈ P.DPBarInf ↔
      (Projectivization.mk ℂ v hv, x) ∈ P.DPBar ∧ v none = 0 := by
  rw [mem_DPBarInf_iff, mk_rep_none_eq_zero_iff]

/-- The affine chart intersection `P.DPBar ∩ {w ≠ 0}` recovers `P.DP`:
`dpToProj pt ∈ P.DPBar ↔ pt ∈ P.DP`. -/
theorem dpToProj_mem_DPBar_iff (P : RadicalParam T n) (pt : DPVar m n → ℂ) :
    dpToProj pt ∈ P.DPBar ↔ pt ∈ P.DP := by
  rw [dpToProj_def, mk_mem_DPBar_iff, DP_def, MvPolynomial.mem_zeroLocus_iff]
  refine forall₂_congr fun f _ ↦ ?_
  rw [evalFiber_fiberHomogenize_dpHomogVec, aeval_eq_eval]

/-- Every point of `P.DPBar` with `w ≠ 0` lies in the image of `dpToProj` on `P.DP`. -/
theorem mem_image_dpToProj_DP_iff (P : RadicalParam T n)
    (p : ℙ ℂ (DPHomogVar m → ℂ) × (Fin n → ℂ)) :
    p ∈ dpToProj '' P.DP ↔ p ∈ P.DPBar ∧ p.1.rep none ≠ 0 := by
  constructor
  · rintro ⟨pt, hpt, rfl⟩
    refine ⟨(dpToProj_mem_DPBar_iff P pt).mpr hpt, ?_⟩
    rw [dpToProj_def, ne_eq, mk_rep_none_eq_zero_iff, dpHomogVec_none]
    exact one_ne_zero
  · rintro ⟨hp, hw⟩
    let v := p.1.rep
    let pt : DPVar m n → ℂ :=
      Option.elim' (v (some none) / v none) (Sum.elim (fun w ↦ v (some (some w)) / v none) p.2)
    have hmk : Projectivization.mk ℂ (dpHomogVec pt) (dpHomogVec_ne_zero pt) = p.1 := by
      conv_rhs => rw [← p.1.mk_rep]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (v none) hw)⁻¹, ?_⟩
      funext u; rcases u with _ | (_ | w)
      · simp [dpHomogVec, Units.smul_def, inv_mul_cancel₀ hw, v]
      · simp [dpHomogVec, dpFiberCoord, pt, Units.smul_def, inv_mul_eq_div, v]
      · simp [dpHomogVec, dpFiberCoord, pt, Units.smul_def, inv_mul_eq_div, v]
    have hpt_eq : dpToProj pt = p := Prod.ext hmk (funext fun _ ↦ rfl)
    exact ⟨pt, (dpToProj_mem_DPBar_iff P pt).mp (hpt_eq.symm ▸ hp), hpt_eq⟩

/-- **Projective closure vanishing theorem** (Section 5, item 3; Cox–Little–O'Shea §8.5 Prop. 8):
a fiber-homogeneous polynomial `F ∈ ℂ[x][w, z, t, Δ]` vanishes on `P.DPBar` if and only if
`fiberDehomogenize m n F ∈ I(DP)` (equivalently, `F` vanishes on `dpToProj '' P.DP`). -/
theorem vanishing_DPBar_iff_vanishing_DP (P : RadicalParam T n) {d : ℕ}
    {F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)} (hF : F.IsHomogeneous d) :
    (∀ p ∈ P.DPBar, evalFiber p.1.rep p.2 F = 0) ↔
      fiberDehomogenize m n F ∈ MvPolynomial.vanishingIdeal ℂ P.DP := by
  constructor
  · intro h
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro pt hpt
    have h0 := h (dpToProj pt) ((dpToProj_mem_DPBar_iff P pt).mpr hpt)
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (dpHomogVec pt)
      (dpHomogVec_ne_zero pt)
    rw [dpToProj_def] at h0; dsimp only at h0
    rw [← hc, Units.smul_def, evalFiber_smul hF, mul_eq_zero,
      or_iff_right (pow_ne_zero _ c.ne_zero)] at h0
    rw [aeval_eq_eval, eval_fiberDehomogenize]; exact h0
  · intro hFdp p hp
    rw [DP_def, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hFdp
    obtain ⟨N, hN⟩ := Ideal.mem_radical_iff.mp hFdp
    have hN' : fiberDehomogenize m n (F ^ N) ∈ P.dpIdeal := by rwa [map_pow]
    obtain ⟨k, hk⟩ := eq_X_none_pow_mul_fiberHomogenize (hF.pow N)
    have h0 : evalFiber p.1.rep p.2 (F ^ N) = 0 := by
      rw [hk, evalFiber_def, eval₂_mul]
      change evalFiber p.1.rep p.2 (X none ^ k) *
        evalFiber p.1.rep p.2 (fiberHomogenize (fiberDehomogenize m n (F ^ N))) = 0
      rw [hp _ hN', mul_zero]
    rw [evalFiber_def, eval₂_pow] at h0
    exact eq_zero_of_pow_eq_zero h0

/-- Variant of `vanishing_DPBar_iff_vanishing_DP` phrased directly on `dpToProj '' P.DP`. -/
theorem vanishing_DPBar_iff_vanishing_image_dpToProj (P : RadicalParam T n) {d : ℕ}
    {F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)} (hF : F.IsHomogeneous d) :
    (∀ p ∈ P.DPBar, evalFiber p.1.rep p.2 F = 0) ↔
      ∀ p ∈ dpToProj '' P.DP, evalFiber p.1.rep p.2 F = 0 := by
  rw [vanishing_DPBar_iff_vanishing_DP P hF, MvPolynomial.mem_vanishingIdeal_iff]
  refine ⟨fun h _ ⟨pt, hpt, hEq⟩ ↦ hEq ▸ ?_, fun h pt hpt ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (dpHomogVec pt)
      (dpHomogVec_ne_zero pt)
    rw [dpToProj_def]; dsimp only
    rw [← hc, Units.smul_def, evalFiber_smul hF, ← eval_fiberDehomogenize, ← aeval_eq_eval,
      h pt hpt, mul_zero]
  · have h0 := h (dpToProj pt) ⟨pt, hpt, rfl⟩
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (dpHomogVec pt)
      (dpHomogVec_ne_zero pt)
    rw [dpToProj_def] at h0; dsimp only at h0
    rw [← hc, Units.smul_def, evalFiber_smul hF, mul_eq_zero,
      or_iff_right (pow_ne_zero _ c.ne_zero)] at h0
    rw [aeval_eq_eval, eval_fiberDehomogenize]; exact h0

/-- Bihomogenizes `F ∈ ℂ[x][w, z, t, Δ]` in the base `x`-variables using `Option (Fin n)`
(`none` = base homogenizing variable `u₀`, `some j` = `x_j`). -/
private noncomputable def bihomogMap {m n : ℕ}
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)) :
    MvPolynomial
      (Σ o : Option Unit, Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))) ℂ :=
  let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
  let degX : ℕ := F.support.sup fun s ↦ (F.coeff s).totalDegree
  ∑ s ∈ F.support,
    rename (fun k : Option (Fin n) ↦ (⟨some (), k⟩ :
      Σ o : Option Unit, Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))))
      (rename e.symm (MvPolynomial.projHomogenize n degX (F.coeff s))) *
      monomial (s.mapDomain (fun u : DPHomogVar m ↦ (⟨none, u⟩ :
        Σ o : Option Unit, Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))))) (1 : ℂ)

private lemma isMultihomogeneous_bihomogMap {m n d : ℕ}
    {F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ)} (hF : F.IsHomogeneous d) :
    (bihomogMap F).IsMultihomogeneous (κ := fun o : Option Unit ↦
        Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)))
      (Option.elim' d (fun _ ↦ F.support.sup fun s ↦ (F.coeff s).totalDegree)) := by
  classical
  let κ : Option Unit → Type := fun o ↦ Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))
  let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
  let degX : ℕ := F.support.sup fun s ↦ (F.coeff s).totalDegree
  rw [bihomogMap]
  refine MvPolynomial.IsMultihomogeneous.sum fun s hs ↦ ?_
  have h1 : (rename (fun k : Option (Fin n) ↦ (⟨some (), k⟩ : Σ o : Option Unit, κ o))
      (rename e.symm (MvPolynomial.projHomogenize n degX (F.coeff s)))).IsMultihomogeneous
      (κ := κ) (Option.elim' 0 (fun _ ↦ degX)) := by
    have hhom := (MvPolynomial.isHomogeneous_projHomogenize n degX (F.coeff s)).rename_isHomogeneous
      (f := e.symm)
    intro u hu o
    obtain ⟨v, rfl, hv⟩ := coeff_rename_ne_zero _ _ u (mem_support_iff.mp hu)
    rcases o with _ | ⟨⟩
    · exact Finset.sum_eq_zero fun j _ ↦
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, hk⟩; cases hk)
    · have hinj : Function.Injective (fun k : Option (Fin n) ↦ (⟨some (), k⟩ : Σ o, κ o)) :=
        fun _ _ h ↦ by cases h; rfl
      have hwt := hhom hv
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hwt
      change ∑ j : Option (Fin n),
          (v.mapDomain fun k : Option (Fin n) ↦ (⟨some (), k⟩ : Σ o, κ o)) ⟨some (), j⟩ = degX
      simp_rw [Finsupp.mapDomain_apply_of_injective hinj]
      simpa using hwt
  have h2 : (monomial (s.mapDomain (fun u : DPHomogVar m ↦ (⟨none, u⟩ : Σ o : Option Unit, κ o)))
      (1 : ℂ)).IsMultihomogeneous (κ := κ) (Option.elim' d (fun _ ↦ 0)) := by
    refine MvPolynomial.isMultihomogeneous_monomial (fun o ↦ ?_) 1
    rcases o with _ | ⟨⟩
    · have hinj : Function.Injective (fun u : DPHomogVar m ↦ (⟨none, u⟩ : Σ o, κ o)) :=
        fun _ _ h ↦ by cases h; rfl
      have hwt := hF (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hwt
      change ∑ j : DPHomogVar m,
          (s.mapDomain fun u : DPHomogVar m ↦ (⟨none, u⟩ : Σ o, κ o)) ⟨none, j⟩ = d
      simp_rw [Finsupp.mapDomain_apply_of_injective hinj]
      simpa using hwt
    · exact Finset.sum_eq_zero fun j _ ↦
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, hu⟩; cases hu)
  have hdeg_eq : Option.elim' 0 (fun _ : Unit ↦ degX) + Option.elim' d (fun _ : Unit ↦ 0) =
      Option.elim' d (fun _ : Unit ↦ degX) := by funext o; cases o <;> simp
  exact hdeg_eq ▸ h1.mul h2

private lemma eval_bihomogMap_cons_one {m n : ℕ}
    (F : MvPolynomial (DPHomogVar m) (MvPolynomial (Fin n) ℂ))
    (v : DPHomogVar m → ℂ) (x : Fin n → ℂ) :
    eval (fun p : Σ o : Option Unit, Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) ↦
        match p with
        | ⟨none, u⟩ => v u
        | ⟨some (), k⟩ => Option.elim' 1 x k)
      (bihomogMap F) = evalFiber v x F := by
  classical
  let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
  let degX : ℕ := F.support.sup fun s ↦ (F.coeff s).totalDegree
  let w : (Σ o : Option Unit, Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))) → ℂ :=
    fun p ↦ match p with | ⟨none, u⟩ => v u | ⟨some (), k⟩ => Option.elim' 1 x k
  rw [bihomogMap, map_sum, evalFiber_def, eval₂_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_mul, eval_rename, eval_rename]
  have h1 : (((w ∘ fun k : Option (Fin n) ↦ ⟨some (), k⟩) ∘ ⇑e.symm)) = Fin.cons 1 x := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, w]
  have hle : (F.coeff s).totalDegree ≤ degX :=
    Finset.le_sup (f := fun s ↦ (F.coeff s).totalDegree) hs
  change eval (((w ∘ fun k : Option (Fin n) ↦ ⟨some (), k⟩) ∘ ⇑e.symm))
      (MvPolynomial.projHomogenize n degX (F.coeff s)) * _ = _
  rw [h1, MvPolynomial.eval_projHomogenize_cons_one hle x, eval_monomial, one_mul,
    Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_fintype s (fun i k ↦ v i ^ k) (fun _ ↦ pow_zero _)]

/-- **Projective Elimination for `DPBar`** (Section 5, item 3; Cox–Little–O'Shea §8.5 Cor. 9):
the projection of `\overline{D_P} \subseteq \mathbb{P}^{m+2}(\mathbb{C}) \times \mathbb{C}^n`
onto `ℂ^n` is Zariski closed and equals `\overline{X(P)}`. -/
theorem proj_DPBar_eq_XPBar (P : RadicalParam T n) :
    Prod.snd '' P.DPBar = P.XPBar := by
  have hXP_sub : P.XP ⊆ Prod.snd '' P.DPBar := by
    rw [← P.DP_proj_eq_XP]
    rintro _ ⟨pt, hpt, rfl⟩
    exact ⟨dpToProj pt, (dpToProj_mem_DPBar_iff P pt).mpr hpt, rfl⟩
  have hsub_XPBar : Prod.snd '' P.DPBar ⊆ P.XPBar := by
    rintro x ⟨p, hp, rfl⟩
    rw [P.XPBar_eq_zeroLocus_vanishingIdeal, MvPolynomial.mem_zeroLocus_iff]
    intro g hg
    rw [Ideal.mem_comap] at hg
    have hdehom : fiberDehomogenize m n (C g) = rename (Option.some ∘ Sum.inr) g := by
      have hcomp : (fiberDehomogenize m n).comp C = (rename (Option.some ∘ Sum.inr)).toRingHom := by
        apply MvPolynomial.ringHom_ext <;> intro _ <;> simp
      exact RingHom.congr_fun hcomp g
    have h0 := (vanishing_DPBar_iff_vanishing_DP P (isHomogeneous_C _ g)).mpr
      (by rwa [hdehom]) p hp
    simpa [evalFiber_def, aeval_eq_eval] using h0
  let S : Set (MvPolynomial
      (Σ o : Option Unit, Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))) ℂ) :=
    (fun f ↦ bihomogMap (fiberHomogenize f)) '' (P.dpIdeal : Set (MvPolynomial (DPVar m n) ℂ))
  let Z : Set ((o : Option Unit) →
      ℙ ℂ (Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) → ℂ)) :=
    Projectivization.multiprojZeroLocus S
  have hZ : Projectivization.IsMultiprojClosed
      (κ := fun o : Option Unit ↦ Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n))) Z :=
    ⟨S, by rintro _ ⟨f, _, rfl⟩
           exact ⟨_, isMultihomogeneous_bihomogMap (isHomogeneous_fiberHomogenize f)⟩, rfl⟩
  have hImgClosed := Projectivization.isMultiprojClosed_image_comp_some hZ
  let imgSet : Set (ℙ ℂ (Option (Fin n) → ℂ)) :=
    (fun R : (o : Option Unit) →
      ℙ ℂ (Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) → ℂ) ↦ R (some ())) '' Z
  have hUnitSet : {Q : Unit → ℙ ℂ (Option (Fin n) → ℂ) | Q () ∈ imgSet} =
      (((fun Q i ↦ Q (some i)) :
        ((o : Option Unit) →
          ℙ ℂ (Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) → ℂ)) →
          (i : Unit) → ℙ ℂ (Option (Fin n) → ℂ)) '' Z) := by
    ext Q; simp only [Set.mem_ofPred_eq, imgSet]
    exact ⟨fun ⟨R, hRZ, hR⟩ ↦ ⟨R, hRZ, funext fun _ ↦ hR⟩,
      fun ⟨R, hRZ, hR⟩ ↦ ⟨R, hRZ, congrFun hR ()⟩⟩
  obtain ⟨Tset, hThom, hTzero⟩ :=
    Projectivization.isMultiprojClosed_unit_iff_exists_zeroLocus.mp (hUnitSet.symm ▸ hImgClosed)
  let dehomX : MvPolynomial (Option (Fin n)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (Option.elim' 1 X)
  let J : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (dehomX '' Tset)
  have hClosedEq : Prod.snd '' P.DPBar = MvPolynomial.zeroLocus ℂ J := by
    ext x
    have hx_ne : (Option.elim' (1 : ℂ) x) ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
    let qx : ℙ ℂ (Option (Fin n) → ℂ) := Projectivization.mk ℂ (Option.elim' 1 x) hx_ne
    have hqx_mem : qx ∈ imgSet ↔ x ∈ Prod.snd '' P.DPBar := by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (Option.elim' 1 x) hx_ne
      let cVec : Option Unit → ℂ := Option.elim' 1 (fun _ ↦ (c : ℂ))
      have hc_apply : ∀ j : Option (Fin n), qx.rep j = (c : ℂ) * Option.elim' 1 x j := fun j ↦ by
        have h := congrFun hc j
        simpa [qx, Units.smul_def, Pi.smul_apply, smul_eq_mul] using h.symm
      constructor
      · rintro ⟨R, hRZ, hR⟩
        refine ⟨(R none, x), fun f hf ↦ ?_, rfl⟩
        have hhom := isMultihomogeneous_bihomogMap (isHomogeneous_fiberHomogenize f)
        have h0 := (Projectivization.evalMultihomogeneousEqZero_iff_eval_rep hhom R).mp
          (hRZ _ ⟨f, hf, rfl⟩)
        have hrescale : (fun p : Σ o : Option Unit,
              Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) ↦ (R p.1).rep p.2) =
            fun p : Σ o : Option Unit,
              Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) ↦ cVec p.1 *
              (match p with | ⟨none, u⟩ => (R none).rep u
                            | ⟨some (), k⟩ => Option.elim' 1 x k) := by
          funext p; rcases p with ⟨_ | ⟨⟩, j⟩
          · simp [cVec]
          · have hR' : R (some ()) = qx := hR
            let j' : Option (Fin n) := j
            change (R (some ())).rep j' = (c : ℂ) * Option.elim' 1 x j'
            rw [hR']; exact hc_apply j'
        rw [hrescale, hhom.eval_mul cVec] at h0
        have hev := eval_bihomogMap_cons_one (fiberHomogenize f) (R none).rep x
        rw [hev] at h0
        have hprod : (∏ i : Option Unit,
            cVec i ^ Option.elim' (fiberSplitEquiv m n f).totalDegree
              (fun _ ↦ (fiberHomogenize f).support.sup fun s ↦
                ((fiberHomogenize f).coeff s).totalDegree) i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
            cases i with | none => simp [cVec] | some _ => exact pow_ne_zero _ c.ne_zero
        exact (mul_eq_zero.mp h0).resolve_left hprod
      · rintro ⟨⟨q, y⟩, hqy, rfl⟩
        let R : (o : Option Unit) →
            ℙ ℂ (Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) → ℂ) :=
          fun | none => q | some _ => qx
        refine ⟨R, ?_, rfl⟩
        rintro _ ⟨f, hf, rfl⟩
        have hhom := isMultihomogeneous_bihomogMap (isHomogeneous_fiberHomogenize f)
        rw [Projectivization.evalMultihomogeneousEqZero_iff_eval_rep hhom]
        have hrescale : (fun p : Σ o : Option Unit,
              Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) ↦ (R p.1).rep p.2) =
            fun p : Σ o : Option Unit,
              Option.elim o (DPHomogVar m) (fun _ ↦ Option (Fin n)) ↦ cVec p.1 *
              (match p with | ⟨none, u⟩ => q.rep u | ⟨some (), k⟩ => Option.elim' 1 y k) := by
          funext p; rcases p with ⟨_ | ⟨⟩, j⟩
          · change q.rep j = 1 * q.rep j; rw [one_mul]
          · change qx.rep j = (c : ℂ) * Option.elim' 1 y j; exact hc_apply j
        rw [hrescale, hhom.eval_mul cVec]
        have hev := eval_bihomogMap_cons_one (fiberHomogenize f) q.rep y
        rw [hev, hqy f hf, mul_zero]
    have hTdeg : ∀ p : Tset, (p.1).IsHomogeneous (hThom p.1 p.2).choose :=
      fun p ↦ (hThom p.1 p.2).choose_spec
    have hmk_iff : qx ∈ Projectivization.zeroLocus (fun p : Tset ↦ p.1) ↔
        ∀ p : Tset, eval (Option.elim' 1 x) p.1 = 0 :=
      Projectivization.mk_mem_zeroLocus_iff hTdeg (Option.elim' 1 x) hx_ne
    rw [← hqx_mem, hTzero, hmk_iff, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq]
    simp only [Subtype.forall, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun p _ ↦ ?_
    have hcomp : (aeval (R := ℂ) x).comp dehomX = aeval (Option.elim' 1 x) := by
      ext (_ | j) <;> simp [dehomX]
    rw [← AlgHom.comp_apply, hcomp, aeval_eq_eval]
  refine Set.Subset.antisymm hsub_XPBar ?_
  rw [XPBar_def, hClosedEq, MvPolynomial.zariskiClosure_le_zeroLocus_iff, ← hClosedEq]
  exact hXP_sub

/-- **Missing points lie in the projection of the locus at infinity** (Section 5, item 4):
`\overline{X(P)} \setminus X(P) \subseteq \pi_x(\overline{D_P} \cap V(w))`. -/
theorem missingPoints_subset_proj_DPBarInf (P : RadicalParam T n) :
    P.missingPoints ⊆ Prod.snd '' P.DPBarInf := by
  intro x hx
  rw [missingPoints_def, Set.mem_sdiff] at hx
  rcases hx with ⟨hxBar, hxXP⟩
  rw [← proj_DPBar_eq_XPBar P] at hxBar
  obtain ⟨p, hpBar, rfl⟩ := hxBar
  refine ⟨p, ⟨hpBar, ?_⟩, rfl⟩
  by_contra hw
  obtain ⟨pt, hpt, hpt_eq⟩ := (mem_image_dpToProj_DP_iff P p).mpr ⟨hpBar, hw⟩
  apply hxXP; rw [← P.DP_proj_eq_XP]
  exact ⟨pt, hpt, congrArg Prod.snd hpt_eq⟩

/-! ### 3. Principal generator of `I(AP) ∩ ℂ[x_i, t]` and Remark `rem:cota1` -/

/-- Canonical `ℂ`-algebra embedding `ℂ[x_i][t] →ₐ[ℂ] ℂ[t, Δ, x]` sending the outer variable `t` to
`X (Sum.inl .t)` and the inner coefficient variable `x_i` to `X (Sum.inr i)`.
In `Polynomial (Polynomial ℂ)`, an element `F` is written `c_α(x_i) t^α + …` with leading
coefficient `F.leadingCoeff : Polynomial ℂ` equal to `c_α(x_i)`. -/
@[expose]
noncomputable def apXiTEmbed (m n : ℕ) (i : Fin n) :
    Polynomial (Polynomial ℂ) →ₐ[ℂ] MvPolynomial (APVar m n) ℂ :=
  Polynomial.aevalTower (Polynomial.aeval (X (Sum.inr i : APVar m n))) (X (Sum.inl .t : APVar m n))

theorem apXiTEmbed_def (m n : ℕ) (i : Fin n) :
    apXiTEmbed m n i =
      Polynomial.aevalTower (Polynomial.aeval (X (Sum.inr i : APVar m n)))
        (X (Sum.inl .t : APVar m n)) := rfl

@[simp] theorem apXiTEmbed_X (m n : ℕ) (i : Fin n) :
    apXiTEmbed m n i Polynomial.X = X (Sum.inl .t : APVar m n) := by simp [apXiTEmbed_def]
@[simp] theorem apXiTEmbed_C (m n : ℕ) (i : Fin n) (p : Polynomial ℂ) :
    apXiTEmbed m n i (Polynomial.C p) = Polynomial.aeval (X (Sum.inr i : APVar m n)) p := by
  simp [apXiTEmbed_def]

/-- The elimination ideal `I(AP) ∩ ℂ[x_i, t]` viewed inside `Polynomial (Polynomial ℂ)`
(`ℂ[x_i][t]`) so that `F.leadingCoeff` is `c_α(x_i) ∈ ℂ[x_i]` (Remark `\label{rem:cota1}`). -/
@[expose]
noncomputable def apXiTIdeal (P : RadicalParam T n) (i : Fin n) :
    Ideal (Polynomial (Polynomial ℂ)) :=
  (MvPolynomial.vanishingIdeal ℂ P.AP).comap (apXiTEmbed m n i).toRingHom

theorem apXiTIdeal_def (P : RadicalParam T n) (i : Fin n) :
    P.apXiTIdeal i = (MvPolynomial.vanishingIdeal ℂ P.AP).comap (apXiTEmbed m n i).toRingHom := rfl

/-- Evaluation of `apXiTEmbed m n i F` at `y : APVar m n → ℂ` evaluates `F` at
`(y (Sum.inr i), y (Sum.inl .t))`. -/
theorem aeval_apXiTEmbed {m n : ℕ} (i : Fin n) (y : APVar m n → ℂ)
    (F : Polynomial (Polynomial ℂ)) :
    aeval y (apXiTEmbed m n i F) =
      (F.map (Polynomial.evalRingHom (y (Sum.inr i)))).eval (y (Sum.inl .t)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, apXiTEmbed_C, apXiTEmbed_X,
      map_mul, map_pow, aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.coe_evalRingHom]
    have hcomp : (aeval (R := ℂ) y).comp (Polynomial.aeval (X (Sum.inr i : APVar m n))) =
        Polynomial.aeval (y (Sum.inr i)) := by
      apply Polynomial.algHom_ext; simp
    rw [← AlgHom.comp_apply, hcomp, Polynomial.coe_aeval_eq_eval]

/-- Involutive variable-swapping isomorphism `ℂ[x][t] ≃ₐ[ℂ] ℂ[t][x]`. -/
private noncomputable def polyPolySwap :
    Polynomial (Polynomial ℂ) ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  AlgEquiv.ofAlgHom
    (Polynomial.aevalTower (Polynomial.aeval Polynomial.X) (Polynomial.C Polynomial.X))
    (Polynomial.aevalTower (Polynomial.aeval Polynomial.X) (Polynomial.C Polynomial.X))
    (by apply Polynomial.algHom_ext'
        · apply Polynomial.algHom_ext; simp
        · simp)
    (by apply Polynomial.algHom_ext'
        · apply Polynomial.algHom_ext; simp
        · simp)

private lemma polyPolySwap_X :
    polyPolySwap Polynomial.X = Polynomial.C Polynomial.X := by simp [polyPolySwap]

private lemma polyPolySwap_C (p : Polynomial ℂ) :
    polyPolySwap (Polynomial.C p) = p.map Polynomial.C := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [Polynomial.map_add, ha, hb]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    simp [polyPolySwap]

private lemma polyPolySwap_involutive (q : Polynomial (Polynomial ℂ)) :
    polyPolySwap (polyPolySwap q) = q :=
  polyPolySwap.symm_apply_apply q

private lemma apXiTEmbed_polyPolySwap_C (m n : ℕ) (i : Fin n) (p : Polynomial ℂ) :
    apXiTEmbed m n i (polyPolySwap (Polynomial.C p)) = rename Sum.inl (liftTPoly m p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
      map_pow, polyPolySwap_C, polyPolySwap_C, Polynomial.map_C, Polynomial.map_X]
    simp [liftTPoly_C, liftTPoly_X]

private lemma eval_map_polyPolySwap (q : Polynomial (Polynomial ℂ)) (a b : ℂ) :
    ((polyPolySwap q).map (Polynomial.evalRingHom a)).eval b =
      (q.map (Polynomial.evalRingHom b)).eval a := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, h₁, h₂]
  | monomial k r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyPolySwap_C, polyPolySwap_X]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.coe_evalRingHom]
    have hr : ((r.map Polynomial.C).map (Polynomial.evalRingHom a)).eval b = r.eval b := by
      rw [Polynomial.map_map]
      have hid : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
      rw [hid, Polynomial.map_id]
    rw [hr, mul_comm]

/-- Any nonzero prime ideal `Q` of `(ℂ[t])[x]` satisfying `Q ∩ ℂ[t] = 0` is principal. -/
private lemma isPrincipal_of_isPrime_comap_C_eq_bot
    {Q : Ideal (Polynomial (Polynomial ℂ))} (hQp : Q.IsPrime) (hQne : Q ≠ ⊥)
    (hQC : Q.comap Polynomial.C = ⊥) :
    ∃ h : Polynomial (Polynomial ℂ), h ≠ 0 ∧ Q = Ideal.span {h} := by
  let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  let φ : Polynomial (Polynomial ℂ) →+* Polynomial (RatFunc ℂ) := Polynomial.mapRingHom ι
  have hφ_inj : Function.Injective φ := Polynomial.map_injective ι hι_inj
  let Q' : Ideal (Polynomial (RatFunc ℂ)) := Q.map φ
  have hQ'_ne : Q' ≠ ⊥ := fun hbot ↦ hQne <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    have h0 : φ f ∈ Q' := Ideal.mem_map_of_mem φ hf
    rw [hbot, Ideal.mem_bot] at h0
    exact hφ_inj (h0.trans (map_zero φ).symm)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal Q'
  have hg_ne : g ≠ 0 := fun h0 ↦ hQ'_ne (by rw [hg, h0, Ideal.span_singleton_eq_bot])
  let gInt := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) g
  have hgInt_ne : gInt ≠ 0 := fun h0 ↦
    hg_ne ((IsFractionRing.integerNormalization_eq_zero_iff (A := Polynomial ℂ)
      (K := RatFunc ℂ)).mp h0)
  let h : Polynomial (Polynomial ℂ) := gInt.primPart
  have hprim : h.IsPrimitive := gInt.isPrimitive_primPart
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) g
  have hcont_ne : gInt.content ≠ 0 := by rwa [ne_eq, Polynomial.content_eq_zero_iff]
  have hφh_assoc : Associated (φ h) g := by
    have h2 : Polynomial.C (ι gInt.content) * φ h = Polynomial.C (ι c) * g := by
      have h1 : Polynomial.map ι gInt = c • g := hc
      rw [gInt.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C,
        Algebra.smul_def, Polynomial.algebraMap_apply] at h1
      exact h1
    obtain ⟨u1, hu1⟩ := (Ne.isUnit (mt (map_eq_zero_iff ι hι_inj).mp hcont_ne)).map Polynomial.C
    obtain ⟨u2, hu2⟩ :=
      (Ne.isUnit (mt (map_eq_zero_iff ι hι_inj).mp (nonZeroDivisors.ne_zero hc0))).map Polynomial.C
    refine ⟨u2⁻¹ * u1, mul_left_cancel₀ u2.ne_zero ?_⟩
    calc (u2 : Polynomial (RatFunc ℂ)) * (φ h * ↑(u2⁻¹ * u1))
        = (u2 * u2⁻¹ : Polynomial (RatFunc ℂ)) * ((u1 : Polynomial (RatFunc ℂ)) * φ h) := by
          rw [Units.val_mul]; ring
      _ = (u1 : Polynomial (RatFunc ℂ)) * φ h := by rw [Units.mul_inv, one_mul]
      _ = (u2 : Polynomial (RatFunc ℂ)) * g := by rw [hu1, hu2]; exact h2
  have hQ'_span : Q' = Ideal.span {φ h} := by
    rw [hg]; exact Ideal.span_singleton_eq_span_singleton.mpr hφh_assoc.symm
  have hh_mem : h ∈ Q := by
    have hφh_mem : φ h ∈ Q.map φ := by
      change φ h ∈ Q'; rw [hQ'_span]; exact Ideal.subset_span (Set.mem_singleton _)
    have hclear : ∀ z ∈ Q.map φ, ∃ d : Polynomial ℂ, d ≠ 0 ∧
        ∃ q ∈ Q, φ q = Polynomial.C (ι d) * z := fun z hz ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨q, hq, rfl⟩; exact ⟨1, one_ne_zero, q, hq, by simp⟩
      · exact ⟨1, one_ne_zero, 0, Q.zero_mem, by simp⟩
      · rintro z₁ z₂ _ _ ⟨d₁, hd₁, q₁, hq₁, h1⟩ ⟨d₂, hd₂, q₂, hq₂, h2⟩
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, Polynomial.C d₂ * q₁ + Polynomial.C d₁ * q₂,
          Q.add_mem (Q.mul_mem_left _ hq₁) (Q.mul_mem_left _ hq₂), ?_⟩
        rw [map_add, map_mul, map_mul, show φ (Polynomial.C d₂) = Polynomial.C (ι d₂) from
          Polynomial.map_C ι, show φ (Polynomial.C d₁) = Polynomial.C (ι d₁) from
          Polynomial.map_C ι, h1, h2, map_mul, Polynomial.C_mul]; ring
      · rintro r z _ ⟨d, hd, q, hq, hzq⟩
        obtain ⟨a, ha0, ha⟩ := IsLocalization.integerNormalization_spec
          (nonZeroDivisors (Polynomial ℂ)) r
        refine ⟨a * d, mul_ne_zero (nonZeroDivisors.ne_zero ha0) hd,
          IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) r * q,
          Q.mul_mem_left _ hq, ?_⟩
        rw [map_mul, hzq]
        change Polynomial.map ι (IsLocalization.integerNormalization _ r) * _ = _
        rw [ha, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul, Polynomial.C_mul,
          smul_eq_mul]; ring
    obtain ⟨d, hd, q, hq, hqd⟩ := hclear (φ h) hφh_mem
    have hEq : q = Polynomial.C d * h := hφ_inj <| by
      rw [hqd, map_mul]; exact congrArg (· * φ h) (Polynomial.map_C ι).symm
    rw [hEq] at hq
    rcases hQp.mem_or_mem hq with hdQ | hhQ
    · exfalso; have hd_bot : d ∈ Q.comap Polynomial.C := hdQ
      rw [hQC, Ideal.mem_bot] at hd_bot; exact hd hd_bot
    · exact hhQ
  refine ⟨h, hprim.ne_zero, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem Q).mpr hh_mem)⟩
  intro f hf
  rw [Ideal.mem_span_singleton]
  have hf' : φ f ∈ Ideal.span {φ h} := by rw [← hQ'_span]; exact Ideal.mem_map_of_mem φ hf
  exact hprim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc ℂ)
    (Ideal.mem_span_singleton.mp hf')

/-- In a UFD, a finite infimum of principal ideals generated by nonzero elements is principal. -/
private lemma exists_ne_zero_span_eq_finset_inf {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ F : R, F ≠ 0 ∧ s.inf (fun i ↦ Ideal.span ({f i} : Set R)) = Ideal.span {F} := by
  classical
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨G, hGne, hGeq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfane : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    let L := GCDMonoid.lcm (f a) G
    have hLne : L ≠ 0 := fun h0 ↦ by
      have hdvd : L ∣ f a * G := lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
      rw [h0, zero_dvd_iff] at hdvd; exact mul_ne_zero hfane hGne hdvd
    refine ⟨L, hLne, ?_⟩
    rw [Finset.inf_insert, hGeq]; ext x
    simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ lcm_dvd h1 h2,
      fun h ↦ ⟨(dvd_lcm_left _ _).trans h, (dvd_lcm_right _ _).trans h⟩⟩

/-- Clears the denominator `P.q i` from `F ∈ ℂ[x_i][t]` to obtain `q_i^d * F(p_i/q_i, t) ∈ ℂ[t, Δ]`.
-/
private noncomputable def clearPolyAt {m n : ℕ} {T : RadicalTower m}
    (P : RadicalParam T n) (i : Fin n) (F : Polynomial (Polynomial ℂ)) :
    MvPolynomial (TowerVar m) ℂ :=
  let F' := polyPolySwap F
  let d := F'.natDegree
  ∑ k ∈ Finset.range (d + 1), liftTPoly m (F'.coeff k) * P.p i ^ k * P.q i ^ (d - k)

private lemma aeval_clearPolyAt {m n : ℕ} {T : RadicalTower m}
    (P : RadicalParam T n) (i : Fin n) (F : Polynomial (Polynomial ℂ))
    {v : TowerVar m → ℂ} (hqi_v : aeval v (P.q i) ≠ 0) :
    aeval v (clearPolyAt P i F) =
      aeval v (P.q i) ^ (polyPolySwap F).natDegree *
        (F.map (Polynomial.evalRingHom (aeval v (P.p i) / aeval v (P.q i)))).eval (v .t) := by
  let F' := polyPolySwap F
  have hswap : (F.map (Polynomial.evalRingHom (aeval v (P.p i) / aeval v (P.q i)))).eval (v .t) =
      (F'.map (Polynomial.evalRingHom (v .t))).eval (aeval v (P.p i) / aeval v (P.q i)) := by
    have h1 := eval_map_polyPolySwap F' (aeval v (P.p i) / aeval v (P.q i)) (v .t)
    rwa [polyPolySwap_involutive] at h1
  rw [hswap, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  simp only [clearPolyAt, F', map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ F'.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcoeff : aeval v (liftTPoly m (F'.coeff k)) = (F'.coeff k).eval (v .t) := by
    have hcomp : (aeval (R := ℂ) v).comp (liftTPoly m) = Polynomial.aeval (v .t) := by
      apply Polynomial.algHom_ext; simp
    rw [← AlgHom.comp_apply, hcomp, Polynomial.coe_aeval_eq_eval]
  have hdiv : aeval v (P.q i) ^ F'.natDegree * (aeval v (P.p i) / aeval v (P.q i)) ^ k =
      aeval v (P.p i) ^ k * aeval v (P.q i) ^ (F'.natDegree - k) := by
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero k hqi_v),
      mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le, mul_comm]
  rw [hcoeff]; linear_combination (F'.coeff k).eval (v .t) * hdiv.symm

/-- Every minimal prime `𝔭` of `T.ideal` with `P.towerLcm ∉ 𝔭` yields a nonzero polynomial in
`ℂ[x_i][t]` vanishing on the `𝔭`-branch of `P`. -/
private lemma exists_nonzero_poly_in_ker_tower_frac
    {m n : ℕ} {T : RadicalTower m} (P : RadicalParam T n) (i : Fin n)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (hlcm : P.towerLcm ∉ 𝔭) :
    ∃ h : Polynomial (Polynomial ℂ), h ≠ 0 ∧
      ∀ v : TowerVar m → ℂ, (∀ g ∈ 𝔭, aeval v g = 0) → aeval v P.towerLcm ≠ 0 →
        (h.map (Polynomial.evalRingHom (aeval v (P.p i) / aeval v (P.q i)))).eval (v .t) = 0 := by
  have h𝔭Prime : 𝔭.IsPrime := h𝔭.1.1
  let R := MvPolynomial (TowerVar m) ℂ ⧸ 𝔭
  let L := FractionRing R
  let mkR : MvPolynomial (TowerVar m) ℂ →+* R := Ideal.Quotient.mk 𝔭
  let toL : MvPolynomial (TowerVar m) ℂ →+* L := (algebraMap R L).comp mkR
  have hCt_inj : Function.Injective (toL.comp (liftTPoly m).toRingHom) := by
    rw [injective_iff_map_eq_zero]; intro p hp
    have h1 : mkR (liftTPoly m p) = 0 :=
      (injective_iff_map_eq_zero (algebraMap R L)).mp (IsFractionRing.injective R L) _ hp
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have hmem : p ∈ 𝔭.comap (liftTPoly m).toRingHom := h1
    rwa [T.comap_liftTPoly_eq_bot_of_mem_minimalPrimes h𝔭, Ideal.mem_bot] at hmem
  let _ : Algebra (RatFunc ℂ) L :=
    (IsFractionRing.lift (g := toL.comp (liftTPoly m).toRingHom) hCt_inj).toAlgebra
  have hrat_alg : ∀ p : Polynomial ℂ,
      algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
        toL (liftTPoly m p) := fun p ↦ IsFractionRing.lift_algebraMap hCt_inj p
  let δ : Fin m → L := fun j ↦ toL (X (.delta j))
  have heval_eq : RadicalTower.evalTowerRatFunc L δ = toL := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [RadicalTower.evalTowerRatFunc_C]
      exact (hrat_alg (Polynomial.C c)).trans (by rw [liftTPoly_C])
    · rintro (_ | j)
      · rw [RadicalTower.evalTowerRatFunc_X_t]
        exact (hrat_alg Polynomial.X).trans (by rw [liftTPoly_X])
      · rw [RadicalTower.evalTowerRatFunc_X_delta]
  have hE0 : ∀ j : Fin m, RadicalTower.evalTowerRatFunc L δ (T.E j) = 0 := fun j ↦ by
    rw [heval_eq]
    change algebraMap R L (mkR (T.E j)) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (h𝔭.1.2 (T.E_mem_ideal j)), map_zero]
  have htoL_mem : ∀ f : MvPolynomial (TowerVar m) ℂ,
      toL f ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range δ) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← heval_eq, RadicalTower.evalTowerRatFunc_C]; exact IntermediateField.algebraMap_mem _ _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a v ha =>
      rw [map_mul]; refine mul_mem ha ?_
      cases v with
      | t =>
        rw [← heval_eq, RadicalTower.evalTowerRatFunc_X_t]
        exact IntermediateField.algebraMap_mem _ _
      | delta j => exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  let α : L := toL (P.p i) / toL (P.q i)
  have hAlg : Algebra.IsAlgebraic (RatFunc ℂ)
      (IntermediateField.adjoin (RatFunc ℂ) (Set.range δ)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨j, hj⟩ ↦
      hj ▸ isAlgebraic_iff_isIntegral.mp (T.isAlgebraic_of_tower L hE0 j)
  obtain ⟨Q, hQne, hQ0⟩ : IsAlgebraic (RatFunc ℂ) α := by
    obtain ⟨q, hq0, hqeval⟩ := hAlg.isAlgebraic ⟨α, div_mem (htoL_mem _) (htoL_mem _)⟩
    refine ⟨q, hq0, ?_⟩
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using congrArg Subtype.val hqeval
  let hSwap := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℂ)) Q
  have hhSwap_ne : hSwap ≠ 0 := fun h0 ↦
    hQne ((IsFractionRing.integerNormalization_eq_zero_iff (A := Polynomial ℂ)
      (K := RatFunc ℂ)).mp h0)
  obtain ⟨c, _, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℂ)) Q
  have hhSwap_eval : Polynomial.eval₂ (toL.comp (liftTPoly m).toRingHom) α hSwap = 0 := by
    have hcomp : (algebraMap (RatFunc ℂ) L).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
        toL.comp (liftTPoly m).toRingHom := RingHom.ext hrat_alg
    rw [← hcomp, ← Polynomial.eval₂_map, hc, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) c) *
      Polynomial.aeval α Q = 0
    rw [hQ0, mul_zero]
  let h : Polynomial (Polynomial ℂ) := polyPolySwap hSwap
  have hqi_ne : toL (P.q i) ≠ 0 := fun h0 ↦ by
    have h1 : mkR (P.q i) = 0 :=
      (injective_iff_map_eq_zero (algebraMap R L)).mp (IsFractionRing.injective R L) _ h0
    obtain ⟨u, hu⟩ := P.dvd_towerLcm i
    exact hlcm (hu ▸ 𝔭.mul_mem_right u ((Ideal.Quotient.eq_zero_iff_mem).mp h1))
  have hpoly_mem : clearPolyAt P i h ∈ 𝔭 := by
    suffices h0 : toL (clearPolyAt P i h) = 0 from
      (Ideal.Quotient.eq_zero_iff_mem).mp
        ((injective_iff_map_eq_zero (algebraMap R L)).mp (IsFractionRing.injective R L) _ h0)
    have hmul : toL (clearPolyAt P i h) =
        toL (P.q i) ^ hSwap.natDegree *
          Polynomial.eval₂ (toL.comp (liftTPoly m).toRingHom) α hSwap := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      simp only [clearPolyAt, h, polyPolySwap_involutive, map_sum, map_mul, map_pow,
        RingHom.comp_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ hSwap.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdiv : toL (P.q i) ^ hSwap.natDegree * α ^ k =
          toL (P.p i) ^ k * toL (P.q i) ^ (hSwap.natDegree - k) := by
        dsimp only [α]
        rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero k hqi_ne),
          mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le, mul_comm]
      linear_combination toL (liftTPoly m (hSwap.coeff k)) * hdiv.symm
    rw [hmul, hhSwap_eval, mul_zero]
  refine ⟨h, fun h0 ↦ hhSwap_ne (polyPolySwap.injective (h0.trans (map_zero _).symm)),
    fun v hv hlcm_v ↦ ?_⟩
  have hqi_v : aeval v (P.q i) ≠ 0 := (P.aeval_towerLcm_ne_zero_iff v).mp hlcm_v i
  have h0 : aeval v (clearPolyAt P i h) = 0 := hv _ hpoly_mem
  rw [aeval_clearPolyAt P i h hqi_v] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hqi_v)

/-- Component of `π_z(DP)` lying over a minimal prime `𝔭` of `T.ideal`. -/
private def towerComp (P : RadicalParam T n) (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) :
    Set (APVar m n → ℂ) :=
  {y | (∀ g ∈ 𝔭, aeval (fun v ↦ y (Sum.inl v)) g = 0) ∧
    aeval (fun v ↦ y (Sum.inl v)) P.towerLcm ≠ 0 ∧
    ∀ j : Fin n, y (Sum.inr j) =
      aeval (fun v ↦ y (Sum.inl v)) (P.p j) / aeval (fun v ↦ y (Sum.inl v)) (P.q j)}

/-- For each minimal prime `𝔭` of `T.ideal` with `P.towerLcm ∉ 𝔭`, the component ideal
`(I(towerComp P 𝔭)).comap (apXiTEmbed m n i)` is principal with a nonzero generator. -/
private lemma exists_principal_generator_towerComp (P : RadicalParam T n) (i : Fin n)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (hlcm : P.towerLcm ∉ 𝔭) :
    ∃ g : Polynomial (Polynomial ℂ), g ≠ 0 ∧
      (MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭)).comap (apXiTEmbed m n i).toRingHom =
        Ideal.span {g} := by
  have h𝔭Prime : 𝔭.IsPrime := h𝔭.1.1
  let I𝔭 := (MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭)).comap (apXiTEmbed m n i).toRingHom
  have hI𝔭_prime : I𝔭.IsPrime := by
    have hne : (P.towerComp 𝔭).Nonempty := by
      have hnotrad : P.towerLcm ∉ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ 𝔭) := by
        rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, h𝔭Prime.radical]
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hnotrad; push Not at hnotrad
      obtain ⟨v, hv𝔭, hvlcm⟩ := hnotrad
      exact ⟨Sum.elim v fun j ↦ aeval v (P.p j) / aeval v (P.q j), hv𝔭, hvlcm, fun _ ↦ rfl⟩
    rw [Ideal.isPrime_iff]
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hne
      have h0 := (htop.symm ▸ Submodule.mem_top : (1 : Polynomial (Polynomial ℂ)) ∈ I𝔭) y hy
      simp at h0
    · have hprod_mem : P.towerLcm * (clearPolyAt P i a * clearPolyAt P i b) ∈ 𝔭 := by
        rw [← h𝔭Prime.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
          MvPolynomial.mem_vanishingIdeal_iff]
        intro v hv
        by_cases hvlcm : aeval v P.towerLcm = 0
        · rw [map_mul, hvlcm, zero_mul]
        · have hqi_v : aeval v (P.q i) ≠ 0 := (P.aeval_towerLcm_ne_zero_iff v).mp hvlcm i
          rw [map_mul, map_mul, aeval_clearPolyAt P i a hqi_v, aeval_clearPolyAt P i b hqi_v]
          let y : APVar m n → ℂ := Sum.elim v fun j ↦ aeval v (P.p j) / aeval v (P.q j)
          have hab0 : aeval y (apXiTEmbed m n i (a * b)) = 0 := hab y ⟨hv, hvlcm, fun _ ↦ rfl⟩
          rw [aeval_apXiTEmbed, Polynomial.map_mul, Polynomial.eval_mul] at hab0
          dsimp only [y, Sum.elim_inl, Sum.elim_inr] at hab0
          linear_combination
            aeval v P.towerLcm * aeval v (P.q i) ^ (polyPolySwap a).natDegree *
              aeval v (P.q i) ^ (polyPolySwap b).natDegree * hab0
      rcases h𝔭Prime.mem_or_mem ((h𝔭Prime.mem_or_mem hprod_mem).resolve_left hlcm) with h | h
      · left; intro y hy
        change aeval y (apXiTEmbed m n i a) = 0; rw [aeval_apXiTEmbed, hy.2.2 i]
        have hqi_ne : aeval (fun v ↦ y (Sum.inl v)) (P.q i) ≠ 0 :=
          (P.aeval_towerLcm_ne_zero_iff _).mp hy.2.1 i
        have h0 := hy.1 _ h; rw [aeval_clearPolyAt P i a hqi_ne] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hqi_ne)
      · right; intro y hy
        change aeval y (apXiTEmbed m n i b) = 0; rw [aeval_apXiTEmbed, hy.2.2 i]
        have hqi_ne : aeval (fun v ↦ y (Sum.inl v)) (P.q i) ≠ 0 :=
          (P.aeval_towerLcm_ne_zero_iff _).mp hy.2.1 i
        have h0 := hy.1 _ h; rw [aeval_clearPolyAt P i b hqi_ne] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hqi_ne)
  have hI𝔭_ne : I𝔭 ≠ ⊥ := fun hbot ↦ by
    obtain ⟨h, hhne, hh0⟩ := exists_nonzero_poly_in_ker_tower_frac P i h𝔭 hlcm
    have hmem : h ∈ I𝔭 := fun y hy ↦ by
      change aeval y (apXiTEmbed m n i h) = 0; rw [aeval_apXiTEmbed, hy.2.2 i]
      exact hh0 (fun v ↦ y (Sum.inl v)) hy.1 hy.2.1
    rw [hbot, Ideal.mem_bot] at hmem; exact hhne hmem
  let Q : Ideal (Polynomial (Polynomial ℂ)) := I𝔭.map polyPolySwap.toRingHom
  have hQp : Q.IsPrime := Ideal.map_isPrime_of_equiv polyPolySwap.toRingEquiv
  have hQne : Q ≠ ⊥ := fun hbot ↦ hI𝔭_ne <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    have h0 : polyPolySwap f ∈ Q := Ideal.mem_map_of_mem _ hf
    rw [hbot, Ideal.mem_bot] at h0
    exact polyPolySwap.injective (h0.trans (map_zero polyPolySwap).symm)
  have hQC : Q.comap Polynomial.C = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp
    have hpI : polyPolySwap (Polynomial.C p) ∈ I𝔭 := by
      obtain ⟨q, hq, hqp⟩ := (Ideal.mem_map_iff_of_surjective _ polyPolySwap.surjective).mp hp
      have h1 := congrArg polyPolySwap hqp
      rw [polyPolySwap_involutive] at h1; exact h1 ▸ hq
    have hp_vanish : liftTPoly m p * P.towerLcm ∈ 𝔭 := by
      rw [← h𝔭Prime.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
        MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv
      by_cases hvlcm : aeval v P.towerLcm = 0
      · rw [map_mul, hvlcm, mul_zero]
      · let y : APVar m n → ℂ := Sum.elim v fun j ↦ aeval v (P.p j) / aeval v (P.q j)
        have h0 : aeval y (apXiTEmbed m n i (polyPolySwap (Polynomial.C p))) = 0 :=
          hpI y ⟨hv, hvlcm, fun _ ↦ rfl⟩
        rw [apXiTEmbed_polyPolySwap_C, aeval_rename] at h0
        have hy_inl : y ∘ Sum.inl = v := funext fun _ ↦ rfl
        rw [hy_inl] at h0
        rw [map_mul, h0, zero_mul]
    have hp_comap : p ∈ 𝔭.comap (liftTPoly m).toRingHom :=
      (h𝔭Prime.mem_or_mem hp_vanish).resolve_right hlcm
    rwa [T.comap_liftTPoly_eq_bot_of_mem_minimalPrimes h𝔭, Ideal.mem_bot] at hp_comap
  obtain ⟨h, hhne, hQeq⟩ := isPrincipal_of_isPrime_comap_C_eq_bot hQp hQne hQC
  refine ⟨polyPolySwap h, fun h0 ↦ hhne (polyPolySwap.injective (h0.trans (map_zero _).symm)), ?_⟩
  ext f
  have hiff : f ∈ I𝔭 ↔ polyPolySwap f ∈ Q :=
    ⟨Ideal.mem_map_of_mem _, fun hf ↦ by
      obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective _ polyPolySwap.surjective).mp hf
      exact (polyPolySwap.injective hgf) ▸ hg⟩
  rw [hiff, hQeq, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨polyPolySwap u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨polyPolySwap u, ?_⟩⟩
  · have h1 := congrArg polyPolySwap hu; rwa [polyPolySwap_involutive, map_mul] at h1
  · have h1 := congrArg polyPolySwap hu; rwa [map_mul, polyPolySwap_involutive] at h1

/-- **Principal generator of `I(AP) ∩ ℂ[x_i, t]`** (Remark `\label{rem:cota1}`):
for every coordinate `i : Fin n`, the elimination ideal `P.apXiTIdeal i` is principal and generated
by a nonzero polynomial `F : Polynomial (Polynomial ℂ)`. -/
theorem exists_principal_generator_apXiTIdeal (P : RadicalParam T n) (i : Fin n) :
    ∃ F : Polynomial (Polynomial ℂ), F ≠ 0 ∧ P.apXiTIdeal i = Ideal.span {F} := by
  classical
  let M : Set (Ideal (MvPolynomial (TowerVar m) ℂ)) :=
    {𝔭 ∈ T.ideal.minimalPrimes | P.towerLcm ∉ 𝔭}
  have hMfin : M.Finite :=
    (T.ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (TowerVar m) ℂ)).subset
      fun _ h ↦ h.1
  have hProjEq :
      (fun pt : DPVar m n → ℂ ↦ fun v : APVar m n ↦ pt (Option.some v)) '' P.DP =
        ⋃ 𝔭 ∈ M, P.towerComp 𝔭 := by
    ext y; simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨pt, hpt, rfl⟩
      rw [P.mem_DP_iff] at hpt; rcases hpt with ⟨hz, hE, hpq⟩
      have hlcm : aeval (fun v ↦ pt (some (Sum.inl v))) P.towerLcm ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero, zero_sub] at hz; exact one_ne_zero (neg_eq_zero.mp hz)
      have hq := (P.aeval_towerLcm_ne_zero_iff _).mp hlcm
      have hT : T.ideal ≤ MvPolynomial.vanishingIdeal ℂ {fun v ↦ pt (some (Sum.inl v))} := by
        rw [T.ideal_def, Ideal.span_le]; rintro _ ⟨k, rfl⟩
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mpr (hE k)
      obtain ⟨𝔭, h𝔭min, h𝔭le⟩ := Ideal.exists_minimalPrimes_le hT
      have h𝔭zero : ∀ g ∈ 𝔭, aeval (fun v ↦ pt (some (Sum.inl v))) g = 0 := fun g hg ↦
        (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp (h𝔭le hg)
      refine ⟨𝔭, ⟨h𝔭min, fun hmem ↦ hlcm (h𝔭zero P.towerLcm hmem)⟩, h𝔭zero, hlcm, fun j ↦ ?_⟩
      rw [eq_div_iff (hq j)]; exact (sub_eq_zero.mp (hpq j)).symm
    · rintro ⟨𝔭, ⟨h𝔭min, _⟩, h𝔭zero, hlcm, hy⟩
      have hq := (P.aeval_towerLcm_ne_zero_iff _).mp hlcm
      let pt : DPVar m n → ℂ := Option.elim' (aeval (fun v ↦ y (Sum.inl v)) P.towerLcm)⁻¹ y
      refine ⟨pt, (P.mem_DP_iff pt).mpr ⟨?_, fun k ↦ h𝔭zero _ (h𝔭min.1.2 (T.E_mem_ideal k)),
        fun j ↦ ?_⟩, rfl⟩
      · change (aeval (fun v ↦ y (Sum.inl v)) P.towerLcm)⁻¹ *
          aeval (fun v ↦ y (Sum.inl v)) P.towerLcm - 1 = 0
        rw [inv_mul_cancel₀ hlcm, sub_self]
      · change aeval (fun v ↦ y (Sum.inl v)) (P.p j) -
          y (Sum.inr j) * aeval (fun v ↦ y (Sum.inl v)) (P.q j) = 0
        rw [hy j, div_mul_cancel₀ _ (hq j), sub_self]
  have hIdealInf : P.apXiTIdeal i =
      hMfin.toFinset.inf fun 𝔭 ↦
        (MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭)).comap (apXiTEmbed m n i).toRingHom := by
    rw [apXiTIdeal_def, AP_def, MvPolynomial.vanishingIdeal_zariskiClosure, hProjEq]
    ext F
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.mem_vanishingIdeal_iff, Set.mem_iUnion, forall_exists_index,
      Submodule.mem_finsetInf, Set.Finite.mem_toFinset]
    exact ⟨fun h 𝔭 h𝔭 y hy ↦ h y 𝔭 h𝔭 hy, fun h y 𝔭 h𝔭 hy ↦ h 𝔭 h𝔭 y hy⟩
  choose g hg_ne hg_eq using fun 𝔭 : hMfin.toFinset ↦
    P.exists_principal_generator_towerComp i (hMfin.mem_toFinset.mp 𝔭.2).1
      (hMfin.mem_toFinset.mp 𝔭.2).2
  let gFun (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) : Polynomial (Polynomial ℂ) :=
    if h : 𝔭 ∈ hMfin.toFinset then g ⟨𝔭, h⟩ else 1
  obtain ⟨F, hFne, hFeq⟩ := exists_ne_zero_span_eq_finset_inf hMfin.toFinset gFun fun 𝔭 h ↦ by
    simp only [gFun, h, ↓reduceDIte]; exact hg_ne ⟨𝔭, h⟩
  refine ⟨F, hFne, ?_⟩
  rw [hIdealInf, ← hFeq]
  exact Finset.inf_congr rfl fun 𝔭 h𝔭 ↦ by simp only [gFun, h𝔭, ↓reduceDIte]; exact hg_eq ⟨𝔭, h𝔭⟩

/-- **Remark `\label{rem:cota1}` (superset of unliftable points)**:
for any family `F i ∈ P.apXiTIdeal i` (`i : Fin n`), every point of
`\overline{X(P)} \setminus \pi(AP)` annihilates all leading coefficients
`(F i).leadingCoeff : Polynomial ℂ`. -/
theorem XPBar_diff_projAP_subset_zeroLocus_leadingCoeff (P : RadicalParam T n)
    (F : Fin n → Polynomial (Polynomial ℂ)) (hF_mem : ∀ i : Fin n, F i ∈ P.apXiTIdeal i) :
    P.XPBar \ P.projAP ⊆
      {x : Fin n → ℂ | ∀ i : Fin n, (F i).leadingCoeff.eval (x i) = 0} ∩ P.XPBar := by
  intro x ⟨hxBar, hxAP⟩
  refine ⟨fun i ↦ ?_, hxBar⟩
  by_contra hlead_ne
  let txEmbed : Polynomial (Polynomial ℂ) →ₐ[ℂ] MvPolynomial (Option (Fin n)) ℂ :=
    Polynomial.aevalTower (Polynomial.aeval (X (some i : Option (Fin n))))
      (X (none : Option (Fin n)))
  let f : MvPolynomial (Option (Fin n)) ℂ := txEmbed (F i)
  have hf_ren : rename (RadicalTower.apTXVar m n) f = apXiTEmbed m n i (F i) := by
    have hnone : RadicalTower.apTXVar m n none = Sum.inl .t := rfl
    have hsome : RadicalTower.apTXVar m n (some i) = Sum.inr i := rfl
    have hcomp : (rename (R := ℂ) (RadicalTower.apTXVar m n)).comp txEmbed = apXiTEmbed m n i := by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext; simp [txEmbed, apXiTEmbed_def, hsome]
      · simp [txEmbed, apXiTEmbed_def, hnone]
    exact AlgHom.congr_fun hcomp (F i)
  let I_tx := (MvPolynomial.vanishingIdeal ℂ P.AP).comap (rename (RadicalTower.apTXVar m n))
  have hfI : f ∈ I_tx := by
    rw [Ideal.mem_comap]
    change rename (RadicalTower.apTXVar m n) f ∈ MvPolynomial.vanishingIdeal ℂ P.AP
    rw [hf_ren]; exact hF_mem i
  have hx_zero : x ∈ MvPolynomial.zeroLocus ℂ (I_tx.comap (rename Option.some)) := by
    rw [MvPolynomial.mem_zeroLocus_iff]; intro g hg
    have hg' : rename (Option.some ∘ Sum.inr) g ∈ MvPolynomial.vanishingIdeal ℂ P.DP := by
      have h1 : rename (RadicalTower.apTXVar m n) (rename Option.some g) ∈
          MvPolynomial.vanishingIdeal ℂ P.AP := hg
      rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename, rename_rename] at h1
      have hfn : (Option.some ∘ RadicalTower.apTXVar m n ∘ Option.some) =
          (Option.some ∘ Sum.inr : Fin n → DPVar m n) := funext fun _ ↦ rfl
      rwa [Function.comp_assoc, hfn] at h1
    rw [P.XPBar_eq_zeroLocus_vanishingIdeal, MvPolynomial.mem_zeroLocus_iff] at hxBar
    exact hxBar g hg'
  have hopt : optionEquivLeft ℂ (Fin n) f =
      (F i).map (Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ)).toRingHom := by
    have hcomp : (optionEquivLeft ℂ (Fin n)).toRingHom.comp txEmbed.toRingHom =
        Polynomial.mapRingHom (Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ)).toRingHom := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c; simp [txEmbed]
        · simp [txEmbed]
      · simp [txEmbed]
    exact RingHom.congr_fun hcomp (F i)
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) (X i : MvPolynomial (Fin n) ℂ)) := by
    let retr : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval (fun j : Fin n ↦ if j = i then Polynomial.X else 0)
    refine Function.LeftInverse.injective (g := retr) fun p ↦ ?_
    have hcomp : retr.comp (Polynomial.aeval (R := ℂ) (X i : MvPolynomial (Fin n) ℂ)) =
        AlgHom.id ℂ (Polynomial ℂ) := by apply Polynomial.algHom_ext; simp [retr]
    exact AlgHom.congr_fun hcomp p
  have hlead_eval : aeval x (optionEquivLeft ℂ (Fin n) f).leadingCoeff ≠ 0 := by
    rw [hopt, Polynomial.leadingCoeff_map_of_injective hinj]
    let emb := Polynomial.aeval (R := ℂ) (X i : MvPolynomial (Fin n) ℂ)
    have hcomp : (aeval (R := ℂ) x).comp emb = Polynomial.aeval (x i) := by
      apply Polynomial.algHom_ext; simp [emb]
    change aeval x (emb (F i).leadingCoeff) ≠ 0
    rw [← AlgHom.comp_apply, hcomp, Polynomial.coe_aeval_eq_eval]
    exact hlead_ne
  obtain ⟨t₀, ht₀⟩ := exists_mem_zeroLocus_extension hx_zero hfI hlead_eval
  obtain ⟨δ, hδ⟩ := P.exists_lift_AP_of_mem_comap_t_x ht₀
  exact hxAP ⟨Sum.elim (TowerVar.elim t₀ δ) x, hδ, rfl⟩

/-- **Remark `\label{rem:cota1}` (finiteness)**:
if `F i ∈ P.apXiTIdeal i` is nonzero for every `i : Fin n`, then `\overline{X(P)} \setminus \pi(AP)`
is finite. -/
theorem finite_XPBar_diff_projAP_of_apXiTIdeal (P : RadicalParam T n)
    (F : Fin n → Polynomial (Polynomial ℂ))
    (hF_ne : ∀ i : Fin n, F i ≠ 0) (hF_mem : ∀ i : Fin n, F i ∈ P.apXiTIdeal i) :
    Set.Finite (P.XPBar \ P.projAP) := by
  have hsub : P.XPBar \ P.projAP ⊆
      Set.univ.pi fun i : Fin n ↦ {c : ℂ | (F i).leadingCoeff.eval c = 0} := fun x hx i _ ↦
    (XPBar_diff_projAP_subset_zeroLocus_leadingCoeff P F hF_mem hx).1 i
  refine (Set.Finite.pi fun i ↦ ?_).subset hsub
  have hlead_ne := Polynomial.leadingCoeff_ne_zero.mpr (hF_ne i)
  have hroot_eq : {c : ℂ | (F i).leadingCoeff.eval c = 0} =
      ((F i).leadingCoeff.roots.toFinset : Set ℂ) := by
    ext c; simp [Polynomial.mem_roots hlead_ne, Polynomial.IsRoot]
  rw [hroot_eq]; exact Finset.finite_toSet _

/-- **Remark `\label{rem:cota1}` (cardinality bound)**:
for any nonzero family `F i ∈ P.apXiTIdeal i` (`i : Fin n`), the number of points in
`\overline{X(P)} \setminus \pi(AP)` is at most `∏ i, deg((F i).leadingCoeff)`. -/
theorem ncard_XPBar_diff_projAP_le_prod_natDegree (P : RadicalParam T n)
    (F : Fin n → Polynomial (Polynomial ℂ))
    (hF_ne : ∀ i : Fin n, F i ≠ 0) (hF_mem : ∀ i : Fin n, F i ∈ P.apXiTIdeal i) :
    (P.XPBar \ P.projAP).ncard ≤ ∏ i : Fin n, (F i).leadingCoeff.natDegree := by
  classical
  let R : Fin n → Finset ℂ := fun i ↦ (F i).leadingCoeff.roots.toFinset
  let box : Finset (Fin n → ℂ) := Fintype.piFinset R
  have hsub : P.XPBar \ P.projAP ⊆ (box : Set (Fin n → ℂ)) := by
    intro x hx; rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i
    have hlead_ne := Polynomial.leadingCoeff_ne_zero.mpr (hF_ne i)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hlead_ne, Polynomial.IsRoot]
    exact (XPBar_diff_projAP_subset_zeroLocus_leadingCoeff P F hF_mem hx).1 i
  calc (P.XPBar \ P.projAP).ncard
      ≤ (box : Set (Fin n → ℂ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet box)
    _ = box.card := Set.ncard_coe_finset box
    _ = ∏ i : Fin n, (R i).card := Fintype.card_piFinset R
    _ ≤ ∏ i : Fin n, (F i).leadingCoeff.natDegree :=
      Finset.prod_le_prod fun i _ ↦ (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

/-- **Remark `\label{rem:cota1}` (principal-generator existential form)**:
there exist nonzero principal generators `F i` of `I(AP) ∩ ℂ[x_i, t]` such that
`\overline{X(P)} \setminus \pi(AP)` lies in `{x | ∀ i, c_{\alpha_i}(x_i) = 0} ∩ \overline{X(P)}`,
is finite, and has cardinality at most `∏ i, deg(c_{\alpha_i})`. -/
theorem exists_principal_generators_rem_cota1 (P : RadicalParam T n) :
    ∃ F : Fin n → Polynomial (Polynomial ℂ),
      (∀ i : Fin n, F i ≠ 0) ∧
      (∀ i : Fin n, P.apXiTIdeal i = Ideal.span {F i}) ∧
      P.XPBar \ P.projAP ⊆
        {x : Fin n → ℂ | ∀ i : Fin n, (F i).leadingCoeff.eval (x i) = 0} ∩ P.XPBar ∧
      Set.Finite (P.XPBar \ P.projAP) ∧
      (P.XPBar \ P.projAP).ncard ≤ ∏ i : Fin n, (F i).leadingCoeff.natDegree := by
  choose F hF_ne hF_eq using P.exists_principal_generator_apXiTIdeal
  have hF_mem : ∀ i : Fin n, F i ∈ P.apXiTIdeal i := fun i ↦ by
    rw [hF_eq i]; exact Ideal.subset_span (Set.mem_singleton _)
  exact ⟨F, hF_ne, hF_eq,
    P.XPBar_diff_projAP_subset_zeroLocus_leadingCoeff F hF_mem,
    P.finite_XPBar_diff_projAP_of_apXiTIdeal F hF_ne hF_mem,
    P.ncard_XPBar_diff_projAP_le_prod_natDegree F hF_ne hF_mem⟩

end RadicalParam

end

end Papers.arxiv_2303_00368
