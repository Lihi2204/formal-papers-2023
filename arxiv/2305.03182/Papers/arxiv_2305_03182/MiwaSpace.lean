module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Faria Martins, Frank W Nijhoff, Daniel
   Riccombeni, "The Darboux-KP system as an integrable Chern-Simons multiform theory in infinite
   dimensional space", arXiv:2305.03182 (v1), https://arxiv.org/abs/2305.03182. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Analysis.Normed.Module.Alternating.Alternatization

/-!
# Miwa Coordinate Space, Coordinate Differential Forms, and Smooth $\ell^\infty$ Series Lift

Infinite-dimensional Miwa coordinate space `MiwaSpace ι := ι →₀ ℝ` with scoped $\ell^1$ norm,
coordinate differential forms `dXi` / `dXiWedge`, partial derivatives `partialXi`, the $\ell^\infty$
Banach algebra `BoundedFamily`, infinite-series $k$-forms `miwaSeriesCLM` and `extDeriv` formula,
and `IsUniformlySmoothField` for `arXiv:2305.03182v1` (Sections 1 and 3).

## Main declarations

- `MiwaSpace`, `miwaNorm`, `instNormedAddCommGroupMiwaSpace`, `instNormedSpaceMiwaSpace`
- `miwaBasisVec`, `miwaCoordCLM`, `dXi`, `dXiWedge`, `partialXi`, `partialXi_comm`,
  `fderiv_apply_eq_sum_partialXi`
- `BoundedFamily`, `boundedFamilyMk`, `boundedFamilyEvalCLM`, `boundedFamilyPrecompCLM`
- `miwaMultilinearCLM`, `miwaSeriesCLM`, `miwaPartialLiftCLM`, `extDeriv_miwaSeriesCLM`
- `IsUniformlySmoothField`
-/

public section

open ContinuousAlternatingMap
open scoped ContDiff ENNReal

namespace Papers.arxiv_2305_03182

/-- Infinite-dimensional Miwa coordinate space $\mathbb{R}^{(\iota)}$ of finitely supported
real coordinate tuples indexed by `ι`. -/
abbrev MiwaSpace (ι : Type*) := ι →₀ ℝ

section MiwaNorm

variable {ι : Type*}

/-- The $\ell^1$ norm on `MiwaSpace ι`. -/
noncomputable def miwaNorm (x : MiwaSpace ι) : ℝ := x.sum fun _ r ↦ ‖r‖
/-- Unfolding identity for `miwaNorm`. -/
theorem miwaNorm_def (x : MiwaSpace ι) : miwaNorm x = x.sum fun _ r ↦ ‖r‖ := by rfl
/-- Nonnegativity of `miwaNorm`. -/
theorem miwaNorm_nonneg (x : MiwaSpace ι) : 0 ≤ miwaNorm x :=
  Finsupp.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- Triangle inequality for `miwaNorm`. -/
theorem miwaNorm_add_le (x y : MiwaSpace ι) : miwaNorm (x + y) ≤ miwaNorm x + miwaNorm y := by
  classical
  simp only [miwaNorm]; rw [Finsupp.sum_of_support_subset (x + y) Finsupp.support_add _
    (fun _ _ ↦ norm_zero), Finsupp.sum_of_support_subset x Finset.subset_union_left _
    (fun _ _ ↦ norm_zero), Finsupp.sum_of_support_subset y Finset.subset_union_right _
    (fun _ _ ↦ norm_zero), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (x i) (y i)
/-- Homogeneity of `miwaNorm` under real scalar multiplication. -/
theorem miwaNorm_smul (c : ℝ) (x : MiwaSpace ι) : miwaNorm (c • x) = ‖c‖ * miwaNorm x := by
  classical
  simp only [miwaNorm]; rw [Finsupp.sum_of_support_subset (c • x) Finsupp.support_smul _
    (fun _ _ ↦ norm_zero), Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.coe_smul, Pi.smul_apply, norm_smul]
/-- Invariance of `miwaNorm` under negation. -/
theorem miwaNorm_neg (x : MiwaSpace ι) : miwaNorm (-x) = miwaNorm x := by
  rw [← neg_one_smul ℝ x, miwaNorm_smul, norm_neg, norm_one, one_mul]
/-- Scoped $\ell^1$ normed additive commutative group structure on `MiwaSpace ι`. -/
noncomputable scoped instance instNormedAddCommGroupMiwaSpace :
    NormedAddCommGroup (MiwaSpace ι) where
  norm := miwaNorm
  dist x y := miwaNorm (x - y)
  dist_self x := by simp [miwaNorm]
  dist_comm x y := by rw [← neg_sub y x, miwaNorm_neg]
  dist_triangle x y z := by rw [← sub_add_sub_cancel x y z]; exact miwaNorm_add_le _ _
  edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (miwaNorm_nonneg (x - y))).symm
  dist_eq x y := by rw [show -x + y = -(x - y) by abel, miwaNorm_neg]
  eq_of_dist_eq_zero {x y} hxy := by
    classical
    have hsum : ∑ i ∈ (x - y).support, ‖(x - y) i‖ = 0 := hxy
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at hsum
    ext i; by_cases hi : i ∈ (x - y).support
    · exact sub_eq_zero.mp (norm_eq_zero.mp (hsum i hi))
    · exact sub_eq_zero.mp (Finsupp.notMem_support_iff.mp hi)
/-- The scoped norm on `MiwaSpace ι` coincides with `miwaNorm`. -/
theorem norm_eq_miwaNorm (x : MiwaSpace ι) : ‖x‖ = miwaNorm x := by rfl
/-- Scoped real normed space structure on `MiwaSpace ι`. -/
noncomputable scoped instance instNormedSpaceMiwaSpace : NormedSpace ℝ (MiwaSpace ι) where
  norm_smul_le c x := (miwaNorm_smul c x).le
/-- Coordinate basis vector $e_i \in \mathrm{MiwaSpace}\ \iota$. -/
noncomputable def miwaBasisVec (i : ι) : MiwaSpace ι := Finsupp.single i 1
/-- Unfolding identity for `miwaBasisVec`. -/
theorem miwaBasisVec_def (i : ι) : miwaBasisVec i = Finsupp.single i 1 := by rfl
/-- Coordinate `i` of `miwaBasisVec i` equals `1`. -/
@[simp] theorem miwaBasisVec_apply_self (i : ι) : miwaBasisVec i i = 1 := Finsupp.single_eq_same
/-- Coordinate `j` of `miwaBasisVec i` vanishes when `i ≠ j`. -/
theorem miwaBasisVec_apply_of_ne {i j : ι} (hij : i ≠ j) : miwaBasisVec i j = 0 :=
  Finsupp.single_eq_of_ne hij.symm
/-- Support of `miwaBasisVec i` is `{i}`. -/
@[simp] theorem support_miwaBasisVec (i : ι) : (miwaBasisVec i).support = {i} := by
  simp [miwaBasisVec_def]
/-- Norm of `miwaBasisVec i` equals `1`. -/
@[simp] theorem norm_miwaBasisVec (i : ι) : ‖miwaBasisVec i‖ = 1 := by
  rw [norm_eq_miwaNorm, miwaNorm_def, miwaBasisVec_def]; simp
/-- Coordinate continuous linear functional evaluating the `i`-th Miwa coordinate. -/
noncomputable def miwaCoordCLM (i : ι) : MiwaSpace ι →L[ℝ] ℝ :=
  (Finsupp.lapply i).mkContinuous 1 fun x ↦ by
    classical
    rw [Finsupp.lapply_apply, one_mul, norm_eq_miwaNorm, miwaNorm_def]
    by_cases hi : i ∈ x.support
    · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) hi
    · rw [Finsupp.notMem_support_iff.mp hi, norm_zero]; exact miwaNorm_nonneg x
/-- Evaluation of `miwaCoordCLM i` at `x` returns `x i`. -/
@[simp] theorem miwaCoordCLM_apply (i : ι) (x : MiwaSpace ι) : miwaCoordCLM i x = x i := by rfl
/-- Evaluation of `miwaCoordCLM i` on `miwaBasisVec i` equals `1`. -/
theorem miwaCoordCLM_miwaBasisVec_self (i : ι) : miwaCoordCLM i (miwaBasisVec i) = 1 := by
  simp
/-- Evaluation of `miwaCoordCLM i` on `miwaBasisVec j` vanishes when `i ≠ j`. -/
theorem miwaCoordCLM_miwaBasisVec_of_ne {i j : ι} (hij : i ≠ j) :
    miwaCoordCLM i (miwaBasisVec j) = 0 := by
  rw [miwaCoordCLM_apply, miwaBasisVec_apply_of_ne hij.symm]
/-- Kronecker-delta evaluation of `miwaCoordCLM i` on `miwaBasisVec j`. -/
theorem miwaCoordCLM_miwaBasisVec [DecidableEq ι] (i j : ι) :
    miwaCoordCLM i (miwaBasisVec j) = if i = j then 1 else 0 := by
  rw [miwaCoordCLM_apply, miwaBasisVec_def, Finsupp.single_apply]; simp [eq_comm]
/-- Coordinate differential 1-form $\mathrm{d}\xi_i$ on `MiwaSpace ι`. -/
noncomputable def dXi (i : ι) (_x : MiwaSpace ι) : MiwaSpace ι [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (MiwaSpace ι) ℝ (0 : Fin 1) (miwaCoordCLM i)
/-- Evaluation of $\mathrm{d}\xi_i$ on a 1-tuple `v` extracts `v 0 i`. -/
@[simp] theorem dXi_apply (i : ι) (x : MiwaSpace ι) (v : Fin 1 → MiwaSpace ι) :
    dXi i x v = v 0 i := by rfl
/-- Elementary $k$-fold coordinate wedge product
$\mathrm{d}\xi_{\mathrm{idx}(0)} \wedge \cdots \wedge \mathrm{d}\xi_{\mathrm{idx}(k-1)}$. -/
noncomputable def dXiWedge : (k : ℕ) → (Fin k → ι) → MiwaSpace ι → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ
  | 0, _, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (MiwaSpace ι) (Fin 0) 1
  | k + 1, idx, x =>
      (ContinuousAlternatingMap.wedge (dXi (idx 0) x)
        (dXiWedge k (fun m ↦ idx m.succ) x)).domDomCongr (finCongr (Nat.add_comm 1 k))
/-- Degree-zero coordinate wedge product is the constant `0`-form `1`. -/
@[simp] theorem dXiWedge_zero (idx : Fin 0 → ι) (x : MiwaSpace ι) :
    dXiWedge 0 idx x = ContinuousAlternatingMap.constOfIsEmpty ℝ (MiwaSpace ι) (Fin 0) 1 := by rfl
/-- Recursive unfolding of `dXiWedge` in degree `k + 1`. -/
theorem dXiWedge_succ (k : ℕ) (idx : Fin (k + 1) → ι) (x : MiwaSpace ι) :
    dXiWedge (k + 1) idx x = (ContinuousAlternatingMap.wedge (dXi (idx 0) x)
      (dXiWedge k (fun m ↦ idx m.succ) x)).domDomCongr (finCongr (Nat.add_comm 1 k)) := by rfl
/-- In degree `1`, `dXiWedge 1 ![p] x = dXi p x`. -/
@[simp] theorem dXiWedge_one (p : ι) (x : MiwaSpace ι) : dXiWedge 1 ![p] x = dXi p x := by
  ext v; rw [dXiWedge_succ, domDomCongr_finCongr_apply, dXiWedge_zero, wedge_def,
    pairedWedge_apply_zero_right]; simp
/-- In degree `2`, `dXiWedge 2 ![p, q] x = dXi p x ∧ dXi q x`. -/
theorem dXiWedge_two (p q : ι) (x : MiwaSpace ι) :
    dXiWedge 2 ![p, q] x = ContinuousAlternatingMap.wedge (dXi p x) (dXi q x) := by
  rw [dXiWedge_succ, show (fun m : Fin 1 ↦ (![p, q] : Fin 2 → ι) m.succ) = ![q] by
    ext m; fin_cases m; rfl, dXiWedge_one,
    show finCongr (Nat.add_comm 1 1) = Equiv.refl (Fin 2) by ext; rfl, domDomCongr_refl]; rfl
/-- In degree `3`, `dXiWedge 3 ![p, q, r] x = dXi p x ∧ (dXi q x ∧ dXi r x)`. -/
theorem dXiWedge_three (p q r : ι) (x : MiwaSpace ι) :
    dXiWedge 3 ![p, q, r] x = ContinuousAlternatingMap.wedge (dXi p x)
      (ContinuousAlternatingMap.wedge (dXi q x) (dXi r x)) := by
  rw [dXiWedge_succ, show (fun m : Fin 2 ↦ (![p, q, r] : Fin 3 → ι) m.succ) = ![q, r] by
    ext m; fin_cases m <;> rfl, dXiWedge_two,
    show finCongr (Nat.add_comm 1 2) = Equiv.refl (Fin 3) by ext; rfl, domDomCongr_refl]; rfl
/-- Determinant evaluation formula for `dXiWedge`. -/
theorem dXiWedge_apply (k : ℕ) (idx : Fin k → ι) (x : MiwaSpace ι) (v : Fin k → MiwaSpace ι) :
    dXiWedge k idx x v =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin k, v (σ m) (idx m) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [dXiWedge_succ, domDomCongr_finCongr_apply, wedge_def, pairedWedge_apply]
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, ContinuousLinearMap.mul_apply',
        dXi_apply, Function.comp_apply, Units.smul_def, zsmul_eq_mul, smul_eq_mul]
      let e : Fin (1 + k) ≃ Fin (k + 1) := finCongr (Nat.add_comm 1 k)
      have he0 (ρ : Equiv.Perm (Fin (1 + k))) :
          Fin.cast (Nat.add_comm 1 k) (ρ (Fin.castAdd k 0)) = (e.permCongr ρ) 0 := by
        rw [show Fin.castAdd k (0 : Fin 1) = e.symm 0 by ext; simp [e]]; rfl
      have hes (ρ : Equiv.Perm (Fin (1 + k))) (j : Fin k) :
          Fin.cast (Nat.add_comm 1 k) (ρ (Fin.natAdd 1 j)) = (e.permCongr ρ) j.succ := by
        rw [show Fin.natAdd 1 j = e.symm j.succ by ext; simp [e]; omega]; rfl
      have hreind : (∑ ρ : Equiv.Perm (Fin (1 + k)), (Equiv.Perm.sign ρ : ℝ) *
          (v (Fin.cast (Nat.add_comm 1 k) (ρ (Fin.castAdd k 0))) (idx 0) *
            dXiWedge k (fun m ↦ idx m.succ) x
              (fun j ↦ v (Fin.cast (Nat.add_comm 1 k) (ρ (Fin.natAdd 1 j)))))) =
          ∑ σ : Equiv.Perm (Fin (k + 1)), (Equiv.Perm.sign σ : ℝ) *
            (v (σ 0) (idx 0) * dXiWedge k (fun m ↦ idx m.succ) x (fun j ↦ v (σ j.succ))) := by
        rw [← Equiv.sum_comp e.permCongr]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        have hfun : (fun j : Fin k ↦ v (Fin.cast (Nat.add_comm 1 k) (ρ (Fin.natAdd 1 j)))) =
            fun j : Fin k ↦ v ((e.permCongr ρ) j.succ) := funext fun j ↦ by rw [hes ρ j]
        rw [Equiv.Perm.sign_permCongr, he0 ρ, hfun]
      rw [hreind]; simp_rw [ih (fun m ↦ idx m.succ) x, Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hinner (τ : Equiv.Perm (Fin k)) :
          (∑ σ : Equiv.Perm (Fin (k + 1)), (Equiv.Perm.sign σ : ℝ) * (v (σ 0) (idx 0) *
            ((Equiv.Perm.sign τ : ℝ) * ∏ m : Fin k, v (σ (τ m).succ) (idx m.succ)))) =
          ∑ σ' : Equiv.Perm (Fin (k + 1)),
            (Equiv.Perm.sign σ' : ℝ) * ∏ m : Fin (k + 1), v (σ' m) (idx m) := by
        cases k with
        | zero => rw [Subsingleton.elim τ 1]; simp
        | succ m =>
            let τ' : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin'Symm 0 τ⁻¹
            have hτ'_sign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by
              simp [τ', Equiv.Perm.sign_decomposeFin'Symm]
            have hτ'_zero : τ' 0 = 0 := Equiv.Perm.decomposeFin'Symm_zero 0 τ⁻¹
            have hτ'_succ (r : Fin (m + 1)) : τ' r.succ = (τ⁻¹ r).succ :=
              (Equiv.Perm.decomposeFin'Symm_succ 0 τ⁻¹ r).trans (congr_fun Fin.succAbove_zero _)
            symm; refine Fintype.sum_bijective (· * τ') (Group.mulRight_bijective τ') _ _ fun σ ↦ ?_
            have hmul : (Equiv.Perm.sign (σ * τ') : ℝ) =
                (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) := by
              rw [map_mul, hτ'_sign, Units.val_mul, Int.cast_mul]
            have hsq : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
            rw [Fin.prod_univ_succ, hmul]
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, hτ'_zero, hτ'_succ,
              Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            linear_combination (v (σ 0) (idx 0) * (Equiv.Perm.sign σ : ℝ) *
              ∏ x : Fin (m + 1), v (σ x.succ) (idx x.succ)) * hsq.symm
      rw [Finset.sum_congr rfl fun τ _ ↦ hinner τ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
/-- Permuting the index tuple of `dXiWedge k` multiplies by the permutation sign. -/
theorem dXiWedge_comp_perm {k : ℕ} (idx : Fin k → ι) (τ : Equiv.Perm (Fin k)) (x : MiwaSpace ι) :
    dXiWedge k (idx ∘ τ) x = (Equiv.Perm.sign τ : ℝ) • dXiWedge k idx x := by
  ext v; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, dXiWedge_apply, dXiWedge_apply,
    Finset.mul_sum]
  symm; refine Fintype.sum_bijective (· * τ) (Group.mulRight_bijective τ) _ _ fun σ ↦ ?_
  have hprod : (∏ m : Fin k, v ((σ * τ) m) (idx (τ m))) = ∏ m : Fin k, v (σ m) (idx m) := by
    simpa [Equiv.Perm.coe_mul] using (Equiv.prod_comp τ fun m : Fin k ↦ v (σ m) (idx m))
  have hsign : (Equiv.Perm.sign (σ * τ) : ℝ) =
      (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  simp only [Function.comp_apply, hprod, hsign, mul_assoc]
/-- Vanishing of `dXiWedge k` whenever two coordinate indices coincide. -/
theorem dXiWedge_eq_zero_of_ne {k : ℕ} {idx : Fin k → ι} {a b : Fin k} (hab : a ≠ b)
    (h : idx a = idx b) (x : MiwaSpace ι) : dXiWedge k idx x = 0 := by
  have hc := dXiWedge_comp_perm idx (Equiv.swap a b) x
  have hcomp : idx ∘ Equiv.swap a b = idx := by
    ext m; by_cases ha : m = a
    · subst ha; simp [Equiv.swap_apply_left, h]
    · by_cases hb : m = b
      · subst hb; simp [Equiv.swap_apply_right, h]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [hcomp, Equiv.Perm.sign_swap hab] at hc
  ext v; have hv := DFunLike.congr_fun hc v
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
    ContinuousAlternatingMap.neg_apply] at hv
  change dXiWedge k idx x v = 0; linarith
/-- Vanishing of `dXiWedge k` when the index map `idx` is not injective. -/
theorem dXiWedge_eq_zero_of_not_injective {k : ℕ} {idx : Fin k → ι}
    (h : ¬ Function.Injective idx) (x : MiwaSpace ι) : dXiWedge k idx x = 0 := by
  rw [Function.Injective] at h; push Not at h
  rcases h with ⟨a, b, heq, hne⟩; exact dXiWedge_eq_zero_of_ne hne heq x
/-- Evaluating `dXiWedge k idx x` on the basis vectors `miwaBasisVec (idx m)` equals `1` when
`idx` is injective. -/
theorem dXiWedge_basis_self {k : ℕ} {idx : Fin k → ι} (hidx : Function.Injective idx)
    (x : MiwaSpace ι) : dXiWedge k idx x (fun m ↦ miwaBasisVec (idx m)) = 1 := by
  classical
  rw [dXiWedge_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp [miwaBasisVec_apply_self]
  · intro σ _ hσ
    have hne : ∃ m : Fin k, σ m ≠ m := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    rcases hne with ⟨m, hm⟩
    have hzero : miwaBasisVec (idx (σ m)) (idx m) = 0 :=
      miwaBasisVec_apply_of_ne (fun heq ↦ hm (hidx heq))
    rw [Finset.prod_eq_zero (Finset.mem_univ m) hzero, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ 1)).elim
/-- Evaluating `dXiWedge k idx x` on basis vectors `miwaBasisVec (jdx m)` vanishes if some `idx m`
does not lie in the range of `jdx`. -/
theorem dXiWedge_basis_eq_zero_of_not_mem {k : ℕ} {idx jdx : Fin k → ι}
    (h : ∃ m : Fin k, idx m ∉ Set.range jdx) (x : MiwaSpace ι) :
    dXiWedge k idx x (fun m ↦ miwaBasisVec (jdx m)) = 0 := by
  rcases h with ⟨m, hm⟩
  rw [dXiWedge_apply]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hzero : miwaBasisVec (jdx (σ m)) (idx m) = 0 :=
    miwaBasisVec_apply_of_ne (fun heq ↦ hm ⟨σ m, heq⟩)
  rw [Finset.prod_eq_zero (Finset.mem_univ m) hzero, mul_zero]
/-- Coordinate partial derivative $\partial_{\xi_i} f(x) = Df(x)(e_i)$. -/
noncomputable def partialXi (i : ι) (f : MiwaSpace ι → ℝ) (x : MiwaSpace ι) : ℝ :=
  fderiv ℝ f x (miwaBasisVec i)
/-- Unfolding identity for `partialXi`. -/
theorem partialXi_def (i : ι) (f : MiwaSpace ι → ℝ) (x : MiwaSpace ι) :
    partialXi i f x = fderiv ℝ f x (miwaBasisVec i) := by rfl
/-- Partial derivative of a constant function vanishes. -/
@[simp] theorem partialXi_const (i : ι) (c : ℝ) (x : MiwaSpace ι) :
    partialXi i (fun _ ↦ c) x = 0 := by simp [partialXi]
/-- Partial derivative of negation. -/
theorem partialXi_neg (i : ι) (f : MiwaSpace ι → ℝ) (x : MiwaSpace ι) :
    partialXi i (fun y ↦ -f y) x = -partialXi i f x := by simp [partialXi, fderiv_fun_neg]
/-- Partial derivative of the `j`-th coordinate function along $\xi_i$. -/
theorem partialXi_miwaCoord [DecidableEq ι] (i j : ι) (x : MiwaSpace ι) :
    partialXi i (fun y : MiwaSpace ι ↦ y j) x = if i = j then 1 else 0 := by
  rw [partialXi, show (fun y : MiwaSpace ι ↦ y j) = miwaCoordCLM j from rfl,
    (miwaCoordCLM j).hasFDerivAt.fderiv, miwaCoordCLM_miwaBasisVec]; simp only [eq_comm]
/-- Linearity of `partialXi i` under addition of differentiable functions. -/
theorem partialXi_add {f g : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    partialXi i (fun y ↦ f y + g y) x = partialXi i f x + partialXi i g x := by
  change fderiv ℝ (f + g) x (miwaBasisVec i) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, _root_.add_apply, ← partialXi, ← partialXi]
/-- Linearity of `partialXi i` under subtraction of differentiable functions. -/
theorem partialXi_sub {f g : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    partialXi i (fun y ↦ f y - g y) x = partialXi i f x - partialXi i g x := by
  change fderiv ℝ (f - g) x (miwaBasisVec i) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv, _root_.sub_apply, ← partialXi, ← partialXi]
/-- Linearity of `partialXi i` under scalar multiplication. -/
theorem partialXi_smul {f : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : ι) :
    partialXi i (fun y ↦ c * f y) x = c * partialXi i f x := by
  change fderiv ℝ (c • f) x (miwaBasisVec i) = _
  rw [(hf.hasFDerivAt.const_smul c).fderiv, _root_.smul_apply, smul_eq_mul, ← partialXi]
/-- Leibniz product rule for `partialXi i`. -/
theorem partialXi_mul {f g : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    partialXi i (fun y ↦ f y * g y) x = partialXi i f x * g x + f x * partialXi i g x := by
  change fderiv ℝ (f * g) x (miwaBasisVec i) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← partialXi, ← partialXi]; ring
/-- Smoothness of `partialXi i f` for $C^\infty$ functions `f` on `MiwaSpace ι`. -/
theorem contDiff_partialXi {f : MiwaSpace ι → ℝ} (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (partialXi i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (miwaBasisVec i)).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))
private lemma partialXi_eq_sndFDeriv {f : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : ContDiffAt ℝ 2 f x) (i j : ι) :
    partialXi i (partialXi j f) x = fderiv ℝ (fderiv ℝ f) x (miwaBasisVec i) (miwaBasisVec j) := by
  have hdf := (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (miwaBasisVec j)) ∘ (fderiv ℝ f)) x
    (miwaBasisVec i) = _
  rw [((ContinuousLinearMap.apply ℝ ℝ (miwaBasisVec j)).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
/-- Schwarz commutativity of mixed partial derivatives for $C^2$ functions on `MiwaSpace ι`. -/
theorem partialXi_comm {f : MiwaSpace ι → ℝ} {x : MiwaSpace ι}
    (hf : ContDiffAt ℝ 2 f x) (i j : ι) :
    partialXi i (partialXi j f) x = partialXi j (partialXi i f) x := by
  rw [partialXi_eq_sndFDeriv hf i j, partialXi_eq_sndFDeriv hf j i]
  exact hf.isSymmSndFDerivAt (by norm_num) (miwaBasisVec i) (miwaBasisVec j)
/-- Expansion of `fderiv ℝ f x v` along finitely supported Miwa coordinates `v`. -/
theorem fderiv_apply_eq_sum_partialXi {f : MiwaSpace ι → ℝ} (x v : MiwaSpace ι) :
    fderiv ℝ f x v = v.sum fun i a ↦ a * partialXi i f x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, _root_.map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : Finsupp.single i (v i) = v i • miwaBasisVec i := by
    simp [miwaBasisVec, Finsupp.smul_single]
  rw [hs, map_smul, smul_eq_mul]; rfl

end MiwaNorm

/-! ### Smooth $\ell^\infty$ Banach algebra lift and `miwaSeriesCLM` -/

/-- Banach algebra $\ell^\infty(\alpha, \mathbb{R})$ of uniformly bounded real families. -/
abbrev BoundedFamily (α : Type*) : Type _ := lp (fun _ : α ↦ ℝ) ⊤

section BoundedFamilyAPI

variable {α β ι : Type*}

/-- Construct an element of `BoundedFamily α` from a pointwise bound `|f a| ≤ C`. -/
noncomputable def boundedFamilyMk (f : α → ℝ) (C : ℝ) (hf : ∀ a, |f a| ≤ C) : BoundedFamily α :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨a, rfl⟩; simpa only [Real.norm_eq_abs] using hf a⟩⟩
/-- Coordinate evaluation of `boundedFamilyMk`. -/
@[simp] theorem boundedFamilyMk_apply (f : α → ℝ) (C : ℝ) (hf : ∀ a, |f a| ≤ C) (a : α) :
    boundedFamilyMk f C hf a = f a := by rfl
/-- Norm bound for `boundedFamilyMk` when `0 ≤ C`. -/
theorem norm_boundedFamilyMk_le {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ a, |f a| ≤ C) :
    ‖boundedFamilyMk f C hf‖ ≤ C :=
  lp.norm_le_of_forall_le hC fun a ↦ by
    simpa only [boundedFamilyMk_apply, Real.norm_eq_abs] using hf a

/-- Coordinate evaluation at `a : α` as a continuous linear functional on `BoundedFamily α`. -/
noncomputable def boundedFamilyEvalCLM (a : α) : BoundedFamily α →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : α ↦ ℝ) ⊤ a
/-- Evaluation of `boundedFamilyEvalCLM a` at `f` returns `f a`. -/
@[simp] theorem boundedFamilyEvalCLM_apply (a : α) (f : BoundedFamily α) :
    boundedFamilyEvalCLM a f = f a := by rfl

/-- Reindexing `BoundedFamily α` along `g : β → α` as a continuous linear map of norm `≤ 1`. -/
noncomputable def boundedFamilyPrecompCLM (g : β → α) :
    BoundedFamily α →L[ℝ] BoundedFamily β :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ boundedFamilyMk (fun b ↦ f (g b)) ‖f‖ fun b ↦ by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f (g b)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 fun f ↦ by
      rw [one_mul]; exact norm_boundedFamilyMk_le (norm_nonneg f) fun b ↦ by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f (g b)
/-- Coordinate evaluation of `boundedFamilyPrecompCLM g f` at `b` returns `f (g b)`. -/
@[simp] theorem boundedFamilyPrecompCLM_apply (g : β → α) (f : BoundedFamily α) (b : β) :
    boundedFamilyPrecompCLM g f b = f (g b) := by simp [boundedFamilyPrecompCLM]

private noncomputable def miwaMultilinearEval (k : ℕ) (t : BoundedFamily (Fin k → ι))
    (v : Fin k → MiwaSpace ι) : ℝ :=
  ∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v m).support), t idx * ∏ m : Fin k, v m (idx m)
private lemma miwaMultilinearEval_eq_sum_of_subset {k : ℕ} (t : BoundedFamily (Fin k → ι))
    (v : Fin k → MiwaSpace ι) (S : Fin k → Finset ι) (hS : ∀ m, (v m).support ⊆ S m) :
    miwaMultilinearEval k t v = ∑ idx ∈ Fintype.piFinset S, t idx * ∏ m : Fin k, v m (idx m) := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hS) fun idx _ hnot ↦ ?_
  rw [Fintype.mem_piFinset, not_forall] at hnot; rcases hnot with ⟨m, hm⟩
  have hzero : (∏ r : Fin k, v r (idx r)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m) (Finsupp.notMem_support_iff.mp hm)
  rw [hzero, mul_zero]
private lemma prod_update_apply {k : ℕ} [DecidableEq (Fin k)] (v : Fin k → MiwaSpace ι)
    (m : Fin k) (w : MiwaSpace ι) (idx : Fin k → ι) :
    (∏ r : Fin k, Function.update v m w r (idx r)) =
      w (idx m) * ∏ r ∈ Finset.univ.erase m, v r (idx r) := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m), Function.update_self, mul_comm]
  exact congr_arg _ (Finset.prod_congr rfl fun r hr ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])
private lemma miwaMultilinearEval_update_add {k : ℕ} (t : BoundedFamily (Fin k → ι))
    [DecidableEq (Fin k)] (v : Fin k → MiwaSpace ι) (m : Fin k) (w₁ w₂ : MiwaSpace ι) :
    miwaMultilinearEval k t (Function.update v m (w₁ + w₂)) =
      miwaMultilinearEval k t (Function.update v m w₁) +
        miwaMultilinearEval k t (Function.update v m w₂) := by
  classical
  let S : Fin k → Finset ι := Function.update (fun r ↦ (v r).support) m (w₁.support ∪ w₂.support)
  rw [miwaMultilinearEval_eq_sum_of_subset _ _ S (fun r ↦ by
      by_cases hr : r = m <;> simp [S, hr, Finsupp.support_add]),
    miwaMultilinearEval_eq_sum_of_subset _ _ S (fun r ↦ by by_cases hr : r = m <;> simp [S, hr]),
    miwaMultilinearEval_eq_sum_of_subset _ _ S (fun r ↦ by by_cases hr : r = m <;> simp [S, hr]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [prod_update_apply, prod_update_apply, prod_update_apply, Finsupp.coe_add, Pi.add_apply]; ring
private lemma miwaMultilinearEval_update_smul {k : ℕ} (t : BoundedFamily (Fin k → ι))
    [DecidableEq (Fin k)] (v : Fin k → MiwaSpace ι) (m : Fin k) (c : ℝ) (w : MiwaSpace ι) :
    miwaMultilinearEval k t (Function.update v m (c • w)) =
      c • miwaMultilinearEval k t (Function.update v m w) := by
  let S : Fin k → Finset ι := Function.update (fun r ↦ (v r).support) m w.support
  rw [smul_eq_mul,
    miwaMultilinearEval_eq_sum_of_subset _ _ S (fun r ↦ by
      by_cases hr : r = m <;> simp [S, hr, Finsupp.support_smul]),
    miwaMultilinearEval_eq_sum_of_subset _ _ S (fun r ↦ by by_cases hr : r = m <;> simp [S, hr]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [prod_update_apply, prod_update_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
private lemma abs_miwaMultilinearEval_le (k : ℕ) (t : BoundedFamily (Fin k → ι))
    (v : Fin k → MiwaSpace ι) : |miwaMultilinearEval k t v| ≤ ‖t‖ * ∏ m : Fin k, ‖v m‖ := by
  have hv (m : Fin k) : ‖v m‖ = ∑ j ∈ (v m).support, ‖v m j‖ := by
    rw [norm_eq_miwaNorm, miwaNorm_def]; rfl
  calc |miwaMultilinearEval k t v|
      ≤ ∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v m).support),
          |t idx * ∏ m : Fin k, v m (idx m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v m).support),
          ‖t‖ * ∏ m : Fin k, ‖v m (idx m)‖ := Finset.sum_le_sum fun idx _ ↦ by
        rw [abs_mul, Finset.abs_prod]
        have ht : |t idx| ≤ ‖t‖ := by
          simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero t idx
        exact mul_le_mul_of_nonneg_right ht (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = ‖t‖ * ∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v m).support),
          ∏ m : Fin k, ‖v m (idx m)‖ := (Finset.mul_sum _ _ _).symm
    _ = ‖t‖ * ∏ m : Fin k, ‖v m‖ := by simp_rw [hv, Finset.prod_univ_sum]
private noncomputable def miwaMultilinearMap (k : ℕ) (t : BoundedFamily (Fin k → ι)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ MiwaSpace ι) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := miwaMultilinearEval k t
      map_update_add' := fun {_} v m w₁ w₂ ↦ miwaMultilinearEval_update_add t v m w₁ w₂
      map_update_smul' := fun {_} v m c w ↦ miwaMultilinearEval_update_smul t v m c w }
    ‖t‖ fun v ↦ by
      simpa only [MultilinearMap.coe_mk, Real.norm_eq_abs] using abs_miwaMultilinearEval_le k t v
/-- Continuous linear map lifting `t : BoundedFamily (Fin k → ι)` to a continuous $k$-multilinear
form on `MiwaSpace ι`. -/
noncomputable def miwaMultilinearCLM (k : ℕ) :
    BoundedFamily (Fin k → ι) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ MiwaSpace ι) ℝ :=
  LinearMap.mkContinuous
    { toFun := miwaMultilinearMap k
      map_add' := fun t₁ t₂ ↦ by
        ext v; change miwaMultilinearEval k (t₁ + t₂) v =
          miwaMultilinearEval k t₁ v + miwaMultilinearEval k t₂ v
        simp [miwaMultilinearEval, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c t ↦ by
        ext v; change miwaMultilinearEval k (c • t) v = c * miwaMultilinearEval k t v
        simp [miwaMultilinearEval, mul_assoc, Finset.mul_sum] }
    1 fun t ↦ by
      rw [one_mul]; exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg t) fun v ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, miwaMultilinearMap,
          MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk, Real.norm_eq_abs]
          using abs_miwaMultilinearEval_le k t v
/-- Evaluation formula for `miwaMultilinearCLM`. -/
theorem miwaMultilinearCLM_apply (k : ℕ) (t : BoundedFamily (Fin k → ι))
    (v : Fin k → MiwaSpace ι) : miwaMultilinearCLM k t v =
      ∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v m).support),
        t idx * ∏ m : Fin k, v m (idx m) := by
  simp [miwaMultilinearCLM, miwaMultilinearMap, miwaMultilinearEval]
/-- Continuous linear map lifting `t : BoundedFamily (Fin k → ι)` to an infinite-series alternating
$k$-form on `MiwaSpace ι`. -/
noncomputable def miwaSeriesCLM (k : ℕ) :
    BoundedFamily (Fin k → ι) →L[ℝ] (MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.alternatizationCLM.comp (miwaMultilinearCLM k)
/-- Pointwise evaluation formula for `miwaSeriesCLM`. -/
theorem miwaSeriesCLM_apply (k : ℕ) (t : BoundedFamily (Fin k → ι)) (v : Fin k → MiwaSpace ι) :
    miwaSeriesCLM k t v = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) *
      ∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v (σ m)).support),
        t idx * ∏ m : Fin k, v (σ m) (idx m) := by
  simp only [miwaSeriesCLM, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.alternatizationCLM_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, miwaMultilinearCLM_apply,
    Function.comp_apply, Units.smul_def, zsmul_eq_mul]
/-- Superset evaluation of `miwaSeriesCLM k t v` via `dXiWedge k idx x v`. -/
theorem miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset {k : ℕ}
    (t : BoundedFamily (Fin k → ι)) (x : MiwaSpace ι) (v : Fin k → MiwaSpace ι)
    (S : Finset ι) (hS : ∀ m : Fin k, (v m).support ⊆ S) : miwaSeriesCLM k t v =
      ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ S), t idx * dXiWedge k idx x v := by
  rw [miwaSeriesCLM_apply]
  have h1 (σ : Equiv.Perm (Fin k)) :
      (∑ idx ∈ Fintype.piFinset (fun m : Fin k ↦ (v (σ m)).support),
        t idx * ∏ m : Fin k, v (σ m) (idx m)) =
      ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ S), t idx * ∏ m : Fin k, v (σ m) (idx m) :=
    miwaMultilinearEval_eq_sum_of_subset t (v ∘ σ) (fun _ ↦ S) fun m ↦ hS (σ m)
  simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [dXiWedge_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- On a finite index type `ι`, `miwaSeriesCLM k t` equals the finite sum over `dXiWedge k idx x`
(`\eqref{eq:gen3form}`). -/
theorem miwaSeriesCLM_eq_sum_dXiWedge [Fintype ι] (k : ℕ)
    (t : BoundedFamily (Fin k → ι)) (x : MiwaSpace ι) :
    miwaSeriesCLM k t = ∑ idx : Fin k → ι, (t idx) • dXiWedge k idx x := by
  ext v; rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset t x v Finset.univ
    (fun _ ↦ Finset.subset_univ _), Fintype.piFinset_univ]
  simp [ContinuousAlternatingMap.sum_apply, smul_eq_mul]
/-- Basis evaluation of `miwaSeriesCLM k t` equals the antisymmetrization of `t`. -/
theorem miwaSeriesCLM_basis (k : ℕ) (t : BoundedFamily (Fin k → ι)) (idx : Fin k → ι) :
    miwaSeriesCLM k t (fun m ↦ miwaBasisVec (idx m)) =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * t (idx ∘ σ) := by
  rw [miwaSeriesCLM_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsupp : (fun m : Fin k ↦ (miwaBasisVec (idx (σ m))).support) =
      fun m : Fin k ↦ {(idx ∘ σ) m} := funext fun m ↦ support_miwaBasisVec _
  rw [hsupp, Fintype.piFinset_singleton, Finset.sum_singleton]
  have hprod : (∏ m : Fin k, miwaBasisVec (idx (σ m)) ((fun m ↦ (idx ∘ σ) m) m)) = 1 :=
    Finset.prod_eq_one fun m _ ↦ miwaBasisVec_apply_self _
  rw [hprod, mul_one]
/-- When `t` is totally antisymmetric, basis evaluation of `miwaSeriesCLM k t` yields
$k!\, t(\mathrm{idx})$. -/
theorem miwaSeriesCLM_basis_of_antisymm {k : ℕ} (t : BoundedFamily (Fin k → ι))
    (ht : ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → ι),
      t (idx ∘ σ) = (Equiv.Perm.sign σ : ℝ) * t idx) (idx : Fin k → ι) :
    miwaSeriesCLM k t (fun m ↦ miwaBasisVec (idx m)) = (k.factorial : ℝ) * t idx := by
  rw [miwaSeriesCLM_basis]
  have hterm (σ : Equiv.Perm (Fin k)) : (Equiv.Perm.sign σ : ℝ) * t (idx ∘ σ) = t idx := by
    rw [ht σ idx, ← mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [hterm]; simp [Fintype.card_perm]
/-- If the antisymmetrization of `u` vanishes everywhere, then `miwaSeriesCLM k u = 0`. -/
theorem miwaSeriesCLM_eq_zero_of_antisymm_eq_zero {k : ℕ} (u : BoundedFamily (Fin k → ι))
    (hu : ∀ idx : Fin k → ι,
      ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℝ) * u (idx ∘ τ) = 0) :
    miwaSeriesCLM k u = 0 := by
  classical
  ext v; let S : Finset ι := Finset.univ.biUnion fun m : Fin k ↦ (v m).support
  have hS (m : Fin k) : (v m).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun r : Fin k ↦ (v r).support) (Finset.mem_univ m)
  have hval := miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset u 0 v S hS
  have hperm (τ : Equiv.Perm (Fin k)) : miwaSeriesCLM k u v =
      ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
        (Equiv.Perm.sign τ : ℝ) * u (idx ∘ τ) * dXiWedge k idx 0 v := by
    rw [hval]
    let eτ : (Fin k → ι) ≃ (Fin k → ι) :=
      { toFun := (· ∘ τ), invFun := (· ∘ τ.symm)
        left_inv := fun f ↦ by ext; simp, right_inv := fun f ↦ by ext; simp }
    have hbij : Finset.map eτ.toEmbedding (Fintype.piFinset (fun _ : Fin k ↦ S)) =
        Fintype.piFinset (fun _ : Fin k ↦ S) := by
      ext idx; simp only [Finset.mem_map_equiv, Fintype.mem_piFinset, eτ, Equiv.coe_fn_symm_mk,
        Function.comp_apply]
      exact ⟨fun h m ↦ by simpa using h (τ m), fun h m ↦ h (τ.symm m)⟩
    conv_lhs => rw [← hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    change u (idx ∘ τ) * dXiWedge k (idx ∘ τ) 0 v = _
    rw [dXiWedge_comp_perm idx τ 0, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  have hsum_τ : (k.factorial : ℝ) * miwaSeriesCLM k u v = 0 := by
    have hconst : (∑ _τ : Equiv.Perm (Fin k), miwaSeriesCLM k u v) =
        (k.factorial : ℝ) * miwaSeriesCLM k u v := by simp [Fintype.card_perm]
    rw [← hconst]
    trans ∑ τ : Equiv.Perm (Fin k), ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
        (Equiv.Perm.sign τ : ℝ) * u (idx ∘ τ) * dXiWedge k idx 0 v
    · exact Finset.sum_congr rfl fun τ _ ↦ hperm τ
    · rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun idx _ ↦ by rw [← Finset.sum_mul, hu idx, zero_mul]
  exact (mul_eq_zero.mp hsum_τ).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
private lemma abs_apply_miwaBasisVec_le (L : MiwaSpace ι →L[ℝ] BoundedFamily α) (p : ι × α) :
    |L (miwaBasisVec p.1) p.2| ≤ ‖L‖ := by
  calc |L (miwaBasisVec p.1) p.2|
      ≤ ‖L (miwaBasisVec p.1)‖ := by
        simpa only [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (L (miwaBasisVec p.1)) p.2
    _ ≤ ‖L‖ * ‖miwaBasisVec p.1‖ := L.le_opNorm _
    _ = ‖L‖ := by rw [norm_miwaBasisVec, mul_one]
/-- Continuous linear map extracting coordinate directional values `L (miwaBasisVec j) a`. -/
noncomputable def miwaPartialLiftCLM :
    (MiwaSpace ι →L[ℝ] BoundedFamily α) →L[ℝ] BoundedFamily (ι × α) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ boundedFamilyMk (fun p ↦ L (miwaBasisVec p.1) p.2) ‖L‖
        (abs_apply_miwaBasisVec_le L)
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    1 fun L ↦ by
      rw [one_mul]; exact norm_boundedFamilyMk_le (norm_nonneg L) (abs_apply_miwaBasisVec_le L)
/-- Evaluation of `miwaPartialLiftCLM L` at `(j, a)`. -/
@[simp] theorem miwaPartialLiftCLM_apply (L : MiwaSpace ι →L[ℝ] BoundedFamily α) (j : ι) (a : α) :
    miwaPartialLiftCLM L (j, a) = L (miwaBasisVec j) a := by simp [miwaPartialLiftCLM]
/-- Coordinate directional derivative identity for `miwaPartialLiftCLM (fderiv ℝ T x)`. -/
theorem miwaPartialLiftCLM_fderiv_apply {T : MiwaSpace ι → BoundedFamily α} {x : MiwaSpace ι}
    (hT : DifferentiableAt ℝ T x) (j : ι) (a : α) :
    miwaPartialLiftCLM (fderiv ℝ T x) (j, a) = partialXi j (fun y ↦ T y a) x := by
  have heval : (fun y ↦ T y a) = (boundedFamilyEvalCLM a) ∘ T := rfl
  rw [partialXi, heval, ((boundedFamilyEvalCLM a).hasFDerivAt.comp x hT.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, boundedFamilyEvalCLM_apply, miwaPartialLiftCLM_apply]
/-- Exterior derivative of a differentiable infinite-series $k$-form `y ↦ miwaSeriesCLM k (T y)`. -/
theorem extDeriv_miwaSeriesCLM {k : ℕ} {T : MiwaSpace ι → BoundedFamily (Fin k → ι)}
    {x : MiwaSpace ι} (hT : DifferentiableAt ℝ T x) :
    extDeriv (fun y ↦ miwaSeriesCLM k (T y)) x = miwaSeriesCLM (k + 1)
      (boundedFamilyPrecompCLM (fun idx : Fin (k + 1) → ι ↦ (idx 0, fun m : Fin k ↦ idx m.succ))
        (miwaPartialLiftCLM (fderiv ℝ T x))) := by
  classical
  let η : MiwaSpace ι → MiwaSpace ι [⋀^Fin k]→L[ℝ] ℝ := fun y ↦ miwaSeriesCLM k (T y)
  have hη : HasFDerivAt η ((miwaSeriesCLM k).comp (fderiv ℝ T x)) x :=
    (miwaSeriesCLM k).hasFDerivAt.comp x hT.hasFDerivAt
  ext v; change extDeriv η x v = _; rw [extDeriv_apply hη.differentiableAt v]
  let L := fderiv ℝ T x
  let S : Finset ι := Finset.univ.biUnion fun r : Fin (k + 1) ↦ (v r).support
  have hS (r : Fin (k + 1)) : (v r).support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun m : Fin (k + 1) ↦ (v m).support) (Finset.mem_univ r)
  have hterm (i : Fin (k + 1)) : fderiv ℝ (fun y ↦ η y (i.removeNth v)) x (v i) =
      ∑ j ∈ S, v i j * miwaSeriesCLM k (L (miwaBasisVec j)) (i.removeNth v) := by
    let ev := ContinuousAlternatingMap.apply ℝ (MiwaSpace ι) ℝ (i.removeNth v)
    have hev : (fun y ↦ η y (i.removeNth v)) = ev ∘ η := rfl
    rw [hev, (ev.hasFDerivAt.comp x hη).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change miwaSeriesCLM k (L (v i)) (i.removeNth v) = _
    have hvi : v i = ∑ j ∈ S, v i j • miwaBasisVec j := by
      conv_lhs => rw [← Finsupp.sum_single (v i)]
      exact (Finset.sum_subset (hS i) fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, Finsupp.single_zero]).trans
        (Finset.sum_congr rfl fun j _ ↦ by simp [miwaBasisVec, Finsupp.smul_single])
    conv_lhs => rw [hvi]
    rw [_root_.map_sum, _root_.map_sum, ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  let P := boundedFamilyPrecompCLM
    (fun idx : Fin (k + 1) → ι ↦ (idx 0, fun m : Fin k ↦ idx m.succ)) (miwaPartialLiftCLM L)
  let eCons : ι × (Fin k → ι) ≃ (Fin (k + 1) → ι) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun idx' ↦ (idx' 0, fun m ↦ idx' m.succ)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun idx' ↦ by ext m; refine Fin.cases ?_ ?_ m <;> simp }
  have hmap : Finset.map eCons.toEmbedding (S ×ˢ Fintype.piFinset (fun _ : Fin k ↦ S)) =
      Fintype.piFinset (fun _ : Fin (k + 1) ↦ S) := by
    ext idx'; simp only [Finset.mem_map_equiv, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun h m ↦ Fin.cases h.1 h.2 m, fun h ↦ ⟨h 0, fun m ↦ h m.succ⟩⟩
  symm; rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset P x v S hS]
  cases k with
  | zero =>
      rw [← hmap, Finset.sum_map, Finset.sum_product, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset (L (miwaBasisVec j)) x
        ((0 : Fin 1).removeNth v) S (fun m ↦ Fin.elim0 m),
        Fintype.piFinset_of_isEmpty, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hP : P (eCons.toEmbedding (j, idx)) = L (miwaBasisVec j) idx := by simp [P, eCons]
      rw [hP, dXiWedge_apply, dXiWedge_zero]; simp [eCons]; ring
  | succ m =>
      rw [← hmap, Finset.sum_map, Finset.sum_product]; simp_rw [dXiWedge_apply, Finset.mul_sum]
      trans ∑ j ∈ S, ∑ idx ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S),
          ∑ p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)), P (eCons.toEmbedding (j, idx)) *
            ((Equiv.Perm.sign (Equiv.Perm.decomposeFin'.symm p) : ℝ) *
              ∏ r : Fin (m + 2), v (Equiv.Perm.decomposeFin'.symm p r)
                (eCons.toEmbedding (j, idx) r))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          (Equiv.sum_comp Equiv.Perm.decomposeFin'.symm _).symm
      · simp_rw [Fintype.sum_prod_type]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [miwaSeriesCLM_apply_eq_sum_dXiWedge_of_subset (L (miwaBasisVec j)) x
          (i.removeNth v) S (fun r ↦ hS (i.succAbove r))]
        simp_rw [dXiWedge_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hP : P (eCons.toEmbedding (j, idx)) = L (miwaBasisVec j) idx := by simp [P, eCons]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [hP, Fin.prod_univ_succ]
        simp only [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm,
          Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
          Fin.removeNth_apply]
        change L (miwaBasisVec j) idx * ((-1 : ℝ) ^ i.val * (Equiv.Perm.sign τ : ℝ) *
          (v i j * ∏ r : Fin (m + 1), v (i.succAbove (τ r)) (idx r))) = _; ring
/-- Coordinatewise product evaluation in the Banach algebra `BoundedFamily α`. -/
theorem boundedFamily_mul_apply (f g : BoundedFamily α) (a : α) : (f * g) a = f a * g a := rfl
/-- Two infinite-series forms `miwaSeriesCLM k t₁` and `miwaSeriesCLM k t₂` coincide iff `t₁`
and `t₂` have equal antisymmetrizations. -/
theorem miwaSeriesCLM_eq_iff_antisymm_eq {k : ℕ} (t₁ t₂ : BoundedFamily (Fin k → ι)) :
    miwaSeriesCLM k t₁ = miwaSeriesCLM k t₂ ↔ ∀ idx : Fin k → ι,
      (∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℝ) * t₁ (idx ∘ τ)) =
        ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℝ) * t₂ (idx ∘ τ) := by
  refine ⟨fun h idx ↦ ?_, fun h ↦ sub_eq_zero.mp ?_⟩
  · simpa only [miwaSeriesCLM_basis] using DFunLike.congr_fun h (fun m ↦ miwaBasisVec (idx m))
  · rw [← map_sub]; refine miwaSeriesCLM_eq_zero_of_antisymm_eq_zero (t₁ - t₂) fun idx ↦ ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, h idx]
end BoundedFamilyAPI

section UniformlySmoothField
variable {ι : Type*}
/-- A matrix-valued field $B = (B_{ij})_{i,j \in \iota}$ on `MiwaSpace ι` is uniformly smooth if
it lifts to a $C^\infty$ map `MiwaSpace ι → BoundedFamily (ι × ι)`. -/
def IsUniformlySmoothField (B : ι → ι → MiwaSpace ι → ℝ) : Prop :=
  ∃ ℬ : MiwaSpace ι → BoundedFamily (ι × ι), ContDiff ℝ ∞ ℬ ∧ ∀ x i j, ℬ x (i, j) = B i j x
/-- Unfolding equivalence for `IsUniformlySmoothField`. -/
@[simp] theorem isUniformlySmoothField_iff (B : ι → ι → MiwaSpace ι → ℝ) :
    IsUniformlySmoothField B ↔ ∃ ℬ : MiwaSpace ι → BoundedFamily (ι × ι),
      ContDiff ℝ ∞ ℬ ∧ ∀ x i j, ℬ x (i, j) = B i j x := Iff.rfl
/-- Every entry `B i j` of a uniformly smooth field is $C^\infty$. -/
theorem IsUniformlySmoothField.contDiff {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) (i j : ι) : ContDiff ℝ ∞ (B i j) := by
  rcases hB with ⟨ℬ, hℬ, heq⟩
  exact (funext fun x ↦ (heq x i j).symm) ▸ (boundedFamilyEvalCLM (i, j)).contDiff.comp hℬ
/-- Canonical $\ell^\infty$ lift `MiwaSpace ι → BoundedFamily (ι × ι)`. -/
noncomputable def IsUniformlySmoothField.lpLift {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) : MiwaSpace ι → BoundedFamily (ι × ι) := Classical.choose hB
/-- Smoothness of `hB.lpLift`. -/
theorem IsUniformlySmoothField.contDiff_lpLift {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ hB.lpLift := (Classical.choose_spec hB).1
/-- Pointwise evaluation of `hB.lpLift` recovers `B i j x`. -/
@[simp] theorem IsUniformlySmoothField.lpLift_apply {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (i j : ι) :
    hB.lpLift x (i, j) = B i j x := (Classical.choose_spec hB).2 x i j
/-- Smooth $\ell^\infty$ lift of all first-order partials `(k, i, j) ↦ ∂_{ξ_k} B_{ij}(x)`. -/
noncomputable def IsUniformlySmoothField.partialLpLift {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) : BoundedFamily (ι × ι × ι) :=
  miwaPartialLiftCLM (fderiv ℝ hB.lpLift x)
/-- Smoothness of `hB.partialLpLift`. -/
theorem IsUniformlySmoothField.contDiff_partialLpLift {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) : ContDiff ℝ ∞ hB.partialLpLift :=
  (miwaPartialLiftCLM (ι := ι) (α := ι × ι)).contDiff.comp
    (hB.contDiff_lpLift.fderiv_right (m := ∞) (by simp))
/-- Coordinate evaluation of `hB.partialLpLift x` at `(k, i, j)` equals `partialXi k (B i j) x`. -/
@[simp] theorem IsUniformlySmoothField.partialLpLift_apply {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : IsUniformlySmoothField B) (x : MiwaSpace ι) (k i j : ι) :
    hB.partialLpLift x (k, i, j) = partialXi k (B i j) x := by
  have hd := (hB.contDiff_lpLift.differentiable (by simp)).differentiableAt (x := x)
  have hfn : (fun y ↦ hB.lpLift y (i, j)) = B i j := funext fun y ↦ hB.lpLift_apply y i j
  simpa only [IsUniformlySmoothField.partialLpLift, hfn] using
    miwaPartialLiftCLM_fderiv_apply hd k (i, j)
/-- Zero field is uniformly smooth. -/
theorem IsUniformlySmoothField.zero :
    IsUniformlySmoothField (fun (_ _ : ι) (_ : MiwaSpace ι) ↦ (0 : ℝ)) :=
  ⟨0, contDiff_const, fun _ _ _ ↦ rfl⟩
/-- Addition of uniformly smooth fields. -/
theorem IsUniformlySmoothField.add {B₁ B₂ : ι → ι → MiwaSpace ι → ℝ}
    (h₁ : IsUniformlySmoothField B₁) (h₂ : IsUniformlySmoothField B₂) :
    IsUniformlySmoothField (fun i j x ↦ B₁ i j x + B₂ i j x) :=
  ⟨fun x ↦ h₁.lpLift x + h₂.lpLift x, h₁.contDiff_lpLift.add h₂.contDiff_lpLift,
    fun _ _ _ ↦ by simp⟩
/-- Subtraction of uniformly smooth fields. -/
theorem IsUniformlySmoothField.sub {B₁ B₂ : ι → ι → MiwaSpace ι → ℝ}
    (h₁ : IsUniformlySmoothField B₁) (h₂ : IsUniformlySmoothField B₂) :
    IsUniformlySmoothField (fun i j x ↦ B₁ i j x - B₂ i j x) :=
  ⟨fun x ↦ h₁.lpLift x - h₂.lpLift x, h₁.contDiff_lpLift.sub h₂.contDiff_lpLift,
    fun _ _ _ ↦ by simp⟩
/-- Negation of a uniformly smooth field. -/
theorem IsUniformlySmoothField.neg {B : ι → ι → MiwaSpace ι → ℝ} (hB : IsUniformlySmoothField B) :
    IsUniformlySmoothField (fun i j x ↦ -B i j x) :=
  ⟨fun x ↦ -hB.lpLift x, hB.contDiff_lpLift.neg, fun _ _ _ ↦ by simp⟩
/-- Scalar multiplication of a uniformly smooth field. -/
theorem IsUniformlySmoothField.smul {B : ι → ι → MiwaSpace ι → ℝ}
    (c : ℝ) (hB : IsUniformlySmoothField B) : IsUniformlySmoothField (fun i j x ↦ c * B i j x) :=
  ⟨fun x ↦ c • hB.lpLift x, hB.contDiff_lpLift.const_smul c, fun _ _ _ ↦ by simp⟩
/-- On a finite index type `ι`, componentwise smoothness implies `IsUniformlySmoothField B`. -/
theorem isUniformlySmoothField_of_fintype [Finite ι] {B : ι → ι → MiwaSpace ι → ℝ}
    (hB : ∀ i j, ContDiff ℝ ∞ (B i j)) : IsUniformlySmoothField B := by
  classical
  cases nonempty_fintype ι
  let s (p : ι × ι) := lp.singleContinuousLinearMap ℝ (fun _ : ι × ι ↦ ℝ) ⊤ p
  refine ⟨fun x ↦ ∑ p : ι × ι, s p (B p.1 p.2 x),
    ContDiff.sum fun p _ ↦ (s p).contDiff.comp (hB p.1 p.2), fun x i j ↦ ?_⟩
  have hev := _root_.map_sum (boundedFamilyEvalCLM (α := ι × ι) (i, j))
    (fun p : ι × ι ↦ s p (B p.1 p.2 x)) (Finset.univ : Finset (ι × ι))
  simp only [s, boundedFamilyEvalCLM_apply, lp.singleContinuousLinearMap_apply] at hev
  exact hev.trans (by simp [lp.single_apply])
end UniformlySmoothField

end Papers.arxiv_2305_03182
