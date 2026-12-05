module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13913.SidonSpaceSum
public import Papers.arxiv_2305_13913.FieldTowerBasis

import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Base-Field Augmentation and Augmented Sidon Subspaces

This module formalizes Lemma 3.9 and Lemma 3.10 of Li, Liu,
and Mesnager (`arXiv:2305.13913v1`), building directly on `SidonSpace`, `SidonSpaceSum`, and
`FieldTowerBasis`:

1. **Base-field augmentation intersection bound**:
   `baseFieldSubmodule` and `lemma3_9`, showing that if $U, V \le K$ are disjoint $F$-subspaces
   with $\dim_F(U \cap \alpha V) \le 1$ for all $\alpha \in K^\times$ and
   $F + (U + V) + UV = F \oplus (U + V) \oplus UV$, then
   $\dim_F((F + U) \cap \alpha(F + V)) \le 1$ for all $\alpha \in K^\times$.
2. **Augmented Sidon spaces**:
   `augSidonElem`, `augSidonCore`, `augSidonSubspace`, `augSidonCore_isSidonSpace`,
   `isInternalDirectSum3_baseField_augSidonCore`, `disjoint_augSidonCore_cyclicShift`, and
   `lemma3_10`, constructing $(k + 1)$-dimensional Sidon spaces $F + U'_{\delta, l}$ for
   $2 \le l$ with $2l < r$.

## Main declarations

* `Papers.arxiv_2305_13913.baseFieldSubmodule`, `Papers.arxiv_2305_13913.lemma3_9`:
  base-field subspace and Lemma 3.9.
* `Papers.arxiv_2305_13913.augSidonElem`, `Papers.arxiv_2305_13913.augSidonCore`,
  `Papers.arxiv_2305_13913.augSidonSubspace`,
  `Papers.arxiv_2305_13913.finrank_augSidonCore`,
  `Papers.arxiv_2305_13913.finrank_augSidonSubspace`,
  `Papers.arxiv_2305_13913.augSidonCore_isSidonSpace`,
  `Papers.arxiv_2305_13913.lemma3_10`:
  $(k + 1)$-dimensional augmented Sidon spaces and Lemma 3.10.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  * `\label{lem3.9}`: `baseFieldSubmodule`, `lemma3_9`.
  * `\label{3.10}`: `augSidonElem`, `augSidonCore`, `augSidonSubspace`,
    `augSidonCore_isSidonSpace`, `isInternalDirectSum3_baseField_augSidonCore`,
    `disjoint_augSidonCore_cyclicShift`, `lemma3_10`.

## Formalization Notes

* In `\label{3.10}`, the augmented subspace $U_{\delta, l} = F \oplus U'_{\delta, l}$ has
  $F$-dimension $k + 1$ rather than $k$ (since $1, \gamma, \gamma^l$ are $E$-linearly
  independent for $2 \le l < r$; see `README.md#formalization-notes` §4).
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section BaseFieldAugmentation

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

variable (F K) in
/-- The $1$-dimensional $F$-subspace of $K$ formed by the image of the base field $F$. -/
def baseFieldSubmodule : Submodule F K :=
  (Algebra.linearMap F K).range

variable (F K) in
/-- Definitional unfolding of `baseFieldSubmodule`. -/
lemma baseFieldSubmodule_def :
    baseFieldSubmodule F K = (Algebra.linearMap F K).range := rfl

/-- Membership characterization of `baseFieldSubmodule`. -/
@[simp, grind =] lemma mem_baseFieldSubmodule {x : K} :
    x ∈ baseFieldSubmodule F K ↔ ∃ a : F, algebraMap F K a = x := Iff.rfl

variable (F K) in
/-- The base-field image `baseFieldSubmodule F K` has $F$-dimension $1$. -/
lemma finrank_baseFieldSubmodule :
    Module.finrank F (baseFieldSubmodule F K) = 1 := by
  rw [baseFieldSubmodule_def,
    LinearMap.finrank_range_of_inj fun _ _ h ↦ (algebraMap F K).injective h,
    Module.finrank_self]

end BaseFieldAugmentation

section Lemma3_9

private lemma span_pair_eq_of_units_smul {F K : Type*} [Field F] [Field K] [Algebra F K]
    {x x' y y' : K} (hx0 : x ≠ 0) (hx'0 : x' ≠ 0) (_hy0 : y ≠ 0) (hy'0 : y' ≠ 0)
    (hxy : x * y = x' * y') (r : Fˣ) (hr : r • x = x') :
    Submodule.span F {x} = Submodule.span F {x'} ∧
      Submodule.span F {y} = Submodule.span F {y'} := by
  refine ⟨(span_singleton_eq_iff_exists_units_smul hx'0).mpr ⟨r, hr⟩, ?_⟩
  refine (span_singleton_eq_iff_exists_units_smul hy'0).mpr ⟨r⁻¹, ?_⟩
  apply mul_left_cancel₀ hx'0
  have hr' : algebraMap F K r * x = x' := by rwa [Units.smul_def, Algebra.smul_def] at hr
  have hy_eq : y = algebraMap F K r * y' := by
    apply mul_left_cancel₀ hx0
    calc x * y = x' * y' := hxy
      _ = (algebraMap F K r * x) * y' := by rw [hr']
      _ = x * (algebraMap F K r * y') := by ring
  rw [Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def, hy_eq]
  calc x' * (algebraMap F K (r : F)⁻¹ * (algebraMap F K r * y'))
      = x' * ((algebraMap F K ((r : F)⁻¹ * r)) * y') := by rw [map_mul]; ring
    _ = x' * y' := by rw [inv_mul_cancel₀ r.ne_zero, map_one, one_mul]

private lemma exists_units_smul_of_mem_baseField {F K : Type*} [Field F] [Field K] [Algebra F K]
    {a a' : K} (ha : a ∈ baseFieldSubmodule F K) (ha' : a' ∈ baseFieldSubmodule F K)
    (ha0 : a ≠ 0) (ha'0 : a' ≠ 0) :
    ∃ r : Fˣ, r • a = a' := by
  rcases mem_baseFieldSubmodule.mp ha with ⟨fa, rfl⟩
  rcases mem_baseFieldSubmodule.mp ha' with ⟨fa', rfl⟩
  have hfa0 : fa ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hfa'0 : fa' ≠ 0 := fun h ↦ ha'0 (by simp [h])
  refine ⟨Units.mk0 (fa' * fa⁻¹) (mul_ne_zero hfa'0 (inv_ne_zero hfa0)), ?_⟩
  rw [Units.smul_def, Units.val_mk0, Algebra.smul_def, ← map_mul, mul_assoc,
    inv_mul_cancel₀ hfa0, mul_one]

private lemma mul_baseField_mem_left {F K : Type*} [Field F] [Field K] [Algebra F K]
    {W : Submodule F K} {a w : K} (ha : a ∈ baseFieldSubmodule F K) (hw : w ∈ W) :
    a * w ∈ W := by
  rcases mem_baseFieldSubmodule.mp ha with ⟨fa, rfl⟩
  rw [← Algebra.smul_def]
  exact W.smul_mem fa hw

private lemma not_mem_of_disjoint_of_baseField_mul_eq {F K : Type*} [Field F] [Field K]
    [Algebra F K] {U V : Submodule F K} (hUV : Disjoint U V)
    {a b u v : K} (ha : a ∈ baseFieldSubmodule F K) (hb : b ∈ baseFieldSubmodule F K)
    (ha0 : a ≠ 0) (hu : u ∈ U) (hv : v ∈ V) (hu0 : u ≠ 0) (heq : a * u = b * v) : False := by
  rcases mem_baseFieldSubmodule.mp ha with ⟨fa, rfl⟩
  rcases mem_baseFieldSubmodule.mp hb with ⟨fb, rfl⟩
  have hfa0 : fa ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hu_eq : u = (fa⁻¹ * fb) • v := by
    apply mul_left_cancel₀ ha0
    calc algebraMap F K fa * u = algebraMap F K fb * v := heq
      _ = algebraMap F K fa * (algebraMap F K (fa⁻¹ * fb) * v) := by
          rw [← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hfa0, one_mul]
      _ = algebraMap F K fa * ((fa⁻¹ * fb) • v) := by rw [Algebra.smul_def]
  have huV : u ∈ V := hu_eq ▸ V.smul_mem (fa⁻¹ * fb) hv
  have hbot : u ∈ U ⊓ V := ⟨hu, huV⟩
  rw [disjoint_iff.mp hUV, Submodule.mem_bot] at hbot
  exact hu0 hbot

/-- **Lemma 3.9**: if $U, V \le K$ are disjoint $F$-subspaces such that
$\dim_F(U \cap \alpha V) \le 1$ for all $\alpha \in K^\times$ and
$F + (U + V) + UV = F \oplus (U + V) \oplus UV$, then
$\dim_F((F + U) \cap \alpha(F + V)) \le 1$ for all $\alpha \in K^\times$. -/
theorem lemma3_9 {F K : Type*} [Field F] [Field K]
    [Finite K] [Algebra F K] {U V : Submodule F K}
    (hUV_disj : Disjoint U V)
    (hcross : ∀ α : Kˣ, Module.finrank F ↥(U ⊓ cyclicShift (α : K) V) ≤ 1)
    (hsum : IsInternalDirectSum3 (baseFieldSubmodule F K) (U ⊔ V) (U * V)) :
    ∀ α : Kˣ, Module.finrank F ↥((baseFieldSubmodule F K ⊔ U) ⊓
      cyclicShift (α : K) (baseFieldSubmodule F K ⊔ V)) ≤ 1 := by
  have hprod_UV := (finrank_inf_cyclicShift_le_one_iff U V).mp hcross
  rw [finrank_inf_cyclicShift_le_one_iff]
  intro x hx x' hx' y hy y' hy' hx0 hx'0 hy0 hy'0 hxy
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, u, hu, rfl⟩
  rcases Submodule.mem_sup.mp hx' with ⟨a', ha', u', hu', rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨b, hb, v, hv, rfl⟩
  rcases Submodule.mem_sup.mp hy' with ⟨b', hb', v', hv', rfl⟩
  have hab_mem : a * b ∈ baseFieldSubmodule F K := mul_baseField_mem_left ha hb
  have hab'_mem : a' * b' ∈ baseFieldSubmodule F K := mul_baseField_mem_left ha' hb'
  have hav_bu_mem : a * v + b * u ∈ U ⊔ V :=
    (U ⊔ V).add_mem (Submodule.mem_sup_right (mul_baseField_mem_left ha hv))
      (Submodule.mem_sup_left (mul_baseField_mem_left hb hu))
  have hav'_bu'_mem : a' * v' + b' * u' ∈ U ⊔ V :=
    (U ⊔ V).add_mem (Submodule.mem_sup_right (mul_baseField_mem_left ha' hv'))
      (Submodule.mem_sup_left (mul_baseField_mem_left hb' hu'))
  have hexp : a * b + (a * v + b * u) + u * v = a' * b' + (a' * v' + b' * u') + u' * v' := by
    calc a * b + (a * v + b * u) + u * v = (a + u) * (b + v) := by ring
      _ = (a' + u') * (b' + v') := hxy
      _ = a' * b' + (a' * v' + b' * u') + u' * v' := by ring
  obtain ⟨hab, hav_bu, huv⟩ := hsum.eq_of_add_eq hab_mem hab'_mem hav_bu_mem hav'_bu'_mem
    (Submodule.mul_mem_mul hu hv) (Submodule.mul_mem_mul hu' hv') hexp
  by_cases hab0 : a * b = 0
  · by_cases huv0 : u * v = 0
    · -- Case 4: a * b = 0 and u * v = 0
      rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · subst ha0
        simp only [zero_add, zero_mul] at hx0 hab hav_bu hxy ⊢
        have hv0 : v = 0 := (mul_eq_zero.mp huv0).resolve_left hx0
        subst hv0
        simp only [add_zero] at hy0 hxy ⊢
        rcases mul_eq_zero.mp hab.symm with ha'0 | hb'0
        · subst ha'0
          simp only [zero_add, zero_mul] at hx'0 hav_bu hxy ⊢
          have hv'0 : v' = 0 := (mul_eq_zero.mp (huv.symm.trans huv0)).resolve_left hx'0
          subst hv'0
          simp only [add_zero] at hy'0 hxy ⊢
          obtain ⟨r, hr⟩ := exists_units_smul_of_mem_baseField hb hb' hy0 hy'0
          exact (span_pair_eq_of_units_smul hy0 hy'0 hx0 hx'0 (by linear_combination hxy) r hr).symm
        · subst hb'0
          simp only [zero_add, zero_mul] at hy'0 hav_bu
          have hu'0 : u' = 0 := (mul_eq_zero.mp (huv.symm.trans huv0)).resolve_right hy'0
          subst hu'0
          simp only [add_zero] at hav_bu
          exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq hUV_disj hb ha' hy0 hu hv' hx0
            hav_bu)
      · subst hb0
        simp only [zero_add, zero_mul] at hy0 hav_bu hxy ⊢
        simp only [mul_zero] at hab
        have hu0 : u = 0 := (mul_eq_zero.mp huv0).resolve_right hy0
        subst hu0
        simp only [add_zero] at hx0 hxy ⊢
        rcases mul_eq_zero.mp hab.symm with ha'0 | hb'0
        · subst ha'0
          simp only [zero_add, zero_mul] at hx'0 hav_bu
          have hv'0 : v' = 0 := (mul_eq_zero.mp (huv.symm.trans huv0)).resolve_left hx'0
          subst hv'0
          simp only [add_zero] at hy'0 hav_bu
          exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq (Disjoint.symm hUV_disj)
            ha hb' hx0 hv hu' hy0 hav_bu)
        · subst hb'0
          simp only [zero_add, zero_mul] at hy'0 hav_bu hxy ⊢
          have hu'0 : u' = 0 := (mul_eq_zero.mp (huv.symm.trans huv0)).resolve_right hy'0
          subst hu'0
          simp only [add_zero] at hx'0 hxy ⊢
          obtain ⟨r, hr⟩ := exists_units_smul_of_mem_baseField ha ha' hx0 hx'0
          exact span_pair_eq_of_units_smul hx0 hx'0 hy0 hy'0 hxy r hr
    · -- Case 2: a * b = 0 and u * v ≠ 0
      have hu0 : u ≠ 0 := left_ne_zero_of_mul huv0
      have hv0 : v ≠ 0 := right_ne_zero_of_mul huv0
      have huv'0 : u' * v' ≠ 0 := huv ▸ huv0
      have hu'0 : u' ≠ 0 := left_ne_zero_of_mul huv'0
      have hv'0 : v' ≠ 0 := right_ne_zero_of_mul huv'0
      obtain ⟨hspan_u, hspan_v⟩ := hprod_UV u hu u' hu' v hv v' hv' hu0 hu'0 hv0 hv'0 huv
      obtain ⟨lam, hlam⟩ := (span_singleton_eq_iff_exists_units_smul hu'0).mp hspan_u
      have hlam_v : lam⁻¹ • v = v' := by
        obtain ⟨mu, hmu⟩ := (span_singleton_eq_iff_exists_units_smul hv'0).mp hspan_v
        have hmu_eq : mu = lam⁻¹ := by
          apply Units.ext
          rw [Units.val_inv_eq_inv_val]
          apply (algebraMap F K).injective
          rw [map_inv₀]
          apply mul_right_cancel₀ (mul_ne_zero hu0 hv0)
          have h1 : algebraMap F K lam * u = u' := by rwa [Units.smul_def, Algebra.smul_def] at hlam
          have h2 : algebraMap F K mu * v = v' := by rwa [Units.smul_def, Algebra.smul_def] at hmu
          have hlam0 : algebraMap F K lam ≠ 0 := by rw [ne_eq, map_eq_zero]; exact lam.ne_zero
          calc algebraMap F K mu * (u * v)
              = ((algebraMap F K lam)⁻¹ * algebraMap F K lam) *
                  (algebraMap F K mu * (u * v)) := by rw [inv_mul_cancel₀ hlam0, one_mul]
            _ = (algebraMap F K lam)⁻¹ * ((algebraMap F K lam * u) * (algebraMap F K mu * v)) := by
                  ring
            _ = (algebraMap F K lam)⁻¹ * (u' * v') := by rw [h1, h2]
            _ = (algebraMap F K lam)⁻¹ * (u * v) := by rw [huv]
        exact hmu_eq ▸ hmu
      rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · subst ha0
        simp only [zero_add, zero_mul] at hx0 hab hav_bu hxy ⊢
        rcases mul_eq_zero.mp hab.symm with ha'0 | hb'0
        · subst ha'0
          simp only [zero_add, zero_mul] at hx'0 hav_bu ⊢
          have hb_eq : lam⁻¹ • b = b' := by
            rcases eq_or_ne b 0 with rfl | hb_ne
            · simp only [zero_mul] at hav_bu
              have hb'0 : b' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_right hu'0
              simp [hb'0]
            · apply mul_right_cancel₀ hu'0
              have hlam' : algebraMap F K lam * u = u' := by
                rwa [Units.smul_def, Algebra.smul_def] at hlam
              calc (lam⁻¹ • b) * u'
                  = (algebraMap F K ((lam : F)⁻¹ * lam)) * (b * u) := by
                      rw [Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def,
                        ← hlam', map_mul]
                      ring
                _ = b * u := by rw [inv_mul_cancel₀ lam.ne_zero, map_one, one_mul]
                _ = b' * u' := hav_bu
          refine ⟨(span_singleton_eq_iff_exists_units_smul hx'0).mpr ⟨lam, hlam⟩, ?_⟩
          refine (span_singleton_eq_iff_exists_units_smul hy'0).mpr ⟨lam⁻¹, ?_⟩
          rw [smul_add, hb_eq, hlam_v]
        · subst hb'0
          simp only [zero_add, zero_mul] at hy'0 hav_bu hxy ⊢
          rcases eq_or_ne b 0 with rfl | hb_ne
          · simp only [zero_mul, add_zero] at hav_bu
            have ha'0 : a' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_right hv'0
            subst ha'0
            simp only [zero_add] at hx'0 hy0 hy'0 hxy ⊢
            exact span_pair_eq_of_units_smul hx0 hx'0 hy0 hy'0 hxy lam hlam
          · simp only [add_zero] at hav_bu
            exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq hUV_disj hb ha' hb_ne
              hu hv' hu0 hav_bu)
      · subst hb0
        simp only [zero_add, zero_mul] at hy0 hav_bu hxy ⊢
        simp only [mul_zero] at hab
        rcases mul_eq_zero.mp hab.symm with ha'0 | hb'0
        · subst ha'0
          simp only [zero_add, zero_mul] at hx'0 hav_bu hxy ⊢
          rcases eq_or_ne a 0 with rfl | ha_ne
          · simp only [zero_mul, zero_add] at hav_bu
            have hb'0 : b' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_right hu'0
            subst hb'0
            simp only [zero_add] at hx0 hx'0 hy'0 hxy ⊢
            exact span_pair_eq_of_units_smul hx0 hx'0 hy0 hy'0 hxy lam hlam
          · simp only [add_zero] at hav_bu
            exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq (Disjoint.symm hUV_disj)
              ha hb' ha_ne hv hu' hv0 hav_bu)
        · subst hb'0
          simp only [zero_add, zero_mul, add_zero] at hy'0 hav_bu ⊢
          have ha_eq : lam • a = a' := by
            rcases eq_or_ne a 0 with rfl | ha_ne
            · simp only [zero_mul] at hav_bu
              have ha'0 : a' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_right hv'0
              simp [ha'0]
            · apply mul_right_cancel₀ hv'0
              have hlam_v' : algebraMap F K (lam : F)⁻¹ * v = v' := by
                rwa [Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def] at hlam_v
              calc (lam • a) * v'
                  = (algebraMap F K ((lam : F) * (lam : F)⁻¹)) * (a * v) := by
                      rw [Units.smul_def, Algebra.smul_def, ← hlam_v', map_mul]; ring
                _ = a * v := by rw [mul_inv_cancel₀ lam.ne_zero, map_one, one_mul]
                _ = a' * v' := hav_bu
          refine ⟨(span_singleton_eq_iff_exists_units_smul hx'0).mpr ⟨lam, ?_⟩, ?_⟩
          · rw [smul_add, ha_eq, hlam]
          · exact (span_singleton_eq_iff_exists_units_smul hy'0).mpr ⟨lam⁻¹, hlam_v⟩
  · -- ab ≠ 0
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hab'0 : a' * b' ≠ 0 := hab ▸ hab0
    have ha'0 : a' ≠ 0 := left_ne_zero_of_mul hab'0
    have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hab'0
    obtain ⟨lam, hlam⟩ := exists_units_smul_of_mem_baseField ha ha' ha0 ha'0
    have hlam_b : lam⁻¹ • b = b' := by
      apply mul_left_cancel₀ ha'0
      have hlam' : algebraMap F K lam * a = a' := by rwa [Units.smul_def, Algebra.smul_def] at hlam
      calc a' * (lam⁻¹ • b)
          = (algebraMap F K ((lam : F) * (lam : F)⁻¹)) * (a * b) := by
              rw [← hlam', Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def, map_mul]
              ring
        _ = a * b := by rw [mul_inv_cancel₀ lam.ne_zero, map_one, one_mul]
        _ = a' * b' := hab
    by_cases huv0 : u * v = 0
    · -- Case 3: a * b ≠ 0 and u * v = 0
      rcases mul_eq_zero.mp huv0 with hu0 | hv0
      · subst hu0
        simp only [add_zero, mul_zero] at hx0 hav_bu hxy ⊢
        simp only [zero_mul] at huv
        rcases mul_eq_zero.mp huv.symm with hu'0 | hv'0
        · subst hu'0
          simp only [add_zero, mul_zero] at hx'0 hav_bu ⊢
          have hv_eq : lam⁻¹ • v = v' := by
            rcases eq_or_ne v 0 with rfl | hv_ne
            · simp only [mul_zero] at hav_bu
              have hv'0 : v' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_left ha'0
              simp [hv'0]
            · apply mul_left_cancel₀ ha'0
              have hlam' : algebraMap F K lam * a = a' := by
                rwa [Units.smul_def, Algebra.smul_def] at hlam
              calc a' * (lam⁻¹ • v)
                  = (algebraMap F K ((lam : F) * (lam : F)⁻¹)) * (a * v) := by
                      rw [← hlam', Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def,
                        map_mul]
                      ring
                _ = a * v := by rw [mul_inv_cancel₀ lam.ne_zero, map_one, one_mul]
                _ = a' * v' := hav_bu
          refine ⟨(span_singleton_eq_iff_exists_units_smul hx'0).mpr ⟨lam, hlam⟩, ?_⟩
          refine (span_singleton_eq_iff_exists_units_smul hy'0).mpr ⟨lam⁻¹, ?_⟩
          rw [smul_add, hlam_b, hv_eq]
        · subst hv'0
          simp only [add_zero, mul_zero] at hy'0 hav_bu hxy ⊢
          rcases eq_or_ne v 0 with rfl | hv_ne
          · simp only [mul_zero, zero_add] at hav_bu
            have hu'0 : u' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_left hb'0
            subst hu'0
            simp only [add_zero] at hx'0 hxy ⊢
            exact span_pair_eq_of_units_smul hx0 hx'0 (by simpa using hy0) hy'0 hxy lam hlam
          · simp only [zero_add] at hav_bu
            exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq (Disjoint.symm hUV_disj)
              ha hb' ha0 hv hu' hv_ne hav_bu)
      · subst hv0
        simp only [add_zero, mul_zero] at hy0 hav_bu huv hxy ⊢
        rcases mul_eq_zero.mp huv.symm with hu'0 | hv'0
        · subst hu'0
          simp only [add_zero, mul_zero] at hx'0 hav_bu hxy ⊢
          rcases eq_or_ne u 0 with rfl | hu_ne
          · simp only [mul_zero, zero_add] at hav_bu
            have hv'0 : v' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_left ha'0
            subst hv'0
            simp only [add_zero] at hy'0 hxy ⊢
            exact span_pair_eq_of_units_smul (by simpa using hx0) hx'0 hy0 hy'0 hxy lam hlam
          · simp only [zero_add] at hav_bu
            exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq hUV_disj hb ha' hb0 hu hv'
              hu_ne hav_bu)
        · subst hv'0
          simp only [add_zero, mul_zero] at hy'0 hav_bu ⊢
          simp only [zero_add] at hav_bu
          have hu_eq : lam • u = u' := by
            rcases eq_or_ne u 0 with rfl | hu_ne
            · simp only [mul_zero] at hav_bu
              have hu'0 : u' = 0 := (mul_eq_zero.mp hav_bu.symm).resolve_left hb'0
              simp [hu'0]
            · apply mul_left_cancel₀ hb'0
              have hlam_b' : algebraMap F K (lam : F)⁻¹ * b = b' := by
                rwa [Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def] at hlam_b
              calc b' * (lam • u)
                  = (algebraMap F K ((lam : F)⁻¹ * lam)) * (b * u) := by
                      rw [← hlam_b', Units.smul_def, Algebra.smul_def, map_mul]; ring
                _ = b * u := by rw [inv_mul_cancel₀ lam.ne_zero, map_one, one_mul]
                _ = b' * u' := hav_bu
          refine ⟨(span_singleton_eq_iff_exists_units_smul hx'0).mpr ⟨lam, ?_⟩, ?_⟩
          · rw [smul_add, hlam, hu_eq]
          · exact (span_singleton_eq_iff_exists_units_smul hy'0).mpr ⟨lam⁻¹, hlam_b⟩
    · -- Case 1: a * b ≠ 0 and u * v ≠ 0
      have hu0 : u ≠ 0 := left_ne_zero_of_mul huv0
      have hv0 : v ≠ 0 := right_ne_zero_of_mul huv0
      have huv'0 : u' * v' ≠ 0 := huv ▸ huv0
      have hu'0 : u' ≠ 0 := left_ne_zero_of_mul huv'0
      have hv'0 : v' ≠ 0 := right_ne_zero_of_mul huv'0
      obtain ⟨hspan_u, hspan_v⟩ := hprod_UV u hu u' hu' v hv v' hv' hu0 hu'0 hv0 hv'0 huv
      obtain ⟨del, hdel⟩ := (span_singleton_eq_iff_exists_units_smul hu'0).mp hspan_u
      have hdel_v : del⁻¹ • v = v' := by
        obtain ⟨mu, hmu⟩ := (span_singleton_eq_iff_exists_units_smul hv'0).mp hspan_v
        have hmu_eq : mu = del⁻¹ := by
          apply Units.ext
          rw [Units.val_inv_eq_inv_val]
          apply (algebraMap F K).injective
          rw [map_inv₀]
          apply mul_right_cancel₀ (mul_ne_zero hu0 hv0)
          have h1 : algebraMap F K del * u = u' := by rwa [Units.smul_def, Algebra.smul_def] at hdel
          have h2 : algebraMap F K mu * v = v' := by rwa [Units.smul_def, Algebra.smul_def] at hmu
          have hdel0 : algebraMap F K del ≠ 0 := by rw [ne_eq, map_eq_zero]; exact del.ne_zero
          calc algebraMap F K mu * (u * v)
              = ((algebraMap F K del)⁻¹ * algebraMap F K del) *
                  (algebraMap F K mu * (u * v)) := by rw [inv_mul_cancel₀ hdel0, one_mul]
            _ = (algebraMap F K del)⁻¹ * ((algebraMap F K del * u) * (algebraMap F K mu * v)) := by
                  ring
            _ = (algebraMap F K del)⁻¹ * (u' * v') := by rw [h1, h2]
            _ = (algebraMap F K del)⁻¹ * (u * v) := by rw [huv]
        exact hmu_eq ▸ hmu
      by_cases hld : lam = del
      · subst hld
        refine ⟨(span_singleton_eq_iff_exists_units_smul hx'0).mpr ⟨lam, ?_⟩, ?_⟩
        · rw [smul_add, hlam, hdel]
        · refine (span_singleton_eq_iff_exists_units_smul hy'0).mpr ⟨lam⁻¹, ?_⟩
          rw [smul_add, hlam_b, hdel_v]
      · have hdiff : algebraMap F K lam - algebraMap F K del ≠ 0 := by
          rw [← map_sub, ne_eq, map_eq_zero, sub_eq_zero]
          exact fun h ↦ hld (Units.ext h)
        have hlam' : algebraMap F K lam * a = a' := by
          rwa [Units.smul_def, Algebra.smul_def] at hlam
        have hdel' : algebraMap F K del * u = u' := by
          rwa [Units.smul_def, Algebra.smul_def] at hdel
        have hlam_b' : algebraMap F K (lam : F)⁻¹ * b = b' := by
          rwa [Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def] at hlam_b
        have hdel_v' : algebraMap F K (del : F)⁻¹ * v = v' := by
          rwa [Units.smul_def, Units.val_inv_eq_inv_val, Algebra.smul_def] at hdel_v
        have hll : algebraMap F K lam * algebraMap F K (lam : F)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ lam.ne_zero, map_one]
        have hdd : algebraMap F K del * algebraMap F K (del : F)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ del.ne_zero, map_one]
        have hrel : (algebraMap F K lam * algebraMap F K (del : F)⁻¹) * (a * v) +
            (algebraMap F K (lam : F)⁻¹ * algebraMap F K del) * (b * u) = a * v + b * u := by
          calc (algebraMap F K lam * algebraMap F K (del : F)⁻¹) * (a * v) +
                (algebraMap F K (lam : F)⁻¹ * algebraMap F K del) * (b * u)
              = a' * v' + b' * u' := by rw [← hlam', ← hdel_v', ← hlam_b', ← hdel']; ring
            _ = a * v + b * u := hav_bu.symm
        have h1 := congrArg (algebraMap F K lam * algebraMap F K del * ·) hrel
        have h2 : algebraMap F K lam * algebraMap F K del *
            ((algebraMap F K lam * algebraMap F K (del : F)⁻¹) * (a * v) +
              (algebraMap F K (lam : F)⁻¹ * algebraMap F K del) * (b * u)) =
            algebraMap F K lam * algebraMap F K lam * (a * v) +
              algebraMap F K del * algebraMap F K del * (b * u) := by
          calc algebraMap F K lam * algebraMap F K del *
                ((algebraMap F K lam * algebraMap F K (del : F)⁻¹) * (a * v) +
                  (algebraMap F K (lam : F)⁻¹ * algebraMap F K del) * (b * u))
              = algebraMap F K lam * algebraMap F K lam *
                  (algebraMap F K del * algebraMap F K (del : F)⁻¹) * (a * v) +
                algebraMap F K del * algebraMap F K del *
                  (algebraMap F K lam * algebraMap F K (lam : F)⁻¹) * (b * u) := by ring
            _ = algebraMap F K lam * algebraMap F K lam * (a * v) +
                  algebraMap F K del * algebraMap F K del * (b * u) := by
                rw [hdd, hll, mul_one, mul_one]
        rw [h2] at h1
        have hfact : (algebraMap F K lam - algebraMap F K del) *
            (algebraMap F K lam * (a * v) - algebraMap F K del * (b * u)) = 0 := by
          linear_combination h1
        have hcross_eq : algebraMap F K lam * (a * v) = algebraMap F K del * (b * u) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hdiff)
        have hdisj_eq : b * u' = a' * v := by
          calc b * u' = algebraMap F K del * (b * u) := by rw [← hdel']; ring
            _ = algebraMap F K lam * (a * v) := hcross_eq.symm
            _ = a' * v := by rw [← hlam']; ring
        exact False.elim (not_mem_of_disjoint_of_baseField_mul_eq hUV_disj hb ha' hb0 hu' hv hu'0
          hdisj_eq)

end Lemma3_9

section AugmentedSidonSubspaces

private lemma frobenius_natCard_add {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    (u v : E) :
    (u + v) ^ Nat.card F = u ^ Nat.card F + v ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  have hcharF : CharP F (ringChar F) := ringChar.charP F
  have hcharE : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  obtain ⟨m, hm⟩ := FiniteField.card F (ringChar F)
  have _ : Fact (Nat.Prime (ringChar F)) := ⟨hm.1⟩
  rw [Nat.card_eq_fintype_card, hm.2]
  exact add_pow_char_pow u v (ringChar F) m

private lemma frobenius_natCard_algebraMap {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] (c : F) :
    (algebraMap F E c) ^ Nat.card F = algebraMap F E c := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card]

private lemma frobenius_natCard_smul {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    (c : F) (u : E) :
    (algebraMap F E c * u) ^ Nat.card F = algebraMap F E c * u ^ Nat.card F := by
  rw [mul_pow, frobenius_natCard_algebraMap]

private lemma frobenius_natCard_mul {E : Type*} [Field E] (q : ℕ) (u v : E) :
    (u * v) ^ q = u ^ q * v ^ q := mul_pow u v q

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]

/-- The core element $u \gamma + (u^q + \delta u) \gamma^l \in K$ associated to $u \in E$. -/
noncomputable def augSidonElem (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) (u : E) : K :=
  algebraMap E K u * γ + algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l

/-- Definitional unfolding of `augSidonElem`. -/
lemma augSidonElem_apply (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) (u : E) :
    augSidonElem F E γ δ l u =
      algebraMap E K u * γ + algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l := rfl

variable {F} [Finite F]

/-- Zero property of `augSidonElem`. -/
lemma augSidonElem_zero (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) :
    augSidonElem F E γ δ l 0 = 0 := by
  have hq : Nat.card F ≠ 0 := Nat.card_pos.ne'
  simp [augSidonElem, zero_pow hq]

/-- Additivity of `augSidonElem`. -/
lemma augSidonElem_add (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) (u v : E) :
    augSidonElem F E γ δ l (u + v) =
      augSidonElem F E γ δ l u + augSidonElem F E γ δ l v := by
  simp only [augSidonElem, frobenius_natCard_add, mul_add, map_add, add_mul]
  ring

/-- $F$-homogeneity of `augSidonElem`. -/
lemma augSidonElem_smul (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ)
    (c : F) (u : E) :
    augSidonElem F E γ δ l (algebraMap F E c * u) = c • augSidonElem F E γ δ l u := by
  have h1 : algebraMap E K (algebraMap F E c * u) = algebraMap F K c * algebraMap E K u := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
  have h2 : (algebraMap F E c * u) ^ Nat.card F + δ * (algebraMap F E c * u) =
      algebraMap F E c * (u ^ Nat.card F + δ * u) := by
    rw [frobenius_natCard_smul]
    ring
  have h3 : algebraMap E K ((algebraMap F E c * u) ^ Nat.card F + δ * (algebraMap F E c * u)) =
      algebraMap F K c * algebraMap E K (u ^ Nat.card F + δ * u) := by
    rw [h2, map_mul, ← IsScalarTower.algebraMap_apply]
  simp only [augSidonElem, h1, h3, Algebra.smul_def]
  ring

/-- The $k$-dimensional core subspace
$U'_{\delta, l} = \{u \gamma + (u^q + \delta u)\gamma^l \mid u \in E\} \le K$. -/
def augSidonCore (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) : Submodule F K where
  carrier := {augSidonElem F E γ δ l u | u : E}
  zero_mem' := ⟨0, augSidonElem_zero E γ δ l⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, augSidonElem_add E γ δ l u v⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    exact ⟨algebraMap F E c * u, augSidonElem_smul E γ δ l c u⟩

/-- Definitional unfolding of `augSidonCore`. -/
lemma augSidonCore_def (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) :
    (augSidonCore E γ δ l : Set K) =
      {algebraMap E K u * γ + algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l | u : E} := rfl

/-- Membership characterization of `augSidonCore`. -/
@[simp, grind =] lemma mem_augSidonCore {E : IntermediateField F K} {γ : K} {δ : E} {l : ℕ}
    {x : K} :
    x ∈ augSidonCore E γ δ l ↔
      ∃ u : E, algebraMap E K u * γ + algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l = x :=
  Iff.rfl

/-- The $(k + 1)$-dimensional augmented subspace
$U_{\delta, l} = F + U'_{\delta, l} \le K$. -/
def augSidonSubspace (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) : Submodule F K :=
  baseFieldSubmodule F K ⊔ augSidonCore E γ δ l

/-- Definitional unfolding of `augSidonSubspace`. -/
lemma augSidonSubspace_def (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ) :
    augSidonSubspace E γ δ l = baseFieldSubmodule F K ⊔ augSidonCore E γ δ l := rfl

/-- Membership characterization of `augSidonSubspace`. -/
lemma mem_augSidonSubspace {E : IntermediateField F K} {γ : K} {δ : E} {l : ℕ} {x : K} :
    x ∈ augSidonSubspace E γ δ l ↔
      ∃ (a : F) (u : E),
        algebraMap F K a + algebraMap E K u * γ +
          algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l = x := by
  rw [augSidonSubspace_def, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
    simp only [Algebra.linearMap_apply]
    exact ⟨a, u, add_assoc _ _ _⟩
  · rintro ⟨a, u, rfl⟩
    exact ⟨algebraMap F K a, ⟨a, rfl⟩, augSidonElem F E γ δ l u, ⟨u, rfl⟩,
      (add_assoc _ _ _).symm⟩

/-- Vanishing characterization of `augSidonElem` when $1 < l < r$. -/
lemma augSidonElem_eq_zero_iff {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    {l : ℕ} (hl1 : 1 < l) (hlr : l < Module.finrank E K) (δ u : E) :
    augSidonElem F E γ δ l u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact augSidonElem_zero E γ δ l⟩
  have h1 : algebraMap E K 0 + algebraMap E K u * γ ^ 1 +
      algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l =
      algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 + algebraMap E K 0 * γ ^ l := by
    simp only [map_zero, zero_add, zero_mul, pow_one]
    exact h
  exact (eq_of_linear_three_powers_eq hlin Nat.one_pos hl1 hlr h1).2.1

/-- The core subspace `augSidonCore E γ δ l` has $F$-dimension $k = [E : F]$ when $1 < l < r$. -/
theorem finrank_augSidonCore {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl1 : 1 < l) (hlr : l < Module.finrank E K) :
    Module.finrank F (augSidonCore E γ δ l) = Module.finrank F E := by
  let φ : E →ₗ[F] augSidonCore E γ δ l :=
    { toFun := fun u ↦ ⟨augSidonElem F E γ δ l u, ⟨u, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (augSidonElem_add E γ δ l u v)
      map_smul' := fun c u ↦ Subtype.ext (by
        change augSidonElem F E γ δ l (c • u) = c • augSidonElem F E γ δ l u
        rw [Algebra.smul_def]
        exact augSidonElem_smul E γ δ l c u) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ ?_, fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩
    have hsub : augSidonElem F E γ δ l (u - v) = 0 := by
      rw [sub_eq_add_neg, augSidonElem_add,
        show -v = algebraMap F E (-1) * v by simp, augSidonElem_smul, neg_one_smul,
        ← sub_eq_add_neg, sub_eq_zero]
      exact Subtype.ext_iff.mp huv
    exact sub_eq_zero.mp ((augSidonElem_eq_zero_iff hlin hl1 hlr δ (u - v)).mp hsub)
  exact (LinearEquiv.ofBijective φ hbij).finrank_eq.symm

/-- `baseFieldSubmodule F K` and `augSidonCore E γ δ l` are disjoint when $1 < l < r$. -/
lemma disjoint_baseFieldSubmodule_augSidonCore {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl1 : 1 < l) (hlr : l < Module.finrank E K) :
    Disjoint (baseFieldSubmodule F K) (augSidonCore E γ δ l) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨⟨a, rfl⟩, ⟨u, hu⟩⟩
  simp only [Algebra.linearMap_apply] at hu ⊢
  have h1 : algebraMap E K (algebraMap F E a) + algebraMap E K 0 * γ ^ 1 +
      algebraMap E K 0 * γ ^ l =
      algebraMap E K 0 + algebraMap E K u * γ ^ 1 +
        algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l := by
    simp only [map_zero, zero_mul, zero_add, add_zero, pow_one, ← IsScalarTower.algebraMap_apply]
    exact hu.symm
  have ha0 : algebraMap F E a = 0 :=
    (eq_of_linear_three_powers_eq hlin Nat.one_pos hl1 hlr h1).1
  rw [Submodule.mem_bot, IsScalarTower.algebraMap_apply F E K a, ha0, map_zero]

/-- The augmented subspace `augSidonSubspace E γ δ l` has $F$-dimension $k + 1$ when $1 < l < r$. -/
theorem finrank_augSidonSubspace [Finite K] {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl1 : 1 < l) (hlr : l < Module.finrank E K) :
    Module.finrank F (augSidonSubspace E γ δ l) = Module.finrank F E + 1 := by
  have _ : FiniteDimensional F K := Module.Finite.of_finite
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (baseFieldSubmodule F K) (augSidonCore E γ δ l)
  have hinf0 : Module.finrank F ↥(baseFieldSubmodule F K ⊓ augSidonCore E γ δ l) = 0 := by
    rw [disjoint_iff.mp (disjoint_baseFieldSubmodule_augSidonCore hlin δ hl1 hlr), finrank_bot]
  rw [hinf0, add_zero, finrank_baseFieldSubmodule,
    finrank_augSidonCore hlin δ hl1 hlr, add_comm] at hgrass
  exact hgrass

/-- Scalar-proportionality extraction from simultaneous equations $u_1 v_1 = u_2 v_2$ and
$u_1 v_1^q = u_2 v_2^q$ in an extension $E / F$ with $|F| = q$. -/
lemma exists_units_smul_of_mul_and_frobenius_mul_eq {E : Type*} [Field E] [Algebra F E]
    {q : ℕ} {u₁ u₂ v₁ v₂ : E}
    (hu₁ : u₁ ≠ 0) (_hu₂ : u₂ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hmul : u₁ * v₁ = u₂ * v₂) (hfrob : u₁ * v₁ ^ q = u₂ * v₂ ^ q) (hq : Nat.card F = q) :
    ∃ r : Fˣ, algebraMap F E r * u₁ = u₂ ∧ algebraMap F E r⁻¹ * v₁ = v₂ := by
  have hfixed : (v₁ * v₂⁻¹) ^ q = v₁ * v₂⁻¹ := by
    rw [← div_eq_mul_inv, div_pow, div_eq_div_iff (pow_ne_zero q hv₂) hv₂]
    apply mul_left_cancel₀ hu₁
    calc u₁ * (v₁ ^ q * v₂) = (u₁ * v₁ ^ q) * v₂ := by ring
      _ = (u₂ * v₂ ^ q) * v₂ := by rw [hfrob]
      _ = (u₂ * v₂) * v₂ ^ q := by ring
      _ = (u₁ * v₁) * v₂ ^ q := by rw [hmul]
      _ = u₁ * (v₁ * v₂ ^ q) := by ring
  rw [← hq, TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap] at hfixed
  rcases hfixed with ⟨rf, hrf⟩
  have hrf0 : rf ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hrf
    rcases mul_eq_zero.mp hrf.symm with h | h
    · exact hv₁ h
    · exact inv_ne_zero hv₂ h
  let r : Fˣ := Units.mk0 rf hrf0
  have hv_eq : algebraMap F E r⁻¹ * v₁ = v₂ := by
    have hr1 : algebraMap F E rf * v₂ = v₁ := by
      calc algebraMap F E rf * v₂ = (v₁ * v₂⁻¹) * v₂ := by rw [hrf]
        _ = v₁ * (v₂⁻¹ * v₂) := mul_assoc _ _ _
        _ = v₁ := by rw [inv_mul_cancel₀ hv₂, mul_one]
    rw [map_inv₀, ← hr1, Units.val_mk0, inv_mul_cancel_left₀ ((map_ne_zero _).mpr hrf0)]
  refine ⟨r, ?_, hv_eq⟩
  apply mul_right_cancel₀ hv₂
  calc (algebraMap F E r * u₁) * v₂
      = (algebraMap F E r * u₁) * (algebraMap F E r⁻¹ * v₁) := by rw [hv_eq]
    _ = (algebraMap F E ((r : F) * (r : F)⁻¹)) * (u₁ * v₁) := by rw [map_mul]; ring
    _ = u₁ * v₁ := by rw [mul_inv_cancel₀ r.ne_zero, map_one, one_mul]
    _ = u₂ * v₂ := hmul

/-- For $2 \le l$ and $2l < r$, the core subspace `augSidonCore E γ δ l` is a Sidon space. -/
theorem augSidonCore_isSidonSpace {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl : 2 ≤ l) (hlr : 2 * l < Module.finrank E K) :
    IsSidonSpace F (augSidonCore E γ δ l) := by
  have hl1 : 1 < l := by omega
  have hl_lt_r : l < Module.finrank E K := by omega
  rw [isSidonSpace_iff_exists_units_smul]
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hx₁ hx₂ hy₁ hy₂ hprod
  have hu₁ : u₁ ≠ 0 := fun h ↦ hx₁ ((augSidonElem_eq_zero_iff hlin hl1 hl_lt_r δ u₁).mpr h)
  have hu₂ : u₂ ≠ 0 := fun h ↦ hx₂ ((augSidonElem_eq_zero_iff hlin hl1 hl_lt_r δ u₂).mpr h)
  have hv₁ : v₁ ≠ 0 := fun h ↦ hy₁ ((augSidonElem_eq_zero_iff hlin hl1 hl_lt_r δ v₁).mpr h)
  have hv₂ : v₂ ≠ 0 := fun h ↦ hy₂ ((augSidonElem_eq_zero_iff hlin hl1 hl_lt_r δ v₂).mpr h)
  set q := Nat.card F
  set U₁ := u₁ ^ q + δ * u₁
  set U₂ := u₂ ^ q + δ * u₂
  set V₁ := v₁ ^ q + δ * v₁
  set V₂ := v₂ ^ q + δ * v₂
  have hexp : algebraMap E K 0 + algebraMap E K 0 * γ +
      algebraMap E K (u₁ * u₂ - v₁ * v₂) * γ ^ 2 +
      algebraMap E K 0 * γ ^ l +
      algebraMap E K (u₁ * U₂ + u₂ * U₁ - (v₁ * V₂ + v₂ * V₁)) * γ ^ (l + 1) +
      algebraMap E K (U₁ * U₂ - V₁ * V₂) * γ ^ (2 * l) = 0 := by
    have hmul1 : augSidonElem F E γ δ l u₁ * augSidonElem F E γ δ l u₂ =
        algebraMap E K (u₁ * u₂) * γ ^ 2 +
          algebraMap E K (u₁ * U₂ + u₂ * U₁) * γ ^ (l + 1) +
          algebraMap E K (U₁ * U₂) * γ ^ (2 * l) := by
      simp only [augSidonElem, U₁, U₂, map_mul, map_add, pow_succ, two_mul, pow_add]
      ring
    have hmul2 : augSidonElem F E γ δ l v₁ * augSidonElem F E γ δ l v₂ =
        algebraMap E K (v₁ * v₂) * γ ^ 2 +
          algebraMap E K (v₁ * V₂ + v₂ * V₁) * γ ^ (l + 1) +
          algebraMap E K (V₁ * V₂) * γ ^ (2 * l) := by
      simp only [augSidonElem, V₁, V₂, map_mul, map_add, pow_succ, two_mul, pow_add]
      ring
    simp only [map_zero, zero_mul, zero_add, map_sub, sub_mul]
    linear_combination hmul1.symm.trans (hprod.trans hmul2)
  have ⟨hu12, hcross⟩ :
      u₁ * u₂ = v₁ * v₂ ∧ u₁ * U₂ + u₂ * U₁ = v₁ * V₂ + v₂ * V₁ := by
    by_cases hl2 : l = 2
    · subst hl2
      simp only [map_zero, zero_mul, add_zero] at hexp
      have hexp' : algebraMap E K 0 + algebraMap E K 0 * γ +
          algebraMap E K (u₁ * u₂ - v₁ * v₂) * γ ^ 2 +
          algebraMap E K (u₁ * U₂ + u₂ * U₁ - (v₁ * V₂ + v₂ * V₁)) * γ ^ 3 +
          algebraMap E K (U₁ * U₂ - V₁ * V₂) * γ ^ 4 =
        algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
          algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
        simp only [map_zero, zero_mul, add_zero]
        exact hexp
      obtain ⟨_, _, h2, hl1_eq, _⟩ :=
        eq_of_linear_five_consecutive_powers_eq hlin hlr hexp'
      exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp hl1_eq⟩
    · obtain ⟨_, _, h2, _, hl1_eq, _⟩ :=
        eq_zero_of_linear_five_powers_same_eq hlin (by omega) hlr hexp
      exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp hl1_eq⟩
  have hfrob_sum : u₁ * u₂ ^ q + u₂ * u₁ ^ q = v₁ * v₂ ^ q + v₂ * v₁ ^ q := by
    dsimp only [U₁, U₂, V₁, V₂] at hcross
    linear_combination hcross - 2 * δ * hu12
  have hfrob_prod : (u₁ * u₂ ^ q) * (u₂ * u₁ ^ q) = (v₁ * v₂ ^ q) * (v₂ * v₁ ^ q) := by
    calc (u₁ * u₂ ^ q) * (u₂ * u₁ ^ q)
        = (u₁ * u₂) * (u₁ * u₂) ^ q := by rw [frobenius_natCard_mul]; ring
      _ = (v₁ * v₂) * (v₁ * v₂) ^ q := by rw [hu12]
      _ = (v₁ * v₂ ^ q) * (v₂ * v₁ ^ q) := by rw [frobenius_natCard_mul]; ring
  have hquad : (u₁ * u₂ ^ q - v₁ * v₂ ^ q) * (u₁ * u₂ ^ q - v₂ * v₁ ^ q) = 0 := by
    linear_combination (u₁ * u₂ ^ q) * hfrob_sum - hfrob_prod
  rcases mul_eq_zero.mp hquad with hcase1 | hcase2
  · obtain ⟨r, hr1, hr2⟩ := exists_units_smul_of_mul_and_frobenius_mul_eq
      hu₁ hv₁ hu₂ hv₂ hu12 (sub_eq_zero.mp hcase1) rfl
    left
    refine ⟨⟨r, ?_⟩, ⟨r⁻¹, ?_⟩⟩
    · rw [Units.smul_def, ← augSidonElem_smul, hr1]
    · rw [Units.smul_def, Units.val_inv_eq_inv_val, ← augSidonElem_smul, hr2]
  · obtain ⟨r, hr1, hr2⟩ := exists_units_smul_of_mul_and_frobenius_mul_eq
      hu₁ hv₂ hu₂ hv₁ (hu12.trans (mul_comm v₁ v₂)) (sub_eq_zero.mp hcase2) rfl
    right
    refine ⟨⟨r, ?_⟩, ⟨r⁻¹, ?_⟩⟩
    · rw [Units.smul_def, ← augSidonElem_smul, hr1]
    · rw [Units.smul_def, Units.val_inv_eq_inv_val, ← augSidonElem_smul, hr2]

private lemma mem_augSidonCore_mul_self (E : IntermediateField F K) (γ : K) (δ : E) (l : ℕ)
    {z : K} (hz : z ∈ augSidonCore E γ δ l * augSidonCore E γ δ l) :
    ∃ c₂ c₁ c₀ : E,
      z = algebraMap E K c₂ * γ ^ 2 + algebraMap E K c₁ * γ ^ (l + 1) +
        algebraMap E K c₀ * γ ^ (2 * l) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨u * v, u * (v ^ Nat.card F + δ * v) + v * (u ^ Nat.card F + δ * u),
      (u ^ Nat.card F + δ * u) * (v ^ Nat.card F + δ * v), ?_⟩
    simp only [augSidonElem, map_mul, map_add, pow_succ, two_mul, pow_add]
    ring
  · rintro z₁ z₂ ⟨c₂, c₁, c₀, rfl⟩ ⟨d₂, d₁, d₁', rfl⟩
    refine ⟨c₂ + d₂, c₁ + d₁, c₀ + d₁', ?_⟩
    simp only [map_add, add_mul]
    ring

/-- Internal direct sum $F \oplus U'_{\delta, l} \oplus (U'_{\delta, l})^2$ when $2 \le l$ and
$2l < r$. -/
theorem isInternalDirectSum3_baseField_augSidonCore {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl : 2 ≤ l) (hlr : 2 * l < Module.finrank E K) :
    IsInternalDirectSum3 (baseFieldSubmodule F K) (augSidonCore E γ δ l)
      (augSidonCore E γ δ l * augSidonCore E γ δ l) := by
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    rintro z ⟨⟨a, rfl⟩, hz_sup⟩
    simp only [Algebra.linearMap_apply] at hz_sup ⊢
    rcases Submodule.mem_sup.mp hz_sup with ⟨_, ⟨u, rfl⟩, w, hw, hsum⟩
    rcases mem_augSidonCore_mul_self E γ δ l hw with ⟨c₂, c₁, c₀, rfl⟩
    have h0 : algebraMap E K (algebraMap F E a) + algebraMap E K (-u) * γ +
        algebraMap E K (-c₂) * γ ^ 2 + algebraMap E K (-(u ^ Nat.card F + δ * u)) * γ ^ l +
        algebraMap E K (-c₁) * γ ^ (l + 1) + algebraMap E K (-c₀) * γ ^ (2 * l) = 0 := by
      simp only [map_neg, neg_mul, ← IsScalarTower.algebraMap_apply]
      dsimp only [augSidonElem] at hsum
      linear_combination -hsum
    have ha0 : algebraMap F E a = 0 := by
      by_cases hl2 : l = 2
      · subst hl2
        have h0' : algebraMap E K (algebraMap F E a) + algebraMap E K (-u) * γ +
            algebraMap E K (-c₂ + -(u ^ Nat.card F + δ * u)) * γ ^ 2 +
            algebraMap E K (-c₁) * γ ^ 3 + algebraMap E K (-c₀) * γ ^ 4 =
          algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
            algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
          simp only [map_zero, zero_mul, add_zero, map_add, add_mul]
          linear_combination h0
        exact (eq_of_linear_five_consecutive_powers_eq hlin hlr h0').1
      · exact (eq_zero_of_linear_five_powers_same_eq hlin (by omega) hlr h0).1
    rw [Submodule.mem_bot, IsScalarTower.algebraMap_apply F E K a, ha0, map_zero]
  · rw [eq_bot_iff]
    rintro z ⟨⟨u, rfl⟩, hw⟩
    rcases mem_augSidonCore_mul_self E γ δ l hw with ⟨c₂, c₁, c₀, hzw⟩
    have h0 : algebraMap E K 0 + algebraMap E K u * γ +
        algebraMap E K (-c₂) * γ ^ 2 + algebraMap E K (u ^ Nat.card F + δ * u) * γ ^ l +
        algebraMap E K (-c₁) * γ ^ (l + 1) + algebraMap E K (-c₀) * γ ^ (2 * l) = 0 := by
      simp only [map_zero, zero_add, map_neg, neg_mul]
      dsimp only [augSidonElem] at hzw
      linear_combination hzw
    have hu0 : u = 0 := by
      by_cases hl2 : l = 2
      · subst hl2
        have h0' : algebraMap E K 0 + algebraMap E K u * γ +
            algebraMap E K (-c₂ + (u ^ Nat.card F + δ * u)) * γ ^ 2 +
            algebraMap E K (-c₁) * γ ^ 3 + algebraMap E K (-c₀) * γ ^ 4 =
          algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
            algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
          simp only [map_zero, zero_mul, add_zero, map_add, add_mul] at h0 ⊢
          linear_combination h0
        exact (eq_of_linear_five_consecutive_powers_eq hlin hlr h0').2.1
      · exact (eq_zero_of_linear_five_powers_same_eq hlin (by omega) hlr h0).2.1
    rw [Submodule.mem_bot, hu0]
    exact augSidonElem_zero E γ δ l

/-- Any non-fixing shift of `augSidonCore E γ δ l` meets `augSidonCore E γ δ l` in dimension at
most $1$ when $2 \le [E : F]$, $2 \le l$, and $2l < r$. -/
theorem disjoint_augSidonCore_cyclicShift [Finite K] {E : IntermediateField F K} {γ : K}
    (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl : 2 ≤ l) (hlr : 2 * l < Module.finrank E K)
    {α : Kˣ} (hα : cyclicShift (α : K) (augSidonCore E γ δ l) ≠ augSidonCore E γ δ l) :
    Module.finrank F ↥(augSidonCore E γ δ l ⊓
      cyclicShift (α : K) (augSidonCore E γ δ l)) ≤ 1 := by
  have hl1 : 1 < l := by omega
  have hl_lt_r : l < Module.finrank E K := by omega
  have hdim := finrank_augSidonCore hlin δ hl1 hl_lt_r
  have hsidon := augSidonCore_isSidonSpace hlin δ hl hlr
  have ⟨_, hmin, _⟩ :=
    (card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace hk hdim).mpr hsidon
  have hdist := hmin (augSidonCore E γ δ l) (self_mem_cyclicOrbit _)
    (cyclicShift (α : K) (augSidonCore E γ δ l)) ⟨α, rfl⟩ hα.symm
  rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdim
    ((finrank_cyclicShift (Units.ne_zero α) _).trans hdim)] at hdist
  have hle : Module.finrank F ↥(augSidonCore E γ δ l ⊓
      cyclicShift (α : K) (augSidonCore E γ δ l)) ≤ Module.finrank F E :=
    hdim ▸ Submodule.finrank_mono inf_le_left
  omega

/-- **Lemma 3.10**: for $2 \le l$ and $2l < r$, the augmented subspace
$U_{\delta, l} = F + U'_{\delta, l}$ is a Sidon space. -/
theorem lemma3_10 [Finite K] {E : IntermediateField F K} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)))
    (δ : E) {l : ℕ} (hl : 2 ≤ l) (hlr : 2 * l < Module.finrank E K) :
    IsSidonSpace F (augSidonSubspace E γ δ l) := by
  have hF_sidon : IsSidonSpace F (baseFieldSubmodule F K) := by
    intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 _
    have hspan_eq : ∀ x ∈ baseFieldSubmodule F K, x ≠ 0 →
        Submodule.span F {x} = baseFieldSubmodule F K := by
      intro x hx hx0
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) ?_
      rw [finrank_span_singleton hx0, finrank_baseFieldSubmodule]
    rw [hspan_eq a ha ha0, hspan_eq b hb hb0, hspan_eq c hc hc0, hspan_eq d hd hd0]
  have hF_mul_F : baseFieldSubmodule F K * baseFieldSubmodule F K = baseFieldSubmodule F K := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.mul_le]
      rintro a ha b hb
      exact mul_baseField_mem_left ha hb
    · rintro _ ⟨a, rfl⟩
      simp only [Algebra.linearMap_apply]
      have h1 : (1 : K) ∈ baseFieldSubmodule F K := ⟨1, by simp⟩
      have ha : algebraMap F K a ∈ baseFieldSubmodule F K := ⟨a, rfl⟩
      simpa using Submodule.mul_mem_mul h1 ha
  have hF_mul_U : baseFieldSubmodule F K * augSidonCore E γ δ l = augSidonCore E γ δ l := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.mul_le]
      rintro a ha u hu
      exact mul_baseField_mem_left ha hu
    · intro u hu
      have h1 : (1 : K) ∈ baseFieldSubmodule F K := ⟨1, by simp⟩
      simpa using Submodule.mul_mem_mul h1 hu
  have hsum : IsInternalDirectSum3
      (baseFieldSubmodule F K * baseFieldSubmodule F K)
      (baseFieldSubmodule F K * augSidonCore E γ δ l)
      (augSidonCore E γ δ l * augSidonCore E γ δ l) := by
    rw [hF_mul_F, hF_mul_U]
    exact isInternalDirectSum3_baseField_augSidonCore hlin δ hl hlr
  have hcross : ∀ α : Kˣ, Module.finrank F ↥(baseFieldSubmodule F K ⊓
      cyclicShift (α : K) (augSidonCore E γ δ l)) ≤ 1 := fun α ↦
    finrank_baseFieldSubmodule F K ▸ Submodule.finrank_mono inf_le_left
  exact IsSidonSpace.sup_of_directSum hF_sidon (augSidonCore_isSidonSpace hlin δ hl hlr)
    hsum hcross

end AugmentedSidonSubspaces

end Papers.arxiv_2305_13913
