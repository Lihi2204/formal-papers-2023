module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Exposedness of elementary
   positive maps between matrix algebras", arXiv:2301.05788 (v1),
   https://arxiv.org/abs/2301.05788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05788.BlockPos

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Cone Duality and Bi-Dual Face Characterization of Exposed Positive Maps

This module proves:
* Closedness of the separable matrix cone and superpositive cone `𝕊ℙ₁[M_m, M_n]` via
  Carathéodory compactness,
* Bipolar cone duality `ℙ₁* = 𝕊ℙ₁` via Hahn–Banach separation (Section 2, L242–248),
* Characterization of exposed rays via bi-dual faces `φ'' = ℝ≥0 · φ` (Section 2, L251–258),
* Bi-dual face criteria eqs. (5) and (6) (`bidual-2` and `bidual-1`, Section 2, L260–272).
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder

noncomputable section

public section

/-- The Choi isomorphism as a continuous `ℂ`-linear map `MatMap m n →L[ℂ] M_{m×n}(ℂ)`. -/
def choiCLM (m n : ℕ) : MatMap m n →L[ℂ] Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ Matrix.choiMatrix φ
      map_add' := choiMatrix_add
      map_smul' := choiMatrix_smul }

@[simp]
lemma choiCLM_apply {m n : ℕ} (φ : MatMap m n) :
    choiCLM m n φ = Matrix.choiMatrix φ := by
  rfl

/-- The inverse Choi isomorphism as a continuous `ℂ`-linear map `M_{m×n}(ℂ) →L[ℂ] MatMap m n`. -/
def ofChoiCLM (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ →L[ℂ] MatMap m n :=
  LinearMap.toContinuousLinearMap
    { toFun := ofChoiMatrix
      map_add' := fun ϱ₁ ϱ₂ ↦ by
        apply choiMatrix_injective; dsimp only
        rw [choiMatrix_add, choiMatrix_ofChoiMatrix, choiMatrix_ofChoiMatrix,
          choiMatrix_ofChoiMatrix]
      map_smul' := fun c ϱ ↦ by
        apply choiMatrix_injective; dsimp only
        rw [RingHom.id_apply, choiMatrix_smul, choiMatrix_ofChoiMatrix, choiMatrix_ofChoiMatrix] }

@[simp]
lemma ofChoiCLM_apply {m n : ℕ} (ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    ofChoiCLM m n ϱ = ofChoiMatrix ϱ := by
  rfl

private def sepMatUnitAtom (m n : ℕ) : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
  (fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦ vecProj (kronVec p.1 p.2)) ''
    ({ξ : Fin m → ℂ | ∑ i, ‖ξ i‖ ^ 2 = 1} ×ˢ {η : Fin n → ℂ | ∑ j, ‖η j‖ ^ 2 = 1})

private lemma isCompact_unitSpherePi (k : ℕ) :
    IsCompact {ξ : Fin k → ℂ | ∑ i : Fin k, ‖ξ i‖ ^ 2 = 1} := by
  have hclosed : IsClosed {ξ : Fin k → ℂ | ∑ i : Fin k, ‖ξ i‖ ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : {ξ : Fin k → ℂ | ∑ i : Fin k, ‖ξ i‖ ^ 2 = 1} ⊆
      Metric.closedBall (0 : Fin k → ℂ) 1 := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖ξ i‖ ^ 2 ≤ 1 := by
      rw [← hξ]
      exact Finset.single_le_sum (f := fun j ↦ ‖ξ j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  exact (isCompact_closedBall (0 : Fin k → ℂ) 1).of_isClosed_subset hclosed hsub

private lemma isCompact_sepMatUnitAtom (m n : ℕ) : IsCompact (sepMatUnitAtom m n) := by
  refine ((isCompact_unitSpherePi m).prod (isCompact_unitSpherePi n)).image ?_
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  simp only [vecProj_apply, kronVec_apply]
  fun_prop

private lemma trace_of_mem_sepMatUnitAtom {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : ϱ ∈ sepMatUnitAtom m n) :
    ϱ.trace = 1 := by
  rcases hϱ with ⟨⟨ξ, η⟩, ⟨hξ, hη⟩, rfl⟩
  simp only [Matrix.trace, Matrix.diag, vecProj_apply, kronVec_apply, Fintype.sum_prod_type]
  have hnorm : ∀ {k : ℕ} (v : Fin k → ℂ), ∑ i : Fin k, v i * star (v i) =
      ((∑ i : Fin k, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    intro k v
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
  calc ∑ i : Fin m, ∑ j : Fin n, ξ i * η j * star (ξ i * η j)
      = ∑ i : Fin m, (ξ i * star (ξ i)) * ∑ j : Fin n, η j * star (η j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [star_mul']; ring
    _ = (∑ i : Fin m, ξ i * star (ξ i)) * (∑ j : Fin n, η j * star (η j)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ((∑ i, ‖ξ i‖ ^ 2 : ℝ) : ℂ) * ((∑ j, ‖η j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hnorm ξ, hnorm η]
    _ = 1 := by rw [hξ, hη]; simp

private lemma trace_of_mem_convexHull_sepMatUnitAtom {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hϱ : ϱ ∈ convexHull ℝ (sepMatUnitAtom m n)) :
    ϱ.trace = 1 := by
  let S : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := {σ | σ.trace = 1}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b _ _ hab
    have hx' : x.trace = 1 := hx
    have hy' : y.trace = 1 := hy
    change (a • x + b • y).trace = 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx', hy']
    simp only [Complex.real_smul, mul_one]
    exact_mod_cast hab
  exact convexHull_min (fun _ h ↦ trace_of_mem_sepMatUnitAtom h) hconv hϱ

private lemma convex_isSeparableMatrix (m n : ℕ) :
    Convex ℝ {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ | IsSeparableMatrix ϱ} := by
  intro x hx y hy a b ha hb _
  have hx' : ofChoiMatrix x ∈ superpositiveMapCone m n := by
    rw [mem_superpositiveMapCone_iff, choiMatrix_ofChoiMatrix]; exact hx
  have hy' : ofChoiMatrix y ∈ superpositiveMapCone m n := by
    rw [mem_superpositiveMapCone_iff, choiMatrix_ofChoiMatrix]; exact hy
  have hcomb : a • ofChoiMatrix x + b • ofChoiMatrix y ∈ superpositiveMapCone m n := by
    have ha' : a • ofChoiMatrix x ∈ superpositiveMapCone m n := by
      by_cases ha0 : a = 0
      · rw [ha0, zero_smul]; exact zero_mem_superpositiveMapCone m n
      · exact (superpositiveMapCone m n).smul_mem (lt_of_le_of_ne ha (Ne.symm ha0)) hx'
    have hb' : b • ofChoiMatrix y ∈ superpositiveMapCone m n := by
      by_cases hb0 : b = 0
      · rw [hb0, zero_smul]; exact zero_mem_superpositiveMapCone m n
      · exact (superpositiveMapCone m n).smul_mem (lt_of_le_of_ne hb (Ne.symm hb0)) hy'
    exact (superpositiveMapCone m n).add_mem ha' hb'
  rw [mem_superpositiveMapCone_iff, choiMatrix_add, choiMatrix_real_smul, choiMatrix_real_smul,
    choiMatrix_ofChoiMatrix, choiMatrix_ofChoiMatrix] at hcomb
  simpa [Complex.real_smul] using hcomb

private lemma isSeparableMatrix_of_mem_convexHull_sepMatUnitAtom {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hϱ : ϱ ∈ convexHull ℝ (sepMatUnitAtom m n)) :
    IsSeparableMatrix ϱ := by
  have hsub : sepMatUnitAtom m n ⊆ {σ | IsSeparableMatrix σ} := by
    rintro _ ⟨⟨ξ, η⟩, _, rfl⟩
    rw [Set.mem_ofPred_eq, isSeparableMatrix_def]
    exact ⟨1, fun _ ↦ ξ, fun _ ↦ η, by simp⟩
  exact convexHull_min hsub (convex_isSeparableMatrix m n) hϱ

private lemma exists_pos_smul_convexHull_sepMatUnitAtom {m n : ℕ}
    {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hϱ : IsSeparableMatrix ϱ) (hne : ϱ ≠ 0) :
    ∃ (t : ℝ) (σ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ),
      0 < t ∧ σ ∈ convexHull ℝ (sepMatUnitAtom m n) ∧ ϱ = t • σ := by
  rw [isSeparableMatrix_def] at hϱ
  rcases hϱ with ⟨k, ξ, η, rfl⟩
  let w : Fin k → ℝ := fun r ↦ (∑ i, ‖ξ r i‖ ^ 2) * (∑ j, ‖η r j‖ ^ 2)
  have hw_nonneg : ∀ r, 0 ≤ w r := fun r ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let t : ℝ := ∑ r : Fin k, w r
  have ht_pos : 0 < t := by
    by_contra ht
    push Not at ht
    have ht0 : t = 0 := le_antisymm ht (Finset.sum_nonneg fun r _ ↦ hw_nonneg r)
    apply hne
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hwr : w r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hw_nonneg j)).mp ht0 r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hwr with h1 | h2
    · have hξ0 : ∀ i, ξ r i = 0 := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖ξ r j‖)).mp h1 i
          (Finset.mem_univ i)
        simpa using hi
      ext ⟨i, a⟩ ⟨j, b⟩; simp [vecProj_apply, kronVec_apply, hξ0 i]
    · have hη0 : ∀ a, η r a = 0 := fun a ↦ by
        have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖η r j‖)).mp h2 a
          (Finset.mem_univ a)
        simpa using ha
      ext ⟨i, a⟩ ⟨j, b⟩; simp [vecProj_apply, kronVec_apply, hη0 a]
  let active := Finset.univ.filter fun r : Fin k ↦ 0 < w r
  have hactive_sum : ∑ r ∈ active, w r = t := by
    symm
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
    exact le_antisymm hr (hw_nonneg r)
  let atom : Fin k → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := fun r ↦
    vecProj (kronVec
      (fun i ↦ ((Real.sqrt (∑ x, ‖ξ r x‖ ^ 2))⁻¹ : ℂ) * ξ r i)
      (fun j ↦ ((Real.sqrt (∑ y, ‖η r y‖ ^ 2))⁻¹ : ℂ) * η r j))
  have hatom_mem : ∀ r ∈ active, atom r ∈ sepMatUnitAtom m n := by
    intro r hr
    have hwr : 0 < w r := (Finset.mem_filter.mp hr).2
    have hξpos : 0 < ∑ x, ‖ξ r x‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ x, ‖ξ r x‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [w, h0] at hwr
    have hηpos : 0 < ∑ y, ‖η r y‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ y, ‖η r y‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [w, h0] at hwr
    refine ⟨(fun i ↦ ((Real.sqrt (∑ x, ‖ξ r x‖ ^ 2))⁻¹ : ℂ) * ξ r i,
      fun j ↦ ((Real.sqrt (∑ y, ‖η r y‖ ^ 2))⁻¹ : ℂ) * η r j), ⟨?_, ?_⟩, rfl⟩
    · change ∑ i, ‖((Real.sqrt (∑ x, ‖ξ r x‖ ^ 2))⁻¹ : ℂ) * ξ r i‖ ^ 2 = 1
      have hsq : Real.sqrt (∑ x, ‖ξ r x‖ ^ 2) ^ 2 = ∑ x, ‖ξ r x‖ ^ 2 := Real.sq_sqrt hξpos.le
      simp only [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hξpos), inv_pow, hsq, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hξpos.ne'
    · change ∑ j, ‖((Real.sqrt (∑ y, ‖η r y‖ ^ 2))⁻¹ : ℂ) * η r j‖ ^ 2 = 1
      have hsq : Real.sqrt (∑ y, ‖η r y‖ ^ 2) ^ 2 = ∑ y, ‖η r y‖ ^ 2 := Real.sq_sqrt hηpos.le
      simp only [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hηpos), inv_pow, hsq, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hηpos.ne'
  refine ⟨t, ∑ r ∈ active, (w r / t) • atom r, ht_pos, ?_, ?_⟩
  · refine (convex_convexHull ℝ (sepMatUnitAtom m n)).sum_mem
      (fun r _ ↦ div_nonneg (hw_nonneg r) ht_pos.le) ?_
      (fun r hr ↦ subset_convexHull ℝ _ (hatom_mem r hr))
    rw [← Finset.sum_div, hactive_sum, div_self ht_pos.ne']
  · rw [Finset.smul_sum]
    have hsplit : ∑ r : Fin k, vecProj (kronVec (ξ r) (η r)) =
        ∑ r ∈ active, vecProj (kronVec (ξ r) (η r)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      have hwr : w r = 0 := le_antisymm hr (hw_nonneg r)
      rcases mul_eq_zero.mp hwr with h1 | h2
      · have hξ0 : ∀ i, ξ r i = 0 := fun i ↦ by
          have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖ξ r j‖)).mp h1 i
            (Finset.mem_univ i)
          simpa using hi
        ext ⟨i, a⟩ ⟨j, b⟩; simp [vecProj_apply, kronVec_apply, hξ0 i]
      · have hη0 : ∀ a, η r a = 0 := fun a ↦ by
          have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖η r j‖)).mp h2 a
            (Finset.mem_univ a)
          simpa using ha
        ext ⟨i, a⟩ ⟨j, b⟩; simp [vecProj_apply, kronVec_apply, hη0 a]
    rw [hsplit]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hwr : 0 < w r := (Finset.mem_filter.mp hr).2
    have hξpos : 0 < ∑ x, ‖ξ r x‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ x, ‖ξ r x‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [w, h0] at hwr
    have hηpos : 0 < ∑ y, ‖η r y‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ y, ‖η r y‖ ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [w, h0] at hwr
    rw [smul_smul, mul_div_cancel₀ (w r) ht_pos.ne']
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.smul_apply, Complex.real_smul, atom, vecProj_apply, kronVec_apply,
      star_mul', Complex.star_def, star_inv₀, Complex.conj_ofReal]
    have hsq1 : (Real.sqrt (∑ x, ‖ξ r x‖ ^ 2) : ℂ) * (Real.sqrt (∑ x, ‖ξ r x‖ ^ 2) : ℂ) =
        ((∑ x, ‖ξ r x‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hξpos.le
    have hsq2 : (Real.sqrt (∑ y, ‖η r y‖ ^ 2) : ℂ) * (Real.sqrt (∑ y, ‖η r y‖ ^ 2) : ℂ) =
        ((∑ y, ‖η r y‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hηpos.le
    have hs1ne : (Real.sqrt (∑ x, ‖ξ r x‖ ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hξpos).ne'
    have hs2ne : (Real.sqrt (∑ y, ‖η r y‖ ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hηpos).ne'
    have hwc : (w r : ℂ) = ((∑ x, ‖ξ r x‖ ^ 2 : ℝ) : ℂ) * ((∑ y, ‖η r y‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast rfl
    rw [hwc, ← hsq1, ← hsq2]
    field_simp [hs1ne, hs2ne]

/-- The cone of separable matrices in `M_m ⊗ M_n` is closed. -/
theorem isClosed_isSeparableMatrix (m n : ℕ) :
    IsClosed {ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ | IsSeparableMatrix ϱ} := by
  let S : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := {ϱ | IsSeparableMatrix ϱ}
  let K : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := convexHull ℝ (sepMatUnitAtom m n)
  have hK : IsCompact K := (isCompact_sepMatUnitAtom m n).convexHull
  have htr_cont : Continuous fun ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ ↦ ϱ.trace.re :=
    Complex.continuous_re.comp (by
      change Continuous fun ϱ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ ↦
        ∑ p : Fin m × Fin n, ϱ p p
      fun_prop)
  have h0S : (0 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) ∈ S := by
    rw [Set.mem_ofPred_eq, isSeparableMatrix_def]
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let R : ℝ := max 0 x.trace.re + 1
  let U : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := {ϱ | ϱ.trace.re < R}
  let C : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
    (fun p : ℝ × Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ ↦ p.1 • p.2) '' (Set.Icc 0 R ×ˢ K)
  let C₀ : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := {0} ∪ C
  have hU_open : IsOpen U := isOpen_lt htr_cont continuous_const
  have hxU : x ∈ U := by
    change x.trace.re < max 0 x.trace.re + 1
    linarith [le_max_right (0 : ℝ) x.trace.re]
  have hC_closed : IsClosed C :=
    (isCompact_Icc.prod hK).image (continuous_fst.smul continuous_snd) |>.isClosed
  have hC₀_closed : IsClosed C₀ := isClosed_singleton.union hC_closed
  have hC₀_sub : C₀ ⊆ S := by
    rintro ϱ (rfl | ⟨⟨t, σ⟩, ⟨⟨ht0, _⟩, hσK⟩, rfl⟩)
    · exact h0S
    · by_cases ht : t = 0
      · simpa [ht] using h0S
      · have hσS : IsSeparableMatrix σ := isSeparableMatrix_of_mem_convexHull_sepMatUnitAtom hσK
        have hmem : t • ofChoiMatrix σ ∈ superpositiveMapCone m n :=
          (superpositiveMapCone m n).smul_mem (lt_of_le_of_ne ht0 (Ne.symm ht))
            (by rw [mem_superpositiveMapCone_iff, choiMatrix_ofChoiMatrix]; exact hσS)
        rw [mem_superpositiveMapCone_iff, choiMatrix_real_smul, choiMatrix_ofChoiMatrix] at hmem
        simpa [S, Complex.real_smul] using hmem
  have hxC₀ : x ∉ C₀ := fun h ↦ hx (hC₀_sub h)
  refine Filter.mem_of_superset ((hU_open.inter hC₀_closed.isOpen_compl).mem_nhds ⟨hxU, hxC₀⟩) ?_
  intro y ⟨hyU, hyC₀⟩ hyS
  apply hyC₀
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  · obtain ⟨t, σ, ht_pos, hσK, rfl⟩ := exists_pos_smul_convexHull_sepMatUnitAtom hyS hy0
    have htr1 : σ.trace = 1 := trace_of_mem_convexHull_sepMatUnitAtom hσK
    have ht_eq : (t • σ).trace.re = t := by
      rw [Matrix.trace_smul, htr1, Complex.real_smul, mul_one, Complex.ofReal_re]
    have htR : t ≤ R := le_of_lt (ht_eq ▸ hyU)
    exact Or.inr ⟨⟨t, σ⟩, ⟨⟨ht_pos.le, htR⟩, hσK⟩, rfl⟩

/-- The superpositive cone `𝕊ℙ₁[M_m, M_n]` is closed in `L(M_m, M_n)`. -/
theorem isClosed_superpositiveMapCone (m n : ℕ) :
    IsClosed (superpositiveMapCone m n : Set (MatMap m n)) := by
  have heq : (superpositiveMapCone m n : Set (MatMap m n)) =
      (choiCLM m n) ⁻¹' {ϱ | IsSeparableMatrix ϱ} := by
    ext φ
    simp [mem_superpositiveMapCone_iff]
  rw [heq]
  exact (isClosed_isSeparableMatrix m n).preimage (choiCLM m n).continuous

/-- Every continuous real-linear functional on `MatMap m n` agrees on Hermiticity-preserving maps
with `Re ⟨·, Φ⟩` for some Hermiticity-preserving `Φ : MatMap m n`. -/
lemma exists_repr_strongDual_real {m n : ℕ} (f : StrongDual ℝ (MatMap m n)) :
    ∃ Φ : MatMap m n, IsHermitianPreserving Φ ∧
      ∀ ψ : MatMap m n, IsHermitianPreserving ψ → f ψ = (mapPairing ψ Φ).re := by
  let a : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    Matrix.of fun p q ↦
      (f (ofChoiMatrix (Matrix.single p q 1)) : ℂ) -
        Complex.I * (f (ofChoiMatrix (Complex.I • Matrix.single p q 1)) : ℂ)
  have hf_eq : ∀ ψ : MatMap m n, f ψ = (matrixPairing (Matrix.choiMatrix ψ) a).re := by
    intro ψ
    have hdecomp : Matrix.choiMatrix ψ = ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
        (((Matrix.choiMatrix ψ p q).re : ℝ) • Matrix.single p q (1 : ℂ) +
          ((Matrix.choiMatrix ψ p q).im : ℝ) • (Complex.I • Matrix.single p q (1 : ℂ))) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single,
        Matrix.of_apply, ite_and, Complex.real_smul, smul_eq_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simpa [mul_comm] using (Complex.re_add_im (Matrix.choiMatrix ψ r c)).symm
        · intro q _ hq; simp [hq]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro p _ hp
        simp only [hp, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hψ_eq : ψ = ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
        (((Matrix.choiMatrix ψ p q).re : ℝ) • ofChoiMatrix (Matrix.single p q 1) +
          ((Matrix.choiMatrix ψ p q).im : ℝ) •
            ofChoiMatrix (Complex.I • Matrix.single p q 1)) := by
      apply choiMatrix_injective
      dsimp only
      conv_lhs => rw [hdecomp]
      rw [choiMatrix_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [choiMatrix_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [choiMatrix_add, choiMatrix_real_smul, choiMatrix_real_smul,
        choiMatrix_ofChoiMatrix, choiMatrix_ofChoiMatrix]
      ext r c; simp [Complex.real_smul]
    conv_lhs => rw [hψ_eq]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, matrixPairing_eq_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [a, Complex.mul_re, Complex.mul_im]
  let aH : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := ((2 : ℂ)⁻¹) • (a + aᴴ)
  have haH : aH.IsHermitian := by
    change aHᴴ = aH
    simp [aH, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  refine ⟨ofChoiMatrix aH, (isHermitianPreserving_iff_choiMatrix_isHermitian _).mpr (by simpa), ?_⟩
  intro ψ hψ
  rw [hf_eq ψ, mapPairing_def, choiMatrix_ofChoiMatrix]
  have hψH : (Matrix.choiMatrix ψ).IsHermitian :=
    (isHermitianPreserving_iff_choiMatrix_isHermitian ψ).mp hψ
  have hconj : (matrixPairing (Matrix.choiMatrix ψ) aᴴ).re =
      (matrixPairing (Matrix.choiMatrix ψ) a).re := by
    have h1 : star (matrixPairing (Matrix.choiMatrix ψ) a) =
        matrixPairing (Matrix.choiMatrix ψ) aᴴ := by
      simp only [matrixPairing_eq_sum, star_sum, star_mul', Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      have hpq : star (Matrix.choiMatrix ψ p q) = Matrix.choiMatrix ψ q p := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hψH q) p
      rw [hpq]
    have h2 := congr_arg Complex.re h1
    simpa [Complex.star_def] using h2.symm
  rw [show aH = ((2 : ℂ)⁻¹) • (a + aᴴ) from rfl, matrixPairing_smul_right,
    matrixPairing_add_right]
  have hhalf : ((2 : ℂ)⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, hconj]
  ring

/-- Second half of cone duality (bipolar theorem): `ψ ∈ 𝕊ℙ₁` iff `⟨φ, ψ⟩ ≥ 0` for all `φ ∈ ℙ₁`
(Section 2, L244–247). -/
theorem mem_superpositiveMapCone_iff_forall_positive_nonneg {m n : ℕ} (ψ : MatMap m n) :
    ψ ∈ superpositiveMapCone m n ↔
      IsHermitianPreserving ψ ∧ ∀ φ ∈ positiveMapCone m n, 0 ≤ mapPairing φ ψ := by
  constructor
  · intro hψ
    have hsep : IsSeparableMatrix (Matrix.choiMatrix ψ) := mem_superpositiveMapCone_iff.mp hψ
    refine ⟨(isHermitianPreserving_iff_choiMatrix_isHermitian ψ).mpr hsep.isHermitian,
      fun φ hφ ↦ mapPairing_nonneg_of_pos_superpos hφ hψ⟩
  · rintro ⟨hψH, hdual⟩
    by_contra hnot
    let flat : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ →L[ℝ]
        ((Fin m × Fin n) × (Fin m × Fin n) → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun ϱ p ↦ ϱ p.1 p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let unflat : ((Fin m × Fin n) × (Fin m × Fin n) → ℂ) →L[ℝ]
        Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v p q ↦ v (p, q)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let sepFlat : Set ((Fin m × Fin n) × (Fin m × Fin n) → ℂ) :=
      unflat ⁻¹' {ϱ | IsSeparableMatrix ϱ}
    have hsepFlat_conv : Convex ℝ sepFlat :=
      (convex_isSeparableMatrix m n).linear_preimage unflat.toLinearMap
    have hsepFlat_closed : IsClosed sepFlat :=
      (isClosed_isSeparableMatrix m n).preimage unflat.continuous
    have hnotFlat : flat (Matrix.choiMatrix ψ) ∉ sepFlat := by
      intro hmem
      apply hnot
      rw [mem_superpositiveMapCone_iff]
      exact hmem
    obtain ⟨g, u, hgu, hgx⟩ :=
      geometric_hahn_banach_closed_point hsepFlat_conv hsepFlat_closed hnotFlat
    let f : StrongDual ℝ (MatMap m n) :=
      (g.comp flat).comp ((choiCLM m n).restrictScalars ℝ)
    have hf_apply : ∀ θ : MatMap m n, f θ = g (flat (Matrix.choiMatrix θ)) := fun _ ↦ rfl
    obtain ⟨Φ, hΦH, hf_repr⟩ := exists_repr_strongDual_real f
    have hu_pos : 0 < u := by
      have h0sep : IsSeparableMatrix (unflat 0) := by
        rw [isSeparableMatrix_def]
        exact ⟨0, Fin.elim0, Fin.elim0, by simp [unflat]⟩
      have h0 := hgu 0 h0sep
      simpa using h0
    have hnonpos : ∀ σ ∈ superpositiveMapCone m n, f σ ≤ 0 := by
      intro σ hσ
      by_contra hpos
      push Not at hpos
      let t : ℝ := (u + 1) / f σ
      have ht : 0 < t := div_pos (by linarith) hpos
      have hmem : t • σ ∈ superpositiveMapCone m n := (superpositiveMapCone m n).smul_mem ht hσ
      have hlt : f (t • σ) < u := by
        rw [hf_apply]
        exact hgu (flat (Matrix.choiMatrix (t • σ))) (mem_superpositiveMapCone_iff.mp hmem)
      rw [map_smul, smul_eq_mul] at hlt
      have heq : t * f σ = u + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    have hnegΦ_pos : (-Φ) ∈ positiveMapCone m n := by
      rw [mem_positiveMapCone_iff_forall_superpositive_nonneg]
      intro σ hσ
      have hsep : IsSeparableMatrix (Matrix.choiMatrix σ) := mem_superpositiveMapCone_iff.mp hσ
      have hσH : IsHermitianPreserving σ :=
        (isHermitianPreserving_iff_choiMatrix_isHermitian σ).mpr hsep.isHermitian
      have hle := hnonpos σ hσ
      rw [hf_repr σ hσH] at hle
      have hneg_pair : mapPairing (-Φ) σ = -mapPairing σ Φ := by
        rw [mapPairing_comm, mapPairing_def, mapPairing_def]
        have hc : Matrix.choiMatrix (⇑(-Φ)) = -Matrix.choiMatrix (⇑Φ) := by
          ext p q; simp [Matrix.choiMatrix_apply]
        rw [hc]
        simp [matrixPairing_eq_sum]
      rw [hneg_pair, Complex.le_def]
      have him : (mapPairing σ Φ).im = 0 := by
        rw [mapPairing_def]
        exact matrixPairing_im_eq_zero_of_isHermitian
          ((isHermitianPreserving_iff_choiMatrix_isHermitian σ).mp hσH)
          ((isHermitianPreserving_iff_choiMatrix_isHermitian Φ).mp hΦH)
      refine ⟨by simp; linarith, by simp [him]⟩
    have h0 := hdual (-Φ) hnegΦ_pos
    have hneg_pair : mapPairing (-Φ) ψ = -mapPairing ψ Φ := by
      rw [mapPairing_comm, mapPairing_def, mapPairing_def]
      have hc : Matrix.choiMatrix (⇑(-Φ)) = -Matrix.choiMatrix (⇑Φ) := by
        ext p q; simp [Matrix.choiMatrix_apply]
      rw [hc]
      simp [matrixPairing_eq_sum]
    rw [hneg_pair, Complex.le_def] at h0
    have hfψ : f ψ = (mapPairing ψ Φ).re := hf_repr ψ hψH
    have hfx : u < f ψ := by rw [hf_apply]; exact hgx
    simp only [Complex.zero_re, Complex.neg_re, neg_nonneg] at h0
    linarith

private lemma mapPairing_sum_left {ι : Type*} {m n : ℕ} (s : Finset ι) (f : ι → MatMap m n)
    (ψ : MatMap m n) :
    mapPairing (∑ x ∈ s, f x) ψ = ∑ x ∈ s, mapPairing (f x) ψ := by
  rw [mapPairing_def, choiMatrix_sum]
  simp only [matrixPairing_eq_sum, Matrix.sum_apply, Finset.sum_mul, mapPairing_def]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma mapPairing_sum_right {ι : Type*} {m n : ℕ} (s : Finset ι) (φ : MatMap m n)
    (f : ι → MatMap m n) :
    mapPairing φ (∑ x ∈ s, f x) = ∑ x ∈ s, mapPairing φ (f x) := by
  rw [mapPairing_comm, mapPairing_sum_left]
  refine Finset.sum_congr rfl fun _ _ ↦ mapPairing_comm _ _

/-- Bi-dual face characterization of exposed rays: `φ ∈ ℙ₁` generates an exposed ray iff
`φ'' = ℝ≥0 · φ` (Section 2, L251–258). -/
theorem isExposedPositiveMap_iff_bidualFace_eq_ray {m n : ℕ} (φ : MatMap m n) :
    IsExposedPositiveMap φ ↔ φ ∈ positiveMapCone m n ∧ bidualFace φ = nonnegRay φ := by
  rw [isExposedPositiveMap_def]
  constructor
  · rintro ⟨hφ, hexp⟩
    have hφ_pos : IsPositiveMap φ := mem_positiveMapCone_iff.mp hφ
    refine ⟨hφ, Set.Subset.antisymm ?_ ?_⟩
    · obtain ⟨l, hl⟩ := hexp ⟨0, zero_mem_nonnegRay φ⟩
      obtain ⟨Φ, hΦH, hl_repr⟩ := exists_repr_strongDual_real l
      have hl_nonpos : ∀ ψ ∈ positiveMapCone m n, l ψ ≤ 0 := by
        intro ψ hψ
        have h0 : (0 : MatMap m n) ∈ nonnegRay φ := zero_mem_nonnegRay φ
        rw [hl] at h0
        simpa using h0.2 ψ hψ
      have hl_φ : l φ = 0 := by
        have h1 : φ ∈ nonnegRay φ := self_mem_nonnegRay φ
        rw [hl] at h1
        exact le_antisymm (hl_nonpos φ hφ) (by simpa using h1.2 0 (zero_mem_positiveMapCone m n))
      have hnegΦ_mem : (-Φ) ∈ superpositiveMapCone m n := by
        rw [mem_superpositiveMapCone_iff_forall_positive_nonneg]
        refine ⟨?_, fun ψ hψ ↦ ?_⟩
        · rw [isHermitianPreserving_def] at hΦH ⊢
          intro a; simp [hΦH a]
        · have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ
          have hle := hl_nonpos ψ hψ
          rw [hl_repr ψ hψ_pos.isHermitianPreserving] at hle
          have hneg : mapPairing ψ (-Φ) = -mapPairing ψ Φ := by
            rw [mapPairing_def, mapPairing_def]
            have hc : Matrix.choiMatrix (⇑(-Φ)) = -Matrix.choiMatrix (⇑Φ) := by
              ext p q; simp [Matrix.choiMatrix_apply]
            rw [hc]; simp [matrixPairing_eq_sum]
          rw [hneg, Complex.le_def]
          have him : (mapPairing ψ Φ).im = 0 := by
            rw [mapPairing_def]
            exact matrixPairing_im_eq_zero_of_isHermitian hψ_pos.choiMatrix_isHermitian
              ((isHermitianPreserving_iff_choiMatrix_isHermitian Φ).mp hΦH)
          exact ⟨by simp; linarith, by simp [him]⟩
      have hnegΦ_dual : (-Φ) ∈ dualFace φ := by
        rw [mem_dualFace_iff]
        refine ⟨hnegΦ_mem, ?_⟩
        have hre : (mapPairing φ Φ).re = 0 := by
          rw [← hl_repr φ hφ_pos.isHermitianPreserving, hl_φ]
        have him : (mapPairing φ Φ).im = 0 := by
          rw [mapPairing_def]
          exact matrixPairing_im_eq_zero_of_isHermitian hφ_pos.choiMatrix_isHermitian
            ((isHermitianPreserving_iff_choiMatrix_isHermitian Φ).mp hΦH)
        have h0 : mapPairing φ Φ = 0 := Complex.ext hre him
        have hneg : mapPairing φ (-Φ) = -mapPairing φ Φ := by
          rw [mapPairing_def, mapPairing_def]
          have hc : Matrix.choiMatrix (⇑(-Φ)) = -Matrix.choiMatrix (⇑Φ) := by
            ext p q; simp [Matrix.choiMatrix_apply]
          rw [hc]; simp [matrixPairing_eq_sum]
        rw [hneg, h0, neg_zero]
      intro ψ hψ
      rw [mem_bidualFace_iff] at hψ
      have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ.1
      rw [hl]
      refine ⟨hψ.1, fun y hy ↦ ?_⟩
      have hpair0 : mapPairing (-Φ) ψ = 0 := hψ.2 (-Φ) hnegΦ_dual
      have hlψ : l ψ = 0 := by
        rw [hl_repr ψ hψ_pos.isHermitianPreserving]
        have hneg : mapPairing (-Φ) ψ = -mapPairing ψ Φ := by
          rw [mapPairing_comm, mapPairing_def, mapPairing_def]
          have hc : Matrix.choiMatrix (⇑(-Φ)) = -Matrix.choiMatrix (⇑Φ) := by
            ext p q; simp [Matrix.choiMatrix_apply]
          rw [hc]; simp [matrixPairing_eq_sum]
        rw [hneg, neg_eq_zero] at hpair0
        simp [hpair0]
      rw [hlψ]
      exact hl_nonpos y hy
    · intro ψ hψ
      rw [mem_nonnegRay_iff] at hψ
      rcases hψ with ⟨t, ht, rfl⟩
      rw [mem_bidualFace_iff]
      refine ⟨?_, fun ϱ hϱ ↦ ?_⟩
      · by_cases ht0 : t = 0
        · rw [ht0, zero_smul]; exact zero_mem_positiveMapCone m n
        · exact (positiveMapCone m n).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hφ
      · rw [mem_dualFace_iff] at hϱ
        rw [mapPairing_def, choiMatrix_real_smul, matrixPairing_smul_right,
          ← mapPairing_def, mapPairing_comm, hϱ.2, mul_zero]
  · rintro ⟨hφ, hbi⟩
    refine ⟨hφ, fun _ ↦ ?_⟩
    -- Extract a finite subset `t ⊆ choiMatrix '' dualFace φ` spanning its real linear span.
    let imgSet : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
      (fun x : MatMap m n ↦ Matrix.choiMatrix x) '' dualFace φ
    have hfg : (Submodule.span ℝ imgSet).FG := IsNoetherian.noetherian _
    obtain ⟨tMat, htMat_sub, htMat_span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
    classical
    let s : Finset (MatMap m n) := tMat.image ofChoiMatrix
    have hs_sub : (s : Set (MatMap m n)) ⊆ dualFace φ := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨ϱ, hϱt, rfl⟩
      obtain ⟨y, hy, hyEq⟩ := htMat_sub hϱt
      rw [← hyEq, ofChoiMatrix_choiMatrix]
      exact hy
    let ϱ₀ : MatMap m n := ∑ x ∈ s, x
    have hϱ₀_mem : ϱ₀ ∈ dualFace φ := by
      rw [mem_dualFace_iff]
      have hsp : ϱ₀ ∈ superpositiveMapCone m n :=
        Finset.sum_induction (fun x ↦ x) (fun x ↦ x ∈ superpositiveMapCone m n)
          (fun _ _ hx hy ↦ (superpositiveMapCone m n).add_mem hx hy)
          (zero_mem_superpositiveMapCone m n) (fun x hx ↦ (mem_dualFace_iff.mp (hs_sub hx)).1)
      have hpair : mapPairing φ ϱ₀ = 0 := by
        rw [mapPairing_sum_right]
        exact Finset.sum_eq_zero fun x hx ↦ (mem_dualFace_iff.mp (hs_sub hx)).2
      exact ⟨hsp, hpair⟩
    let lMat : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M ↦ -(matrixPairing (Matrix.choiMatrix ϱ₀) M).re
        map_add' := fun M₁ M₂ ↦ by
          simp only [matrixPairing_add_right, Complex.add_re]; ring
        map_smul' := fun c M ↦ by
          have hc : c • M = (c : ℂ) • M := by ext p q; simp [Complex.real_smul]
          rw [hc, matrixPairing_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]
          ring }
    let l : StrongDual ℝ (MatMap m n) :=
      lMat.toContinuousLinearMap.comp ((choiCLM m n).restrictScalars ℝ)
    have hl_apply : ∀ ψ : MatMap m n, l ψ = -(mapPairing ϱ₀ ψ).re := fun ψ ↦ by
      rw [mapPairing_def]; rfl
    refine ⟨l, ?_⟩
    rw [← hbi]
    ext ψ
    simp only [Set.mem_ofPred_eq, mem_bidualFace_iff, hl_apply]
    constructor
    · rintro ⟨hψ, hbiψ⟩
      refine ⟨hψ, fun y hy ↦ ?_⟩
      have hψ0 : mapPairing ϱ₀ ψ = 0 := hbiψ ϱ₀ hϱ₀_mem
      have hy0 : 0 ≤ mapPairing y ϱ₀ :=
        mapPairing_nonneg_of_pos_superpos hy (mem_dualFace_iff.mp hϱ₀_mem).1
      rw [mapPairing_comm, Complex.le_def] at hy0
      simp only [hψ0, Complex.zero_re, neg_zero, neg_nonpos]
      exact hy0.1
    · rintro ⟨hψ, hmax⟩
      have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ
      refine ⟨hψ, fun ϱ hϱ ↦ ?_⟩
      have hle0 : -(mapPairing ϱ₀ ψ).re = 0 := by
        have h1 := hmax 0 (zero_mem_positiveMapCone m n)
        have h00 : mapPairing ϱ₀ 0 = 0 := by
          rw [mapPairing_def, choiMatrix_zero, matrixPairing_zero_right]
        rw [h00, Complex.zero_re, neg_zero] at h1
        have h2 : 0 ≤ mapPairing ψ ϱ₀ :=
          mapPairing_nonneg_of_pos_superpos hψ (mem_dualFace_iff.mp hϱ₀_mem).1
        rw [mapPairing_comm, Complex.le_def, Complex.zero_re] at h2
        linarith
      have hre_sum : ∑ x ∈ s, (mapPairing x ψ).re = 0 := by
        rw [mapPairing_sum_left, Complex.re_sum] at hle0
        linarith
      have hx0 : ∀ x ∈ s, mapPairing x ψ = 0 := by
        intro x hx
        have hnn : ∀ y ∈ s, 0 ≤ (mapPairing y ψ).re := fun y hy ↦ by
          have h := mapPairing_nonneg_of_pos_superpos hψ (mem_dualFace_iff.mp (hs_sub hy)).1
          rw [mapPairing_comm, Complex.le_def] at h
          exact h.1
        have hre : (mapPairing x ψ).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre_sum x hx
        have hsep : IsSeparableMatrix (Matrix.choiMatrix x) :=
          mem_superpositiveMapCone_iff.mp (mem_dualFace_iff.mp (hs_sub hx)).1
        have him : (mapPairing x ψ).im = 0 := by
          rw [mapPairing_def]
          exact matrixPairing_im_eq_zero_of_isHermitian hsep.isHermitian
            hψ_pos.choiMatrix_isHermitian
        exact Complex.ext hre him
      have hmem_span : Matrix.choiMatrix ϱ ∈
          Submodule.span ℝ (tMat : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)) := by
        rw [← htMat_span]
        exact Submodule.subset_span ⟨ϱ, hϱ, rfl⟩
      let kerMap : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ →ₗ[ℝ] ℂ :=
        { toFun := fun M ↦ matrixPairing M (Matrix.choiMatrix ψ)
          map_add' := fun M₁ M₂ ↦ matrixPairing_add_left M₁ M₂ _
          map_smul' := fun c M ↦ by
            have hc : c • M = (c : ℂ) • M := by ext p q; simp [Complex.real_smul]
            rw [hc, matrixPairing_smul_left, RingHom.id_apply, Complex.real_smul] }
      have hle_ker : Submodule.span ℝ (tMat : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)) ≤
          LinearMap.ker kerMap := by
        rw [Submodule.span_le]
        intro M hM
        have hmem_s : ofChoiMatrix M ∈ s := Finset.mem_image.mpr ⟨M, hM, rfl⟩
        have h0 := hx0 (ofChoiMatrix M) hmem_s
        rw [mapPairing_def, choiMatrix_ofChoiMatrix] at h0
        exact h0
      rw [mapPairing_def]
      exact hle_ker hmem_span

/-- Equation (5) (`bidual-2`, L261–265): `ψ ∈ φ''` iff `⟨Ad_s, φ⟩ = 0 → ⟨Ad_s, ψ⟩ = 0` for all
rank-one matrices `s ∈ M_{m × n}(ℂ)`. -/
theorem mem_bidualFace_iff_rankOne_adMap {m n : ℕ} {φ ψ : MatMap m n}
    (hφ : φ ∈ positiveMapCone m n) (hψ : ψ ∈ positiveMapCone m n) :
    ψ ∈ bidualFace φ ↔
      ∀ s : Matrix (Fin m) (Fin n) ℂ, s.rank = 1 →
        mapPairing (adMap s) φ = 0 → mapPairing (adMap s) ψ = 0 := by
  have hφ_pos : IsPositiveMap φ := mem_positiveMapCone_iff.mp hφ
  rw [mem_bidualFace_iff]
  constructor
  · intro hmem s hs h0
    refine hmem.2 (adMap s) ?_
    rw [mem_dualFace_iff]
    exact ⟨adMap_mem_superpositiveMapCone_of_rank_le_one hs.le, by rwa [mapPairing_comm]⟩
  · intro h
    refine ⟨hψ, fun ϱ hϱ ↦ ?_⟩
    rw [mem_dualFace_iff] at hϱ
    obtain ⟨k, s, hs, rfl⟩ := mem_superpositiveMapCone_iff_sum_rank_one.mp hϱ.1
    rw [mapPairing_sum_left]
    refine Finset.sum_eq_zero fun r _ ↦ h (s r) (hs r) ?_
    have h0 : mapPairing (∑ r : Fin k, adMap (s r)) φ = 0 := by
      rw [mapPairing_comm]; exact hϱ.2
    rw [mapPairing_sum_left] at h0
    have hre0 : ∑ r : Fin k, (mapPairing (adMap (s r)) φ).re = 0 := by
      rw [← Complex.re_sum, h0]; rfl
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (mapPairing (adMap (s j)) φ).re := fun j _ ↦ by
      have hp := mapPairing_nonneg_of_pos_superpos hφ
        (adMap_mem_superpositiveMapCone_of_rank_le_one (hs j).le)
      rw [mapPairing_comm, Complex.le_def] at hp
      exact hp.1
    have hre := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre0 r (Finset.mem_univ r)
    have him : (mapPairing (adMap (s r)) φ).im = 0 := by
      rw [mapPairing_def]
      exact matrixPairing_im_eq_zero_of_isHermitian
        (isPositiveMap_adMap (s r)).choiMatrix_isHermitian hφ_pos.choiMatrix_isHermitian
    exact Complex.ext hre him

/-- Equation (6) (`bidual-1`, L267–271): `ψ ∈ φ''` iff `⟨a ⊗ |η⟩⟨η|, φ⟩ = 0 → ⟨a ⊗ |η⟩⟨η|, ψ⟩ = 0`
for all `a ∈ M_m^+` and `|η⟩ ∈ ℂ^n`. -/
theorem mem_bidualFace_iff_posSemidef_vec {m n : ℕ} {φ ψ : MatMap m n}
    (hφ : φ ∈ positiveMapCone m n) (hψ : ψ ∈ positiveMapCone m n) :
    ψ ∈ bidualFace φ ↔
      ∀ (a : Matrix (Fin m) (Fin m) ℂ) (η : Fin n → ℂ), a.PosSemidef →
        tensorMapPairing (Matrix.kronecker a (vecProj η)) φ = 0 →
        tensorMapPairing (Matrix.kronecker a (vecProj η)) ψ = 0 := by
  have hφ_pos : IsPositiveMap φ := mem_positiveMapCone_iff.mp hφ
  rw [mem_bidualFace_iff_rankOne_adMap hφ hψ]
  constructor
  · intro h a η ha h0
    obtain ⟨v, rfl⟩ := posSemidef_eq_sum_vecProj ha
    have hkr : ∀ (θ : MatMap m n),
        tensorMapPairing (Matrix.kronecker (∑ k : Fin m, vecProj (v k)) (vecProj η)) θ =
          ∑ k : Fin m, mapPairing (adMap (Matrix.vecMulVec (star (v k)) (star η))) θ := by
      intro θ
      rw [tensorMapPairing_kronecker, map_sum]
      have hterm : ∀ k : Fin m,
          matrixPairing (vecProj η) (θ (vecProj (v k))) =
            mapPairing (adMap (Matrix.vecMulVec (star (v k)) (star η))) θ := fun k ↦ by
        rw [← tensorMapPairing_kronecker, tensorMapPairing_def, mapPairing_def,
          choiMatrix_adMap_vecMulVec]
        congr 1
        ext ⟨i, r⟩ ⟨j, c⟩
        simp [Matrix.kronecker, Matrix.kroneckerMap_apply, vecProj_apply, kronVec_apply]
        ring
      simp_rw [← hterm]
      simp only [matrixPairing_eq_sum, Matrix.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hkr ψ]
    rw [hkr φ] at h0
    have hre0 : ∑ k : Fin m,
        (mapPairing (adMap (Matrix.vecMulVec (star (v k)) (star η))) φ).re = 0 := by
      rw [← Complex.re_sum, h0]; rfl
    have hnn : ∀ k ∈ Finset.univ,
        0 ≤ (mapPairing (adMap (Matrix.vecMulVec (star (v k)) (star η))) φ).re := fun k _ ↦ by
      have hsp : adMap (Matrix.vecMulVec (star (v k)) (star η)) ∈ superpositiveMapCone m n :=
        adMap_mem_superpositiveMapCone_of_rank_le_one
          ((rank_le_one_iff_exists_vecMulVec (Matrix.vecMulVec (star (v k)) (star η))).mpr
            ⟨star (v k), star η, rfl⟩)
      have hp := mapPairing_nonneg_of_pos_superpos hφ hsp
      rw [mapPairing_comm, Complex.le_def] at hp
      exact hp.1
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    set s := Matrix.vecMulVec (star (v k)) (star η)
    by_cases hs0 : s = 0
    · rw [hs0, adMap_zero, mapPairing_def, choiMatrix_zero, matrixPairing_zero_left]
    · have hsle : s.rank ≤ 1 := (rank_le_one_iff_exists_vecMulVec s).mpr ⟨_, _, rfl⟩
      have hspos : 1 ≤ s.rank := by
        rw [Nat.one_le_iff_ne_zero]
        intro hr0
        apply hs0
        rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero,
          Submodule.span_eq_bot] at hr0
        ext i l
        exact congr_fun (hr0 _ ⟨l, rfl⟩) i
      have hre := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre0 k (Finset.mem_univ k)
      have him : (mapPairing (adMap s) φ).im = 0 := by
        rw [mapPairing_def]
        exact matrixPairing_im_eq_zero_of_isHermitian
          (isPositiveMap_adMap s).choiMatrix_isHermitian hφ_pos.choiMatrix_isHermitian
      exact h s (le_antisymm hsle hspos) (Complex.ext hre him)
  · intro h s hs h0
    obtain ⟨u, v, rfl⟩ := (rank_le_one_iff_exists_vecMulVec s).mp hs.le
    have hkr : ∀ (θ : MatMap m n),
        mapPairing (adMap (Matrix.vecMulVec u v)) θ =
          tensorMapPairing (Matrix.kronecker (vecProj (star u)) (vecProj (star v))) θ := by
      intro θ
      rw [mapPairing_def, tensorMapPairing_def]
      have heq : Matrix.choiMatrix (adMap (Matrix.vecMulVec u v)) =
          Matrix.kronecker (vecProj (star u)) (vecProj (star v)) := by
        ext ⟨i, k⟩ ⟨j, l⟩
        rw [choiMatrix_adMap]
        simp [Matrix.vecMulVec_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, vecProj_apply]
        ring
      rw [heq]
    rw [hkr ψ]
    rw [hkr φ] at h0
    exact h (vecProj (star u)) (star v) (vecProj_posSemidef _) h0

end

end

end Papers.arxiv_2301_05788
