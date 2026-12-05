module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2305_03163.Z2Normable

import Mathlib.Algebra.CharP.Lemmas

/-!
# Characterization of Isosceles-Free Normed Spaces and Additive $2^{(I)}$ Norms

This module formalizes the third part of Section 4 of Christian Bargetz, Adam Bartoš, Wiesław
Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 862–902) in Lean under standard Lean axioms.

## Main declarations

- `isIsoscelesFree_iff_injective_norm`, `eq_zero_or_one_of_isIsoscelesFree`,
  `nonempty_ringEquiv_zmod_two_of_isIsoscelesFree`: characterization of isosceles-free normed
  spaces over normed fields.
- `Z2NormedSpace.isHomogeneousOfDegree_one`, `Z2NormedSpace.isIsoscelesFree_of_injective`,
  `Z2NormedSpace.isUltrahomogeneous_of_injective`,
  `Z2NormedSpace.mkNorm_isUltrahomogeneous_isIsoscelesFree`,
  `exists_z2NormedSpace_injective_of_homogeneous_isIsoscelesFree`: representation of homogeneous
  isosceles-free spaces via injective norms on `FinsetVec I` (Theorem `\ref{thm:homog_iso-free}`).
- `additiveNorm`, `additiveNorm_apply`, `additiveNorm_mono`,
  `Z2NormedSpace.additiveNorm_dist_eq_sum`, `Z2NormedSpace.additiveNorm_dist_eq`,
  `Z2NormedSpace.toLpOne`, `Z2NormedSpace.toLpOne_apply`, `Z2NormedSpace.isometry_toLpOne`,
  `IsAdditiveZ2Normable`, `isAdditiveZ2Normable_def`, `IsMonotoneZ2Normable`,
  `isMonotoneZ2Normable_def`, `IsAdditiveZ2Normable.isZ2Normable`,
  `IsMonotoneZ2Normable.isZ2Normable`, `IsAdditiveZ2Normable.isMonotoneZ2Normable`: additive
  and monotone $\mathbb{Z}_2$-normable spaces and the $\ell_1(I)$ embedding.
- `disjointTripleShift`, `mem_disjointTripleShift`, `disjoint_symmDiff_disjointTripleShift`,
  `symmDiff_shift_cancel`, `symmDiff_triangle_iff_pairwise_disjoint`,
  `symmDiff_triangle_iff_add_le`, `union_le_add_of_disjoint`: reduction of the triangle
  inequality on `FinsetVec I` to pairwise disjoint triples.

## Source correspondence

- Isosceles-free normed spaces observation (`main.tex` lines 863–865):
  `isIsoscelesFree_iff_injective_norm`, `eq_zero_or_one_of_isIsoscelesFree`,
  `nonempty_ringEquiv_zmod_two_of_isIsoscelesFree`.
- `\label{thm:homog_iso-free}` (`main.tex` lines 868–872):
  `Z2NormedSpace.isIsoscelesFree_of_injective`,
  `Z2NormedSpace.isUltrahomogeneous_of_injective`,
  `exists_z2NormedSpace_injective_of_homogeneous_isIsoscelesFree`.
- Additive and monotone `ZMod 2`-normable spaces (`main.tex` lines 874–881):
  `additiveNorm`, `Z2NormedSpace.additiveNorm_dist_eq`,
  `Z2NormedSpace.additiveNorm_dist_eq_sum`, `Z2NormedSpace.toLpOne`,
  `Z2NormedSpace.isometry_toLpOne`, `IsAdditiveZ2Normable`, `IsMonotoneZ2Normable`,
  `IsAdditiveZ2Normable.isMonotoneZ2Normable`.
- Disjoint-triple triangle inequality remark (`main.tex` lines 883–902): `disjointTripleShift`,
  `symmDiff_triangle_iff_pairwise_disjoint`, `symmDiff_triangle_iff_add_le`,
  `union_le_add_of_disjoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

universe u

/-! ### Characterization of isosceles-free normed spaces and `2^{(I)}` classification -/

section IsoscelesFreeNormed

/-- A normed additive commutative group is isosceles-free iff its norm is injective. -/
theorem isIsoscelesFree_iff_injective_norm {E : Type*} [NormedAddCommGroup E] :
    IsIsoscelesFree E ↔ Function.Injective (norm : E → ℝ) := by
  rw [isIsoscelesFree_def]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y z hxyz ↦ ?_⟩
  · exact @h 0 x y (by simpa only [dist_zero_left] using hxy)
  · rw [dist_eq_norm, dist_eq_norm] at hxyz
    exact sub_right_inj.mp (h hxyz)

/-- Any nontrivial isosceles-free normed space over a normed field forces the field to have only
the elements `0` and `1`. -/
theorem eq_zero_or_one_of_isIsoscelesFree {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] [IsIsoscelesFree E] (α : 𝕜) : α = 0 ∨ α = 1 := by
  have hnorm_inj : Function.Injective (norm : E → ℝ) := isIsoscelesFree_iff_injective_norm.mp ‹_›
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hneg_x : -x = x := hnorm_inj (norm_neg x)
  have hneg1 : (-1 : 𝕜) = 1 := by
    have hsmul : ((-1 : 𝕜) - 1) • x = 0 := by
      rw [sub_smul, neg_one_smul, one_smul, hneg_x, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hx)
  have h2_zero : (2 : 𝕜) = 0 := by
    calc (2 : 𝕜) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1 : 𝕜) + 1 := by rw [hneg1]
      _ = 0 := neg_add_cancel 1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP 𝕜 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2_zero
  have hpow2_atTop : Filter.Tendsto (fun k : ℕ ↦ 2 ^ k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ (Nat.lt_pow_self (by omega : 1 < 2)).le.trans
        (Nat.pow_le_pow_right (by omega) hk)⟩
  by_contra hα
  push Not at hα
  rcases hα with ⟨hα0, hα1⟩
  by_cases hnorm1 : ‖α‖ = 1
  · have hax : α • x = (1 : 𝕜) • x := hnorm_inj (by simp [norm_smul, hnorm1])
    exact hα1 (smul_left_injective 𝕜 hx (by simpa using hax))
  · have exists_lt_one : ∃ u : 𝕜, u ≠ 0 ∧ ‖u‖ < 1 := by
      rcases lt_or_gt_of_ne hnorm1 with hlt | hgt
      · exact ⟨α, hα0, hlt⟩
      · exact ⟨α⁻¹, inv_ne_zero hα0, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt⟩
    obtain ⟨u, hu0, hu_lt⟩ := exists_lt_one
    have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ ‖u‖ ^ (2 ^ k)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu_lt).comp hpow2_atTop
    have hbound : ∀ k : ℕ, 1 - ‖u‖ ^ (2 ^ k) ≤ ‖1 + u‖ ^ (2 ^ k) ∧
        ‖1 + u‖ ^ (2 ^ k) ≤ 1 + ‖u‖ ^ (2 ^ k) := fun k ↦ by
      have hfrob : (1 + u) ^ (2 ^ k) = 1 + u ^ (2 ^ k) := by
        simpa using add_pow_char_pow (1 : 𝕜) u 2 k
      have hnorm_eq : ‖1 + u‖ ^ (2 ^ k) = ‖1 + u ^ (2 ^ k)‖ := by
        rw [← norm_pow, hfrob]
      rw [hnorm_eq]
      constructor
      · have htri := norm_sub_le (1 + u ^ (2 ^ k)) (u ^ (2 ^ k))
        simp only [add_sub_cancel_right, norm_one, norm_pow] at htri
        linarith
      · have htri := norm_add_le (1 : 𝕜) (u ^ (2 ^ k))
        simp only [norm_one, norm_pow] at htri
        exact htri
    have hlim1 : Filter.Tendsto (fun k : ℕ ↦ ‖1 + u‖ ^ (2 ^ k)) Filter.atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hpow_lim)
        (by simpa using tendsto_const_nhds.add hpow_lim)
        (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)
    have hr1 : ‖1 + u‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : Filter.Tendsto (fun k : ℕ ↦ ‖1 + u‖ ^ (2 ^ k)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp hpow2_atTop
        exact zero_ne_one (tendsto_nhds_unique h0 hlim1)
      · have htop : Filter.Tendsto (fun k : ℕ ↦ ‖1 + u‖ ^ (2 ^ k)) Filter.atTop Filter.atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hgt).comp hpow2_atTop
        exact not_tendsto_atTop_of_tendsto_nhds hlim1 htop
    have h1u : (1 + u) • x = (1 : 𝕜) • x := hnorm_inj (by simp [norm_smul, hr1])
    have heq1 : 1 + u = 1 := smul_left_injective 𝕜 hx (by simpa using h1u)
    exact hu0 (add_eq_left.mp heq1)

/-- The scalar field of any nontrivial isosceles-free normed space is isomorphic to `ZMod 2`. -/
theorem nonempty_ringEquiv_zmod_two_of_isIsoscelesFree {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] [IsIsoscelesFree E] :
    Nonempty (𝕜 ≃+* ZMod 2) := by
  classical
  have h11 : (1 : 𝕜) + 1 = 0 := by
    have h := eq_zero_or_one_of_isIsoscelesFree (𝕜 := 𝕜) (E := E) (1 + 1)
    rcases h with h0 | h1
    · exact h0
    · exact absurd (add_eq_right.mp h1) one_ne_zero
  refine ⟨{
    toFun := fun α ↦ if α = 0 then 0 else 1
    invFun := fun c ↦ if c = 0 then 0 else 1
    left_inv := fun α ↦ by
      rcases eq_zero_or_one_of_isIsoscelesFree (𝕜 := 𝕜) (E := E) α with rfl | rfl <;> simp
    right_inv := fun c ↦ by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · simp [show (1 : ZMod 2) ≠ 0 by decide]
    map_mul' := fun α β ↦ by
      rcases eq_zero_or_one_of_isIsoscelesFree (𝕜 := 𝕜) (E := E) α with rfl | rfl <;>
        rcases eq_zero_or_one_of_isIsoscelesFree (𝕜 := 𝕜) (E := E) β with rfl | rfl <;> simp
    map_add' := fun α β ↦ by
      rcases eq_zero_or_one_of_isIsoscelesFree (𝕜 := 𝕜) (E := E) α with rfl | rfl <;>
        rcases eq_zero_or_one_of_isIsoscelesFree (𝕜 := 𝕜) (E := E) β with rfl | rfl
      · simp
      · simp
      · simp
      · simp [h11, show (1 : ZMod 2) + 1 = 0 by decide] }⟩

end IsoscelesFreeNormed

section HomogIsoFreeClassification

open scoped symmDiff

/-- Every `Z2NormedSpace I n` is $1$-homogeneous. -/
theorem Z2NormedSpace.isHomogeneousOfDegree_one {I : Type*} (n : AddGroupNorm (FinsetVec I)) :
    IsHomogeneousOfDegree (Z2NormedSpace I n) 1 := by
  rw [isHomogeneousOfDegree_one_iff]
  intro u v
  exact ⟨translationIsometryEquiv (v - u), by simp⟩

/-- If `n : AddGroupNorm (FinsetVec I)` is injective, then `Z2NormedSpace I n` is
isosceles-free. -/
theorem Z2NormedSpace.isIsoscelesFree_of_injective {I : Type*} {n : AddGroupNorm (FinsetVec I)}
    (hn : Function.Injective n) : IsIsoscelesFree (Z2NormedSpace I n) := by
  rw [isIsoscelesFree_iff_injective_norm]
  intro u v huv
  rw [Z2NormedSpace.norm_eq, Z2NormedSpace.norm_eq] at huv
  exact Z2NormedSpace.ext (hn huv)

/-- If `n : AddGroupNorm (FinsetVec I)` is injective, then `Z2NormedSpace I n` is
ultrahomogeneous. -/
theorem Z2NormedSpace.isUltrahomogeneous_of_injective {I : Type*} {n : AddGroupNorm (FinsetVec I)}
    (hn : Function.Injective n) : IsUltrahomogeneous (Z2NormedSpace I n) := by
  have _ := Z2NormedSpace.isIsoscelesFree_of_injective hn
  exact IsIsoscelesFree.isUltrahomogeneous (Z2NormedSpace.isHomogeneousOfDegree_one n)

/-- Given an injective map `n : Finset I → ℝ` with `n ∅ = 0` and
`n (symmDiff s t) ≤ n s + n t`, the induced `Z2NormedSpace` is ultrahomogeneous and
isosceles-free. -/
theorem Z2NormedSpace.mkNorm_isUltrahomogeneous_isIsoscelesFree {I : Type*} [DecidableEq I]
    (n : Finset I → ℝ) (hzero : n ∅ = 0) (hinj : Function.Injective n)
    (htri : ∀ s t, n (symmDiff s t) ≤ n s + n t) :
    let m := Z2NormedSpace.mkNorm n hzero (fun _ hs ↦ hinj (hs.trans hzero.symm)) htri
    IsUltrahomogeneous (Z2NormedSpace I m) ∧ IsIsoscelesFree (Z2NormedSpace I m) := by
  let m := Z2NormedSpace.mkNorm n hzero (fun _ hs ↦ hinj (hs.trans hzero.symm)) htri
  have hm_inj : Function.Injective m := fun u v huv ↦ by
    rw [Z2NormedSpace.mkNorm_apply, Z2NormedSpace.mkNorm_apply] at huv
    exact FinsetVec.ext (hinj huv)
  exact ⟨Z2NormedSpace.isUltrahomogeneous_of_injective hm_inj,
    Z2NormedSpace.isIsoscelesFree_of_injective hm_inj⟩

/-- Every nonempty $1$-homogeneous isosceles-free metric space is isometric to `Z2NormedSpace I n`
for some set $I$ and injective norm `n : AddGroupNorm (FinsetVec I)`. -/
theorem exists_z2NormedSpace_injective_of_homogeneous_isIsoscelesFree {X : Type u}
    [MetricSpace X] [Nonempty X] [IsIsoscelesFree X] (h1 : IsHomogeneousOfDegree X 1) :
    ∃ (I : Type u) (n : AddGroupNorm (FinsetVec I)),
      Function.Injective n ∧ Nonempty (X ≃ᵢ Z2NormedSpace I n) := by
  obtain ⟨I, n, ⟨e⟩⟩ := (IsIsoscelesFree.isBooleanMetricSpace h1).isZ2Normable
  have _ : IsIsoscelesFree (Z2NormedSpace I n) := (isIsoscelesFree_congr e).mp ‹_›
  have hnorm_inj : Function.Injective (norm : Z2NormedSpace I n → ℝ) :=
    isIsoscelesFree_iff_injective_norm.mp ‹_›
  have hn_inj : Function.Injective n := fun u v huv ↦ by
    have h0 : ‖(⟨u⟩ : Z2NormedSpace I n)‖ = ‖(⟨v⟩ : Z2NormedSpace I n)‖ := by
      simpa only [Z2NormedSpace.norm_eq] using huv
    exact congrArg Z2NormedSpace.toFinsetVec (hnorm_inj h0)
  exact ⟨I, n, hn_inj, ⟨e⟩⟩

end HomogIsoFreeClassification

/-! ### Additive, monotone, and disjoint-triple norms on $2^{(I)}$ -/

section AdditiveMonotone

open scoped symmDiff

/-- The additive `AddGroupNorm` on `FinsetVec I` associated to a family of positive weights
`r : I → ℝ`. -/
noncomputable def additiveNorm {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    AddGroupNorm (FinsetVec I) where
  toFun u := ∑ i ∈ u.supp, r i
  map_zero' := by
    change ∑ i ∈ (0 : FinsetVec I).supp, r i = 0
    rw [FinsetVec.supp_zero, Finset.sum_empty]
  add_le' u v := by
    classical
    have hsub : (u + v).supp ⊆ u.supp ∪ v.supp := by
      rw [FinsetVec.supp_add]
      exact Finset.symmDiff_subset_union
    calc ∑ i ∈ (u + v).supp, r i ≤ ∑ i ∈ u.supp ∪ v.supp, r i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ (hr i).le
      _ = ∑ i ∈ u.supp, r i + ∑ i ∈ v.supp \ u.supp, r i := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union
            (Finset.disjoint_left.mpr fun _ hi1 hi2 ↦ (Finset.mem_sdiff.mp hi2).2 hi1)]
      _ ≤ ∑ i ∈ u.supp, r i + ∑ i ∈ v.supp, r i :=
          add_le_add le_rfl
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦ (hr i).le)
  neg' u := rfl
  eq_zero_of_map_eq_zero' u hu :=
    FinsetVec.ext <| (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      (hr i).not_ge <| hu ▸ Finset.single_le_sum (fun j _ ↦ (hr j).le) hi).trans
        (FinsetVec.supp_zero I).symm

@[simp, grind =]
theorem additiveNorm_apply {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i) (u : FinsetVec I) :
    additiveNorm r hr u = ∑ i ∈ u.supp, r i := rfl

/-- Every additive norm `additiveNorm r hr` is monotone under set inclusion. -/
theorem additiveNorm_mono {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i) {u v : FinsetVec I}
    (huv : u.supp ⊆ v.supp) : additiveNorm r hr u ≤ additiveNorm r hr v :=
  Finset.sum_le_sum_of_subset_of_nonneg huv fun i _ _ ↦ (hr i).le

/-- On `Z2NormedSpace I (additiveNorm r hr)`, the distance equals the finite weighted
$\ell_1$-sum over `u.toFinsetVec.supp ∪ v.toFinsetVec.supp`. -/
theorem Z2NormedSpace.additiveNorm_dist_eq_sum {I : Type*} [DecidableEq I]
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (u v : Z2NormedSpace I (additiveNorm r hr)) :
    dist u v = ∑ i ∈ u.toFinsetVec.supp ∪ v.toFinsetVec.supp,
      |(if i ∈ u.toFinsetVec.supp then (1 : ℝ) else 0) -
        (if i ∈ v.toFinsetVec.supp then (1 : ℝ) else 0)| * r i := by
  rw [Z2NormedSpace.dist_eq, additiveNorm_apply, FinsetVec.supp_add]
  calc ∑ i ∈ symmDiff u.toFinsetVec.supp v.toFinsetVec.supp, r i
      = ∑ i ∈ symmDiff u.toFinsetVec.supp v.toFinsetVec.supp,
          |(if i ∈ u.toFinsetVec.supp then (1 : ℝ) else 0) -
            (if i ∈ v.toFinsetVec.supp then (1 : ℝ) else 0)| * r i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_symmDiff] at hi
        rcases hi with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> simp [hu, hv]
    _ = ∑ i ∈ u.toFinsetVec.supp ∪ v.toFinsetVec.supp,
          |(if i ∈ u.toFinsetVec.supp then (1 : ℝ) else 0) -
            (if i ∈ v.toFinsetVec.supp then (1 : ℝ) else 0)| * r i := by
        refine Finset.sum_subset Finset.symmDiff_subset_union fun i _ hnot ↦ ?_
        rw [Finset.mem_symmDiff] at hnot
        by_cases hu : i ∈ u.toFinsetVec.supp <;> by_cases hv : i ∈ v.toFinsetVec.supp <;>
          simp_all

/-- On `Z2NormedSpace I (additiveNorm r hr)`, the distance equals the $\ell_1(I)$ sum
`∑' i : I, |(if i ∈ u.toFinsetVec.supp then 1 else 0) - ...| * r i`. -/
theorem Z2NormedSpace.additiveNorm_dist_eq {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (u v : Z2NormedSpace I (additiveNorm r hr)) :
    dist u v =
      let _ := Classical.decEq I
      ∑' i : I,
        |(if i ∈ u.toFinsetVec.supp then (1 : ℝ) else 0) -
          (if i ∈ v.toFinsetVec.supp then (1 : ℝ) else 0)| * r i := by
  let _ := Classical.decEq I
  rw [Z2NormedSpace.additiveNorm_dist_eq_sum r hr u v, tsum_eq_sum]
  intro i hi
  simp only [Finset.mem_union, not_or] at hi
  simp [hi.1, hi.2]

/-- The isometric embedding of `Z2NormedSpace I (additiveNorm r hr)` into
`ℓ¹(I, ℝ)` sending `u` to `fun i ↦ if i ∈ u.toFinsetVec.supp then r i else 0`. -/
noncomputable def Z2NormedSpace.toLpOne {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (u : Z2NormedSpace I (additiveNorm r hr)) : lp (fun _ : I ↦ ℝ) 1 :=
  let _ := Classical.decEq I
  ⟨fun i ↦ if i ∈ u.toFinsetVec.supp then r i else 0, by
    refine memℓp_gen (summable_of_ne_finset_zero (s := u.toFinsetVec.supp) fun i hi ↦ ?_)
    simp [hi]⟩

@[simp, grind =]
theorem Z2NormedSpace.toLpOne_apply {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (u : Z2NormedSpace I (additiveNorm r hr)) (i : I) :
    Z2NormedSpace.toLpOne r hr u i =
      let _ := Classical.decEq I
      if i ∈ u.toFinsetVec.supp then r i else 0 := rfl

/-- The map `Z2NormedSpace.toLpOne r hr` is an isometry into `ℓ¹(I, ℝ)`. -/
theorem Z2NormedSpace.isometry_toLpOne {I : Type*} (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    Isometry (Z2NormedSpace.toLpOne r hr) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
    Z2NormedSpace.toLpOne_apply, Real.norm_eq_abs]
  rw [Z2NormedSpace.additiveNorm_dist_eq r hr u v]
  refine tsum_congr fun i ↦ ?_
  let _ := Classical.decEq I
  by_cases hu : i ∈ u.toFinsetVec.supp <;> by_cases hv : i ∈ v.toFinsetVec.supp <;>
    simp [hu, hv, abs_of_pos (hr i), abs_neg]

/-- A metric space $X$ is additive $\mathbb{Z}_2$-normable if it is isometric to
`Z2NormedSpace I (additiveNorm r hr)` for some family of positive weights `r`. -/
def IsAdditiveZ2Normable (X : Type u) [MetricSpace X] : Prop :=
  ∃ (I : Type u) (r : I → ℝ) (hr : ∀ i, 0 < r i),
    Nonempty (X ≃ᵢ Z2NormedSpace I (additiveNorm r hr))

/-- Definitional characterization of `IsAdditiveZ2Normable`. -/
theorem isAdditiveZ2Normable_def (X : Type u) [MetricSpace X] :
    IsAdditiveZ2Normable X ↔
      ∃ (I : Type u) (r : I → ℝ) (hr : ∀ i, 0 < r i),
        Nonempty (X ≃ᵢ Z2NormedSpace I (additiveNorm r hr)) := Iff.rfl

/-- A metric space $X$ is monotone $\mathbb{Z}_2$-normable if it is isometric to
`Z2NormedSpace I n` for a monotone norm `n`. -/
def IsMonotoneZ2Normable (X : Type u) [MetricSpace X] : Prop :=
  ∃ (I : Type u) (n : AddGroupNorm (FinsetVec I)),
    (∀ u v : FinsetVec I, u.supp ⊆ v.supp → n u ≤ n v) ∧ Nonempty (X ≃ᵢ Z2NormedSpace I n)

/-- Definitional characterization of `IsMonotoneZ2Normable`. -/
theorem isMonotoneZ2Normable_def (X : Type u) [MetricSpace X] :
    IsMonotoneZ2Normable X ↔
      ∃ (I : Type u) (n : AddGroupNorm (FinsetVec I)),
        (∀ u v : FinsetVec I, u.supp ⊆ v.supp → n u ≤ n v) ∧ Nonempty (X ≃ᵢ Z2NormedSpace I n) :=
  Iff.rfl

/-- Every additive $\mathbb{Z}_2$-normable space is $\mathbb{Z}_2$-normable. -/
theorem IsAdditiveZ2Normable.isZ2Normable {X : Type u} [MetricSpace X]
    (hX : IsAdditiveZ2Normable X) : IsZ2Normable X :=
  let ⟨I, r, hr, he⟩ := hX
  ⟨I, additiveNorm r hr, he⟩

/-- Every monotone $\mathbb{Z}_2$-normable space is $\mathbb{Z}_2$-normable. -/
theorem IsMonotoneZ2Normable.isZ2Normable {X : Type u} [MetricSpace X]
    (hX : IsMonotoneZ2Normable X) : IsZ2Normable X :=
  let ⟨I, n, _, he⟩ := hX
  ⟨I, n, he⟩

/-- Every additive $\mathbb{Z}_2$-normable space is monotone $\mathbb{Z}_2$-normable. -/
theorem IsAdditiveZ2Normable.isMonotoneZ2Normable {X : Type u} [MetricSpace X]
    (hX : IsAdditiveZ2Normable X) : IsMonotoneZ2Normable X :=
  let ⟨I, r, hr, he⟩ := hX
  ⟨I, additiveNorm r hr, fun _ _ huv ↦ additiveNorm_mono r hr huv, he⟩

/-- Shifting element $w = \{i : \lvert\{k < 3 : i \in x_k\}\rvert \ge 2\}$ turning a triple of
finite sets into pairwise disjoint finite sets via symmetric difference. -/
def disjointTripleShift {I : Type*} [DecidableEq I] (x₁ x₂ x₃ : Finset I) : Finset I :=
  (x₁ ∪ x₂ ∪ x₃).filter fun i ↦ (i ∈ x₁ ∧ i ∈ x₂) ∨ (i ∈ x₂ ∧ i ∈ x₃) ∨ (i ∈ x₁ ∧ i ∈ x₃)

/-- Membership characterization for `disjointTripleShift`. -/
theorem mem_disjointTripleShift {I : Type*} [DecidableEq I] {x₁ x₂ x₃ : Finset I} {i : I} :
    i ∈ disjointTripleShift x₁ x₂ x₃ ↔
      (i ∈ x₁ ∧ i ∈ x₂) ∨ (i ∈ x₂ ∧ i ∈ x₃) ∨ (i ∈ x₁ ∧ i ∈ x₃) := by
  simp only [disjointTripleShift, Finset.mem_filter, Finset.mem_union]
  tauto

/-- Shifting a triple `(x₁, x₂, x₃)` by `disjointTripleShift x₁ x₂ x₃` produces pairwise
disjoint finite sets. -/
theorem disjoint_symmDiff_disjointTripleShift {I : Type*} [DecidableEq I] (x₁ x₂ x₃ : Finset I) :
    let w := disjointTripleShift x₁ x₂ x₃
    Disjoint (symmDiff x₁ w) (symmDiff x₂ w) ∧
      Disjoint (symmDiff x₂ w) (symmDiff x₃ w) ∧
      Disjoint (symmDiff x₁ w) (symmDiff x₃ w) := by
  intro w
  refine ⟨Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_,
    Finset.disjoint_left.mpr fun i hi2 hi3 ↦ ?_,
    Finset.disjoint_left.mpr fun i hi1 hi3 ↦ ?_⟩ <;>
  · dsimp only [w] at *
    simp only [Finset.mem_symmDiff, mem_disjointTripleShift] at *
    tauto

/-- Shifting by any finite set `w` preserves symmetric differences. -/
theorem symmDiff_shift_cancel {I : Type*} [DecidableEq I] (a b w : Finset I) :
    symmDiff (symmDiff a w) (symmDiff b w) = symmDiff a b := by
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

/-- On `Finset I`, the general triangle inequality for `symmDiff` reduces to the pairwise disjoint
triangle inequality `n (x ∪ z) ≤ n (x ∪ y) + n (y ∪ z)`. -/
theorem symmDiff_triangle_iff_pairwise_disjoint {I : Type*} [DecidableEq I] (n : Finset I → ℝ) :
    (∀ x y z : Finset I, n (symmDiff x z) ≤ n (symmDiff x y) + n (symmDiff y z)) ↔
      (∀ x y z : Finset I, Disjoint x y → Disjoint y z → Disjoint x z →
        n (x ∪ z) ≤ n (x ∪ y) + n (y ∪ z)) := by
  refine ⟨fun h x y z hxy hyz hxz ↦ ?_, fun h x y z ↦ ?_⟩
  · simpa only [Finset.symmDiff_eq_union hxz, Finset.symmDiff_eq_union hxy,
      Finset.symmDiff_eq_union hyz] using h x y z
  · obtain ⟨h12, h23, h13⟩ := disjoint_symmDiff_disjointTripleShift x y z
    let w := disjointTripleShift x y z
    have hdisj := h (symmDiff x w) (symmDiff y w) (symmDiff z w) h12 h23 h13
    rwa [← Finset.symmDiff_eq_union h13, ← Finset.symmDiff_eq_union h12,
      ← Finset.symmDiff_eq_union h23, symmDiff_shift_cancel, symmDiff_shift_cancel,
      symmDiff_shift_cancel] at hdisj

/-- On `Finset I`, the triangle inequality for `symmDiff` is equivalent to subadditivity
`n (symmDiff x y) ≤ n x + n y`. -/
theorem symmDiff_triangle_iff_add_le {I : Type*} [DecidableEq I] (n : Finset I → ℝ) :
    (∀ x y z : Finset I, n (symmDiff x z) ≤ n (symmDiff x y) + n (symmDiff y z)) ↔
      (∀ x y : Finset I, n (symmDiff x y) ≤ n x + n y) := by
  refine ⟨fun h x y ↦ ?_, fun h x y z ↦ ?_⟩
  · have hxy := h x ∅ y
    rw [← Finset.bot_eq_empty, symmDiff_bot, bot_symmDiff] at hxy
    exact hxy
  · have heq : symmDiff x z = symmDiff (symmDiff x y) (symmDiff y z) := by
      rw [symmDiff_comm y z]
      exact (symmDiff_shift_cancel x z y).symm
    rw [heq]
    exact h (symmDiff x y) (symmDiff y z)

/-- Every `AddGroupNorm` on `FinsetVec I` is $\cup$-subadditive on disjoint finite sets. -/
theorem union_le_add_of_disjoint {I : Type*} [DecidableEq I] (n : AddGroupNorm (FinsetVec I))
    {x y : Finset I} (hxy : Disjoint x y) : n ⟨x ∪ y⟩ ≤ n ⟨x⟩ + n ⟨y⟩ := by
  rw [← Finset.symmDiff_eq_union hxy, ← FinsetVec.supp_add]
  exact n.add_le' ⟨x⟩ ⟨y⟩

end AdditiveMonotone

end Papers.arxiv_2305_03163
