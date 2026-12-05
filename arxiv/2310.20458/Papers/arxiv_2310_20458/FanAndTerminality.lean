module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Coates, Alexander M. Kasprzyk, Sara
   Veneziale, "Machine learning detects terminal singularities", arXiv:2310.20458 (v1),
   https://arxiv.org/abs/2310.20458. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Toric.SimplicialCone
public import PaperLib.Geometry.Toric.WeilDivisor
public import Mathlib.Order.Minimal
public import Papers.arxiv_2310_20458.Defs
public import Papers.arxiv_2310_20458.KernelLattice
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Gale Dual Toric Fan, Completeness, Simpliciality, Class Group, and Terminality

This module formalizes Appendix A of `main.tex`
(`arXiv:2310.20458v1`, lines 526–579), constructing the canonical Gale dual toric fan
`Σ(X)` associated to an admissible Picard-rank-two weight matrix `W` and kernel basis `M`,
proving that it is a complete simplicial toric fan with `N` rays and divisor class group `ℤ²`,
proving that cone-by-cone terminality (Reid's criterion) is equivalent to the fan polytope `P`
being mostly empty, and exhibiting the index-three quotient-grading example `(ℙ¹ × ℙ²) / μ₃`.

## Main declarations

- `weightCol`, `openWeightCone`, `weightSumVec`, `admissibleComplements`,
  `minor2_pos_of_mem_sPos_of_mem_sNeg`, `mem_admissibleComplements_iff`: stability condition
  `ω = (a, b)` and `I ∈ 𝒜_ω ↔ (I ∩ s_+).Nonempty ∧ (I ∩ s_-).Nonempty`.
- `galeCone`, `IsFanIndexSet`, `linearIndepOn_rayVec_of_isFanIndexSet`,
  `isSimplicialCone_galeCone`, `isFaceOf_galeCone_iff`, `galeCone_inf`,
  `exists_isFanIndexSet_mem_galeCone`: linear independence, simpliciality, faces, pairwise
  intersections, and completeness of the cones `σ_I = Cone{e_i | i ∈ I}`.
- `galeDualFan`, `mem_galeDualFan_cones`, `isComplete_galeDualFan`, `isSimplicial_galeDualFan`,
  `galeDualFanRayEquiv`, `rayGenerator_galeDualFanRayEquiv`, `galeDualFanWeilClassGroupEquiv`:
  the Gale dual `TauCeti.Toric.Fan`, its completeness, simpliciality, ray generators, and
  Picard-rank-two class group `Cl(Σ) ≃+ ℤ²`.
- `maximal_mem_galeDualFan_cones_iff`, `existsUnique_fanoHyperplane`,
  `fanoHyperplane_lt_one_of_notMem`, `zero_mem_fanPolytope`, `IsTerminalMaximalCone`,
  `IsTerminalFan`, `isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope`: Fano strict convexity
  and equivalence between cone-by-cone terminality and `P` being mostly empty.
- `p1P2Mu3Rays`, `mem_closure_p1P2Mu3Rays_iff`, `quotientGrading_p1_p2_mu3`: the quotient
  grading example `(ℙ¹ × ℙ²) / μ₃` whose five primitive ray generators span an index-3 sublattice
  of `ℤ³`.

## Source correspondence

Formalizes Appendix A (`\label{sec:mathematical_background_supp}`, lines 526–579) of
`main.tex` (`arXiv:2310.20458v1`):
- "From weight matrices to fans" (lines 526–569).
- "Checking terminality" (lines 571–574).
- "A subtlety with quotient gradings" (lines 576–579).

## Formalization Notes

None in Appendix A.
-/

public section

namespace Papers.arxiv_2310_20458

open Matrix

/-! ### 1. Stability condition and admissible complements -/

section StabilityAndComplements

variable {N : ℕ}

private theorem rayVec_eq_intCastMap (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) :
    rayVec M j = intCastMap (N - 2) (M j) := by
  ext c; rw [rayVec_apply, intCastMap_apply]

private theorem rayVec_eq_cast (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) :
    rayVec M j = fun c ↦ (M j c : ℝ) := by
  ext c; exact rayVec_apply M j c

private theorem sum_weight_smul_rayVec {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hM : IsKernelBasis W M) (r : Fin 2) :
    ∑ j : Fin N, (W r j : ℝ) • rayVec M j = 0 := by
  ext c
  have h0 := congrArg (Int.cast : ℤ → ℝ) (congrFun (hM.sum_weight_smul_row r) c)
  simpa [Finset.sum_apply, rayVec_apply] using h0

/-- The `i`-th column vector `D_i = (a_i, b_i) ∈ ℝ²` of a `2 × N` weight matrix `W`. -/
def weightCol (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) : Fin 2 → ℝ :=
  ![(W 0 i : ℝ), (W 1 i : ℝ)]

@[simp]
theorem weightCol_apply (W : Matrix (Fin 2) (Fin N) ℤ) (i : Fin N) (r : Fin 2) :
    weightCol W i r = (W r i : ℝ) := by
  fin_cases r <;> rfl

/-- The open positive cone `∠_I = {∑_{i ∈ I} λ_i D_i | ∀ i ∈ I, 0 < λ_i} ⊆ ℝ²` spanned by the
columns of `W` indexed by `I`. -/
def openWeightCone (W : Matrix (Fin 2) (Fin N) ℤ) (I : Finset (Fin N)) : Set (Fin 2 → ℝ) :=
  {x | ∃ lam : Fin N → ℝ, (∀ i ∈ I, 0 < lam i) ∧ x = ∑ i ∈ I, lam i • weightCol W i}

theorem mem_openWeightCone_iff (W : Matrix (Fin 2) (Fin N) ℤ) (I : Finset (Fin N))
    (x : Fin 2 → ℝ) :
    x ∈ openWeightCone W I ↔
      ∃ lam : Fin N → ℝ, (∀ i ∈ I, 0 < lam i) ∧ x = ∑ i ∈ I, lam i • weightCol W i := by
  rfl

/-- The canonical Fano stability vector `ω = (a, b) ∈ ℝ²`, equal to the sum of the columns of
`W`. -/
def weightSumVec (W : Matrix (Fin 2) (Fin N) ℤ) : Fin 2 → ℝ :=
  ![(sumA W : ℝ), (sumB W : ℝ)]

@[simp]
theorem weightSumVec_zero (W : Matrix (Fin 2) (Fin N) ℤ) :
    weightSumVec W 0 = (sumA W : ℝ) := by rfl

@[simp]
theorem weightSumVec_one (W : Matrix (Fin 2) (Fin N) ℤ) :
    weightSumVec W 1 = (sumB W : ℝ) := by rfl

/-- The collection `𝒜_ω = {I ⊆ Fin N | ω ∈ ∠_I}` of admissible complements for the Fano
stability vector `ω = (a, b)`. -/
def admissibleComplements (W : Matrix (Fin 2) (Fin N) ℤ) : Set (Finset (Fin N)) :=
  {I | weightSumVec W ∈ openWeightCone W I}

theorem mem_admissibleComplements_def (W : Matrix (Fin 2) (Fin N) ℤ) (I : Finset (Fin N)) :
    I ∈ admissibleComplements W ↔ weightSumVec W ∈ openWeightCone W I := by rfl

/-- For any strictly convex weight matrix, every pair `(i_p, i_m) ∈ s_+ × s_-` has strictly
positive `2 × 2` minor `a_{i_p} b_{i_m} - b_{i_p} a_{i_m} > 0`. -/
theorem minor2_pos_of_mem_sPos_of_mem_sNeg {W : Matrix (Fin 2) (Fin N) ℤ}
    (hconv : HasStrictlyConvexColumns W) {i_p i_m : Fin N}
    (hp : i_p ∈ sPos W) (hm : i_m ∈ sNeg W) : 0 < minor2 W i_p i_m := by
  obtain ⟨u, v, huv⟩ := (hasStrictlyConvexColumns_iff W).mp hconv
  have hp' : (0 : ℝ) < (detColSum W i_p : ℝ) := by exact_mod_cast (mem_sPos W i_p).mp hp
  have hm' : (detColSum W i_m : ℝ) < 0 := by exact_mod_cast (mem_sNeg W i_m).mp hm
  have hlsum : 0 < u * (sumA W : ℝ) + v * (sumB W : ℝ) := by
    have heq : u * (sumA W : ℝ) + v * (sumB W : ℝ) =
        ∑ j : Fin N, (u * (W 0 j : ℝ) + v * (W 1 j : ℝ)) := by
      simp only [sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [heq]; exact Finset.sum_pos (fun j _ ↦ huv j) ⟨i_p, Finset.mem_univ _⟩
  have hid : (u * (sumA W : ℝ) + v * (sumB W : ℝ)) * (minor2 W i_p i_m : ℝ) =
      (u * (W 0 i_m : ℝ) + v * (W 1 i_m : ℝ)) * (detColSum W i_p : ℝ) -
      (u * (W 0 i_p : ℝ) + v * (W 1 i_p : ℝ)) * (detColSum W i_m : ℝ) := by
    simp only [minor2_def, detColSum_def, Int.cast_sub, Int.cast_mul]; ring
  have hrhs : 0 < (u * (sumA W : ℝ) + v * (sumB W : ℝ)) * (minor2 W i_p i_m : ℝ) := by
    rw [hid]
    linarith [mul_pos (huv i_m) hp', mul_neg_of_pos_of_neg (huv i_p) hm']
  exact_mod_cast pos_of_mul_pos_right hrhs hlsum.le

private theorem eq_zero_of_minor2_ne_zero {W : Matrix (Fin 2) (Fin N) ℤ} {i_p i_m : Fin N}
    (hd : (minor2 W i_p i_m : ℝ) ≠ 0) {s t : ℝ}
    (hp : s * (W 0 i_p : ℝ) + t * (W 1 i_p : ℝ) = 0)
    (hm : s * (W 0 i_m : ℝ) + t * (W 1 i_m : ℝ) = 0) : s = 0 ∧ t = 0 := by
  constructor
  · have hmul : s * (minor2 W i_p i_m : ℝ) = 0 := by
      rw [minor2_def]; push_cast
      linear_combination (W 1 i_m : ℝ) * hp - (W 1 i_p : ℝ) * hm
    exact (mul_eq_zero.mp hmul).resolve_right hd
  · have hmul : t * (minor2 W i_p i_m : ℝ) = 0 := by
      rw [minor2_def]; push_cast
      linear_combination -(W 0 i_m : ℝ) * hp + (W 0 i_p : ℝ) * hm
    exact (mul_eq_zero.mp hmul).resolve_right hd

/-- Combinatorial characterization of admissible complements: for an admissible weight matrix `W`,
`I ∈ 𝒜_ω` if and only if `I` meets both `s_+` and `s_-`. -/
theorem mem_admissibleComplements_iff {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) (I : Finset (Fin N)) :
    I ∈ admissibleComplements W ↔ (I ∩ sPos W).Nonempty ∧ (I ∩ sNeg W).Nonempty := by
  classical
  constructor
  · intro hI
    obtain ⟨lam, hlam_pos, hsum⟩ := (mem_openWeightCone_iff W I (weightSumVec W)).mp hI
    have hsum0 : (sumA W : ℝ) = ∑ i ∈ I, lam i * (W 0 i : ℝ) := by
      simpa [Finset.sum_apply] using congrFun hsum 0
    have hsum1 : (sumB W : ℝ) = ∑ i ∈ I, lam i * (W 1 i : ℝ) := by
      simpa [Finset.sum_apply] using congrFun hsum 1
    have hIne : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum0 hsum1
      obtain ⟨u, v, huv⟩ := (hasStrictlyConvexColumns_iff W).mp hW.strictlyConvex
      have hN : 0 < N := by have := hW.four_le; omega
      have hpos : 0 < u * (sumA W : ℝ) + v * (sumB W : ℝ) := by
        have heq : u * (sumA W : ℝ) + v * (sumB W : ℝ) =
            ∑ j : Fin N, (u * (W 0 j : ℝ) + v * (W 1 j : ℝ)) := by
          simp only [sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [heq]; exact Finset.sum_pos (fun j _ ↦ huv j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      rw [hsum0, hsum1] at hpos; norm_num at hpos
    have hdet_sum : ∑ i ∈ I, lam i * (detColSum W i : ℝ) = 0 := by
      calc ∑ i ∈ I, lam i * (detColSum W i : ℝ)
          = (∑ i ∈ I, lam i * (W 0 i : ℝ)) * (sumB W : ℝ) -
              (∑ i ∈ I, lam i * (W 1 i : ℝ)) * (sumA W : ℝ) := by
            simp only [detColSum_def, Int.cast_sub, Int.cast_mul, Finset.sum_mul,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [← hsum0, ← hsum1]; ring
    constructor <;> by_contra hno
    · have hneg : ∀ i ∈ I, lam i * (detColSum W i : ℝ) < 0 := fun i hi ↦ by
        have hnotpos : i ∉ sPos W := fun hp ↦ hno ⟨i, Finset.mem_inter.mpr ⟨hi, hp⟩⟩
        have hne := (isSimplicialWeight_iff W).mp hW.simplicial i
        rw [mem_sPos] at hnotpos
        exact mul_neg_of_pos_of_neg (hlam_pos i hi)
          (by exact_mod_cast (by omega : detColSum W i < 0))
      linarith [Finset.sum_neg (s := I) hneg hIne]
    · have hpos : ∀ i ∈ I, 0 < lam i * (detColSum W i : ℝ) := fun i hi ↦ by
        have hnotneg : i ∉ sNeg W := fun hm ↦ hno ⟨i, Finset.mem_inter.mpr ⟨hi, hm⟩⟩
        have hne := (isSimplicialWeight_iff W).mp hW.simplicial i
        rw [mem_sNeg] at hnotneg
        exact mul_pos (hlam_pos i hi) (by exact_mod_cast (by omega : 0 < detColSum W i))
      linarith [Finset.sum_pos (s := I) hpos hIne]
  · rintro ⟨⟨i_p, hp⟩, ⟨i_m, hm⟩⟩
    rw [Finset.mem_inter] at hp hm
    have hne : i_p ≠ i_m := fun h ↦
      Finset.disjoint_left.mp (disjoint_sPos_sNeg W) hp.2 (h ▸ hm.2)
    have hd_pos : (0 : ℝ) < (minor2 W i_p i_m : ℝ) := by
      exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hp.2 hm.2
    let d : ℝ := (minor2 W i_p i_m : ℝ)
    let cp : ℝ := -(detColSum W i_m : ℝ) / d
    let cm : ℝ := (detColSum W i_p : ℝ) / d
    have hcp_pos : 0 < cp :=
      div_pos (neg_pos.mpr (by exact_mod_cast (mem_sNeg W i_m).mp hm.2)) hd_pos
    have hcm_pos : 0 < cm := div_pos (by exact_mod_cast (mem_sPos W i_p).mp hp.2) hd_pos
    let α : Fin N → ℝ := fun j ↦ (minor2 W j i_m : ℝ) / d
    let β : Fin N → ℝ := fun j ↦ (minor2 W i_p j : ℝ) / d
    have hdecomp : ∀ (r : Fin 2) (j : Fin N),
        α j * (W r i_p : ℝ) + β j * (W r i_m : ℝ) = (W r j : ℝ) := fun r j ↦ by
      fin_cases r <;>
        (simp only [α, β, Fin.zero_eta, Fin.mk_one]
         rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd_pos.ne']
         simp only [minor2_def, Int.cast_sub, Int.cast_mul]; ring)
    have hω : ∀ r : Fin 2, cp * (W r i_p : ℝ) + cm * (W r i_m : ℝ) = weightSumVec W r := fun r ↦ by
      fin_cases r <;>
        (simp only [cp, cm, Fin.zero_eta, Fin.mk_one, weightSumVec_zero, weightSumVec_one]
         rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd_pos.ne']
         simp only [minor2_def, detColSum_def, Int.cast_sub, Int.cast_mul]; ring)
    let J : Finset (Fin N) := (I.erase i_p).erase i_m
    let Sα : ℝ := ∑ j ∈ J, α j
    let Sβ : ℝ := ∑ j ∈ J, β j
    let B : ℝ := max |Sα| |Sβ| + 1
    have hB_pos : 0 < B := by positivity
    let ε : ℝ := min cp cm / (2 * B)
    have hε_pos : 0 < ε := div_pos (lt_min hcp_pos hcm_pos) (by positivity)
    have hεB : ε * B = min cp cm / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
    have hcp' : 0 < cp - ε * Sα := by
      have h1 : ε * Sα ≤ ε * B := mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self Sα) (le_trans (le_max_left _ _) (by linarith))) hε_pos.le
      linarith [min_le_left cp cm]
    have hcm' : 0 < cm - ε * Sβ := by
      have h1 : ε * Sβ ≤ ε * B := mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self Sβ) (le_trans (le_max_right _ _) (by linarith))) hε_pos.le
      linarith [min_le_right cp cm]
    let lam : Fin N → ℝ := fun j ↦
      if j = i_p then cp - ε * Sα else if j = i_m then cm - ε * Sβ else ε
    refine ⟨lam, fun j _ ↦ by dsimp [lam]; split_ifs <;> assumption, ?_⟩
    have hI_eq : I = insert i_p (insert i_m J) := by
      ext j
      simp only [J, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · by_cases h1 : j = i_p
        · exact Or.inl h1
        · by_cases h2 : j = i_m
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, h1, hj⟩)
      · rintro (rfl | rfl | ⟨_, _, hj⟩); exacts [hp.1, hm.1, hj]
    ext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weightCol_apply]
    rw [hI_eq, Finset.sum_insert (by simp [J, hne]), Finset.sum_insert (by simp [J])]
    have hlam_J : ∑ j ∈ J, lam j * (W r j : ℝ) =
        ε * Sα * (W r i_p : ℝ) + ε * Sβ * (W r i_m : ℝ) := by
      have hterm : ∀ j ∈ J, lam j * (W r j : ℝ) =
          ε * α j * (W r i_p : ℝ) + ε * β j * (W r i_m : ℝ) := fun j hj ↦ by
        have hjp : j ≠ i_p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjm : j ≠ i_m := (Finset.mem_erase.mp hj).1
        simp only [lam, hjp, hjm, ite_false]; rw [← hdecomp r j]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp only [Sα, Sβ, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [hlam_J, ← hω r]
    simp only [lam, ite_true, hne.symm, ite_false]
    ring

/-- The Gale dual cone `σ_I = Cone{e_i | i ∈ I} ⊆ ℝ^{N-2}`. -/
def galeCone (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (I : Finset (Fin N)) :
    PointedCone ℝ (Fin (N - 2) → ℝ) :=
  PointedCone.hull ℝ (rayVec M '' (I : Set (Fin N)))

theorem galeCone_def (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (I : Finset (Fin N)) :
    galeCone M I = PointedCone.hull ℝ (rayVec M '' (I : Set (Fin N))) := by rfl

theorem mem_galeCone_iff (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (I : Finset (Fin N))
    (x : Fin (N - 2) → ℝ) :
    x ∈ galeCone M I ↔
      ∃ c : Fin N → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, j ∉ I → c j = 0) ∧
        ∑ j ∈ I, c j • rayVec M j = x := by
  classical
  rw [galeCone_def, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, hcI, hc0, rfl⟩
    rw [Finsupp.mem_supported] at hcI
    refine ⟨fun j ↦ c j, hc0, fun j hj ↦ by_contra fun hne ↦
      hj (hcI (Finsupp.mem_support_iff.mpr hne)), ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact (Finset.sum_subset (Finset.coe_subset.mp hcI) fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]).symm
  · rintro ⟨c, hc0, hcsupp, rfl⟩
    have hsupp : (Finsupp.equivFunOnFinite.symm c).support ⊆ I := fun j hj ↦ by
      rw [Finsupp.mem_support_iff] at hj
      exact by_contra fun hnot ↦ hj (hcsupp j hnot)
    refine ⟨Finsupp.equivFunOnFinite.symm c, (Finsupp.mem_supported _ _).mpr hsupp, hc0, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset hsupp fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]

/-- Index sets of cones in the Gale dual fan: `I` is a fan index set iff `Iᶜ ∈ 𝒜_ω`. -/
def IsFanIndexSet (W : Matrix (Fin 2) (Fin N) ℤ) (I : Finset (Fin N)) : Prop :=
  Iᶜ ∈ admissibleComplements W

theorem isFanIndexSet_iff (W : Matrix (Fin 2) (Fin N) ℤ) (I : Finset (Fin N)) :
    IsFanIndexSet W I ↔ Iᶜ ∈ admissibleComplements W := by rfl

/-- Under admissibility, `I` is a fan index set iff `I` contains neither `s_+` nor `s_-`. -/
theorem isFanIndexSet_iff_not_subset {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) (I : Finset (Fin N)) :
    IsFanIndexSet W I ↔ ¬ sPos W ⊆ I ∧ ¬ sNeg W ⊆ I := by
  rw [isFanIndexSet_iff, mem_admissibleComplements_iff hW]
  simp [Finset.Nonempty, Finset.subset_iff, and_comm]

/-- Fan index sets are closed under taking subsets. -/
theorem IsFanIndexSet.mono {W : Matrix (Fin 2) (Fin N) ℤ} (hW : IsAdmissibleWeight W)
    {I J : Finset (Fin N)} (hI : IsFanIndexSet W I) (hJI : J ⊆ I) : IsFanIndexSet W J := by
  rw [isFanIndexSet_iff_not_subset hW] at hI ⊢
  exact ⟨fun h ↦ hI.1 (h.trans hJI), fun h ↦ hI.2 (h.trans hJI)⟩

/-- Every singleton `{j}` is a fan index set (by Condition (3), `|s_+| ≥ 2` and `|s_-| ≥ 2`). -/
theorem isFanIndexSet_singleton {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) (j : Fin N) : IsFanIndexSet W {j} := by
  rw [isFanIndexSet_iff_not_subset hW]
  have hpr := (hasPicardRankTwo_iff W).mp hW.picardRankTwo
  constructor <;> intro hsub <;>
    (have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega)

private theorem isFanIndexSet_compl_pair {W : Matrix (Fin 2) (Fin N) ℤ}
    (hW : IsAdmissibleWeight W) {i_p i_m : Fin N} (hp : i_p ∈ sPos W) (hm : i_m ∈ sNeg W) :
    IsFanIndexSet W ({i_p, i_m} : Finset (Fin N))ᶜ := by
  rw [isFanIndexSet_iff, compl_compl]
  exact (mem_admissibleComplements_iff hW _).mpr
    ⟨⟨i_p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩, ⟨i_m, Finset.mem_inter.mpr ⟨by simp, hm⟩⟩⟩

end StabilityAndComplements

/-! ### 2. Linear independence, faces, intersections, completeness, and the Gale dual fan -/

section GaleDualFan

variable {N : ℕ}

/-- On every fan index set `I`, the ray vectors `{e_j | j ∈ I}` are `ℝ`-linearly independent. -/
theorem linearIndepOn_rayVec_of_isFanIndexSet {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I) :
    LinearIndepOn ℝ (rayVec M) (I : Set (Fin N)) := by
  classical
  rw [linearIndepOn_iff']
  intro t g ht hsum i hi
  let z : Fin N → ℝ := fun j ↦ if j ∈ t then g j else 0
  have hz_sum : (∑ j : Fin N, z j • (fun c ↦ (M j c : ℝ))) = 0 := by
    rw [← hsum]
    rw [← Finset.sum_subset (Finset.subset_univ t)]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [z, hj, rayVec_eq_cast]
    · exact fun j _ hj ↦ by simp [z, hj]
  obtain ⟨s, r, hsr⟩ := (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight z).mp hz_sum
  obtain ⟨⟨i_p, hp⟩, ⟨i_m, hm⟩⟩ := (mem_admissibleComplements_iff hW Iᶜ).mp hI
  rw [Finset.mem_inter, Finset.mem_compl] at hp hm
  have hip_not : i_p ∉ t := fun h ↦ hp.1 (ht h)
  have him_not : i_m ∉ t := fun h ↦ hm.1 (ht h)
  have hp0 : s * (W 0 i_p : ℝ) + r * (W 1 i_p : ℝ) = 0 := by
    have := hsr i_p; simp [z, hip_not] at this; linarith
  have hm0 : s * (W 0 i_m : ℝ) + r * (W 1 i_m : ℝ) = 0 := by
    have := hsr i_m; simp [z, him_not] at this; linarith
  have hd_ne : (minor2 W i_p i_m : ℝ) ≠ 0 := by
    exact_mod_cast (minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hp.2 hm.2).ne'
  obtain ⟨hs0, hr0⟩ := eq_zero_of_minor2_ne_zero hd_ne hp0 hm0
  have hzi := hsr i
  simp only [z, hi, ite_true, hs0, hr0, zero_mul, add_zero] at hzi
  exact hzi

private theorem linearIndependent_rayVec_sub {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I) :
    LinearIndependent ℝ (fun a : I ↦ rayVec M a.1) :=
  linearIndepOn_rayVec_of_isFanIndexSet hW hM hI

private theorem galeCone_eq_hull_range_sub (M : Matrix (Fin N) (Fin (N - 2)) ℤ)
    (I : Finset (Fin N)) :
    galeCone M I = PointedCone.hull ℝ (Set.range fun a : I ↦ rayVec M a.1) := by
  rw [galeCone_def]; congr 1; ext x; simp

/-- Every cone `σ_I` indexed by a fan index set `I` is a simplicial toric cone. -/
theorem isSimplicialCone_galeCone {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I) :
    TauCeti.Toric.IsSimplicialCone (intCastMap (N - 2)) (galeCone M I) := by
  classical
  have hv := linearIndependent_rayVec_sub hW hM hI
  have hcone := galeCone_eq_hull_range_sub M I
  refine ⟨⟨?_, hcone ▸ PointedCone.salient_hull_range hv⟩,
    Set.range (fun a : I ↦ rayVec M a.1), Set.finite_range _,
    (linearIndepOn_id_range_iff hv.injective).mpr hv, hcone.symm⟩
  rw [TauCeti.Toric.isLatticeRational_iff]
  refine ⟨I.image (fun j ↦ M j), ?_⟩
  rw [galeCone_def]; congr 1; ext x; simp [rayVec_eq_intCastMap]

/-- The faces of `galeCone M I` are precisely the subcones `galeCone M J` for `J ⊆ I`. -/
theorem isFaceOf_galeCone_iff {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I) (τ : PointedCone ℝ (Fin (N - 2) → ℝ)) :
    τ.IsFaceOf (galeCone M I) ↔ ∃ J : Finset (Fin N), J ⊆ I ∧ τ = galeCone M J := by
  classical
  have hv := linearIndependent_rayVec_sub hW hM hI
  have hcone := galeCone_eq_hull_range_sub M I
  constructor
  · intro hτ
    let F : (galeCone M I).Face := ⟨τ, hτ⟩
    refine ⟨I.filter fun j ↦ rayVec M j ∈ τ, Finset.filter_subset _ _, ?_⟩
    refine (F.eq_hull_image hcone).trans ?_
    conv_rhs => rw [galeCone_def]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨j, hjI, hjτ, h⟩ ↦ ⟨j, ⟨hjI, hjτ⟩, h⟩, fun ⟨j, ⟨hjI, hjτ⟩, h⟩ ↦ ⟨j, hjI, hjτ, h⟩⟩
  · rintro ⟨J, hJI, rfl⟩
    let A : Set I := {a : I | a.1 ∈ J}
    have hA : galeCone M J = PointedCone.hull ℝ ((fun a : I ↦ rayVec M a.1) '' A) := by
      rw [galeCone_def]; congr 1; ext x
      simp only [A, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨j, hjJ, h⟩ ↦ ⟨j, hJI hjJ, hjJ, h⟩, fun ⟨j, _, hjJ, h⟩ ↦ ⟨j, hjJ, h⟩⟩
    rw [hA]
    exact PointedCone.isFaceOf_hull_image hv hcone A

/-- The intersection of any two cones in the Gale dual fan is the cone on the intersection of
their index sets: `σ_{I₁} ∩ σ_{I₂} = σ_{I₁ ∩ I₂}`. -/
theorem galeCone_inf {W : Matrix (Fin 2) (Fin N) ℤ} {M : Matrix (Fin N) (Fin (N - 2)) ℤ}
    (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) {I₁ I₂ : Finset (Fin N)}
    (hI₁ : IsFanIndexSet W I₁) (hI₂ : IsFanIndexSet W I₂) :
    galeCone M I₁ ⊓ galeCone M I₂ = galeCone M (I₁ ∩ I₂) := by
  classical
  have hle1 : galeCone M (I₁ ∩ I₂) ≤ galeCone M I₁ := by
    rw [galeCone_def, galeCone_def]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
  have hle2 : galeCone M (I₁ ∩ I₂) ≤ galeCone M I₂ := by
    rw [galeCone_def, galeCone_def]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))
  refine le_antisymm ?_ (le_inf hle1 hle2)
  intro x hx
  obtain ⟨α, hα0, hαs, hαsum⟩ := (mem_galeCone_iff M I₁ x).mp hx.1
  obtain ⟨β, hβ0, hβs, hβsum⟩ := (mem_galeCone_iff M I₂ x).mp hx.2
  have hαall : ∑ j : Fin N, α j • rayVec M j = x :=
    (Finset.sum_subset (Finset.subset_univ I₁) fun j _ hj ↦ by simp [hαs j hj]).symm.trans hαsum
  have hβall : ∑ j : Fin N, β j • rayVec M j = x :=
    (Finset.sum_subset (Finset.subset_univ I₂) fun j _ hj ↦ by simp [hβs j hj]).symm.trans hβsum
  have hz : (∑ j : Fin N, (α j - β j) • (fun c ↦ (M j c : ℝ))) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← rayVec_eq_cast, hαall, hβall, sub_self]
  obtain ⟨s, t, hst⟩ := (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight (fun j ↦ α j - β j)).mp hz
  let φ : Fin N → ℝ := fun j ↦ s * (W 0 j : ℝ) + t * (W 1 j : ℝ)
  have hφ_pos : ∀ j ∈ I₂ᶜ, 0 ≤ φ j := fun j hj ↦ by
    rw [Finset.mem_compl] at hj
    have := (hst j).symm; rw [hβs j hj, sub_zero] at this; linarith [hα0 j]
  have hφ_neg : ∀ j ∈ I₁ᶜ, φ j ≤ 0 := fun j hj ↦ by
    rw [Finset.mem_compl] at hj
    have := (hst j).symm; rw [hαs j hj, zero_sub] at this; linarith [hβ0 j]
  obtain ⟨lam, hlam_pos, hlam_sum⟩ := (mem_openWeightCone_iff W I₂ᶜ (weightSumVec W)).mp hI₂
  obtain ⟨μ, hμ_pos, hμ_sum⟩ := (mem_openWeightCone_iff W I₁ᶜ (weightSumVec W)).mp hI₁
  have heval : ∀ (K : Finset (Fin N)) (w : Fin N → ℝ),
      weightSumVec W = ∑ j ∈ K, w j • weightCol W j →
      s * (sumA W : ℝ) + t * (sumB W : ℝ) = ∑ j ∈ K, w j * φ j := fun K w hw ↦ by
    have h0 : (sumA W : ℝ) = ∑ j ∈ K, w j * (W 0 j : ℝ) := by
      simpa [Finset.sum_apply] using congrFun hw 0
    have h1 : (sumB W : ℝ) = ∑ j ∈ K, w j * (W 1 j : ℝ) := by
      simpa [Finset.sum_apply] using congrFun hw 1
    rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [φ]; ring
  have hge : 0 ≤ s * (sumA W : ℝ) + t * (sumB W : ℝ) := by
    rw [heval I₂ᶜ lam hlam_sum]
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hlam_pos j hj).le (hφ_pos j hj)
  have hle : s * (sumA W : ℝ) + t * (sumB W : ℝ) ≤ 0 := by
    rw [heval I₁ᶜ μ hμ_sum]
    exact Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ_pos j hj).le (hφ_neg j hj)
  have hzero : ∑ j ∈ I₁ᶜ, μ j * (-φ j) = 0 := by
    have h1 : ∑ j ∈ I₁ᶜ, μ j * (-φ j) = -(∑ j ∈ I₁ᶜ, μ j * φ j) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [h1, ← heval I₁ᶜ μ hμ_sum]; linarith
  have hφ_zero : ∀ j ∈ I₁ᶜ, φ j = 0 := fun j hj ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      mul_nonneg (hμ_pos k hk).le (neg_nonneg.mpr (hφ_neg k hk))).mp hzero j hj
    have hneg0 : -φ j = 0 := (mul_eq_zero.mp hterm).resolve_left (hμ_pos j hj).ne'
    linarith
  obtain ⟨⟨i_p, hp⟩, ⟨i_m, hm⟩⟩ := (mem_admissibleComplements_iff hW I₁ᶜ).mp hI₁
  rw [Finset.mem_inter] at hp hm
  have hd_ne : (minor2 W i_p i_m : ℝ) ≠ 0 := by
    exact_mod_cast (minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hp.2 hm.2).ne'
  obtain ⟨hs0, ht0⟩ := eq_zero_of_minor2_ne_zero hd_ne (hφ_zero i_p hp.1) (hφ_zero i_m hm.1)
  have hαβ : ∀ j, α j = β j := fun j ↦ by
    have := hst j; simp only [hs0, ht0, zero_mul, add_zero] at this; linarith
  rw [mem_galeCone_iff]
  refine ⟨α, hα0, fun j hj ↦ ?_, ?_⟩
  · rcases not_and_or.mp (mt Finset.mem_inter.mpr hj) with h1 | h2
    · exact hαs j h1
    · rw [hαβ j]; exact hβs j h2
  · rw [← hαall]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rcases not_and_or.mp (mt Finset.mem_inter.mpr hj) with h1 | h2
      · simp [hαs j h1]
      · simp [hαβ j, hβs j h2]

/-- Completeness of the Gale dual cones: every vector `v ∈ ℝ^{N-2}` belongs to `galeCone M I`
for some fan index set `I`. -/
theorem exists_isFanIndexSet_mem_galeCone {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (v : Fin (N - 2) → ℝ) :
    ∃ I : Finset (Fin N), IsFanIndexSet W I ∧ v ∈ galeCone M I := by
  classical
  have hsurj := hM.surjective_transpose_mulVecLin hW.isStandardWeight
  choose xvec hxvec using fun k : Fin (N - 2) ↦ hsurj (Pi.single k (1 : ℤ))
  let c₀ : Fin N → ℝ := fun j ↦ ∑ k : Fin (N - 2), v k * (xvec k j : ℝ)
  have hc₀_sum : ∑ j : Fin N, c₀ j • rayVec M j = v := by
    ext c
    simp only [c₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rayVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin (N - 2),
        ∑ j : Fin N, v k * (xvec k j : ℝ) * (M j c : ℝ) =
          v k * (((Pi.single k (1 : ℤ) : Fin (N - 2) → ℤ) c : ℤ) : ℝ) := fun k ↦ by
      have hk := congrArg (Int.cast : ℤ → ℝ) (congrFun (hxvec k) c)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Int.cast_sum, Int.cast_mul] at hk
      rw [← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
    simp [Pi.single_apply]
  obtain ⟨u, w, huw⟩ := (hasStrictlyConvexColumns_iff W).mp hW.strictlyConvex
  let lval : Fin N → ℝ := fun j ↦ u * (W 0 j : ℝ) + w * (W 1 j : ℝ)
  let F : Set (ℝ × ℝ) := {p | ∀ j : Fin N, 0 ≤ c₀ j + p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)}
  let L : ℝ × ℝ → ℝ := fun p ↦ p.1 * (sumA W : ℝ) + p.2 * (sumB W : ℝ)
  let t₀ : ℝ := ∑ j : Fin N, |c₀ j| / lval j
  let p₀ : ℝ × ℝ := (t₀ * u, t₀ * w)
  have hp₀F : p₀ ∈ F := fun j ↦ by
    have hle : |c₀ j| / lval j ≤ t₀ :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (abs_nonneg _) (huw k).le) (Finset.mem_univ j)
    have hmul : |c₀ j| ≤ t₀ * lval j := (div_le_iff₀ (huw j)).mp hle
    have hlin : c₀ j + p₀.1 * (W 0 j : ℝ) + p₀.2 * (W 1 j : ℝ) = c₀ j + t₀ * lval j := by
      dsimp [p₀, lval]; ring
    rw [hlin]; linarith [neg_abs_le (c₀ j)]
  let K : Set (ℝ × ℝ) := F ∩ {p | L p ≤ L p₀}
  have hp₀K : p₀ ∈ K := ⟨hp₀F, show L p₀ ≤ L p₀ from le_rfl⟩
  have hK_closed : IsClosed K := by
    have hF_eq : F = ⋂ j : Fin N,
        {p : ℝ × ℝ | (0 : ℝ) ≤ c₀ j + p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)} := by
      ext p; simp [F]
    exact (hF_eq ▸ isClosed_iInter fun j ↦ isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hpos_ne : (sPos W).Nonempty := Finset.card_pos.mp (by
    have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).1; omega)
  have hneg_ne : (sNeg W).Nonempty := Finset.card_pos.mp (by
    have := ((hasPicardRankTwo_iff W).mp hW.picardRankTwo).2; omega)
  have ⟨i_p, hip⟩ := hpos_ne
  have ⟨i_m, him⟩ := hneg_ne
  have hd_pos : (0 : ℝ) < (minor2 W i_p i_m : ℝ) := by
    exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hip him
  let C₀ : ℝ := max (L p₀ + ∑ j : Fin N, c₀ j) 0
  let R₀ : ℝ := C₀ + |c₀ i_p| + |c₀ i_m|
  let A₀ : ℝ := |(W 0 i_p : ℝ)| + |(W 1 i_p : ℝ)| + |(W 0 i_m : ℝ)| + |(W 1 i_m : ℝ)|
  let B : ℝ := A₀ * R₀ / (minor2 W i_p i_m : ℝ) + 1
  have hK_sub : K ⊆ Set.Icc (-B) B ×ˢ Set.Icc (-B) B := by
    intro p ⟨hpF, hpL⟩
    have hpL' : L p ≤ L p₀ := hpL
    have hsum_y : ∑ j : Fin N, (c₀ j + p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)) ≤ C₀ := by
      have heq : ∑ j : Fin N, (c₀ j + p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)) =
          L p + ∑ j : Fin N, c₀ j := by
        simp only [L, sumA_def, sumB_def, Int.cast_sum, Finset.mul_sum, Finset.sum_add_distrib]
        ring
      rw [heq]; exact le_trans (by linarith) (le_max_left _ _)
    have hy_le : ∀ j : Fin N, |p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)| ≤ C₀ + |c₀ j| := fun j ↦ by
      have h1 : c₀ j + p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ) ≤ C₀ :=
        le_trans (Finset.single_le_sum (fun k _ ↦ hpF k) (Finset.mem_univ j)) hsum_y
      rw [abs_le]
      constructor <;> linarith [hpF j, le_abs_self (c₀ j), neg_abs_le (c₀ j),
        le_max_right (L p₀ + ∑ k, c₀ k) (0 : ℝ)]
    have hR0 : 0 ≤ R₀ := by have : 0 ≤ C₀ := le_max_right _ _; positivity
    have hip_bd : |p.1 * (W 0 i_p : ℝ) + p.2 * (W 1 i_p : ℝ)| ≤ R₀ := by
      have := hy_le i_p; dsimp [R₀]; linarith [abs_nonneg (c₀ i_m)]
    have him_bd : |p.1 * (W 0 i_m : ℝ) + p.2 * (W 1 i_m : ℝ)| ≤ R₀ := by
      have := hy_le i_m; dsimp [R₀]; linarith [abs_nonneg (c₀ i_p)]
    have hbound : ∀ (x a1 a2 : ℝ),
        x * (minor2 W i_p i_m : ℝ) =
          a1 * (p.1 * (W 0 i_p : ℝ) + p.2 * (W 1 i_p : ℝ)) +
          a2 * (p.1 * (W 0 i_m : ℝ) + p.2 * (W 1 i_m : ℝ)) →
        |a1| + |a2| ≤ A₀ → |x| ≤ B := fun x a1 a2 hid ha ↦ by
      have hmul : |x| * (minor2 W i_p i_m : ℝ) ≤ A₀ * R₀ := by
        calc |x| * (minor2 W i_p i_m : ℝ)
            = |x * (minor2 W i_p i_m : ℝ)| := by rw [abs_mul, abs_of_pos hd_pos]
          _ ≤ |a1| * |p.1 * (W 0 i_p : ℝ) + p.2 * (W 1 i_p : ℝ)| +
                |a2| * |p.1 * (W 0 i_m : ℝ) + p.2 * (W 1 i_m : ℝ)| := by
              rw [hid, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |a1| * R₀ + |a2| * R₀ := by gcongr
          _ = (|a1| + |a2|) * R₀ := by ring
          _ ≤ A₀ * R₀ := by gcongr
      have := (le_div_iff₀ hd_pos).mpr hmul
      dsimp [B]; linarith
    refine ⟨abs_le.mp (hbound p.1 (W 1 i_m : ℝ) (-(W 1 i_p : ℝ)) ?_ ?_),
      abs_le.mp (hbound p.2 (-(W 0 i_m : ℝ)) (W 0 i_p : ℝ) ?_ ?_)⟩
    · rw [minor2_def]; push_cast; ring
    · rw [abs_neg]; dsimp [A₀]; linarith [abs_nonneg (W 0 i_p : ℝ), abs_nonneg (W 0 i_m : ℝ)]
    · rw [minor2_def]; push_cast; ring
    · rw [abs_neg]; dsimp [A₀]; linarith [abs_nonneg (W 1 i_p : ℝ), abs_nonneg (W 1 i_m : ℝ)]
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  obtain ⟨p, hpK, hpmin⟩ :=
    hK_compact.exists_isMinOn ⟨p₀, hp₀K⟩ (show Continuous L by fun_prop).continuousOn
  have hp_min_F : ∀ q ∈ F, L p ≤ L q := fun q hqF ↦
    if hqL : L q ≤ L p₀ then hpmin ⟨hqF, hqL⟩ else by
      have hpL' : L p ≤ L p₀ := hpK.2
      linarith
  let c : Fin N → ℝ := fun j ↦ c₀ j + p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)
  have hc0 : ∀ j, 0 ≤ c j := hpK.1
  have hc_sum : ∑ j : Fin N, c j • rayVec M j = v := by
    have hshift : (∑ j : Fin N, (p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)) • rayVec M j) = 0 := by
      simpa only [rayVec_eq_cast] using
        (hM.sum_smul_row_eq_zero_iff hW.isStandardWeight
          (fun j ↦ p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ))).mpr ⟨p.1, p.2, fun _ ↦ rfl⟩
    have hsplit : ∑ j : Fin N, c j • rayVec M j =
        (∑ j : Fin N, c₀ j • rayVec M j) +
        ∑ j : Fin N, (p.1 * (W 0 j : ℝ) + p.2 * (W 1 j : ℝ)) • rayVec M j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul]; congr 1; dsimp [c]; ring
    rw [hsplit, hc₀_sum, hshift, add_zero]
  let slope : Fin N → ℝ := fun j ↦ (u * (W 1 j : ℝ) - w * (W 0 j : ℝ)) / lval j
  have huw_pos : 0 < u ^ 2 + w ^ 2 := by
    by_contra hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg w]
    have hw0 : w = 0 := by nlinarith [sq_nonneg u, sq_nonneg w]
    have := huw i_p; simp [hu0, hw0] at this
  have hslope_minor : ∀ i j : Fin N, slope i ≤ slope j → 0 ≤ minor2 W i j := fun i j hij ↦ by
    have hdiff : 0 ≤ slope j - slope i := sub_nonneg.mpr hij
    have hformula : slope j - slope i =
        (u ^ 2 + w ^ 2) * (minor2 W i j : ℝ) / (lval i * lval j) := by
      simp only [slope, lval, minor2_def, Int.cast_sub, Int.cast_mul]
      rw [div_sub_div _ _ (huw j).ne' (huw i).ne']; congr 1 <;> ring
    rw [hformula] at hdiff
    have hnum : 0 ≤ (u ^ 2 + w ^ 2) * (minor2 W i j : ℝ) :=
      (div_nonneg_iff.mp hdiff).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le_of_gt (mul_pos (huw i) (huw j))))
    exact_mod_cast nonneg_of_mul_nonneg_right hnum huw_pos
  let Z : Finset (Fin N) := Finset.univ.filter fun j ↦ c j = 0
  have hZ_pos : (Z ∩ sPos W).Nonempty := by
    by_contra hno
    have hc_pos : ∀ j ∈ sPos W, 0 < c j := fun j hj ↦
      lt_of_le_of_ne (hc0 j) (Ne.symm fun h0 ↦ hno ⟨j, by simp [Z, h0, hj]⟩)
    obtain ⟨j_m, hjm, hjm_min⟩ := Finset.exists_min_image (sNeg W) slope hneg_ne
    let ε : ℝ := (sPos W).inf' hpos_ne fun j ↦ c j / (minor2 W j j_m : ℝ)
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hpos_ne).mpr fun j hj ↦
      div_pos (hc_pos j hj)
        (by exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hj hjm)
    let q : ℝ × ℝ := (p.1 - ε * (W 1 j_m : ℝ), p.2 + ε * (W 0 j_m : ℝ))
    have hqF : q ∈ F := fun j ↦ by
      have hlin : c₀ j + q.1 * (W 0 j : ℝ) + q.2 * (W 1 j : ℝ) =
          c j + ε * (minor2 W j_m j : ℝ) := by dsimp [q, c]; rw [minor2_def]; push_cast; ring
      rw [hlin]
      have huniv : j ∈ sPos W ∪ sNeg W := by
        rw [sPos_union_sNeg hW.simplicial]; exact Finset.mem_univ j
      rcases Finset.mem_union.mp huniv with hj | hj
      · have hdm : (0 : ℝ) < (minor2 W j j_m : ℝ) := by
          exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hj hjm
        have hmul : ε * (minor2 W j j_m : ℝ) ≤ c j :=
          (le_div_iff₀ hdm).mp (Finset.inf'_le _ hj)
        have hanti : (minor2 W j_m j : ℝ) = -(minor2 W j j_m : ℝ) := by
          simp only [minor2_def, Int.cast_sub, Int.cast_mul]; ring
        rw [hanti]; linarith
      · have hm0 : (0 : ℝ) ≤ (minor2 W j_m j : ℝ) := by
          exact_mod_cast hslope_minor j_m j (hjm_min j hj)
        linarith [hc0 j, mul_nonneg hε_pos.le hm0]
    have hLq : L q = L p + ε * (detColSum W j_m : ℝ) := by
      dsimp [L, q]; rw [detColSum_def]; push_cast; ring
    have hdet_neg : (detColSum W j_m : ℝ) < 0 := by exact_mod_cast (mem_sNeg W j_m).mp hjm
    linarith [hp_min_F q hqF, mul_neg_of_pos_of_neg hε_pos hdet_neg]
  have hZ_neg : (Z ∩ sNeg W).Nonempty := by
    by_contra hno
    have hc_pos : ∀ j ∈ sNeg W, 0 < c j := fun j hj ↦
      lt_of_le_of_ne (hc0 j) (Ne.symm fun h0 ↦ hno ⟨j, by simp [Z, h0, hj]⟩)
    obtain ⟨j_p, hjp, hjp_max⟩ := Finset.exists_max_image (sPos W) slope hpos_ne
    let ε : ℝ := (sNeg W).inf' hneg_ne fun j ↦ c j / (minor2 W j_p j : ℝ)
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hneg_ne).mpr fun j hj ↦
      div_pos (hc_pos j hj)
        (by exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hjp hj)
    let q : ℝ × ℝ := (p.1 + ε * (W 1 j_p : ℝ), p.2 - ε * (W 0 j_p : ℝ))
    have hqF : q ∈ F := fun j ↦ by
      have hlin : c₀ j + q.1 * (W 0 j : ℝ) + q.2 * (W 1 j : ℝ) =
          c j + ε * (minor2 W j j_p : ℝ) := by dsimp [q, c]; rw [minor2_def]; push_cast; ring
      rw [hlin]
      have huniv : j ∈ sPos W ∪ sNeg W := by
        rw [sPos_union_sNeg hW.simplicial]; exact Finset.mem_univ j
      rcases Finset.mem_union.mp huniv with hj | hj
      · have hm0 : (0 : ℝ) ≤ (minor2 W j j_p : ℝ) := by
          exact_mod_cast hslope_minor j j_p (hjp_max j hj)
        linarith [hc0 j, mul_nonneg hε_pos.le hm0]
      · have hdp : (0 : ℝ) < (minor2 W j_p j : ℝ) := by
          exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hjp hj
        have hmul : ε * (minor2 W j_p j : ℝ) ≤ c j :=
          (le_div_iff₀ hdp).mp (Finset.inf'_le _ hj)
        have hanti : (minor2 W j j_p : ℝ) = -(minor2 W j_p j : ℝ) := by
          simp only [minor2_def, Int.cast_sub, Int.cast_mul]; ring
        rw [hanti]; linarith
    have hLq : L q = L p - ε * (detColSum W j_p : ℝ) := by
      dsimp [L, q]; rw [detColSum_def]; push_cast; ring
    have hdet_pos : (0 : ℝ) < (detColSum W j_p : ℝ) := by exact_mod_cast (mem_sPos W j_p).mp hjp
    linarith [hp_min_F q hqF, mul_pos hε_pos hdet_pos]
  refine ⟨Zᶜ, ?_, ?_⟩
  · rw [isFanIndexSet_iff, compl_compl]
    exact (mem_admissibleComplements_iff hW Z).mpr ⟨hZ_pos, hZ_neg⟩
  · have hc_zero_of_notMem : ∀ j, j ∉ Zᶜ → c j = 0 := fun j hj ↦ by
      have hjZ : j ∈ Z := by simpa using hj
      exact (Finset.mem_filter.mp hjZ).2
    rw [mem_galeCone_iff]
    refine ⟨c, hc0, hc_zero_of_notMem, ?_⟩
    rw [← hc_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hc_zero_of_notMem j hj]

/-- The canonical Gale dual toric fan `Σ(X)` associated to an admissible weight matrix `W` and
kernel basis `M`. -/
def galeDualFan {W : Matrix (Fin 2) (Fin N) ℤ} {M : Matrix (Fin N) (Fin (N - 2)) ℤ}
    (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    TauCeti.Toric.Fan (intCastMap (N - 2)) where
  lattice := isIntegralLattice_intCastMap (N - 2)
  cones := {σ | ∃ I : Finset (Fin N), Iᶜ ∈ admissibleComplements W ∧ σ = galeCone M I}
  finite_cones := (Set.finite_range (galeCone M)).subset fun _ ⟨I, _, h⟩ ↦ ⟨I, h.symm⟩
  isToricCone := fun _ ⟨_, hI, h⟩ ↦ h ▸ (isSimplicialCone_galeCone hW hM hI).toIsToricCone
  mem_of_isFaceOf := by
    rintro _ τ ⟨I, hI, rfl⟩ hτ
    obtain ⟨J, hJI, rfl⟩ := (isFaceOf_galeCone_iff hW hM hI τ).mp hτ
    exact ⟨J, IsFanIndexSet.mono hW hI hJI, rfl⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨I₁, hI₁, rfl⟩ ⟨I₂, hI₂, rfl⟩
    rw [galeCone_inf hW hM hI₁ hI₂]
    exact (isFaceOf_galeCone_iff hW hM hI₁ _).mpr ⟨I₁ ∩ I₂, Finset.inter_subset_left, rfl⟩

/-- Characterization of cones belonging to the Gale dual fan. -/
theorem mem_galeDualFan_cones {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (σ : PointedCone ℝ (Fin (N - 2) → ℝ)) :
    σ ∈ (galeDualFan hW hM).cones ↔
      ∃ I : Finset (Fin N), Iᶜ ∈ admissibleComplements W ∧ σ = galeCone M I := by
  rfl

/-- The Gale dual fan `Σ(X)` is complete. -/
theorem isComplete_galeDualFan {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    (galeDualFan hW hM).IsComplete := by
  rw [TauCeti.Toric.Fan.isComplete_iff]
  intro v
  obtain ⟨I, hI, hv⟩ := exists_isFanIndexSet_mem_galeCone hW hM v
  exact ⟨galeCone M I, ⟨I, hI, rfl⟩, hv⟩

/-- The Gale dual fan `Σ(X)` is simplicial. -/
theorem isSimplicial_galeDualFan {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    (galeDualFan hW hM).IsSimplicial := by
  rw [TauCeti.Toric.Fan.isSimplicial_iff]
  rintro σ ⟨I, hI, rfl⟩
  exact isSimplicialCone_galeCone hW hM hI

private theorem finrank_span_galeCone {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I) :
    Module.finrank ℝ (Submodule.span ℝ (galeCone M I : Set (Fin (N - 2) → ℝ))) = I.card := by
  have hv := linearIndependent_rayVec_sub hW hM hI
  have hspan : Submodule.span ℝ (galeCone M I : Set (Fin (N - 2) → ℝ)) =
      Submodule.span ℝ (Set.range fun a : I ↦ rayVec M a.1) := by
    rw [galeCone_eq_hull_range_sub]
    exact le_antisymm (Submodule.span_le.mpr (PointedCone.hull_le_span ℝ _))
      (Submodule.span_mono PointedCone.subset_hull)
  rw [hspan, Module.finrank_eq_card_basis (Module.Basis.span hv), Fintype.card_coe]

private theorem rayVec_ne_zero {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (j : Fin N) : rayVec M j ≠ 0 := by
  rw [rayVec_eq_intCastMap]
  exact fun h0 ↦ (hW.isPrimitive_row hM j).ne_zero
    ((isIntegralLattice_intCastMap (N - 2)).injective (by simpa using h0))

private theorem galeCone_singleton_eq (M : Matrix (Fin N) (Fin (N - 2)) ℤ) (j : Fin N) :
    galeCone M {j} = PointedCone.hull ℝ {rayVec M j} := by
  rw [galeCone_def]; simp

/-- Canonical bijection between `Fin N` and the rays of the Gale dual fan, sending `j` to the
one-dimensional cone `ℝ_{\ge 0} e_j`. -/
noncomputable def galeDualFanRayEquiv {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    Fin N ≃ (galeDualFan hW hM).Ray := by
  let toRay : Fin N → (galeDualFan hW hM).Ray := fun j ↦
    ⟨⟨galeCone M {j}, ⟨{j}, isFanIndexSet_singleton hW j, rfl⟩⟩, by
      change Module.finrank ℝ (Submodule.span ℝ (galeCone M {j} : Set (Fin (N - 2) → ℝ))) = 1
      rw [galeCone_singleton_eq]
      exact PointedCone.finrank_span_coe_hull_singleton (rayVec_ne_zero hW hM j)⟩
  refine Equiv.ofBijective toRay ⟨?_, ?_⟩
  · intro j₁ j₂ heq
    have hcone : PointedCone.hull ℝ {rayVec M j₁} = PointedCone.hull ℝ {rayVec M j₂} := by
      have h1 := congrArg (fun ρ : (galeDualFan hW hM).Ray ↦ ρ.toCone.1) heq
      simpa only [toRay, galeCone_singleton_eq] using h1
    obtain ⟨c, hc0, hceq⟩ := PointedCone.mem_hull_singleton.mp (hcone ▸ PointedCone.subset_hull rfl)
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm fun hc ↦ by
      rw [hc, zero_smul] at hceq; exact rayVec_ne_zero hW hM j₁ hceq.symm)
    by_contra hne
    apply hW.row_not_pos_smul hM hne hc_pos
    rw [← rayVec_eq_cast, ← rayVec_eq_cast]; exact hceq.symm
  · intro ρ
    obtain ⟨I, hI, hρI⟩ := (mem_galeDualFan_cones hW hM ρ.toCone.1).mp ρ.toCone.2
    have hcard : I.card = 1 := by
      have hdim := ρ.finrank_span; rw [hρI, finrank_span_galeCone hW hM hI] at hdim; exact hdim
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨j, Subtype.ext (Subtype.ext hρI.symm)⟩

/-- The cone underlying `galeDualFanRayEquiv hW hM j` is `galeCone M {j}`. -/
@[simp]
theorem toCone_galeDualFanRayEquiv {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (j : Fin N) :
    ((galeDualFanRayEquiv hW hM j).toCone : PointedCone ℝ (Fin (N - 2) → ℝ)) = galeCone M {j} := by
  rfl

/-- The canonical primitive ray generator of the `j`-th ray of `galeDualFan hW hM` is row `M j`. -/
@[simp]
theorem rayGenerator_galeDualFanRayEquiv {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (j : Fin N) :
    (galeDualFan hW hM).rayGenerator (galeDualFanRayEquiv hW hM j) = M j := by
  let Φ := galeDualFan hW hM
  let ρ := galeDualFanRayEquiv hW hM j
  rw [TauCeti.Toric.Fan.rayGenerator_def]
  symm
  refine (TauCeti.Toric.isPrimitiveGenerator_iff.mpr
    ⟨?_, hW.isPrimitive_row hM j⟩).eq_primitiveGenerator Φ.lattice (Φ.isToricCone ρ.toCone.2)
  change intCastMap (N - 2) (M j) ∈ (ρ.toToricRay Φ ρ.toCone le_rfl).toPointedCone
  rw [TauCeti.Toric.Fan.Ray.toPointedCone_toToricRay, ← rayVec_eq_intCastMap,
    toCone_galeDualFanRayEquiv, galeCone_singleton_eq]
  exact PointedCone.subset_hull rfl

/-- The divisor class group of the Gale dual fan is canonically isomorphic to `ℤ²`
(Picard rank two). -/
noncomputable def galeDualFanWeilClassGroupEquiv {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    (galeDualFan hW hM).WeilClassGroup ≃+ (Fin 2 → ℤ) := by
  let Φ := galeDualFan hW hM
  let e : Fin N ≃ Φ.Ray := galeDualFanRayEquiv hW hM
  let ψ : Φ.ToricWeilDivisor →+ (Fin 2 → ℤ) :=
    { toFun := fun D ↦ W.mulVec fun j ↦ D (e j)
      map_zero' := Matrix.mulVec_zero W
      map_add' := fun D₁ D₂ ↦ Matrix.mulVec_add W (fun j ↦ D₁ (e j)) (fun j ↦ D₂ (e j)) }
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := (isStandardWeight_iff_surjective_mulVecLin W).mp hW.isStandardWeight y
    exact ⟨fun ρ ↦ x (e.symm ρ), by simpa [ψ] using hx⟩
  have hker : Φ.characterDivisorHom.range = ψ.ker := by
    ext D
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨m, rfl⟩
      let v : Fin (N - 2) → ℤ := fun c ↦ m (Pi.single c 1)
      have hMv : (fun j ↦ Φ.characterDivisorHom m (e j)) = M.mulVecLin v := by
        ext j
        rw [TauCeti.Toric.Fan.characterDivisorHom_apply, rayGenerator_galeDualFanRayEquiv]
        have hMj : M j = ∑ c : Fin (N - 2), M j c • Pi.single c (1 : ℤ) := by
          ext c; simp [Pi.single_apply]
        conv_lhs => rw [hMj]
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [map_zsmul, smul_eq_mul]
      change W.mulVecLin (fun j ↦ Φ.characterDivisorHom m (e j)) = 0
      rw [hMv]; exact LinearMap.mem_ker.mp (hM.range_eq_ker ▸ ⟨v, rfl⟩)
    · intro hD
      obtain ⟨v, hv⟩ : (fun j ↦ D (e j)) ∈ LinearMap.range M.mulVecLin :=
        hM.range_eq_ker.symm ▸ LinearMap.mem_ker.mpr hD
      let m : (Fin (N - 2) → ℤ) →+ ℤ :=
        { toFun := fun u ↦ dotProduct u v
          map_zero' := zero_dotProduct v
          map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ v }
      refine ⟨m, ?_⟩
      ext ρ
      rw [TauCeti.Toric.Fan.characterDivisorHom_apply, ← e.apply_symm_apply ρ,
        rayGenerator_galeDualFanRayEquiv]
      exact congrFun hv (e.symm ρ)
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

end GaleDualFan

/-! ### 3. Fano hyperplane property and equivalence of terminality criteria -/

section Terminality

variable {N : ℕ}

private theorem rayVec_mem_galeCone_iff {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I) (j : Fin N) :
    rayVec M j ∈ galeCone M I ↔ j ∈ I := by
  constructor
  · intro hmem
    by_contra hnot
    have hinf : galeCone M {j} ⊓ galeCone M I = ⊥ := by
      rw [galeCone_inf hW hM (isFanIndexSet_singleton hW j) hI]
      have hemp : ({j} : Finset (Fin N)) ∩ I = ∅ := by
        ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hk⟩; exact hnot hk
      rw [hemp, galeCone_def]; simp
    have hbot : rayVec M j ∈ galeCone M {j} ⊓ galeCone M I :=
      ⟨by rw [galeCone_singleton_eq]; exact PointedCone.subset_hull rfl, hmem⟩
    rw [hinf, Submodule.mem_bot] at hbot
    exact rayVec_ne_zero hW hM j hbot
  · intro hj
    rw [galeCone_def]; exact PointedCone.subset_hull ⟨j, hj, rfl⟩

private theorem galeCone_le_iff_subset {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I₁ I₂ : Finset (Fin N)} (hI₁ : IsFanIndexSet W I₁) (hI₂ : IsFanIndexSet W I₂) :
    galeCone M I₁ ≤ galeCone M I₂ ↔ I₁ ⊆ I₂ :=
  ⟨fun hle j hj ↦ (rayVec_mem_galeCone_iff hW hM hI₂ j).mp
      (hle ((rayVec_mem_galeCone_iff hW hM hI₁ j).mpr hj)),
   fun hsub ↦ by
      rw [galeCone_def, galeCone_def]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))⟩

/-- The maximal cones of `galeDualFan hW hM` are precisely the `(N - 2)`-dimensional cones
`galeCone M ({i_p, i_m})ᶜ` indexed by pairs `(i_p, i_m) ∈ s_+ × s_-`. -/
theorem maximal_mem_galeDualFan_cones_iff {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    (σ : PointedCone ℝ (Fin (N - 2) → ℝ)) :
    Maximal (· ∈ (galeDualFan hW hM).cones) σ ↔
      ∃ i_p ∈ sPos W, ∃ i_m ∈ sNeg W, σ = galeCone M ({i_p, i_m} : Finset (Fin N))ᶜ := by
  classical
  constructor
  · intro hmax
    obtain ⟨I, hI, rfl⟩ := (mem_galeDualFan_cones hW hM σ).mp hmax.prop
    obtain ⟨⟨i_p, hp⟩, ⟨i_m, hm⟩⟩ := (mem_admissibleComplements_iff hW Iᶜ).mp hI
    rw [Finset.mem_inter, Finset.mem_compl] at hp hm
    let J : Finset (Fin N) := ({i_p, i_m} : Finset (Fin N))ᶜ
    have hJ : IsFanIndexSet W J := isFanIndexSet_compl_pair hW hp.2 hm.2
    have hIJ : I ⊆ J := fun k hk ↦ by
      simp only [J, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hp.1 (h ▸ hk), fun h ↦ hm.1 (h ▸ hk)⟩
    have hle : galeCone M I ≤ galeCone M J := (galeCone_le_iff_subset hW hM hI hJ).mpr hIJ
    exact ⟨i_p, hp.2, i_m, hm.2, le_antisymm hle (hmax.le_of_ge ⟨J, hJ, rfl⟩ hle)⟩
  · rintro ⟨i_p, hp, i_m, hm, rfl⟩
    let I : Finset (Fin N) := ({i_p, i_m} : Finset (Fin N))ᶜ
    have hI : IsFanIndexSet W I := isFanIndexSet_compl_pair hW hp hm
    refine ⟨⟨I, hI, rfl⟩, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩ hle
    have hIJ : I ⊆ J := (galeCone_le_iff_subset hW hM hI hJ).mp hle
    have hJI : J ⊆ I := fun k hk ↦ by
      simp only [I, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro hkp
        apply ((isFanIndexSet_iff_not_subset hW J).mp hJ).1
        intro j hj
        by_cases hjp : j = i_p
        · exact hjp ▸ hkp ▸ hk
        · have hjm : j ≠ i_m := fun h ↦
            Finset.disjoint_left.mp (disjoint_sPos_sNeg W) hj (h ▸ hm)
          exact hIJ (by simp [I, hjp, hjm])
      · intro hkm
        apply ((isFanIndexSet_iff_not_subset hW J).mp hJ).2
        intro j hj
        by_cases hjm : j = i_m
        · exact hjm ▸ hkm ▸ hk
        · have hjp : j ≠ i_p := fun h ↦
            Finset.disjoint_right.mp (disjoint_sPos_sNeg W) hj (h ▸ hp)
          exact hIJ (by simp [I, hjp, hjm])
    exact (galeCone_le_iff_subset hW hM hJ hI).mpr hJI

private noncomputable def maximalRayBasis {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i_p i_m : Fin N} (hp : i_p ∈ sPos W) (hm : i_m ∈ sNeg W) :
    Module.Basis (({i_p, i_m} : Finset (Fin N))ᶜ : Finset (Fin N)) ℝ (Fin (N - 2) → ℝ) := by
  classical
  let I : Finset (Fin N) := ({i_p, i_m} : Finset (Fin N))ᶜ
  have hI : IsFanIndexSet W I := isFanIndexSet_compl_pair hW hp hm
  have hv := linearIndependent_rayVec_sub hW hM hI
  have hne : i_p ≠ i_m := fun h ↦
    Finset.disjoint_left.mp (disjoint_sPos_sNeg W) hp (h ▸ hm)
  have htop : Submodule.span ℝ (Set.range fun a : I ↦ rayVec M a.1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_eq_card_basis (Module.Basis.span hv), Fintype.card_coe]
    change I.card = Module.finrank ℝ (Fin (N - 2) → ℝ)
    rw [Finset.card_compl, Finset.card_pair hne, Fintype.card_fin, Module.finrank_fin_fun]
  exact Module.Basis.mk hv htop.ge

/-- For every maximal index set `I = {i_p, i_m}ᶜ`, there is a unique linear functional
`φ : ℝ^{N-2} →ₗ[ℝ] ℝ` taking value `1` on every ray generator `e_j` (`j ∈ I`). -/
theorem existsUnique_fanoHyperplane {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i_p i_m : Fin N} (hp : i_p ∈ sPos W) (hm : i_m ∈ sNeg W) :
    ∃! φ : (Fin (N - 2) → ℝ) →ₗ[ℝ] ℝ,
      ∀ j ∈ ({i_p, i_m} : Finset (Fin N))ᶜ, φ (rayVec M j) = 1 := by
  let b := maximalRayBasis hW hM hp hm
  have hb : ∀ a, b a = rayVec M a.1 := fun a ↦ by simp [b, maximalRayBasis]
  refine ⟨b.constr ℝ (fun _ ↦ (1 : ℝ)), fun j hj ↦ ?_, fun ψ hψ ↦ b.ext fun a ↦ ?_⟩
  · rw [← hb ⟨j, hj⟩, Module.Basis.constr_basis]
  · rw [Module.Basis.constr_basis, hb a, hψ a.1 a.2]

/-- Fano strict convexity: for the hyperplane functional `φ_I` of a maximal cone
`I = {i_p, i_m}ᶜ`, every omitted vertex `e_k` (`k ∉ I`) satisfies `φ_I (e_k) < 1`. -/
theorem fanoHyperplane_lt_one_of_notMem {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {i_p i_m : Fin N} (hp : i_p ∈ sPos W) (hm : i_m ∈ sNeg W)
    {φ : (Fin (N - 2) → ℝ) →ₗ[ℝ] ℝ}
    (hφ : ∀ j ∈ ({i_p, i_m} : Finset (Fin N))ᶜ, φ (rayVec M j) = 1)
    {k : Fin N} (hk : k ∉ ({i_p, i_m} : Finset (Fin N))ᶜ) :
    φ (rayVec M k) < 1 := by
  classical
  have hne : i_p ≠ i_m := fun h ↦
    Finset.disjoint_left.mp (disjoint_sPos_sNeg W) hp (h ▸ hm)
  let xp : ℝ := 1 - φ (rayVec M i_p)
  let xm : ℝ := 1 - φ (rayVec M i_m)
  have heq_row : ∀ r : Fin 2,
      (W r i_p : ℝ) * xp + (W r i_m : ℝ) * xm = ∑ j : Fin N, (W r j : ℝ) := fun r ↦ by
    have hrow : ∑ j : Fin N, (W r j : ℝ) * φ (rayVec M j) = 0 := by
      simpa [map_sum, map_smul, smul_eq_mul] using congrArg φ (sum_weight_smul_rayVec hM r)
    have hdiff : ∑ j : Fin N, (W r j : ℝ) * (1 - φ (rayVec M j)) = ∑ j : Fin N, (W r j : ℝ) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hrow, sub_zero]
    rw [← hdiff, ← Finset.sum_subset (Finset.subset_univ ({i_p, i_m} : Finset (Fin N))),
      Finset.sum_pair hne]
    intro j _ hj
    rw [hφ j (Finset.mem_compl.mpr hj), sub_self, mul_zero]
  have h0 : (W 0 i_p : ℝ) * xp + (W 0 i_m : ℝ) * xm = (sumA W : ℝ) := by
    simpa [sumA_def] using heq_row 0
  have h1 : (W 1 i_p : ℝ) * xp + (W 1 i_m : ℝ) * xm = (sumB W : ℝ) := by
    simpa [sumB_def] using heq_row 1
  have hd_pos : (0 : ℝ) < (minor2 W i_p i_m : ℝ) := by
    exact_mod_cast minor2_pos_of_mem_sPos_of_mem_sNeg hW.strictlyConvex hp hm
  have hxp_pos : 0 < xp := by
    have hmul : (minor2 W i_p i_m : ℝ) * xp = -(detColSum W i_m : ℝ) := by
      simp only [minor2_def, detColSum_def, Int.cast_sub, Int.cast_mul]
      linear_combination (W 1 i_m : ℝ) * h0 - (W 0 i_m : ℝ) * h1
    have hdetm : (detColSum W i_m : ℝ) < 0 := by exact_mod_cast (mem_sNeg W i_m).mp hm
    exact pos_of_mul_pos_right (by linarith) hd_pos.le
  have hxm_pos : 0 < xm := by
    have hmul : (minor2 W i_p i_m : ℝ) * xm = (detColSum W i_p : ℝ) := by
      simp only [minor2_def, detColSum_def, Int.cast_sub, Int.cast_mul]
      linear_combination (W 0 i_p : ℝ) * h1 - (W 1 i_p : ℝ) * h0
    have hdetp : (0 : ℝ) < (detColSum W i_p : ℝ) := by exact_mod_cast (mem_sPos W i_p).mp hp
    exact pos_of_mul_pos_right (by linarith) hd_pos.le
  simp only [Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl <;> linarith

/-- The origin lies in the fan polytope `P = conv{e₁, ..., e_N}`. -/
theorem zero_mem_fanPolytope {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    (0 : Fin (N - 2) → ℝ) ∈ fanPolytope M := by
  obtain ⟨u, v, huv⟩ := (hasStrictlyConvexColumns_iff W).mp hW.strictlyConvex
  have hN : 0 < N := by have := hW.four_le; omega
  let w : Fin N → ℝ := fun j ↦ u * (W 0 j : ℝ) + v * (W 1 j : ℝ)
  let S : ℝ := ∑ j : Fin N, w j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ huv j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum_zero : ∑ j : Fin N, (w j / S) • rayVec M j = 0 := by
    have h1 : ∑ j : Fin N, w j • rayVec M j = 0 := by
      calc ∑ j : Fin N, w j • rayVec M j
          = u • (∑ j : Fin N, (W 0 j : ℝ) • rayVec M j) +
              v • (∑ j : Fin N, (W 1 j : ℝ) • rayVec M j) := by
            simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; rw [add_smul]
        _ = 0 := by
            rw [sum_weight_smul_rayVec hM 0, sum_weight_smul_rayVec hM 1, smul_zero, smul_zero,
              add_zero]
    rw [← smul_zero S⁻¹, ← h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
  rw [fanPolytope_def, ← hsum_zero]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ div_nonneg (huv j).le hS_pos.le)
    (by rw [← Finset.sum_div, div_self hS_pos.ne'])
    fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Reid's terminality criterion for a cone `σ` of a toric fan `Φ`: `σ ∈ Φ.cones` admits a linear
functional `φ : V →ₗ[ℝ] ℝ` taking value `1` on every primitive ray generator of `σ` (uniquely
determined on `σ`, and globally unique when `σ` is full-dimensional), such that every lattice point
`z : L` with `i z ∈ σ` and `φ (i z) ≤ 1` is either `0` or a primitive ray generator of `σ`. -/
def IsTerminalMaximalCone {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℝ V]
    {i : L →+ V} (Φ : TauCeti.Toric.Fan i) (σ : PointedCone ℝ V) : Prop :=
  ∃ (hσ : σ ∈ Φ.cones) (φ : V →ₗ[ℝ] ℝ),
    (∀ ρ : TauCeti.Toric.ToricRay σ,
      φ (i (TauCeti.Toric.primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)) = 1) ∧
    (∀ z : L, i z ∈ σ → φ (i z) ≤ 1 →
      z = 0 ∨ ∃ ρ : TauCeti.Toric.ToricRay σ,
        z = TauCeti.Toric.primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)

theorem isTerminalMaximalCone_iff {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℝ V]
    {i : L →+ V} (Φ : TauCeti.Toric.Fan i) (σ : PointedCone ℝ V) :
    IsTerminalMaximalCone Φ σ ↔
      ∃ (hσ : σ ∈ Φ.cones) (φ : V →ₗ[ℝ] ℝ),
        (∀ ρ : TauCeti.Toric.ToricRay σ,
          φ (i (TauCeti.Toric.primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)) = 1) ∧
        (∀ z : L, i z ∈ σ → φ (i z) ≤ 1 →
          z = 0 ∨ ∃ ρ : TauCeti.Toric.ToricRay σ,
            z = TauCeti.Toric.primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) := by
  rfl

/-- A toric fan `Φ` has *terminal singularities* if every maximal cone of `Φ` satisfies Reid's
terminality criterion. -/
def IsTerminalFan {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℝ V]
    {i : L →+ V} (Φ : TauCeti.Toric.Fan i) : Prop :=
  ∀ σ, Maximal (· ∈ Φ.cones) σ → IsTerminalMaximalCone Φ σ

theorem isTerminalFan_iff {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℝ V]
    {i : L →+ V} (Φ : TauCeti.Toric.Fan i) :
    IsTerminalFan Φ ↔ ∀ σ, Maximal (· ∈ Φ.cones) σ → IsTerminalMaximalCone Φ σ := by
  rfl

private theorem primitiveGenerator_galeCone_equiv {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M)
    {I : Finset (Fin N)} (hI : IsFanIndexSet W I)
    (hσ : TauCeti.Toric.IsToricCone (intCastMap (N - 2)) (galeCone M I)) :
    ∃ e : TauCeti.Toric.ToricRay (galeCone M I) ≃ I,
      ∀ ρ, TauCeti.Toric.primitiveGenerator (isIntegralLattice_intCastMap (N - 2)) hσ ρ =
        M (e ρ).1 := by
  have hv := linearIndependent_rayVec_sub hW hM hI
  have hcone := galeCone_eq_hull_range_sub M I
  let e := TauCeti.Toric.toricRayEquivOfLinearIndependent (fun a : I ↦ rayVec M a.1) hv hcone
  refine ⟨e, fun ρ ↦ ?_⟩
  symm
  refine (TauCeti.Toric.isPrimitiveGenerator_iff.mpr
    ⟨?_, hW.isPrimitive_row hM (e ρ).1⟩).eq_primitiveGenerator
    (isIntegralLattice_intCastMap (N - 2)) hσ
  rw [← rayVec_eq_intCastMap]
  exact (TauCeti.Toric.apply_mem_iff_toricRayEquivOfLinearIndependent
    (fun a : I ↦ rayVec M a.1) hv hcone ρ (e ρ)).mpr rfl

/-- The Gale dual toric fan `Σ(X)` has terminal singularities if and only if the fan polytope
`P = conv{e₁, ..., e_N}` is mostly empty. -/
theorem isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope {W : Matrix (Fin 2) (Fin N) ℤ}
    {M : Matrix (Fin N) (Fin (N - 2)) ℤ} (hW : IsAdmissibleWeight W) (hM : IsKernelBasis W M) :
    IsTerminalFan (galeDualFan hW hM) ↔ IsMostlyEmptyPolytope M := by
  classical
  constructor
  · intro hterm
    rw [isMostlyEmptyPolytope_iff]
    intro z hzP
    obtain ⟨I₀, hI₀, hzI₀⟩ := exists_isFanIndexSet_mem_galeCone hW hM (intCastMap (N - 2) z)
    obtain ⟨⟨i_p, hp⟩, ⟨i_m, hm⟩⟩ := (mem_admissibleComplements_iff hW I₀ᶜ).mp hI₀
    rw [Finset.mem_inter, Finset.mem_compl] at hp hm
    let I : Finset (Fin N) := ({i_p, i_m} : Finset (Fin N))ᶜ
    have hI : IsFanIndexSet W I := isFanIndexSet_compl_pair hW hp.2 hm.2
    have hI₀I : I₀ ⊆ I := fun k hk ↦ by
      simp only [I, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hp.1 (h ▸ hk), fun h ↦ hm.1 (h ▸ hk)⟩
    have hzI : intCastMap (N - 2) z ∈ galeCone M I :=
      ((galeCone_le_iff_subset hW hM hI₀ hI).mpr hI₀I) hzI₀
    have hmax : Maximal (· ∈ (galeDualFan hW hM).cones) (galeCone M I) :=
      (maximal_mem_galeDualFan_cones_iff hW hM _).mpr ⟨i_p, hp.2, i_m, hm.2, rfl⟩
    obtain ⟨hσ, φ, hφ_one, hφ_term⟩ := hterm (galeCone M I) hmax
    obtain ⟨e, he⟩ :=
      primitiveGenerator_galeCone_equiv hW hM hI ((galeDualFan hW hM).isToricCone hσ)
    have hφI : ∀ j ∈ I, φ (rayVec M j) = 1 := fun j hj ↦ by
      have h1 := hφ_one (e.symm ⟨j, hj⟩)
      change φ (intCastMap (N - 2) (TauCeti.Toric.primitiveGenerator
        (isIntegralLattice_intCastMap (N - 2)) ((galeDualFan hW hM).isToricCone hσ)
        (e.symm ⟨j, hj⟩))) = 1 at h1
      rwa [he, Equiv.apply_symm_apply, ← rayVec_eq_intCastMap] at h1
    have hφz : φ (intCastMap (N - 2) z) ≤ 1 := by
      have hconv : Convex ℝ {x : Fin (N - 2) → ℝ | φ x ≤ 1} := fun x hx y hy a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢; nlinarith
      have hsub : fanPolytope M ⊆ {x : Fin (N - 2) → ℝ | φ x ≤ 1} := by
        rw [fanPolytope_def]
        refine convexHull_min (fun _ ⟨j, hj⟩ ↦ hj ▸ ?_) hconv
        by_cases hjI : j ∈ I
        · exact (hφI j hjI).le
        · exact (fanoHyperplane_lt_one_of_notMem hW hM hp.2 hm.2 hφI hjI).le
      exact hsub hzP
    rcases hφ_term z hzI hφz with rfl | ⟨ρ, hρ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(e ρ).1, by simpa [he ρ] using hρ⟩
  · intro hme σ hmax
    obtain ⟨i_p, hp, i_m, hm, rfl⟩ := (maximal_mem_galeDualFan_cones_iff hW hM σ).mp hmax
    let I : Finset (Fin N) := ({i_p, i_m} : Finset (Fin N))ᶜ
    have hI : IsFanIndexSet W I := isFanIndexSet_compl_pair hW hp hm
    have hσ : galeCone M I ∈ (galeDualFan hW hM).cones := ⟨I, hI, rfl⟩
    obtain ⟨φ, hφI, _⟩ := existsUnique_fanoHyperplane hW hM hp hm
    obtain ⟨e, he⟩ :=
      primitiveGenerator_galeCone_equiv hW hM hI ((galeDualFan hW hM).isToricCone hσ)
    refine ⟨hσ, φ, fun ρ ↦ ?_, fun z hzI hφz ↦ ?_⟩
    · change φ (intCastMap (N - 2) (TauCeti.Toric.primitiveGenerator
        (isIntegralLattice_intCastMap (N - 2)) ((galeDualFan hW hM).isToricCone hσ) ρ)) = 1
      rw [he ρ, ← rayVec_eq_intCastMap]; exact hφI (e ρ).1 (e ρ).2
    · obtain ⟨c, hc0, _, hcsum⟩ := (mem_galeCone_iff M I (intCastMap (N - 2) z)).mp hzI
      let S : ℝ := ∑ j ∈ I, c j
      have hS_le : S ≤ 1 := by
        have hφ_eq : φ (intCastMap (N - 2) z) = S := by
          rw [← hcsum, map_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [map_smul, smul_eq_mul, hφI j hj, mul_one]
        exact hφ_eq ▸ hφz
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hc0 j
      have hzP : intCastMap (N - 2) z ∈ fanPolytope M := by
        by_cases hS0 : S = 0
        · have hcj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc0 j).mp hS0
          have hz0 : intCastMap (N - 2) z = 0 :=
            hcsum.symm.trans (Finset.sum_eq_zero fun j hj ↦ by rw [hcj0 j hj, zero_smul])
          exact hz0 ▸ zero_mem_fanPolytope hW hM
        · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
          let w : Fin (N - 2) → ℝ := ∑ j ∈ I, (c j / S) • rayVec M j
          have hwP : w ∈ convexHull ℝ (Set.range (rayVec M)) :=
            (convex_convexHull ℝ _).sum_mem (fun j _ ↦ div_nonneg (hc0 j) hS_pos.le)
              (by rw [← Finset.sum_div, div_self hS_pos.ne'])
              fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
          have h0P : (0 : Fin (N - 2) → ℝ) ∈ convexHull ℝ (Set.range (rayVec M)) :=
            (fanPolytope_def M) ▸ zero_mem_fanPolytope hW hM
          have hcomb : intCastMap (N - 2) z = (1 - S) • (0 : Fin (N - 2) → ℝ) + S • w := by
            rw [smul_zero, zero_add, ← hcsum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
          rw [fanPolytope_def, hcomb]
          exact (convex_convexHull ℝ _) h0P hwP (sub_nonneg.mpr hS_le) hS_nonneg (by ring)
      rcases (isMostlyEmptyPolytope_iff M).mp hme z hzP with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · have hjI : j ∈ I :=
          (rayVec_mem_galeCone_iff hW hM hI j).mp (by rwa [rayVec_eq_intCastMap])
        refine Or.inr ⟨e.symm ⟨j, hjI⟩, ?_⟩
        change M j = TauCeti.Toric.primitiveGenerator (isIntegralLattice_intCastMap (N - 2))
          ((galeDualFan hW hM).isToricCone hσ) (e.symm ⟨j, hjI⟩)
        rw [he, Equiv.apply_symm_apply]

end Terminality

/-! ### 4. Quotient grading example `(ℙ¹ × ℙ²) / μ₃` -/

section QuotientGradingExample

/-- The five primitive ray generators in `ℤ³` for the quotient toric threefold
`(ℙ¹ × ℙ²) / μ₃`, satisfying the exact `ℙ¹ × ℙ²` ray relations `r₀ + r₁ = 0` and
`r₂ + r₃ + r₄ = 0` while generating a proper index-three sublattice of `ℤ³`. -/
def p1P2Mu3Rays : Fin 5 → Fin 3 → ℤ :=
  ![![1, 2, 0], ![-1, -2, 0], ![0, 1, 1], ![1, 0, 1], ![-1, -1, -2]]

@[simp] theorem p1P2Mu3Rays_0 : p1P2Mu3Rays 0 = ![1, 2, 0] := by rfl
@[simp] theorem p1P2Mu3Rays_1 : p1P2Mu3Rays 1 = ![-1, -2, 0] := by rfl
@[simp] theorem p1P2Mu3Rays_2 : p1P2Mu3Rays 2 = ![0, 1, 1] := by rfl
@[simp] theorem p1P2Mu3Rays_3 : p1P2Mu3Rays 3 = ![1, 0, 1] := by rfl
@[simp] theorem p1P2Mu3Rays_4 : p1P2Mu3Rays 4 = ![-1, -1, -2] := by rfl

/-- The `ℤ`-sublattice of `ℤ³` generated by the five rays of `(ℙ¹ × ℙ²) / μ₃` consists precisely of
those `(x₀, x₁, x₂) ∈ ℤ³` with `3 ∣ x₀ + x₁ + 2 x₂`. -/
theorem mem_closure_p1P2Mu3Rays_iff (x : Fin 3 → ℤ) :
    x ∈ AddSubgroup.closure (Set.range p1P2Mu3Rays) ↔ (3 : ℤ) ∣ x 0 + x 1 + 2 * x 2 := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction
      (k := Set.range p1P2Mu3Rays)
      (p := fun y _ ↦ (3 : ℤ) ∣ y 0 + y 1 + 2 * y 2) ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨ka, hka⟩ ⟨kb, hkb⟩ ↦ ⟨ka + kb, by simp only [Pi.add_apply]; linarith⟩)
      (fun _ _ ⟨ka, hka⟩ ↦ ⟨-ka, by simp only [Pi.neg_apply]; linarith⟩) hx
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨-1, by decide⟩; exact ⟨1, by decide⟩;
      exact ⟨1, by decide⟩; exact ⟨-2, by decide⟩]
  · rintro ⟨k, hk⟩
    have hx : x = (k - x 2) • p1P2Mu3Rays 0 + (x 1 - 2 * (k - x 2)) • p1P2Mu3Rays 2 +
        (x 0 - (k - x 2)) • p1P2Mu3Rays 3 := by
      ext j
      fin_cases j <;> [simp; (simp; ring); (simp; linarith)]
    have h0 : p1P2Mu3Rays 0 ∈ AddSubgroup.closure (Set.range p1P2Mu3Rays) :=
      AddSubgroup.subset_closure ⟨0, rfl⟩
    have h2 : p1P2Mu3Rays 2 ∈ AddSubgroup.closure (Set.range p1P2Mu3Rays) :=
      AddSubgroup.subset_closure ⟨2, rfl⟩
    have h3 : p1P2Mu3Rays 3 ∈ AddSubgroup.closure (Set.range p1P2Mu3Rays) :=
      AddSubgroup.subset_closure ⟨3, rfl⟩
    rw [hx]
    exact add_mem (add_mem (zsmul_mem h0 _) (zsmul_mem h2 _)) (zsmul_mem h3 _)

/-- Quotient grading of `(ℙ¹ × ℙ²) / μ₃`: the five ray generators are primitive in `ℤ³` and
satisfy the `ℙ¹ × ℙ²` linear relations, yet their `ℤ`-span is a proper sublattice of `ℤ³` of
index `3` not containing `(1, 0, 0)`. -/
theorem quotientGrading_p1_p2_mu3 :
    (∀ k : Fin 5, TauCeti.IsPrimitive (p1P2Mu3Rays k)) ∧
    p1P2Mu3Rays 0 + p1P2Mu3Rays 1 = 0 ∧
    p1P2Mu3Rays 2 + p1P2Mu3Rays 3 + p1P2Mu3Rays 4 = 0 ∧
    (AddSubgroup.closure (Set.range p1P2Mu3Rays)).index = 3 ∧
    (![1, 0, 0] : Fin 3 → ℤ) ∉ AddSubgroup.closure (Set.range p1P2Mu3Rays) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [TauCeti.isPrimitive_def]
    fin_cases k <;> [exact ⟨LinearMap.proj 0, rfl⟩; exact ⟨-LinearMap.proj 0, rfl⟩;
      exact ⟨LinearMap.proj 1, rfl⟩; exact ⟨LinearMap.proj 0, rfl⟩;
      exact ⟨-LinearMap.proj 0, rfl⟩]
  · ext j; fin_cases j <;> rfl
  · ext j; fin_cases j <;> rfl
  · let ψ : (Fin 3 → ℤ) →+ ZMod 3 :=
      { toFun := fun x ↦ ((x 0 + x 1 + 2 * x 2 : ℤ) : ZMod 3)
        map_zero' := by simp
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply]
          have h : (x 0 + y 0) + (x 1 + y 1) + 2 * (x 2 + y 2) =
              (x 0 + x 1 + 2 * x 2) + (y 0 + y 1 + 2 * y 2) := by ring
          rw [h, Int.cast_add] }
    have hker : AddSubgroup.closure (Set.range p1P2Mu3Rays) = ψ.ker := by
      ext x
      rw [mem_closure_p1P2Mu3Rays_iff, AddMonoidHom.mem_ker]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
    have hsurj : Function.Surjective ψ := fun a ↦ ⟨![(a.val : ℤ), 0, 0], by simp [ψ]⟩
    rw [hker]
    change Nat.card ((Fin 3 → ℤ) ⧸ ψ.ker) = 3
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv,
      Nat.card_zmod]
  · rw [mem_closure_p1P2Mu3Rays_iff]
    norm_num

end QuotientGradingExample

end Papers.arxiv_2310_20458
