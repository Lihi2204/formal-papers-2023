module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Rajabalizadeh, Danial Davarnia,
   "Solving a Class of Cut-Generating Linear Programs via Machine Learning", arXiv:2310.19920,
   https://arxiv.org/abs/2310.19920v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19920.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Polar Boundary Perturbation and Generation of Class-1 CGLP Objectives

Polar-cone interior and frontier characterizations, boundary perturbation criteria for class-1
objective vectors, converse representation of all class-1 objectives, and efficient special-case
generators for Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating Linear
Programs via Machine Learning* (`arXiv:2310.19920`, INFORMS Journal on Computing, 2023), proved
under standard Lean axioms.

## Main declarations

- **Polar-cone interior and boundary characterization**:
  `mem_interior_polar_cglpProperCone_of_neg_coords`, `isSolid_polar_cglpProperCone`,
  `mem_frontier_polar_cglpProperCone_iff`.
- **Boundary perturbation generation of class-1 vectors**:
  `isClassOne_sub_smul_normComb`, `prop_class1`.
- **Converse representation of class-1 vectors**:
  `prop_class1_converse`, `isClassOne_iff_exists_frontier_sub_normComb`.
- **Efficient special cases**:
  `cor_class1_special_1`, `isClassOne_neg_normVec_constraintVec`, `cor_class1_special_2`,
  `cor_class1_special_3`, `cor_class1_special_4_part1`, `cor_class1_special_4_part2`,
  `cor_class1_special_4_part3`, `cor_class1_special_4`,
  `coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant`, `cor_class1_special_4_of_isSolid`.

## Source correspondence

- `CGLP.tex` lines 439, 446--450, 481--484: `mem_interior_polar_cglpProperCone_of_neg_coords`,
  `isSolid_polar_cglpProperCone`, `mem_frontier_polar_cglpProperCone_iff`.
- `CGLP.tex` lines 438--466: `isClassOne_sub_smul_normComb`, `prop_class1`.
- `CGLP.tex` lines 468--494: `prop_class1_converse`,
  `isClassOne_iff_exists_frontier_sub_normComb`.
- `CGLP.tex` lines 504--521: `cor_class1_special_1`,
  `isClassOne_neg_normVec_constraintVec`.
- `CGLP.tex` lines 524--533: `cor_class1_special_2`.
- `CGLP.tex` lines 537--549: `cor_class1_special_3`.
- `CGLP.tex` lines 553--583: `cor_class1_special_4_part1`,
  `cor_class1_special_4_part2`, `cor_class1_special_4_part3`, `cor_class1_special_4`,
  `coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant`, `cor_class1_special_4_of_isSolid`.

## Formalization Notes

- In `\label{cor:class1_special_2}` (`CGLP.tex:524-527`), if a problem-specific row `a i` is the
  zero vector while `cglpProperCone a` is solid, a weight vector `w` supported solely on `i` gives
  `normComb a w = 0`, which belongs to class-0 rather than class-1; `cor_class1_special_2` makes
  the tacit nonzero-row condition `∀ i, a i ≠ 0` explicit.
- In `\label{cor:class1_special_4}` (`CGLP.tex:553-561`), non-redundancy of constraint `jStar`
  alone does not imply `coneFace a {jStar} ≠ {0}` in dimension `n = 1` or for lower-dimensional
  cones (for instance, `m = 0, n = 1` with `C = ℝ₊` and `ε = 1/2`); `cor_class1_special_4` states
  the active-face condition `coneFace a {jStar} ≠ {0}` directly, and
  `coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant` together with
  `cor_class1_special_4_of_isSolid` discharges it whenever `2 ≤ n` and `cglpProperCone a` is solid.
-/

public section

namespace Papers.arxiv_2310_19920

/-! ### Private Helpers on Support Values, Polar Interior, and Segment Frontiers -/

private lemma sum_neg_of_nonpos_of_neg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hle : ∀ i ∈ s, f i ≤ 0) {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : f i₀ < 0) :
    ∑ i ∈ s, f i < 0 := by
  have hpos : 0 < ∑ i ∈ s, -f i :=
    Finset.sum_pos' (fun i hi ↦ neg_nonneg.mpr (hle i hi)) ⟨i₀, hi₀, neg_pos.mpr hlt⟩
  rwa [Finset.sum_neg_distrib, neg_pos] at hpos

private lemma sum_univ_ite_smul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (s : Finset ι) (v : ι → ℝ) (g : ι → E) :
    (∑ i : ι, (if i ∈ s then v i else 0) • g i) = ∑ i ∈ s, v i • g i := by
  have hsub : (∑ i ∈ s, (if i ∈ s then v i else 0) • g i) =
      ∑ i : ι, (if i ∈ s then v i else 0) • g i :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hi]
  rw [← hsub]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma supportVal_eq_top_iff_exists_pos {n : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} :
    supportVal C c = ⊤ ↔ ∃ x ∈ C, 0 < inner ℝ c x := by
  refine ⟨fun htop ↦ ?_, fun ⟨x, hx, hpos⟩ ↦ ?_⟩
  · by_contra! hle
    have h0 : supportVal C c ≤ 0 :=
      supportVal_le_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hle x hx)
    exact absurd (htop ▸ h0) (by simp)
  · rw [EReal.eq_top_iff_forall_lt]
    intro r
    let t : ℝ := max 0 ((r + 1) / inner ℝ c x)
    have htx_mem : t • x ∈ C := Submodule.smul_mem C.toSubmodule (⟨t, le_max_left _ _⟩ : NNReal) hx
    have hlt : r < inner ℝ c (t • x) := by
      rw [inner_smul_right]
      linarith [(div_le_iff₀ hpos).mp (le_max_right 0 ((r + 1) / inner ℝ c x))]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (le_supportVal htx_mem)

private lemma mem_interior_polar_iff {n : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ interior (K.polar : Set (EuclideanSpace ℝ (Fin n))) ↔
      ∀ x ∈ K, x ≠ 0 → inner ℝ u x < 0 := by
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos]
  refine ⟨fun h x hx hx0 ↦ ?_, fun h y hy hy0 ↦ ?_⟩
  · have hmem : -x ∈ ProperCone.innerDual (K.polar : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← ProperCone.neg_mem_polar_iff_mem_innerDual, neg_neg, ProperCone.polar_polar]; exact hx
    have hpos := h (-x) hmem (neg_ne_zero.mpr hx0)
    rw [inner_neg_right] at hpos; linarith
  · have hmem : -y ∈ K :=
      ProperCone.polar_polar K ▸ ProperCone.neg_mem_polar_iff_mem_innerDual.mpr hy
    have hneg := h (-y) hmem (neg_ne_zero.mpr hy0)
    rw [inner_neg_right] at hneg; linarith

private lemma exists_mem_ne_zero_of_zero_mem_of_ne_singleton {E : Type*} [Zero E]
    {S : Set E} (h0 : (0 : E) ∈ S) (hne : S ≠ {0}) : ∃ x ∈ S, x ≠ 0 := by
  by_contra! hall
  exact hne (Set.ext fun x ↦ ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ h0⟩)

private lemma exists_Ioo_frontier_of_mem_interior_of_notMem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsClosed S)
    {b c : E} (hb : b ∈ interior S) (hc : c ∉ S) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1 - θ) • b + θ • c ∈ frontier S := by
  let γ : ℝ → E := fun θ ↦ (1 - θ) • b + θ • c
  have hγ : Continuous γ := by fun_prop
  let T : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' S
  have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hb⟩
  have hT_bdd : BddAbove T := ⟨1, fun θ hθ ↦ hθ.1.2⟩
  let θStar : ℝ := sSup T
  have hθ_mem : θStar ∈ T := (isClosed_Icc.inter (hS.preimage hγ)).csSup_mem hT_ne hT_bdd
  have hθ_lt_one : θStar < 1 := lt_of_le_of_ne hθ_mem.1.2 fun heq ↦
    hc (by simpa [γ] using (show γ 1 ∈ S from heq ▸ hθ_mem.2))
  have hOpen : IsOpen (γ ⁻¹' interior S) := isOpen_interior.preimage hγ
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hOpen 0 (by simpa [γ] using hb)
  let θ₁ : ℝ := min (δ₀ / 2) (1 / 2)
  have hθ₁_pos : 0 < θ₁ := lt_min (half_pos hδ₀) (by norm_num)
  have hθ₁_int : γ θ₁ ∈ interior S := hball₀ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ₁_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hθ₁_mem : θ₁ ∈ T := ⟨⟨hθ₁_pos.le, (min_le_right _ _).trans (by norm_num)⟩,
    Set.mem_preimage.mpr (interior_subset hθ₁_int)⟩
  have hθ_pos : 0 < θStar := lt_of_lt_of_le hθ₁_pos (le_csSup hT_bdd hθ₁_mem)
  have hnot_int : γ θStar ∉ interior S := fun hint ↦ by
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hOpen θStar hint
    let θ₂ : ℝ := min ((θStar + 1) / 2) (θStar + δ₁ / 2)
    have hθ₂_gt : θStar < θ₂ := lt_min (by linarith) (by linarith)
    have hθ₂_int : γ θ₂ ∈ interior S := hball₁ <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hθ₂_gt)]
      linarith [min_le_right ((θStar + 1) / 2) (θStar + δ₁ / 2)]
    have hθ₂_mem : θ₂ ∈ T := ⟨⟨by linarith, (min_le_left _ _).trans (by linarith)⟩,
      Set.mem_preimage.mpr (interior_subset hθ₂_int)⟩
    exact not_lt_of_ge (le_csSup hT_bdd hθ₂_mem) hθ₂_gt
  exact ⟨θStar, hθ_pos, hθ_lt_one, hS.frontier_eq ▸ ⟨hθ_mem.2, hnot_int⟩⟩

section ClassOneTheory

variable {m n : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}

private lemma isClassOne_iff_exists_pos {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔ ∃ x ∈ cglpProperCone a, 0 < inner ℝ c x := by
  rw [isClassOne_iff, supportVal_eq_top_iff_exists_pos]

private lemma isClassOne_iff_notMem_polar {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔ c ∉ (cglpProperCone a).polar := by
  rw [isClassOne_iff_exists_pos, ProperCone.mem_polar_iff]
  push Not
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [real_inner_comm]

private lemma exists_pos_coord_of_mem_cglpProperCone {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cglpProperCone a) (hx0 : x ≠ 0) : ∃ j : Fin n, 0 < x.ofLp j := by
  have hnonneg := (mem_cglpProperCone_iff_split.mp hx).2
  by_contra! hle
  exact hx0 (PiLp.ext fun j ↦ le_antisymm (hle j) (hnonneg j))

private lemma sum_constraintVec_natAdd_ofLp
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ j : Fin n, constraintVec a (Fin.natAdd m j)).ofLp k = -1 := by
  have h := inner_constraintVec_natAdd a k (∑ j : Fin n, constraintVec a (Fin.natAdd m j))
  rw [inner_sum] at h
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n))
  have hsum : (∑ j : Fin n,
      inner ℝ (constraintVec a (Fin.natAdd m k)) (constraintVec a (Fin.natAdd m j))) = 1 := by
    simp [horth]
  linarith

private lemma coneFace_image_natAdd (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    coneFace a (Finset.univ.image (Fin.natAdd m)) = {0} := by
  ext x
  simp only [mem_coneFace_iff, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hzero⟩ ↦ PiLp.ext fun j ↦ ?_, fun hx ↦ ?_⟩
  · have hj := hzero j; rwa [inner_constraintVec_natAdd, neg_eq_zero] at hj
  · subst hx; exact ⟨(cglpProperCone a).zero_mem, fun _ ↦ inner_zero_right _⟩

/-! ### Polar Interior and Boundary Characterization -/

/-- Any vector `b` in `ℝⁿ` with strictly negative coordinates lies in the topological interior of
the polar cone `(cglpProperCone a).polar`. -/
theorem mem_interior_polar_cglpProperCone_of_neg_coords {b : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ j : Fin n, b.ofLp j < 0) :
    b ∈ interior ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [mem_interior_polar_iff]
  intro x hx hx0
  obtain ⟨j₀, hj₀⟩ := exists_pos_coord_of_mem_cglpProperCone hx hx0
  have hnonneg := (mem_cglpProperCone_iff_split.mp hx).2
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact sum_neg_of_nonpos_of_neg (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnonneg j) (hb j).le)
    (Finset.mem_univ j₀) (mul_neg_of_pos_of_neg hj₀ (hb j₀))

/-- The polar cone `(cglpProperCone a).polar` is always full-dimensional (`IsSolid`), since its
generators include all negative standard basis vectors. -/
theorem isSolid_polar_cglpProperCone (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    (cglpProperCone a).polar.IsSolid := by
  rw [ProperCone.isSolid_iff]
  refine ⟨∑ j : Fin n, constraintVec a (Fin.natAdd m j),
    mem_interior_polar_cglpProperCone_of_neg_coords fun k ↦ ?_⟩
  rw [sum_constraintVec_natAdd_ofLp]; norm_num

/-- A vector `u` lies on the topological frontier of `(cglpProperCone a).polar` if and only if it
is a positive linear combination of constraint vectors indexed by a subset `J` whose active face
`coneFace a J` contains a nonzero vector. -/
theorem mem_frontier_polar_cglpProperCone_iff {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) ↔
      ∃ J : Finset (Fin (m + n)),
        coneFace a J ≠ {0} ∧
        ∃ v : Fin (m + n) → ℝ,
          (∀ j ∈ J, 0 < v j) ∧
          u = ∑ j ∈ J, v j • constraintVec a j := by
  classical
  rw [(cglpProperCone a).polar.isClosed.frontier_eq, Set.mem_sdiff, SetLike.mem_coe,
    mem_interior_polar_iff]
  push Not
  refine ⟨fun ⟨hu_mem, x, hx, hx0, hux_ge⟩ ↦ ?_, fun ⟨J, hFace, v, hv, hu⟩ ↦ ?_⟩
  · have hux_zero : inner ℝ u x = 0 := le_antisymm
      (by rw [real_inner_comm]; exact ProperCone.mem_polar_iff.mp hu_mem x hx) hux_ge
    obtain ⟨v, hv_nonneg, hv_sum⟩ := ProperCone.mem_fgSpan_iff.mp
      (polar_cglpProperCone a ▸ hu_mem)
    let J : Finset (Fin (m + n)) := Finset.univ.filter fun i ↦ 0 < v i
    have hu_J : u = ∑ j ∈ J, v j • constraintVec a j := by
      rw [← hv_sum]; symm
      refine Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiJ
      simp [le_antisymm hiJ (hv_nonneg i)]
    have hx_face : x ∈ coneFace a J := by
      rw [mem_coneFace_iff]
      refine ⟨hx, fun j hj ↦ ?_⟩
      have hsum_zero : ∑ i ∈ J, v i * inner ℝ (constraintVec a i) x = 0 := by
        rw [← hux_zero, hu_J, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      have hsum_neg : ∑ i ∈ J, -(v i * inner ℝ (constraintVec a i) x) = 0 := by
        rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
      have hj_zero : -(v j * inner ℝ (constraintVec a j) x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ neg_nonneg.mpr <|
          mul_nonpos_of_nonneg_of_nonpos (Finset.mem_filter.mp hi).2.le
            (mem_cglpProperCone_iff.mp hx i)).mp hsum_neg j hj
      exact (mul_eq_zero.mp (neg_eq_zero.mp hj_zero)).resolve_left (Finset.mem_filter.mp hj).2.ne'
    have hFace_ne : coneFace a J ≠ {0} := fun heq ↦
      hx0 (Set.mem_singleton_iff.mp (heq ▸ hx_face))
    exact ⟨J, hFace_ne, v, fun j hj ↦ (Finset.mem_filter.mp hj).2, hu_J⟩
  · refine ⟨?_, ?_⟩
    · rw [polar_cglpProperCone, ProperCone.mem_fgSpan_iff]
      refine ⟨fun i ↦ if i ∈ J then v i else 0, fun i ↦ ?_, by rw [sum_univ_ite_smul, hu]⟩
      dsimp; split_ifs with hi
      · exact (hv i hi).le
      · exact le_rfl
    · obtain ⟨x, hxJ, hx0⟩ :=
        exists_mem_ne_zero_of_zero_mem_of_ne_singleton (zero_mem_coneFace a J) hFace
      rw [mem_coneFace_iff] at hxJ
      refine ⟨x, hxJ.1, hx0, ?_⟩
      have hux : inner ℝ u x = 0 := by
        rw [hu, sum_inner]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [real_inner_smul_left, hxJ.2 j hj, mul_zero]
      linarith

/-! ### Boundary Perturbation Generation of Class-1 Vectors -/

private lemma inner_sum_constraintVec_neg_of_not_subset {J K : Finset (Fin (m + n))}
    {w : Fin (m + n) → ℝ} (hwK : ∀ k ∈ K, 0 < w k) (hwJ : ∀ k : Fin (m + n), k ∉ J → 0 ≤ w k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxJ : xStar ∈ coneFace a J)
    (hxK : xStar ∉ coneFace a K) :
    inner ℝ (∑ i : Fin (m + n), w i • constraintVec a i) xStar < 0 := by
  rw [mem_coneFace_iff] at hxJ hxK
  push Not at hxK
  obtain ⟨kStar, hkStarK, hkStar_ne⟩ := hxK hxJ.1
  have hkStar_lt : inner ℝ (constraintVec a kStar) xStar < 0 :=
    lt_of_le_of_ne (mem_cglpProperCone_iff.mp hxJ.1 kStar) hkStar_ne
  rw [sum_inner]
  refine sum_neg_of_nonpos_of_neg (fun i _ ↦ ?_) (Finset.mem_univ kStar) ?_
  · rw [real_inner_smul_left]
    by_cases hiJ : i ∈ J
    · rw [hxJ.2 i hiJ, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hwJ i hiJ) (mem_cglpProperCone_iff.mp hxJ.1 i)
  · rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (hwK kStar hkStarK) hkStar_lt

/-- Perturbing a combination `u = ∑ j ∈ J, v j • constraintVec a j` in the direction
`-ε • normComb a w` produces a class-1 objective vector whenever `coneFace a J` is not contained in
`coneFace a K`, `0 < ε`, `w` is strictly positive on `K`, and `w` is nonnegative outside `J`. -/
theorem isClassOne_sub_smul_normComb {J K : Finset (Fin (m + n))}
    {v : Fin (m + n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} {ε : ℝ} {w : Fin (m + n) → ℝ}
    (hu : u = ∑ j ∈ J, v j • constraintVec a j) (hJK : ¬ coneFace a J ⊆ coneFace a K)
    (hε : 0 < ε) (hwK : ∀ k ∈ K, 0 < w k) (hwJ : ∀ k : Fin (m + n), k ∉ J → 0 ≤ w k) :
    IsClassOne a (u - ε • normComb a w) := by
  obtain ⟨xStar, hxJ, hxK⟩ := Set.not_subset.mp hJK
  have hs_lt := inner_sum_constraintVec_neg_of_not_subset hwK hwJ hxJ hxK
  have hs_ne : (∑ i : Fin (m + n), w i • constraintVec a i) ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hs_lt; exact lt_irrefl 0 hs_lt
  have hnorm_pos : 0 < ‖∑ i : Fin (m + n), w i • constraintVec a i‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr hs_ne)
  have hu_zero : inner ℝ u xStar = 0 := by
    rw [hu, sum_inner]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [real_inner_smul_left, (mem_coneFace_iff.mp hxJ).2 j hj, mul_zero]
  rw [isClassOne_iff_exists_pos]
  refine ⟨xStar, (mem_coneFace_iff.mp hxJ).1, ?_⟩
  rw [inner_sub_left, real_inner_smul_left, normComb_eq_inv_norm_smul_sum, real_inner_smul_left,
    hu_zero, zero_sub, neg_pos]
  exact mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg hnorm_pos hs_lt)

/-- If `u = ∑ j ∈ J, v j • constraintVec a j` with `0 < v j` on `J` and `coneFace a J` is not
contained in `coneFace a K`, then `u` lies on the frontier of `(cglpProperCone a).polar`, and for
every `ε > 0` and weight vector `w` strictly positive on `K` and nonnegative off `J`, the perturbed
vector `u - ε • normComb a w` belongs to class-1 and lies at Euclidean distance `ε` from `u`. -/
theorem prop_class1 {J K : Finset (Fin (m + n))}
    {v : Fin (m + n) → ℝ} {u : EuclideanSpace ℝ (Fin n)} {ε : ℝ} {w : Fin (m + n) → ℝ}
    (hv : ∀ j ∈ J, 0 < v j) (hu : u = ∑ j ∈ J, v j • constraintVec a j)
    (hJK : ¬ coneFace a J ⊆ coneFace a K) (hε : 0 < ε) (hwK : ∀ k ∈ K, 0 < w k)
    (hwJ : ∀ k : Fin (m + n), k ∉ J → 0 ≤ w k) :
    u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsClassOne a (u - ε • normComb a w) ∧
      ‖(u - ε • normComb a w) - u‖ = ε := by
  obtain ⟨xStar, hxJ, hxK⟩ := Set.not_subset.mp hJK
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ hxK (h0 ▸ zero_mem_coneFace a K)
  have hFace_ne : coneFace a J ≠ {0} := fun heq ↦ hxStar_ne (Set.mem_singleton_iff.mp (heq ▸ hxJ))
  have hs_lt := inner_sum_constraintVec_neg_of_not_subset hwK hwJ hxJ hxK
  have hs_ne : (∑ i : Fin (m + n), w i • constraintVec a i) ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hs_lt; exact lt_irrefl 0 hs_lt
  have hdist : ‖(u - ε • normComb a w) - u‖ = ε := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε, normComb_def,
      norm_normVec_of_ne_zero hs_ne, mul_one]
  exact ⟨mem_frontier_polar_cglpProperCone_iff.mpr ⟨J, hFace_ne, v, hv, hu⟩,
    isClassOne_sub_smul_normComb hu hJK hε hwK hwJ, hdist⟩

/-! ### Converse Representation of Class-1 Vectors -/

/-- Every class-1 objective vector `c` arises as `u - ε • normComb a w` for a polar-frontier vector
`u = ∑ j ∈ J, v j • constraintVec a j` with `0 < v j` on `J`, an index set `K` satisfying
`¬ coneFace a J ⊆ coneFace a K`, a step length `ε > 0`, and weights `w` strictly positive on `K`
and nonnegative outside `J`. -/
theorem prop_class1_converse {c : EuclideanSpace ℝ (Fin n)} (hc : IsClassOne a c) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (J K : Finset (Fin (m + n)))
      (v w : Fin (m + n) → ℝ) (ε : ℝ),
      u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ j ∈ J, 0 < v j) ∧
      u = ∑ j ∈ J, v j • constraintVec a j ∧
      ¬ coneFace a J ⊆ coneFace a K ∧
      0 < ε ∧
      (∀ k ∈ K, 0 < w k) ∧
      (∀ k : Fin (m + n), k ∉ J → 0 ≤ w k) ∧
      c = u - ε • normComb a w := by
  classical
  have hc_not_polar : c ∉ (cglpProperCone a).polar := isClassOne_iff_notMem_polar.mp hc
  let L : Finset (Fin (m + n)) := Finset.univ.image (Fin.natAdd m)
  let b : EuclideanSpace ℝ (Fin n) := ∑ l ∈ L, constraintVec a l
  have hb_eq : b = ∑ j : Fin n, constraintVec a (Fin.natAdd m j) :=
    Finset.sum_image fun _ _ _ _ hij ↦ Fin.natAdd_injective n m hij
  have hb_int : b ∈ interior ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hb_eq]
    refine mem_interior_polar_cglpProperCone_of_neg_coords fun k ↦ ?_
    rw [sum_constraintVec_natAdd_ofLp]; norm_num
  obtain ⟨θ, hθ_pos, hθ_lt_one, hu_front⟩ :=
    exists_Ioo_frontier_of_mem_interior_of_notMem
      (cglpProperCone a).polar.isClosed hb_int hc_not_polar
  let u : EuclideanSpace ℝ (Fin n) := (1 - θ) • b + θ • c
  obtain ⟨J, hFace_ne, v, hv_pos, hu_sum⟩ :=
    mem_frontier_polar_cglpProperCone_iff.mp hu_front
  let K : Finset (Fin (m + n)) := L \ J
  have hJK : ¬ coneFace a J ⊆ coneFace a K := by
    obtain ⟨xStar, hxJ, hx0⟩ :=
      exists_mem_ne_zero_of_zero_mem_of_ne_singleton (zero_mem_coneFace a J) hFace_ne
    rw [mem_coneFace_iff] at hxJ
    obtain ⟨j₀, hj₀_pos⟩ := exists_pos_coord_of_mem_cglpProperCone hxJ.1 hx0
    let k₀ : Fin (m + n) := Fin.natAdd m j₀
    have hk₀_inner : inner ℝ (constraintVec a k₀) xStar < 0 := by
      rw [inner_constraintVec_natAdd]; linarith
    have hk₀_not_J : k₀ ∉ J := fun hkJ ↦ by linarith [hxJ.2 k₀ hkJ]
    have hk₀_K : k₀ ∈ K :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem (Fin.natAdd m) (Finset.mem_univ j₀), hk₀_not_J⟩
    exact fun hsub ↦ by
      linarith [(mem_coneFace_iff.mp (hsub (mem_coneFace_iff.mpr hxJ))).2 k₀ hk₀_K]
  let w : Fin (m + n) → ℝ :=
    fun k ↦ (if k ∈ L then (1 : ℝ) else 0) - (if k ∈ J then v k else 0)
  have hwK : ∀ k ∈ K, 0 < w k := fun k hk ↦ by
    obtain ⟨hkL, hkJ⟩ := Finset.mem_sdiff.mp hk; simp [w, hkL, hkJ]
  have hwJ : ∀ k : Fin (m + n), k ∉ J → 0 ≤ w k := fun k hkJ ↦ by
    simp only [w, hkJ, ↓reduceIte, sub_zero]; split_ifs <;> norm_num
  have hw_sum : ∑ k : Fin (m + n), w k • constraintVec a k = b - u := by
    have hL : ∑ k : Fin (m + n), (if k ∈ L then (1 : ℝ) else 0) • constraintVec a k = b := by
      rw [sum_univ_ite_smul]; simp [b]
    have hJ : ∑ k : Fin (m + n), (if k ∈ J then v k else 0) • constraintVec a k = u := by
      rw [sum_univ_ite_smul]; exact hu_sum.symm
    calc
      ∑ k : Fin (m + n), w k • constraintVec a k
          = ∑ k : Fin (m + n),
              ((if k ∈ L then (1 : ℝ) else 0) • constraintVec a k -
                (if k ∈ J then v k else 0) • constraintVec a k) :=
            Finset.sum_congr rfl fun k _ ↦ sub_smul _ _ _
      _ = b - u := by rw [Finset.sum_sub_distrib, hL, hJ]
  have hbc_ne : b - c ≠ 0 := fun h0 ↦
    hc_not_polar ((sub_eq_zero.mp h0) ▸ interior_subset hb_int)
  have hbu_eq : b - u = θ • (b - c) := by dsimp [u]; module
  have hcu_eq : c - u = -(((1 - θ) / θ) • (b - u)) := by
    rw [hbu_eq, smul_smul, div_mul_cancel₀ _ hθ_pos.ne']; dsimp [u]; module
  have hα_pos : 0 < (1 - θ) / θ := div_pos (sub_pos.mpr hθ_lt_one) hθ_pos
  have hbu_ne : b - u ≠ 0 := hbu_eq ▸ smul_ne_zero hθ_pos.ne' hbc_ne
  let ε : ℝ := ‖c - u‖
  have hε_eq : ε = ((1 - θ) / θ) * ‖b - u‖ := by
    dsimp [ε]; rw [hcu_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
  have hε_pos : 0 < ε := hε_eq ▸ mul_pos hα_pos (norm_pos_iff.mpr hbu_ne)
  have hc_repr : c = u - ε • normComb a w := by
    rw [normComb_def, hw_sum, normVec_def, hε_eq, smul_smul,
      mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hbu_ne), mul_one,
      sub_eq_add_neg, ← hcu_eq, add_sub_cancel]
  exact ⟨u, J, K, v, w, ε, hu_front, hv_pos, hu_sum, hJK, hε_pos, hwK, hwJ, hc_repr⟩

/-- Necessary and sufficient boundary-perturbation characterization of class-1 objective vectors. -/
theorem isClassOne_iff_exists_frontier_sub_normComb {c : EuclideanSpace ℝ (Fin n)} :
    IsClassOne a c ↔
      ∃ (u : EuclideanSpace ℝ (Fin n)) (J K : Finset (Fin (m + n)))
        (v w : Fin (m + n) → ℝ) (ε : ℝ),
        u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin n))) ∧
        (∀ j ∈ J, 0 < v j) ∧
        u = ∑ j ∈ J, v j • constraintVec a j ∧
        ¬ coneFace a J ⊆ coneFace a K ∧
        0 < ε ∧
        (∀ k ∈ K, 0 < w k) ∧
        (∀ k : Fin (m + n), k ∉ J → 0 ≤ w k) ∧
        c = u - ε • normComb a w := by
  refine ⟨prop_class1_converse, ?_⟩
  rintro ⟨u, J, K, v, w, ε, _, _, hu, hJK, hε, hwK, hwJ, rfl⟩
  exact isClassOne_sub_smul_normComb hu hJK hε hwK hwJ

/-! ### Efficient Special Cases for Generating Class-1 Vectors -/

/-- If the active face `coneFace a {kStar}` of a single constraint does not equal the entire cone
`cglpProperCone a`, then `-normComb a w` belongs to class-1 for every nonnegative weight vector `w`
with `0 < w kStar`. -/
theorem cor_class1_special_1 {kStar : Fin (m + n)}
    (hFace : coneFace a {kStar} ≠ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))))
    {w : Fin (m + n) → ℝ} (hw : ∀ i : Fin (m + n), 0 ≤ w i) (hwk : 0 < w kStar) :
    IsClassOne a (-normComb a w) := by
  have hJK : ¬ coneFace a ∅ ⊆ coneFace a {kStar} := fun hsub ↦ by
    rw [coneFace_empty] at hsub
    exact hFace (Set.Subset.antisymm (coneFace_subset_cglpProperCone a {kStar}) hsub)
  have h1 := isClassOne_sub_smul_normComb (a := a) (J := ∅) (K := {kStar}) (v := 0) (u := 0)
    (ε := 1) (w := w) (by simp) hJK zero_lt_one (by simpa using hwk) (fun k _ ↦ hw k)
  simpa using h1

/-- If `coneFace a {kStar}` is strictly smaller than `cglpProperCone a`, then the negated unit
constraint vector `-normVec (constraintVec a kStar)` belongs to class-1. -/
theorem isClassOne_neg_normVec_constraintVec {kStar : Fin (m + n)}
    (hFace : coneFace a {kStar} ≠ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n)))) :
    IsClassOne a (-normVec (constraintVec a kStar)) := by
  classical
  let w : Fin (m + n) → ℝ := fun i ↦ if i = kStar then 1 else 0
  have hw : ∀ i : Fin (m + n), 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> norm_num
  have hcomb : normComb a w = normVec (constraintVec a kStar) := by
    rw [normComb_def]; congr 1; simp [w]
  exact hcomb ▸ cor_class1_special_1 hFace hw (by simp [w])

/-- When `cglpProperCone a` is full-dimensional (`IsSolid`) and every row `a i` is nonzero, the
vector `-normComb a w` belongs to class-1 for every nonzero nonnegative weight vector `w`. -/
theorem cor_class1_special_2 (hSolid : (cglpProperCone a).IsSolid) (ha : ∀ i : Fin m, a i ≠ 0)
    {w : Fin (m + n) → ℝ} (hw : ∀ i : Fin (m + n), 0 ≤ w i) (hw_ne : w ≠ 0) :
    IsClassOne a (-normComb a w) := by
  obtain ⟨kStar, hwk_ne⟩ := Function.ne_iff.mp hw_ne
  have hwk_pos : 0 < w kStar := lt_of_le_of_ne (hw kStar) hwk_ne.symm
  have ha_ne : constraintVec a kStar ≠ 0 := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) kStar
    · rw [constraintVec_castAdd]; exact ha i
    · rw [constraintVec_natAdd, neg_ne_zero]
      intro h0
      have h1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j
      simp [h0] at h1
  have hFace : coneFace a {kStar} ≠ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) := by
    intro heq
    obtain ⟨x₀, hx₀⟩ := ProperCone.isSolid_iff.mp hSolid
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    let t : ℝ := δ / (2 * ‖constraintVec a kStar‖)
    have ht_pos : 0 < t := div_pos hδ (mul_pos zero_lt_two (norm_pos_iff.mpr ha_ne))
    let x₁ : EuclideanSpace ℝ (Fin n) := x₀ + t • constraintVec a kStar
    have hx₁_mem : x₁ ∈ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      have hmul : t * ‖constraintVec a kStar‖ = δ / 2 := by
        dsimp [t]; field_simp [norm_ne_zero_iff.mpr ha_ne]
      exact hmul ▸ half_lt_self hδ
    have h0 := (mem_coneFace_iff.mp (heq.symm ▸ interior_subset hx₀)).2 kStar
      (Finset.mem_singleton_self kStar)
    have h1 := (mem_coneFace_iff.mp (heq.symm ▸ hx₁_mem)).2 kStar
      (Finset.mem_singleton_self kStar)
    dsimp [x₁] at h1
    rw [inner_add_right, h0, zero_add, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    linarith [mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr ha_ne))]
  exact cor_class1_special_1 hFace hw hwk_pos

/-- Whenever `cglpProperCone a` contains a nonzero vector, `-normComb a w` belongs to class-1 for
every nonnegative weight vector `w` whose last `n` components are strictly positive. -/
theorem cor_class1_special_3 (hC : (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) ≠ {0})
    {w : Fin (m + n) → ℝ} (hw : ∀ i : Fin (m + n), 0 ≤ w i)
    (hwN : ∀ j : Fin n, 0 < w (Fin.natAdd m j)) :
    IsClassOne a (-normComb a w) := by
  classical
  let K : Finset (Fin (m + n)) := Finset.univ.image (Fin.natAdd m)
  have hJK : ¬ coneFace a ∅ ⊆ coneFace a K := by
    rw [coneFace_empty, coneFace_image_natAdd]
    exact fun hsub ↦
      hC (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (cglpProperCone a).zero_mem))
  have hwK : ∀ k ∈ K, 0 < w k := fun k hk ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; exact hwN j
  have h1 := isClassOne_sub_smul_normComb (a := a) (J := ∅) (K := K) (v := 0) (u := 0)
    (ε := 1) (w := w) (by simp) hJK zero_lt_one hwK (fun k _ ↦ hw k)
  simpa using h1

private lemma isClassOne_constraintVec_sub_of_coord_filter {jStar : Fin (m + n)}
    (hFace : coneFace a {jStar} ≠ {0}) {P : Fin n → Prop}
    (hex : ∀ xBar ∈ coneFace a {jStar}, xBar ≠ 0 → ∃ iStar : Fin n, 0 < xBar.ofLp iStar ∧ P iStar)
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∀ k : Fin (m + n), k ≠ jStar → 0 ≤ w k)
    (hwN : ∀ i : Fin n, P i → 0 < w (Fin.natAdd m i)) :
    IsClassOne a (constraintVec a jStar - ε • normComb a w) := by
  classical
  let K : Finset (Fin (m + n)) := (Finset.univ.filter P).image (Fin.natAdd m)
  have hJK : ¬ coneFace a {jStar} ⊆ coneFace a K := by
    obtain ⟨xBar, hxJ, hx0⟩ :=
      exists_mem_ne_zero_of_zero_mem_of_ne_singleton (zero_mem_coneFace a {jStar}) hFace
    obtain ⟨iStar, hiStar_pos, hiStar_P⟩ := hex xBar hxJ hx0
    have hk_mem : Fin.natAdd m iStar ∈ K := Finset.mem_image_of_mem (Fin.natAdd m)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ iStar, hiStar_P⟩)
    intro hsub
    have hxK := (mem_coneFace_iff.mp (hsub hxJ)).2 (Fin.natAdd m iStar) hk_mem
    rw [inner_constraintVec_natAdd] at hxK; linarith
  have hwK : ∀ k ∈ K, 0 < w k := fun k hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact hwN i (Finset.mem_filter.mp hi).2
  exact isClassOne_sub_smul_normComb (J := {jStar}) (K := K) (v := fun _ ↦ 1)
    (by simp) hJK hε hwK (fun k hk ↦ hw k (Finset.notMem_singleton.mp hk))

/-- If the active face `coneFace a {jStar}` is nonzero, then
`constraintVec a jStar - ε • normComb a w` belongs to class-1 whenever `0 < ε`, `w` is nonnegative
away from `jStar`, and `w` is strictly positive on all `n` nonnegativity-bound indices. -/
theorem cor_class1_special_4_part1 {jStar : Fin (m + n)} (hFace : coneFace a {jStar} ≠ {0})
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∀ k : Fin (m + n), k ≠ jStar → 0 ≤ w k)
    (hwN : ∀ i : Fin n, 0 < w (Fin.natAdd m i)) :
    IsClassOne a (constraintVec a jStar - ε • normComb a w) := by
  refine isClassOne_constraintVec_sub_of_coord_filter (P := fun _ ↦ True) hFace ?_ hε hw
    (fun i _ ↦ hwN i)
  intro xBar hxJ hx0
  obtain ⟨iStar, hiStar⟩ := exists_pos_coord_of_mem_cglpProperCone (mem_coneFace_iff.mp hxJ).1 hx0
  exact ⟨iStar, hiStar, trivial⟩

/-- If the active face `coneFace a {jStar}` is nonzero, then
`constraintVec a jStar - ε • normComb a w` belongs to class-1 whenever `0 < ε`, `w` is nonnegative
away from `jStar`, and `w` is strictly positive on every nonnegativity-bound index `m + i` whose
`i`-th coordinate in `constraintVec a jStar` is nonnegative. -/
theorem cor_class1_special_4_part2 {jStar : Fin (m + n)} (hFace : coneFace a {jStar} ≠ {0})
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∀ k : Fin (m + n), k ≠ jStar → 0 ≤ w k)
    (hwN : ∀ i : Fin n, 0 ≤ (constraintVec a jStar).ofLp i → 0 < w (Fin.natAdd m i)) :
    IsClassOne a (constraintVec a jStar - ε • normComb a w) := by
  refine isClassOne_constraintVec_sub_of_coord_filter hFace ?_ hε hw hwN
  intro xBar hxJ hx0
  have hxJ' := mem_coneFace_iff.mp hxJ
  have hj_zero := hxJ'.2 jStar (Finset.mem_singleton_self jStar)
  have hx_nonneg := (mem_cglpProperCone_iff_split.mp hxJ'.1).2
  obtain ⟨i₀, hi₀_pos⟩ := exists_pos_coord_of_mem_cglpProperCone hxJ'.1 hx0
  by_contra! hall
  have hneg_sum : ∑ i : Fin n, xBar.ofLp i * (constraintVec a jStar).ofLp i < 0 := by
    refine sum_neg_of_nonpos_of_neg (fun i _ ↦ ?_) (Finset.mem_univ i₀)
      (mul_neg_of_pos_of_neg hi₀_pos (hall i₀ hi₀_pos))
    rcases eq_or_lt_of_le (hx_nonneg i) with hi_zero | hi_pos
    · simp [← hi_zero]
    · exact (mul_neg_of_pos_of_neg hi_pos (hall i hi_pos)).le
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hj_zero; linarith

/-- If the active face `coneFace a {jStar}` is nonzero, then
`constraintVec a jStar - ε • normComb a w` belongs to class-1 whenever `0 < ε`, `w` is nonnegative
away from `jStar`, and `w` is strictly positive on every nonnegativity-bound index `m + i` whose
`i`-th coordinate in `constraintVec a jStar` is nonpositive. -/
theorem cor_class1_special_4_part3 {jStar : Fin (m + n)} (hFace : coneFace a {jStar} ≠ {0})
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∀ k : Fin (m + n), k ≠ jStar → 0 ≤ w k)
    (hwN : ∀ i : Fin n, (constraintVec a jStar).ofLp i ≤ 0 → 0 < w (Fin.natAdd m i)) :
    IsClassOne a (constraintVec a jStar - ε • normComb a w) := by
  refine isClassOne_constraintVec_sub_of_coord_filter hFace ?_ hε hw hwN
  intro xBar hxJ hx0
  have hxJ' := mem_coneFace_iff.mp hxJ
  have hj_zero := hxJ'.2 jStar (Finset.mem_singleton_self jStar)
  have hx_nonneg := (mem_cglpProperCone_iff_split.mp hxJ'.1).2
  obtain ⟨i₀, hi₀_pos⟩ := exists_pos_coord_of_mem_cglpProperCone hxJ'.1 hx0
  by_contra! hall
  have hpos_sum : 0 < ∑ i : Fin n, xBar.ofLp i * (constraintVec a jStar).ofLp i := by
    refine Finset.sum_pos' (fun i _ ↦ ?_)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos (hall i₀ hi₀_pos)⟩
    rcases eq_or_lt_of_le (hx_nonneg i) with hi_zero | hi_pos
    · simp [← hi_zero]
    · exact (mul_pos hi_pos (hall i hi_pos)).le
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hj_zero; linarith

/-- Combined three-case criterion generating class-1 perturbations
`constraintVec a jStar - ε • normComb a w` around a constraint vector whose active face
`coneFace a {jStar}` is nonzero. -/
theorem cor_class1_special_4 {jStar : Fin (m + n)} (hFace : coneFace a {jStar} ≠ {0})
    {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∀ k : Fin (m + n), k ≠ jStar → 0 ≤ w k)
    (hcond :
      (∀ i : Fin n, 0 < w (Fin.natAdd m i)) ∨
      (∀ i : Fin n, 0 ≤ (constraintVec a jStar).ofLp i → 0 < w (Fin.natAdd m i)) ∨
      (∀ i : Fin n, (constraintVec a jStar).ofLp i ≤ 0 → 0 < w (Fin.natAdd m i))) :
    IsClassOne a (constraintVec a jStar - ε • normComb a w) := by
  rcases hcond with h1 | h2 | h3
  · exact cor_class1_special_4_part1 hFace hε hw h1
  · exact cor_class1_special_4_part2 hFace hε hw h2
  · exact cor_class1_special_4_part3 hFace hε hw h3

/-- In ambient dimension `n ≥ 2`, if `cglpProperCone a` is full-dimensional (`IsSolid`), every
non-redundant constraint `jStar` defines a nonzero active face `coneFace a {jStar} ≠ {0}`. -/
theorem coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant
    (hn : 2 ≤ n) (hSolid : (cglpProperCone a).IsSolid) {jStar : Fin (m + n)}
    (hnr : IsNonRedundant a jStar) :
    coneFace a {jStar} ≠ {0} := by
  obtain ⟨x₀, hx₀_int⟩ := ProperCone.isSolid_iff.mp hSolid
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨y, hy_le, hy_pos⟩ := isNonRedundant_iff_exists.mp hnr
  let β : ℝ := inner ℝ (constraintVec a jStar) y
  have hβ_pos : 0 < β := hy_pos
  let projFace : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ β • x - inner ℝ (constraintVec a jStar) x • y
  have hmem_face : ∀ x ∈ cglpProperCone a, projFace x ∈ coneFace a {jStar} := by
    intro x hx
    have hx_le := mem_cglpProperCone_iff.mp hx
    rw [mem_coneFace_iff, mem_cglpProperCone_iff]
    have hj_zero : inner ℝ (constraintVec a jStar) (projFace x) = 0 := by
      dsimp [projFace, β]; rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring
    refine ⟨fun i ↦ ?_, fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hj_zero⟩
    by_cases hi : i = jStar
    · subst hi; exact hj_zero.le
    · dsimp [projFace]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (hx_le i),
        mul_nonneg_of_nonpos_of_nonpos (hx_le jStar) (hy_le i hi)]
  intro hFace_zero
  have hproj_zero : ∀ x ∈ cglpProperCone a, projFace x = 0 := fun x hx ↦
    Set.mem_singleton_iff.mp (hFace_zero ▸ hmem_face x hx)
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
  have hcoord : ∀ k l : Fin n, β * (if k = l then (1 : ℝ) else 0) =
      inner ℝ (constraintVec a jStar) (EuclideanSpace.single l (1 : ℝ)) * y.ofLp k := by
    intro k l
    let el : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single l (1 : ℝ)
    have hball_l : x₀ + r • el ∈ cglpProperCone a := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr_pos, horth.1 l, mul_one]
      exact half_lt_self hδ
    have h0 : projFace x₀ = 0 := hproj_zero x₀ (interior_subset hx₀_int)
    have hl : projFace (x₀ + r • el) = 0 := hproj_zero (x₀ + r • el) hball_l
    have hlin : projFace (x₀ + r • el) = projFace x₀ + r • projFace el := by
      dsimp [projFace]; rw [inner_add_right, inner_smul_right]; module
    rw [hlin, h0, zero_add] at hl
    have hel : β • el = inner ℝ (constraintVec a jStar) el • y :=
      sub_eq_zero.mp ((smul_eq_zero.mp hl).resolve_left hr_pos.ne')
    have h := congr_arg (inner ℝ (EuclideanSpace.single k (1 : ℝ))) hel
    rwa [inner_smul_right, orthonormal_iff_ite.mp horth k l, inner_smul_right,
      EuclideanSpace.inner_single_left, map_one, one_mul] at h
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  have hk10 : k₁ ≠ k₀ := fun h ↦ by have hval := congr_arg Fin.val h; simp [k₀, k₁] at hval
  have hc0_eq : β = inner ℝ (constraintVec a jStar) (EuclideanSpace.single k₀ 1) * y.ofLp k₀ := by
    simpa using hcoord k₀ k₀
  have hc0_ne : inner ℝ (constraintVec a jStar) (EuclideanSpace.single k₀ 1) ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_mul] at hc0_eq; linarith
  have hy1_zero : y.ofLp k₁ = 0 := by
    have h0 : (0 : ℝ) = inner ℝ (constraintVec a jStar) (EuclideanSpace.single k₀ 1) * y.ofLp k₁ :=
      by simpa [hk10] using hcoord k₁ k₀
    exact (mul_eq_zero.mp h0.symm).resolve_left hc0_ne
  have hc1_eq : β = inner ℝ (constraintVec a jStar) (EuclideanSpace.single k₁ 1) * y.ofLp k₁ := by
    simpa using hcoord k₁ k₁
  rw [hy1_zero, mul_zero] at hc1_eq; linarith

/-- In ambient dimension `n ≥ 2`, if `cglpProperCone a` is full-dimensional (`IsSolid`) and `jStar`
is a non-redundant constraint, then `constraintVec a jStar - ε • normComb a w` belongs to class-1
for every `ε > 0` and weight vector `w` satisfying nonnegativity away from `jStar` together with
any of the three coordinate-sign positivity conditions. -/
theorem cor_class1_special_4_of_isSolid
    (hn : 2 ≤ n) (hSolid : (cglpProperCone a).IsSolid) {jStar : Fin (m + n)}
    (hnr : IsNonRedundant a jStar) {ε : ℝ} (hε : 0 < ε) {w : Fin (m + n) → ℝ}
    (hw : ∀ k : Fin (m + n), k ≠ jStar → 0 ≤ w k)
    (hcond :
      (∀ i : Fin n, 0 < w (Fin.natAdd m i)) ∨
      (∀ i : Fin n, 0 ≤ (constraintVec a jStar).ofLp i → 0 < w (Fin.natAdd m i)) ∨
      (∀ i : Fin n, (constraintVec a jStar).ofLp i ≤ 0 → 0 < w (Fin.natAdd m i))) :
    IsClassOne a (constraintVec a jStar - ε • normComb a w) :=
  cor_class1_special_4 (coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant hn hSolid hnr)
    hε hw hcond

end ClassOneTheory

end Papers.arxiv_2310_19920
