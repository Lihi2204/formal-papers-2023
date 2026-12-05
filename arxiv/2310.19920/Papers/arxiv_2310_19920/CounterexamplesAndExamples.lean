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

public import Papers.arxiv_2310_19920.ClassOneGeneration
public import Papers.arxiv_2310_19920.ConsistencyCuts
public import Papers.arxiv_2310_19920.ProjectionClassification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statement-Discrepancy Counterexamples and Non-Degenerate Examples

Machine-checked boundary-condition counterexamples and concrete non-degenerate examples across all
three mathematical sections of Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of
Cut-Generating Linear Programs via Machine Learning* (`arXiv:2310.19920v1`, INFORMS Journal on
Computing, 2023), proved under standard Lean axioms.

## Main declarations

- **Boundary-condition counterexamples**:
  `errata_prop3_zero_cone_counterexample`, `errata_prop3_step_length_zero_comb_counterexample`,
  `errata_cor3_zero_row_counterexample`, `errata_cor5_degenerate_face_counterexample`.
- **Non-degenerate examples across polyhedral projection, cone classification, and RLT cuts**:
  `example_section1_projection_separation`, `planarConeRows`,
  `isSolid_cglpProperCone_planarConeRows`, `isNonRedundant_planarConeRows_zero`,
  `example_section2_solid_cone_classification`, `inconsistentZeroOneMat`, `inconsistentZeroOneRhs`,
  `hasUnitBounds_inconsistentZeroOneMat`, `not_hasPartialLPConsistency_inconsistentZeroOneMat`,
  `consistencyCglpVal_inconsistentZeroOneMat_one`, `example_section3_consistency_cut_recovery`.

## Source correspondence

- `CGLP.tex` lines 240--256: `example_section1_projection_separation`.
- `CGLP.tex` lines 392--430:
  `errata_prop3_zero_cone_counterexample`, `errata_prop3_step_length_zero_comb_counterexample`,
  `example_section2_solid_cone_classification`.
- `CGLP.tex` lines 524--583:
  `errata_cor3_zero_row_counterexample`, `errata_cor5_degenerate_face_counterexample`,
  `example_section2_solid_cone_classification`.
- `CGLP.tex` lines 604--745: `inconsistentZeroOneMat`,
  `inconsistentZeroOneRhs`, `hasUnitBounds_inconsistentZeroOneMat`,
  `not_hasPartialLPConsistency_inconsistentZeroOneMat`,
  `consistencyCglpVal_inconsistentZeroOneMat_one`, `example_section3_consistency_cut_recovery`.

## Formalization Notes

- `errata_prop3_zero_cone_counterexample` and `errata_prop3_step_length_zero_comb_counterexample`
  witness the cone non-triviality condition `C ≠ {0}` in `\label{prop:class-0 vicinity}`
  (`CGLP.tex:392-403`) and the nonzero combination condition `∑ᵢ wᵢ aⁱ ≠ 0` in the step-length
  equality (`CGLP.tex:407`).
- `errata_cor3_zero_row_counterexample` witnesses the nonzero constraint-row condition
  `∀ i, a i ≠ 0` in `\label{cor:class1_special_2}` (`CGLP.tex:524-527`).
- `errata_cor5_degenerate_face_counterexample` witnesses the nonzero active-face condition
  `coneFace a {jStar} ≠ {0}` in `\label{cor:class1_special_4}` (`CGLP.tex:553-561`).
-/

public section

namespace Papers.arxiv_2310_19920

open Matrix Optimization

/-! ### Private Helpers for Planar Cones and Coordinate Arithmetic -/

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring

private lemma ext_fin2_zero {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = 0) (h1 : x.ofLp 1 = 0) : x = 0 :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private lemma forall_fin_one_two {P : Fin (1 + 2) → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin (1 + 2), P i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

private lemma constraintVec_one_two_zero (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    constraintVec a (0 : Fin (1 + 2)) = a 0 := by
  rw [show (0 : Fin (1 + 2)) = Fin.castAdd 2 (0 : Fin 1) by decide, constraintVec_castAdd]

private lemma constraintVec_one_two_one (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    constraintVec a (1 : Fin (1 + 2)) = -EuclideanSpace.single 0 (1 : ℝ) := by
  rw [show (1 : Fin (1 + 2)) = Fin.natAdd 1 (0 : Fin 2) by decide, constraintVec_natAdd]

private lemma constraintVec_one_two_two (a : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    constraintVec a (2 : Fin (1 + 2)) = -EuclideanSpace.single 1 (1 : ℝ) := by
  rw [show (2 : Fin (1 + 2)) = Fin.natAdd 1 (1 : Fin 2) by decide, constraintVec_natAdd]

private lemma mem_interior_cglpProperCone_of_strict {m n : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i : Fin m, a i = 0 ∨ inner ℝ (a i) x₀ < 0)
    (hx₀ : ∀ j : Fin n, 0 < x₀.ofLp j) :
    x₀ ∈ interior (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (⋂ i : Fin m, {x | a i = 0 ∨ inner ℝ (a i) x < 0}) ∩ (⋂ j : Fin n, {x | 0 < x.ofLp j})
  have hU_open : IsOpen U := by
    refine (isOpen_iInter_of_finite fun i ↦ ?_).inter (isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j))
    by_cases h0 : a i = 0
    · convert isOpen_univ using 1; ext x; simp [h0]
    · rw [show {x : EuclideanSpace ℝ (Fin n) | a i = 0 ∨ inner ℝ (a i) x < 0} =
          {x | inner ℝ (a i) x < (0 : ℝ)} by ext x; simp [h0]]
      exact isOpen_lt (by fun_prop) continuous_const
  have hU_sub : U ⊆ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx
    exact mem_cglpProperCone_iff_split.mpr
      ⟨fun i ↦ (hx.1 i).elim (fun h0 ↦ by simp [h0]) le_of_lt, fun j ↦ (hx.2 j).le⟩
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
  simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; exact ⟨ha, hx₀⟩

private lemma set_ne_singleton_zero_of_mem {E : Type*} [Zero E] {S : Set E} {x : E}
    (hx : x ∈ S) (hne : x ≠ 0) : S ≠ {0} := fun heq ↦
  hne (Set.mem_singleton_iff.mp (heq ▸ hx))

/-! ### Part 1: Compiling Statement-Discrepancy Counterexamples -/

/-- When `m = 1, n = 2` and `a 0 = (1, 1)`, the polyhedral cone `cglpProperCone a` reduces to
`{0}`, so its polar cone is all of `ℝ²` with empty topological frontier; consequently `0` belongs
to class-0 even though no boundary-perturbation representation `0 = u + ε • normComb a w` with
`u ∈ frontier (cglpProperCone a).polar` exists. -/
theorem errata_prop3_zero_cone_counterexample :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) = {0} ∧
    IsClassZero a 0 ∧
    frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
    ¬ ∃ u ∈ frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ ε > (0 : ℝ), ∃ w : Fin (1 + 2) → ℝ,
          (∀ i, 0 ≤ w i) ∧ (0 : EuclideanSpace ℝ (Fin 2)) = u + ε • normComb a w := by
  intro a
  have hC0 : (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (cglpProperCone a).zero_mem⟩
    obtain ⟨ha_le, hx_nonneg⟩ := mem_cglpProperCone_iff_split.mp hx
    have h0 := ha_le 0; rw [inner_fin2_eq] at h0
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0
    exact ext_fin2_zero (by linarith [hx_nonneg 0, hx_nonneg 1])
      (by linarith [hx_nonneg 0, hx_nonneg 1])
  have hpol : ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin 2))) = Set.univ := by
    ext y; simp only [SetLike.mem_coe, ProperCone.mem_polar_iff, Set.mem_univ, iff_true]
    intro x hx
    have hx' : x ∈ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) := hx
    rw [hC0, Set.mem_singleton_iff] at hx'; simp [hx']
  have hfr : frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    rw [hpol, frontier_univ]
  refine ⟨hC0, prop_polar.mpr (cglpProperCone a).polar.zero_mem, hfr, ?_⟩
  rw [hfr]; rintro ⟨_, ⟨⟩, _⟩

/-- On `m = 1, n = 2` with `a 0 = (1, -2)`, the cone `cglpProperCone a` is nontrivial and the
origin lies on `frontier (cglpProperCone a).polar`, yet choosing `ε = 1 > 0` and `w = 0 ≥ 0` gives
`normComb a 0 = 0` so that the Euclidean step distance `‖(0 + 1 • normComb a 0) - 0‖` equals `0`
rather than `1`. -/
theorem errata_prop3_step_length_zero_comb_counterexample :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -2]
    (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) ≠ {0} ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      frontier ((cglpProperCone a).polar : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ‖((0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • normComb a 0) - 0‖ = 0 ∧
    ‖((0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • normComb a 0) - 0‖ ≠ (1 : ℝ) := by
  intro a
  have hx_mem : WithLp.toLp 2 ![0, 1] ∈ (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, mem_cglpProperCone_iff_split]
    refine ⟨fun i ↦ ?_, Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
    fin_cases i; rw [inner_fin2_eq]; norm_num [a]
  have hx_ne : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h; norm_num at h1
  have hC_ne := set_ne_singleton_zero_of_mem hx_mem hx_ne
  exact ⟨hC_ne, (zero_mem_frontier_polar_iff a).mpr hC_ne, by simp, by simp⟩

/-- When `m = 1, n = 2`, `a 0 = 0`, and `w = (1, 0, 0)`, the primal cone `cglpProperCone a` is the
full-dimensional nonnegative quadrant `ℝ₊²`, and `w` is nonnegative and nonzero, yet the active set
`coneFace a {0}` equals `cglpProperCone a` and `-normComb a w = 0` belongs to class-0 rather than
class-1. -/
theorem errata_cor3_zero_row_counterexample :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let w : Fin (1 + 2) → ℝ := ![1, 0, 0]
    WithLp.toLp 2 ![1, 1] ∈ interior (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (cglpProperCone a).IsSolid ∧
    ((∀ i : Fin (1 + 2), 0 ≤ w i) ∧ w ≠ 0) ∧
    coneFace a {0} = (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsClassZero a (-normComb a w) ∧
    ¬ IsClassOne a (-normComb a w) := by
  intro a w
  have hint :
      WithLp.toLp 2 ![1, 1] ∈ interior (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_interior_cglpProperCone_of_strict (fun _ ↦ Or.inl rfl)
      (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hSolid : (cglpProperCone a).IsSolid :=
    ProperCone.isSolid_iff.mpr ⟨WithLp.toLp 2 ![1, 1], hint⟩
  have hw_nonneg : ∀ i : Fin (1 + 2), 0 ≤ w i :=
    forall_fin_one_two (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
  have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; norm_num [w] at h0
  have hFace : coneFace a {0} = (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [mem_coneFace_iff, Finset.mem_singleton, forall_eq, SetLike.mem_coe,
      and_iff_left_iff_imp]
    intro _; rw [constraintVec_one_two_zero]; simp [a]
  have hcomb : normComb a w = 0 := by
    rw [normComb_def]
    have hsum : (∑ i : Fin (1 + 2), w i • constraintVec a i) = 0 := by
      change (∑ i : Fin 3, w i • constraintVec a i) = 0
      rw [Fin.sum_univ_three, constraintVec_one_two_zero]; simp [a, w]
    rw [hsum, normVec_zero]
  have hcz : IsClassZero a (-normComb a w) := by
    rw [hcomb, neg_zero, prop_polar]; exact (cglpProperCone a).polar.zero_mem
  exact ⟨hint, hSolid, ⟨hw_nonneg, hw_ne⟩, hFace, hcz, isClassZero_iff_not_isClassOne.mp hcz⟩

/-- On `m = 1, n = 2` with `a 0 = (1, 0)`, the cone `cglpProperCone a = {0} × [0, ∞)` is nontrivial
and all three nonzero constraints `(1, 0)`, `(-1, 0)`, and `(0, -1)` are non-redundant, yet for
`jStar = 2` (`constraintVec a jStar = (0, -1)`), the active face `coneFace a {jStar}` reduces to
`{0}`, and for `ε = 1 / 2` and `w = (0, 1, 1)` (whose last two entries are strictly positive),
`constraintVec a jStar - ε • normComb a w` belongs to class-0 rather than class-1. -/
theorem errata_cor5_degenerate_face_counterexample :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let jStar : Fin (1 + 2) := ⟨2, by decide⟩
    let ε : ℝ := 1 / 2
    let w : Fin (1 + 2) → ℝ := ![0, 1, 1]
    (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) ≠ {0} ∧
    (∀ i : Fin (1 + 2), constraintVec a i ≠ 0 ∧ IsNonRedundant a i) ∧
    coneFace a {jStar} = {0} ∧
    ((∀ k : Fin (1 + 2), k ≠ jStar → 0 ≤ w k) ∧ ∀ i : Fin 2, 0 < w (Fin.natAdd 1 i)) ∧
    IsClassZero a (constraintVec a jStar - ε • normComb a w) ∧
    ¬ IsClassOne a (constraintVec a jStar - ε • normComb a w) := by
  intro a jStar ε w
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ cglpProperCone a ↔ x.ofLp 0 = 0 ∧ 0 ≤ x.ofLp 1 := by
    intro x; rw [mem_cglpProperCone_iff_split]
    refine ⟨fun ⟨ha_le, hx⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ⟨fun i ↦ ?_,
      Fin.forall_fin_two.mpr ⟨by linarith, hx1⟩⟩⟩
    · have h0 := ha_le 0; rw [inner_fin2_eq] at h0
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0
      exact ⟨le_antisymm h0 (hx 0), hx 1⟩
    · fin_cases i; rw [inner_fin2_eq]; simp [a, hx0]
  have hC_ne : (cglpProperCone a : Set (EuclideanSpace ℝ (Fin 2))) ≠ {0} := by
    refine set_ne_singleton_zero_of_mem (x := WithLp.toLp 2 ![0, 1]) ?_ fun h ↦ ?_
    · rw [SetLike.mem_coe, hmem_iff]; norm_num
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h; norm_num at h1
  have hnr : ∀ i : Fin (1 + 2), constraintVec a i ≠ 0 ∧ IsNonRedundant a i := by
    refine forall_fin_one_two
      ⟨fun h ↦ by
        have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
        rw [constraintVec_one_two_zero] at h0; norm_num [a] at h0,
        isNonRedundant_iff_exists.mpr ⟨WithLp.toLp 2 ![1, 0], forall_fin_one_two
          (fun hk ↦ absurd rfl hk)
          (fun _ ↦ by rw [constraintVec_one_two_one, inner_fin2_eq]; norm_num)
          (fun _ ↦ by rw [constraintVec_one_two_two, inner_fin2_eq]; norm_num),
          by rw [constraintVec_one_two_zero, inner_fin2_eq]; norm_num [a]⟩⟩
      ⟨fun h ↦ by
        have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
        rw [constraintVec_one_two_one] at h0; norm_num at h0,
        isNonRedundant_iff_exists.mpr ⟨WithLp.toLp 2 ![-1, 0], forall_fin_one_two
          (fun _ ↦ by rw [constraintVec_one_two_zero, inner_fin2_eq]; norm_num [a])
          (fun hk ↦ absurd rfl hk)
          (fun _ ↦ by rw [constraintVec_one_two_two, inner_fin2_eq]; norm_num),
          by rw [constraintVec_one_two_one, inner_fin2_eq]; norm_num⟩⟩
      ⟨fun h ↦ by
        have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
        rw [constraintVec_one_two_two] at h1; norm_num at h1,
        isNonRedundant_iff_exists.mpr ⟨WithLp.toLp 2 ![0, -1], forall_fin_one_two
          (fun _ ↦ by rw [constraintVec_one_two_zero, inner_fin2_eq]; norm_num [a])
          (fun _ ↦ by rw [constraintVec_one_two_one, inner_fin2_eq]; norm_num)
          (fun hk ↦ absurd rfl hk),
          by rw [constraintVec_one_two_two, inner_fin2_eq]; norm_num⟩⟩
  have hjStar_eq : jStar = (2 : Fin (1 + 2)) := rfl
  have hFace : coneFace a {jStar} = {0} := by
    ext x; simp only [mem_coneFace_iff, Finset.mem_singleton, forall_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxC, hj⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨(cglpProperCone a).zero_mem, inner_zero_right _⟩⟩
    obtain ⟨hx0, _⟩ := (hmem_iff x).mp hxC
    rw [hjStar_eq, constraintVec_one_two_two, inner_fin2_eq] at hj; norm_num at hj
    exact ext_fin2_zero hx0 hj
  have hw_cond :
      (∀ k : Fin (1 + 2), k ≠ jStar → 0 ≤ w k) ∧ ∀ i : Fin 2, 0 < w (Fin.natAdd 1 i) :=
    ⟨forall_fin_one_two (fun _ ↦ by norm_num [w]) (fun _ ↦ by norm_num [w])
      (fun _ ↦ by norm_num [w]),
      Fin.forall_fin_two.mpr
        ⟨by rw [show Fin.natAdd 1 (0 : Fin 2) = (1 : Fin (1 + 2)) by decide]; norm_num [w],
          by rw [show Fin.natAdd 1 (1 : Fin 2) = (2 : Fin (1 + 2)) by decide]; norm_num [w]⟩⟩
  have hcz : IsClassZero a (constraintVec a jStar - ε • normComb a w) := by
    rw [prop_polar, ProperCone.mem_polar_iff]; intro x hx
    obtain ⟨hx0, hx1⟩ := (hmem_iff x).mp hx
    let s : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin (1 + 2), w i • constraintVec a i
    have hs_eq : s = constraintVec a 1 + constraintVec a 2 := by
      change (∑ i : Fin 3, w i • constraintVec a i) = _; rw [Fin.sum_univ_three]; simp [w]
    have hs0 : s.ofLp 0 = -1 := by
      rw [hs_eq, constraintVec_one_two_one, constraintVec_one_two_two]; norm_num
    have hs1 : s.ofLp 1 = -1 := by
      rw [hs_eq, constraintVec_one_two_one, constraintVec_one_two_two]; norm_num
    have hinv_le : ‖s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
      have hle := PiLp.norm_apply_le s 0
      rwa [hs0, Real.norm_eq_abs, abs_neg, abs_one] at hle
    have hc1 : (constraintVec a jStar - ε • normComb a w).ofLp 1 = -1 + (1 / 2) * ‖s‖⁻¹ := by
      rw [normComb_def, normVec_def, hjStar_eq, constraintVec_one_two_two]
      change (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ) - (1 / 2 : ℝ) • (‖s‖⁻¹ • s)).ofLp 1 =
        -1 + (1 / 2) * ‖s‖⁻¹
      simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, hs1]; ring
    rw [inner_fin2_eq, hx0, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hx1 (by linarith)
  exact ⟨hC_ne, hnr, hFace, hw_cond, hcz, isClassZero_iff_not_isClassOne.mp hcz⟩

/-! ### Part 2: Non-Degenerate Examples Across Polyhedral Projection, Cones, and RLT Cuts -/

/-- Non-degenerate polyhedral projection and CGLP separation example for
`S = {(α, β) ∈ ℝ × ℝ | α + β ≤ 2 ∧ -α + β ≤ 0}`: `S` is nonempty, `β = 0` has CGLP optimal value `0`
and lies in `proj_β(S)`, while `β = 2` admits the CGLP optimal ray `(1, 1)` with CGLP value `⊤` and
is separated from `proj_β(S)`. -/
theorem example_section1_projection_separation :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let γ : Fin 2 → ℝ := ![2, 0]
    (liftedPolyhedron A B γ).Nonempty ∧
    cglpMaxVal A B γ ![0] = 0 ∧
    (![0] : Fin 1 → ℝ) ∈ projBeta (liftedPolyhedron A B γ) ∧
    IsOptimalRay (projectionCone A) (B *ᵥ ![2] - γ) ![1, 1] ∧
    cglpMaxVal A B γ ![2] = ⊤ ∧
    (![2] : Fin 1 → ℝ) ∉ projBeta (liftedPolyhedron A B γ) ∧
    WithLp.toLp 2 ![1, 1] ∈ cglpProperCone (projectionSplitRows A) := by
  intro A B γ
  have hne : (liftedPolyhedron A B γ).Nonempty :=
    ⟨(![1], ![1]), mem_liftedPolyhedron_iff.mpr
      (Fin.forall_fin_two.mpr ⟨by norm_num [A, B, γ, mulVec, dotProduct],
        by norm_num [A, B, γ, mulVec, dotProduct]⟩)⟩
  have hval0 : cglpMaxVal A B γ ![0] = 0 := by
    refine le_antisymm (cglpMaxVal_le_iff.mpr fun x hx ↦ EReal.coe_nonpos.mpr ?_)
      (zero_le_cglpMaxVal A B γ ![0])
    obtain ⟨hx_nonneg, hAx⟩ := mem_projectionCone_iff.mp hx
    have hx0 : 0 ≤ x 0 := hx_nonneg 0
    have hAx0 := congr_fun hAx 0
    simp only [A, mulVec, dotProduct, transpose_apply, of_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero, one_mul, neg_mul, Pi.zero_apply] at hAx0
    simp only [B, γ, mulVec, dotProduct, of_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Pi.sub_apply]
    linarith
  have hcone11 : (![1, 1] : Fin 2 → ℝ) ∈ projectionCone A := by
    rw [mem_projectionCone_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, funext fun j ↦ ?_⟩
    fin_cases j; norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hray : IsOptimalRay (projectionCone A) (B *ᵥ ![2] - γ) ![1, 1] :=
    isOptimalRay_iff.mpr ⟨hcone11, by norm_num [B, γ, mulVec, dotProduct, Fin.sum_univ_two]⟩
  exact ⟨hne, hval0, ((prop_projection A B γ).2.1 ![0]).mp hval0, hray,
    cglpMaxVal_eq_top_iff_exists_isOptimalRay.mpr ⟨![1, 1], hray⟩,
    (((prop_projection A B γ).2.2 ![2]).2 ![1, 1] hray).2.2,
    (projectionCone_equiv_cglpProperCone A ![1, 1]).mp hcone11⟩

/-- Single-row planar constraint family `a 0 = (1, -2)` defining the full-dimensional cone
`{x ∈ ℝ₊² | x₀ - 2 x₁ ≤ 0}`. -/
noncomputable def planarConeRows : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, -2]

lemma planarConeRows_def : planarConeRows = fun _ : Fin 1 ↦ WithLp.toLp 2 ![1, -2] := by rfl

@[simp]
lemma planarConeRows_apply (i : Fin 1) : planarConeRows i = WithLp.toLp 2 ![1, -2] := by rfl

/-- The planar cone `cglpProperCone planarConeRows` is full-dimensional (`IsSolid`), with interior
point `(1, 2)`. -/
theorem isSolid_cglpProperCone_planarConeRows :
    WithLp.toLp 2 ![1, 2] ∈
        interior (cglpProperCone planarConeRows : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (cglpProperCone planarConeRows).IsSolid := by
  have hint : WithLp.toLp 2 ![1, 2] ∈
      interior (cglpProperCone planarConeRows : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine mem_interior_cglpProperCone_of_strict (fun i ↦ Or.inr ?_)
      (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
    fin_cases i; rw [planarConeRows_apply, inner_fin2_eq]; norm_num
  exact ⟨hint, ProperCone.isSolid_iff.mpr ⟨WithLp.toLp 2 ![1, 2], hint⟩⟩

/-- Constraint `0` (`x₀ - 2 x₁ ≤ 0`) is non-redundant in `cglpProperCone planarConeRows`. -/
theorem isNonRedundant_planarConeRows_zero : IsNonRedundant planarConeRows 0 := by
  rw [isNonRedundant_iff_exists]
  refine ⟨WithLp.toLp 2 ![1, 0], forall_fin_one_two (fun hk ↦ absurd rfl hk)
    (fun _ ↦ by rw [constraintVec_one_two_one, inner_fin2_eq]; norm_num)
    (fun _ ↦ by rw [constraintVec_one_two_two, inner_fin2_eq]; norm_num),
    by rw [constraintVec_one_two_zero, planarConeRows_apply, inner_fin2_eq]; norm_num⟩

/-- Non-degenerate full-dimensional cone example in `ℝ²` simultaneously inhabiting the class-0 and
class-1 polar perturbation generators around `planarConeRows`. -/
theorem example_section2_solid_cone_classification :
    (cglpProperCone planarConeRows).IsSolid ∧
    (∀ i : Fin 1, planarConeRows i ≠ 0) ∧
    IsNonRedundant planarConeRows 0 ∧
    coneFace planarConeRows {0} ≠ {0} ∧
    IsClassZero planarConeRows
      (constraintVec planarConeRows 0 + (1 / 4 : ℝ) • normVec (WithLp.toLp 2 ![-1, -1])) ∧
    IsClassOne planarConeRows (-normComb planarConeRows ![1, 0, 0]) ∧
    IsClassOne planarConeRows
      (constraintVec planarConeRows 0 - (1 / 4 : ℝ) • normComb planarConeRows ![0, 1, 1]) := by
  have hSolid := isSolid_cglpProperCone_planarConeRows.2
  have hne : ∀ i : Fin 1, planarConeRows i ≠ 0 := fun i h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp at h0
  have hnr := isNonRedundant_planarConeRows_zero
  exact ⟨hSolid, hne, hnr,
    coneFace_singleton_ne_zero_of_isSolid_of_isNonRedundant (by decide) hSolid hnr,
    cor_class0 planarConeRows 0 (by norm_num) (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩),
    cor_class1_special_2 hSolid hne
      (forall_fin_one_two (by norm_num) (by norm_num) (by norm_num))
      (fun h ↦ by have h0 := congr_fun h 0; norm_num at h0),
    cor_class1_special_4_of_isSolid (by decide) hSolid hnr (by norm_num)
      (forall_fin_one_two (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))
      (Or.inl (Fin.forall_fin_two.mpr
        ⟨by rw [show Fin.natAdd 1 (0 : Fin 2) = (1 : Fin (1 + 2)) by decide]; norm_num,
          by rw [show Fin.natAdd 1 (1 : Fin 2) = (2 : Fin (1 + 2)) by decide]; norm_num⟩))⟩

/-- Six-row 0--1 linear-program constraint matrix in `ℝ²` encoding `2 α₀ + 2 α₁ ≤ 3`,
`2 α₀ - 2 α₁ ≤ 1`, and the explicit `[0, 1]` variable bounds on `α₀` and `α₁`. -/
def inconsistentZeroOneMat : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i ↦
    match i with
    | 0 => ![2, 2]
    | 1 => ![2, -2]
    | 2 => -Pi.single 0 1
    | 3 => -Pi.single 1 1
    | 4 => Pi.single 0 1
    | 5 => Pi.single 1 1

lemma inconsistentZeroOneMat_def :
    inconsistentZeroOneMat = Matrix.of fun i : Fin 6 ↦
      match i with
      | 0 => (![2, 2] : Fin 2 → ℝ)
      | 1 => ![2, -2]
      | 2 => -Pi.single 0 1
      | 3 => -Pi.single 1 1
      | 4 => Pi.single 0 1
      | 5 => Pi.single 1 1 := by rfl

/-- Right-hand side vector `(3, 1, 0, 0, 1, 1)` paired with `inconsistentZeroOneMat`. -/
def inconsistentZeroOneRhs : Fin 6 → ℝ := ![3, 1, 0, 0, 1, 1]

lemma inconsistentZeroOneRhs_def : inconsistentZeroOneRhs = (![3, 1, 0, 0, 1, 1] : Fin 6 → ℝ) := by
  rfl

/-- The linear system `(inconsistentZeroOneMat, inconsistentZeroOneRhs)` explicitly contains the
unit-interval bounds `-α_k ≤ 0` and `α_k ≤ 1` for both coordinates. -/
theorem hasUnitBounds_inconsistentZeroOneMat :
    HasUnitBounds inconsistentZeroOneMat inconsistentZeroOneRhs := by
  rw [hasUnitBounds_def]
  exact ⟨Fin.forall_fin_two.mpr ⟨⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩⟩,
    Fin.forall_fin_two.mpr ⟨⟨4, rfl, rfl⟩, ⟨5, rfl, rfl⟩⟩⟩

private lemma mem_zeroOneSolSet_inconsistentZeroOneMat :
    ![0, 0] ∈ zeroOneSolSet inconsistentZeroOneMat inconsistentZeroOneRhs ∧
      ![0, 1] ∈ zeroOneSolSet inconsistentZeroOneMat inconsistentZeroOneRhs := by
  refine ⟨mem_zeroOneSolSet_iff.mpr ⟨fun i ↦ ?_,
      isBinaryVec_iff.mpr (Fin.forall_fin_two.mpr
        ⟨by simp [isBinary_iff], by simp [isBinary_iff]⟩)⟩,
    mem_zeroOneSolSet_iff.mpr ⟨fun i ↦ ?_,
      isBinaryVec_iff.mpr (Fin.forall_fin_two.mpr
        ⟨by simp [isBinary_iff], by simp [isBinary_iff]⟩)⟩⟩
  · fin_cases i <;>
      norm_num [inconsistentZeroOneMat, inconsistentZeroOneRhs, mulVec, dotProduct,
        Fin.sum_univ_two]
  · fin_cases i <;>
      norm_num [inconsistentZeroOneMat, inconsistentZeroOneRhs, mulVec, dotProduct,
        Fin.sum_univ_two]

private lemma no_binary_ext_slice_one {vJ : ({1} : Finset (Fin 2)) → ℝ}
    (hvJ : IsBinaryAssign vJ) {α : Fin 2 → ℝ}
    (hαLP : α ∈ lpRelaxSet inconsistentZeroOneMat inconsistentZeroOneRhs)
    (hαI : α ∈ partialAssignSlice ({0} : Finset (Fin 2)) (fun _ ↦ 1))
    (hαJ : α ∈ partialAssignSlice ({1} : Finset (Fin 2)) vJ) : False := by
  have hα0 : α 0 = 1 := mem_partialAssignSlice_iff.mp hαI ⟨0, Finset.mem_singleton_self 0⟩
  have hrow0 := (mem_lpRelaxSet_iff.mp hαLP).1 0
  have hrow1 := (mem_lpRelaxSet_iff.mp hαLP).1 1
  simp only [inconsistentZeroOneMat, inconsistentZeroOneRhs, mulVec, dotProduct, of_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hα0] at hrow0 hrow1
  have hbin1 : IsBinary (α 1) := by
    rw [mem_partialAssignSlice_iff.mp hαJ ⟨1, Finset.mem_singleton_self 1⟩]
    exact isBinaryAssign_iff.mp hvJ ⟨1, Finset.mem_singleton_self 1⟩
  rcases (isBinary_iff _).mp hbin1 with h0 | h1 <;> linarith

private lemma lpRelax_slice_one_nonempty :
    (lpRelaxSet inconsistentZeroOneMat inconsistentZeroOneRhs ∩
      partialAssignSlice ({0} : Finset (Fin 2)) (fun _ ↦ 1)).Nonempty := by
  refine ⟨![1, 1 / 2], ⟨mem_lpRelaxSet_iff.mpr ⟨fun i ↦ ?_,
      isUnitIntervalVec_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)⟩,
    mem_partialAssignSlice_iff.mpr fun j ↦ by simp [Finset.mem_singleton.mp j.2]⟩⟩
  fin_cases i <;>
    norm_num [inconsistentZeroOneMat, inconsistentZeroOneRhs, mulVec, dotProduct, Fin.sum_univ_two]

/-- Before adding consistency cuts, `(inconsistentZeroOneMat, inconsistentZeroOneRhs)` fails
partial LP-consistency of rank `1` over `I = {0}` because `α₀ = 1` admits the unique fractional
extension `(1, 1 / 2)` in the LP relaxation and no binary assignment to `α₁`. -/
theorem not_hasPartialLPConsistency_inconsistentZeroOneMat :
    ¬ HasPartialLPConsistency inconsistentZeroOneMat inconsistentZeroOneRhs
      ({0} : Finset (Fin 2)) 1 := by
  intro hP; rw [hasPartialLPConsistency_def] at hP
  obtain ⟨vJ, hvJ, α, ⟨hαLP, hαI⟩, hαJ⟩ := hP.2.2 (fun _ ↦ 1)
    (isBinaryAssign_iff.mpr fun _ ↦ isBinary_one) lpRelax_slice_one_nonempty {1} (by decide) rfl
  exact no_binary_ext_slice_one hvJ hαLP hαI hαJ

/-- At the inconsistent partial assignment `α₀ = 1`, both the equality-constrained and
inequality-constrained rank-1 consistency CGLPs attain optimal value `⊤`, whereas at the feasible
partial assignment `α₀ = 0` the consistency CGLP optimal value is `0`. -/
theorem consistencyCglpVal_inconsistentZeroOneMat_one :
    consistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs
        ({0} : Finset (Fin 2)) (fun _ ↦ 1) = ⊤ ∧
      ineqConsistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs
        ({0} : Finset (Fin 2)) (fun _ ↦ 1) = ⊤ ∧
      consistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs
        ({0} : Finset (Fin 2)) 0 = 0 := by
  have hbnd := hasUnitBounds_inconsistentZeroOneMat
  have htop : consistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs
      ({0} : Finset (Fin 2)) (fun _ ↦ 1) = ⊤ := by
    rcases consistencyCglpVal_eq_zero_or_top (r := 1)
        inconsistentZeroOneMat inconsistentZeroOneRhs ({0} : Finset (Fin 2)) (fun _ ↦ 1) with
      h0 | htop
    · obtain ⟨vJ, α, hvJ, hαLP, hαI, hαJ⟩ := exists_binary_extension_of_mem_rltProjSet
        hbnd zero_lt_one (isBinaryAssign_iff.mpr fun _ ↦ isBinary_one)
        (mem_rltProjSet_iff_consistencyCglpVal_eq_zero.mpr h0) (J := {1}) rfl
      exact False.elim (no_binary_ext_slice_one hvJ hαLP hαI hαJ)
    · exact htop
  have hzero : consistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs
      ({0} : Finset (Fin 2)) 0 = 0 := by
    have hproj := mem_rltProjSet_of_mem_zeroOneSolSet (r := 1) (I := ({0} : Finset (Fin 2)))
      mem_zeroOneSolSet_inconsistentZeroOneMat.1
    have heq : (fun i : ({0} : Finset (Fin 2)) ↦ (![0, 0] : Fin 2 → ℝ) i.1) = 0 := by
      ext i; simp [Finset.mem_singleton.mp i.2]
    exact mem_rltProjSet_iff_consistencyCglpVal_eq_zero.mp (heq ▸ hproj)
  exact ⟨htop, (prop_new_cglp (r := 1) hbnd (by decide) (fun _ ↦ 1)).symm.trans htop, hzero⟩

/-- Joint intended-domain example for 0--1 rank-1 consistency cut generation: `(A, b)` has unit
bounds and nonempty 0--1 feasible set `{(0, 0), (0, 1)}`, fails rank-1 partial LP-consistency over
`I = {0}` at the LP-compatible partial assignment `α₀ = 1` where both consistency CGLPs evaluate to
`⊤`, and recovers rank-1 partial LP-consistency while preserving `zeroOneSolSet` under both optimal
ray consistency cuts and optimal-value clausal cuts. -/
theorem example_section3_consistency_cut_recovery :
    let I : Finset (Fin 2) := {0}
    HasUnitBounds inconsistentZeroOneMat inconsistentZeroOneRhs ∧
    (![0, 0] ∈ zeroOneSolSet inconsistentZeroOneMat inconsistentZeroOneRhs ∧
      ![0, 1] ∈ zeroOneSolSet inconsistentZeroOneMat inconsistentZeroOneRhs) ∧
    (lpRelaxSet inconsistentZeroOneMat inconsistentZeroOneRhs ∩
      partialAssignSlice I (fun _ ↦ 1)).Nonempty ∧
    ¬ HasPartialLPConsistency inconsistentZeroOneMat inconsistentZeroOneRhs I 1 ∧
    (consistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs I (fun _ ↦ 1) = ⊤ ∧
      ineqConsistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs I
        (fun _ ↦ 1) = ⊤ ∧
      consistencyCglpVal (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs I 0 = 0) ∧
    (∃ xBar : InconsistentAssign inconsistentZeroOneMat inconsistentZeroOneRhs I 1 →
        RLTRowIdx (Fin 6) 2 1 → ℝ,
      (∀ v, IsOptimalRay
        (consistencyCglpCone (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs I)
        (rltMatI (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs I *ᵥ v.1 -
          rltRhs (r := 1) inconsistentZeroOneMat inconsistentZeroOneRhs) (xBar v)) ∧
      zeroOneSolSet
        (cglpAugmentedMat inconsistentZeroOneMat inconsistentZeroOneRhs I xBar)
        (cglpAugmentedRhs inconsistentZeroOneMat inconsistentZeroOneRhs I xBar) =
          zeroOneSolSet inconsistentZeroOneMat inconsistentZeroOneRhs ∧
      HasPartialLPConsistency
        (cglpAugmentedMat inconsistentZeroOneMat inconsistentZeroOneRhs I xBar)
        (cglpAugmentedRhs inconsistentZeroOneMat inconsistentZeroOneRhs I xBar) I 1) ∧
    (zeroOneSolSet
        (clausalAugmentedMat inconsistentZeroOneMat inconsistentZeroOneRhs I 1)
        (clausalAugmentedRhs inconsistentZeroOneMat inconsistentZeroOneRhs I 1) =
          zeroOneSolSet inconsistentZeroOneMat inconsistentZeroOneRhs ∧
      HasPartialLPConsistency
        (clausalAugmentedMat inconsistentZeroOneMat inconsistentZeroOneRhs I 1)
        (clausalAugmentedRhs inconsistentZeroOneMat inconsistentZeroOneRhs I 1) I 1) := by
  intro I
  have hbnd := hasUnitBounds_inconsistentZeroOneMat
  obtain ⟨xBar, hxBar⟩ := exists_consistency_optimalRay_family (r := 1)
    inconsistentZeroOneMat inconsistentZeroOneRhs I
  have hcglp := prop_cglp hbnd zero_lt_one (by decide) hxBar
  have hclausal := remark_consistency_clausal (r := 1) (I := I) hbnd zero_lt_one (by decide)
  exact ⟨hbnd, mem_zeroOneSolSet_inconsistentZeroOneMat, lpRelax_slice_one_nonempty,
    not_hasPartialLPConsistency_inconsistentZeroOneMat,
    consistencyCglpVal_inconsistentZeroOneMat_one,
    ⟨xBar, hxBar, hcglp.1, hcglp.2.1⟩, ⟨hclausal.2.1, hclausal.2.2⟩⟩

end Papers.arxiv_2310_19920
