module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.FacesAndVertices

import Mathlib.Tactic.TFAE
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Decompositions, Recession Cones, and Boundedness of RLT Relaxations

This module formalizes Minkowski–Weyl finite generation of $F_\infty$, the five-way
characterization of polyhedra without vertices (Lemma 2.2), Farkas boundedness criteria
(Lemma 2.3), minimal-face Minkowski decompositions $F = \mathrm{conv}\{v^1, \dots, v^s\} +
F_\infty$ with transfers to `TauCeti.polyhedron` and `rltFeasible` (Lemma 2.4), the construction
of RLT recession directions from QP recession generators (Lemma 3.1), and the equivalence between
boundedness of $F$ and boundedness of $\mathcal{F}$ (Lemma 3.2).

## Main declarations

- `Papers.arxiv_2303_15073.fg_recessionCone_qpFeasible`,
  `Papers.arxiv_2303_15073.exists_fin_generators_qpRecession`: Minkowski–Weyl finite generation
  of $F_\infty$.
- `Papers.arxiv_2303_15073.qpFeasible_no_vertices_tfae`: five-way equivalence for absence of
  extreme points (Lemma 2.2).
- `Papers.arxiv_2303_15073.qpFeasible_eq_convexHull_add_qpRecession`,
  `Papers.arxiv_2303_15073.exists_minimalFace_reps_qpFeasible_decomp`,
  `Papers.arxiv_2303_15073.exists_minimalFace_reps_polyhedron_decomp`,
  `Papers.arxiv_2303_15073.exists_minimalFace_reps_rltFeasible_decomp`: minimal-face Minkowski
  decompositions (Lemma 2.4).
- `Papers.arxiv_2303_15073.isBounded_qpFeasible_iff_qpRecession_eq_singleton_zero`,
  `Papers.arxiv_2303_15073.isBounded_qpFeasible_iff_forall_exists_nonneg_comb`,
  `Papers.arxiv_2303_15073.isBounded_rltFeasible_iff_rltRecession_eq_singleton_zero`: polytope
  boundedness criteria (Lemma 2.3).
- `Papers.arxiv_2303_15073.recessionLift`,
  `Papers.arxiv_2303_15073.recessionLift_mem_rltRecession`,
  `Papers.arxiv_2303_15073.nonempty_and_isBounded_qpFeasible_iff_rltFeasible`:
  recession-cone lifting (Lemma 3.1) and boundedness equivalence between $F$ and $\mathcal{F}$
  (Lemma 3.2).

## Source correspondence

Formalizes Section 2 (`\label{Sec2}`, Lemmas 2.2–2.4) and Section 3.2 of `arXiv:2303.15073`:
- `\eqref{def_Dinf_alt}`: `fg_recessionCone_qpFeasible`, `exists_fin_generators_qpRecession`.
- `\label{rec_cone_results}` (Lemma 2.2): `qpFeasible_no_vertices_tfae`,
  `extremePoints_rltFeasible_eq_empty_iff_exists_line_rltRecession`.
- `\label{bounded-F}` (Lemma 2.3): `isBounded_qpFeasible_iff_qpRecession_eq_singleton_zero`,
  `isBounded_qpFeasible_iff_forall_exists_nonneg_comb`,
  `isBounded_rltFeasible_iff_rltRecession_eq_singleton_zero`.
- `\label{decomp_result}` (Lemma 2.4): `qpFeasible_eq_convexHull_add_qpRecession`,
  `exists_minimalFace_reps_qpFeasible_decomp`, `exists_minimalFace_reps_polyhedron_decomp`,
  `exists_minimalFace_reps_rltFeasible_decomp`.
- `\label{rel-rec-cones}` (Lemma 3.1): `recessionLift`, `recessionLift_mem_rltRecession`.
- `\label{bounded_imp}` (Lemma 3.2): `nonempty_and_isBounded_qpFeasible_iff_rltFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix
open scoped Pointwise

/-! ### Minkowski–Weyl finite generation of the recession cone -/

section RecessionFG
variable {n m p : Type*} [Fintype n] [Finite m] [Finite p]
  {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}

/-- For a nonempty `qpFeasible G g H h` (`[Finite m] [Finite p]`), its recession cone is finitely
generated. -/
theorem fg_recessionCone_qpFeasible (hne : (qpFeasible G g H h).Nonempty) :
    (Set.recessionCone ℝ (qpFeasible G g H h)).FG := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite p
  let φ : m ⊕ p ⊕ p → Module.Dual ℝ (n → ℝ) :=
    fun idx ↦ -(LinearMap.proj idx ∘ₗ (qpConstraintMatrix G H).mulVecLin)
  refine PointedCone.fg_iff_dualFG.mpr ⟨Finset.univ.image φ, SetLike.ext' ?_⟩
  rw [recessionCone_qpFeasible_eq hne, qpRecession_eq_halfspacePolyhedron]; ext d
  rw [SetLike.mem_coe, PointedCone.mem_dual, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  refine ⟨fun hd idx ↦ ?_, fun hd f hf ↦ ?_⟩
  · simpa [φ] using hd (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_univ idx)))
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨idx, _, rfl⟩; simpa [φ] using hd idx

/-- For finite `m` and `p`, `qpRecession G H` admits finitely many generators in `qpRecession G H`
spanning it by nonnegative linear combinations. -/
theorem exists_fin_generators_qpRecession (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    ∃ (t : ℕ) (d : Fin t → n → ℝ), (∀ j, d j ∈ qpRecession G H) ∧
      qpRecession G H = {x | ∃ lam : Fin t → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j • d j = x} := by
  have h0 : (0 : n → ℝ) ∈ qpFeasible G (0 : m → ℝ) H (0 : p → ℝ) := by simp [mem_qpFeasible_iff]
  obtain ⟨s, hs⟩ := fg_recessionCone_qpFeasible ⟨0, h0⟩
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let d : Fin s.card → n → ℝ := fun j ↦ (e j : n → ℝ)
  have hrange : Set.range d = (s : Set (n → ℝ)) := by
    ext x; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [d]⟩⟩
  have hcarrier : ((Set.recessionCone ℝ (qpFeasible G (0 : m → ℝ) H (0 : p → ℝ)) :
      PointedCone ℝ (n → ℝ)) : Set (n → ℝ)) = qpRecession G H := recessionCone_qpFeasible_eq ⟨0, h0⟩
  refine ⟨s.card, d, fun j ↦ by rw [← hcarrier, ← hs]; exact Submodule.subset_span (e j).2, ?_⟩
  rw [← hcarrier, ← hs]; ext x; change x ∈ Submodule.span (Nonneg ℝ) (s : Set (n → ℝ)) ↔ _
  rw [← hrange, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun j ↦ (c j : ℝ), fun j ↦ (c j).2, hc⟩,
    fun ⟨lam, hlam, hsum⟩ ↦ ⟨fun j ↦ ⟨lam j, hlam j⟩, hsum⟩⟩

end RecessionFG

/-! ### Characterizations of polyhedra without vertices (Lemma 2.2) -/

section NoVertices
variable {n m p : Type*} [Fintype n] {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}

private lemma extremePoints_qpRecession_subset_singleton_zero (G : Matrix n m ℝ)
    (H : Matrix n p ℝ) : Set.extremePoints ℝ (qpRecession G H) ⊆ {0} := by
  intro d hd
  have heq : (1 / 2 : ℝ) • d = d := hd.2
    (smul_mem_qpRecession (t := 1 / 2) (by norm_num) hd.1)
    (smul_mem_qpRecession (t := 3 / 2) (by norm_num) hd.1)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  refine Set.mem_singleton_iff.mpr (funext fun i ↦ ?_); rw [Pi.zero_apply]
  have hi := congrFun heq i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith

private lemma exists_line_qpRecession_iff_not_zero_mem_extremePoints :
    (∃ d : n → ℝ, d ≠ 0 ∧ d ∈ qpRecession G H ∧ -d ∈ qpRecession G H) ↔
      (0 : n → ℝ) ∉ Set.extremePoints ℝ (qpRecession G H) := by
  have hconv : Convex ℝ (qpRecession G H) :=
    (show qpRecession G H = qpFeasible G 0 H 0 by ext d; simp) ▸ convex_qpFeasible G 0 H 0
  rw [mem_extremePoints_iff_sub_add_mem_of_convex hconv (zero_mem_qpRecession G H)]
  refine ⟨fun ⟨d, hd0, hd, hnd⟩ hall ↦ hd0 ((hall d).mp ⟨by simpa using hnd, by simpa using hd⟩),
    fun hnot ↦ ?_⟩
  by_contra hall; push Not at hall
  refine hnot fun d ↦ ⟨fun ⟨hnd, hd⟩ ↦ ?_, by rintro rfl; exact ⟨by simp, by simp⟩⟩
  by_contra hd0; exact hall d hd0 (by simpa using hd) (by simpa using hnd)

section NoVerticesFiniteIneq
variable [Finite m]

/-- A nonempty `qpFeasible G g H h` has no extreme points iff `qpRecession G H` contains a nonzero
line (`d ∈ qpRecession G H` and `-d ∈ qpRecession G H`). -/
theorem extremePoints_qpFeasible_eq_empty_iff_exists_line_qpRecession
    (hne : (qpFeasible G g H h).Nonempty) :
    Set.extremePoints ℝ (qpFeasible G g H h) = ∅ ↔
      ∃ d : n → ℝ, d ≠ 0 ∧ d ∈ qpRecession G H ∧ -d ∈ qpRecession G H := by
  rw [exists_line_qpRecession_iff_not_zero_mem_extremePoints,
    zero_mem_extremePoints_qpRecession_iff_nonempty_extremePoints hne,
    Set.not_nonempty_iff_eq_empty]

/-- A nonempty `qpFeasible G g H h` has no extreme points iff it contains an affine line
`t ↦ x₀ + t • d` with `d ≠ 0`. -/
theorem extremePoints_qpFeasible_eq_empty_iff_contains_line (hne : (qpFeasible G g H h).Nonempty) :
    Set.extremePoints ℝ (qpFeasible G g H h) = ∅ ↔
      ∃ x₀ d : n → ℝ, d ≠ 0 ∧ ∀ t : ℝ, x₀ + t • d ∈ qpFeasible G g H h := by
  rw [extremePoints_qpFeasible_eq_empty_iff_exists_line_qpRecession hne]; constructor
  · rintro ⟨d, hd0, hd, hnd⟩; obtain ⟨x₀, hx₀⟩ := hne; refine ⟨x₀, d, hd0, fun t ↦ ?_⟩
    rcases le_or_gt 0 t with ht | ht
    · exact add_smul_mem_qpFeasible hx₀ hd ht
    · rw [show x₀ + t • d = x₀ + (-t) • (-d) by module]
      exact add_smul_mem_qpFeasible hx₀ hnd (neg_nonneg.mpr ht.le)
  · rintro ⟨x₀, d, hd0, hline⟩; obtain ⟨hdG, hdH⟩ := ker_of_line_mem_qpFeasible hline
    exact ⟨d, hd0, by rw [mem_qpRecession_iff, hdG, hdH]; exact ⟨le_rfl, rfl⟩,
      by rw [mem_qpRecession_iff, Matrix.mulVec_neg, hdG, neg_zero, Matrix.mulVec_neg, hdH,
        neg_zero]; exact ⟨le_rfl, rfl⟩⟩

/-- A nonempty `qpFeasible G g H h` has no extreme points iff `qpRecession G H` has no extreme
points. -/
theorem extremePoints_qpFeasible_eq_empty_iff_extremePoints_qpRecession_eq_empty
    (hne : (qpFeasible G g H h).Nonempty) :
    Set.extremePoints ℝ (qpFeasible G g H h) = ∅ ↔ Set.extremePoints ℝ (qpRecession G H) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,
    ← zero_mem_extremePoints_qpRecession_iff_nonempty_extremePoints hne]
  refine ⟨fun hnot ↦ Set.eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_,
    fun hemp h0 ↦ by rw [hemp] at h0; exact h0⟩
  have hd0 := Set.mem_singleton_iff.mp (extremePoints_qpRecession_subset_singleton_zero G H hd)
  exact hnot (hd0 ▸ hd)

end NoVerticesFiniteIneq

section NoVerticesFintype
variable [Fintype m] [Fintype p]

/-- A nonempty `qpFeasible G g H h` has no extreme points iff
`qpConstraintRank G H < Fintype.card n`. -/
theorem extremePoints_qpFeasible_eq_empty_iff_qpConstraintRank_lt
    (hne : (qpFeasible G g H h).Nonempty) :
    Set.extremePoints ℝ (qpFeasible G g H h) = ∅ ↔ qpConstraintRank G H < Fintype.card n := by
  rw [extremePoints_qpFeasible_eq_empty_iff_exists_line_qpRecession hne]
  have hlt_iff : qpConstraintRank G H < Fintype.card n ↔ qpConstraintRank G H ≠ Fintype.card n :=
    ⟨ne_of_lt, lt_of_le_of_ne (qpConstraintRank_le_card G H)⟩
  rw [hlt_iff, ne_eq, qpConstraintRank_eq_card_iff_ker_eq_bot]; push Not
  refine exists_congr fun d ↦ ⟨?_, ?_⟩
  · rintro ⟨hd0, hd, hnd⟩; rw [mem_qpRecession_iff] at hd hnd; rw [Matrix.mulVec_neg] at hnd
    exact ⟨funext fun i ↦ le_antisymm (hd.1 i) (neg_nonpos.mp (hnd.1 i)), hd.2, hd0⟩
  · rintro ⟨hdG, hdH, hd0⟩
    exact ⟨hd0, by rw [mem_qpRecession_iff, hdG, hdH]; exact ⟨le_rfl, rfl⟩,
      by rw [mem_qpRecession_iff, Matrix.mulVec_neg, hdG, neg_zero, Matrix.mulVec_neg, hdH,
        neg_zero]; exact ⟨le_rfl, rfl⟩⟩

/-- Five-way equivalence for a nonempty `qpFeasible G g H h` to have no extreme points (Lemma 2.2):
`(1)` no vertices in `F`, `(2)` `F` contains a line, `(3)` `qpConstraintRank G H < Fintype.card n`,
`(4)` `qpRecession G H` contains a nonzero line, and `(5)` `qpRecession G H` has no vertices. -/
theorem qpFeasible_no_vertices_tfae (hne : (qpFeasible G g H h).Nonempty) :
    List.TFAE
      [Set.extremePoints ℝ (qpFeasible G g H h) = ∅,
       ∃ x₀ d : n → ℝ, d ≠ 0 ∧ ∀ t : ℝ, x₀ + t • d ∈ qpFeasible G g H h,
       qpConstraintRank G H < Fintype.card n,
       ∃ d : n → ℝ, d ≠ 0 ∧ d ∈ qpRecession G H ∧ -d ∈ qpRecession G H,
       Set.extremePoints ℝ (qpRecession G H) = ∅] := by
  tfae_have 1 ↔ 2 := extremePoints_qpFeasible_eq_empty_iff_contains_line hne
  tfae_have 1 ↔ 3 := extremePoints_qpFeasible_eq_empty_iff_qpConstraintRank_lt hne
  tfae_have 1 ↔ 4 := extremePoints_qpFeasible_eq_empty_iff_exists_line_qpRecession hne
  tfae_have 1 ↔ 5 := extremePoints_qpFeasible_eq_empty_iff_extremePoints_qpRecession_eq_empty hne
  tfae_finish

end NoVerticesFintype
end NoVertices

/-! ### Minimal-face Minkowski decomposition and boundedness (Lemmas 2.3 and 2.4) -/

section DecompositionAndBounded
variable {n m p : Type*} [Fintype n] [Finite m]
  {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}

/-- Minimal-face Minkowski decomposition of `qpFeasible G g H h`: if `F_fam : s → Set (n → ℝ)`
covers all minimal faces of a nonempty `qpFeasible G g H h` and `v i ∈ F_fam i` selects one
representative from each indexed minimal face, then
`qpFeasible G g H h = convexHull ℝ (Set.range v) + qpRecession G H`. -/
theorem qpFeasible_eq_convexHull_add_qpRecession {s : Type*}
    (hne : (qpFeasible G g H h).Nonempty) {F_fam : s → Set (n → ℝ)}
    (hmin : ∀ i, IsMinimalFace (qpFeasible G g H h) (F_fam i))
    (hcov : ∀ F₀, IsMinimalFace (qpFeasible G g H h) F₀ → ∃ i, F_fam i = F₀)
    {v : s → n → ℝ} (hv : ∀ i, v i ∈ F_fam i) :
    qpFeasible G g H h = convexHull ℝ (Set.range v) + qpRecession G H := by
  refine Set.Subset.antisymm ?_ ?_
  · classical
    let _ := Fintype.ofFinite m
    let inact : (n → ℝ) → Finset m := fun x ↦ Finset.univ.filter (fun j : m ↦ j ∉ activeIneq G g x)
    have hcard_lt {x z : n → ℝ} (hss : activeIneq G g x ⊂ activeIneq G g z) :
        (inact z).card < (inact x).card := by
      refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          fun hjx ↦ (Finset.mem_filter.mp hj).2 (hss.1 hjx)⟩
      · obtain ⟨j, hjz, hjx⟩ := Set.exists_of_ssubset hss
        have hj_in : j ∈ inact x := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx⟩
        rw [← heq] at hj_in; exact (Finset.mem_filter.mp hj_in).2 hjz
    have hmain : ∀ k : ℕ, ∀ x ∈ qpFeasible G g H h, (inact x).card = k →
        x ∈ convexHull ℝ (Set.range v) + qpRecession G H := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro x hx hkx
        obtain ⟨F₀, hF₀_min, hF₀_sub⟩ :=
          exists_isMinimalFace_subset_of_isFace (isFace_activeFace hx)
        obtain ⟨i, hi⟩ := hcov F₀ hF₀_min
        have hvi_act : v i ∈ activeFace G g H h x := hF₀_sub (hi ▸ hv i)
        let d : n → ℝ := x - v i
        have hdH : Hᵀ *ᵥ d = 0 := by
          rw [Matrix.mulVec_sub, hx.2, (mem_activeFace_iff.mp hvi_act).1.2, sub_self]
        by_cases hdG_zero : Gᵀ *ᵥ d = 0
        · exact ⟨v i, subset_convexHull ℝ _ ⟨i, rfl⟩, d,
            by rw [mem_qpRecession_iff, hdG_zero, hdH]; exact ⟨le_rfl, rfl⟩, add_sub_cancel _ _⟩
        · have hdG_act : ∀ j ∈ activeIneq G g x, (Gᵀ *ᵥ d) j = 0 := fun j hj ↦ by
            rw [Matrix.mulVec_sub, Pi.sub_apply, mem_activeIneq_iff.mp hj,
              (mem_activeFace_iff.mp hvi_act).2 j hj, sub_self]
          have hray_rec : ∀ v_dir : n → ℝ,
              (∀ j ∈ activeIneq G g x, (Gᵀ *ᵥ v_dir) j = 0) → Hᵀ *ᵥ v_dir = 0 →
              Gᵀ *ᵥ v_dir ≠ 0 → Gᵀ *ᵥ v_dir ≤ 0 →
              x ∈ convexHull ℝ (Set.range v) + qpRecession G H := by
            intro v_dir hvG hvH hv_ne hv_le
            have hpos_neg : ∃ j : m, 0 < (Gᵀ *ᵥ (-v_dir)) j := by
              by_contra hall; push Not at hall; apply hv_ne; ext j; rw [Pi.zero_apply]
              have hnj := hall j; rw [Matrix.mulVec_neg, Pi.neg_apply] at hnj
              linarith [show (Gᵀ *ᵥ v_dir) j ≤ 0 from hv_le j]
            obtain ⟨t, ht, hz_mem, hss⟩ := exists_pos_ray_ssubset_activeIneq hx
              (fun j hj ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hvG j hj, neg_zero])
              (by rw [Matrix.mulVec_neg, hvH, neg_zero]) hpos_neg
            obtain ⟨u, hu, r, hr, hzr⟩ := ih _ (hkx ▸ hcard_lt hss) (x + t • (-v_dir)) hz_mem rfl
            refine ⟨u, hu, r + t • v_dir,
              add_mem_qpRecession hr (smul_mem_qpRecession ht.le ⟨hv_le, hvH⟩), ?_⟩
            dsimp only at hzr ⊢; rw [← add_assoc, hzr]; module
          by_cases hd_le : Gᵀ *ᵥ d ≤ 0
          · exact hray_rec d hdG_act hdH hdG_zero hd_le
          · by_cases hnd_le : Gᵀ *ᵥ (-d) ≤ 0
            · exact hray_rec (-d)
                (fun j hj ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hdG_act j hj, neg_zero])
                (by rw [Matrix.mulVec_neg, hdH, neg_zero])
                (fun h0 ↦ hdG_zero (neg_eq_zero.mp (by rwa [← Matrix.mulVec_neg]))) hnd_le
            · simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le] at hd_le hnd_le
              obtain ⟨t₁, ht₁, hz₁_mem, hss₁⟩ :=
                exists_pos_ray_ssubset_activeIneq hx hdG_act hdH hd_le
              obtain ⟨t₂, ht₂, hz₂_mem, hss₂⟩ := exists_pos_ray_ssubset_activeIneq hx
                (fun j hj ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hdG_act j hj, neg_zero])
                (by rw [Matrix.mulVec_neg, hdH, neg_zero]) hnd_le
              obtain ⟨u₁, hu₁, r₁, hr₁, hz₁_eq⟩ :=
                ih _ (hkx ▸ hcard_lt hss₁) (x + t₁ • d) hz₁_mem rfl
              obtain ⟨u₂, hu₂, r₂, hr₂, hz₂_eq⟩ :=
                ih _ (hkx ▸ hcard_lt hss₂) (x + t₂ • (-d)) hz₂_mem rfl
              have hden : 0 < t₁ + t₂ := add_pos ht₁ ht₂
              let a : ℝ := t₂ / (t₁ + t₂); let b : ℝ := t₁ / (t₁ + t₂)
              have ha_nn : 0 ≤ a := div_nonneg ht₂.le hden.le
              have hb_nn : 0 ≤ b := div_nonneg ht₁.le hden.le
              have hab : a + b = 1 := by
                dsimp only [a, b]; rw [← add_div, add_comm t₂ t₁, div_self hden.ne']
              refine ⟨a • u₁ + b • u₂, (convex_convexHull ℝ (Set.range v)) hu₁ hu₂ ha_nn hb_nn hab,
                a • r₁ + b • r₂, add_mem_qpRecession (smul_mem_qpRecession ha_nn hr₁)
                  (smul_mem_qpRecession hb_nn hr₂), ?_⟩
              dsimp only at hz₁_eq hz₂_eq ⊢
              rw [show (a • u₁ + b • u₂) + (a • r₁ + b • r₂) =
                a • (u₁ + r₁) + b • (u₂ + r₂) by module, hz₁_eq, hz₂_eq]
              ext coord; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, a, b]
              field_simp [hden.ne']; ring
    exact fun x hx ↦ hmain (inact x).card x hx rfl
  · rintro _ ⟨u, hu, r, hr, rfl⟩; rw [← recessionCone_qpFeasible_eq hne] at hr
    have hconv_sub : convexHull ℝ (Set.range v) ⊆ qpFeasible G g H h :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact (hmin i).isFace.subset (hv i))
        (convex_qpFeasible G g H h)
    simpa using Set.mem_recessionCone.mp hr u (hconv_sub hu) 1 zero_le_one

/-- Existential minimal-face Minkowski decomposition of a nonempty `qpFeasible G g H h`
(Lemma 2.4). -/
theorem exists_minimalFace_reps_qpFeasible_decomp (hne : (qpFeasible G g H h).Nonempty) :
    ∃ (s : ℕ) (F_fam : Fin s → Set (n → ℝ)) (v : Fin s → n → ℝ),
      1 ≤ s ∧ Function.Injective F_fam ∧
      (∀ i, IsMinimalFace (qpFeasible G g H h) (F_fam i)) ∧
      (∀ F₀, IsMinimalFace (qpFeasible G g H h) F₀ → ∃ i, F_fam i = F₀) ∧
      (∀ i, v i ∈ F_fam i) ∧
      qpFeasible G g H h = convexHull ℝ (Set.range v) + qpRecession G H := by
  classical
  have hfin := finite_setOf_isMinimalFace_qpFeasible G g H h
  obtain ⟨F₀_wit, hF₀_wit⟩ := exists_isMinimalFace_qpFeasible_of_nonempty hne
  let M : Finset (Set (n → ℝ)) := hfin.toFinset
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  let F_fam : Fin M.card → Set (n → ℝ) := fun i ↦ (e i : Set (n → ℝ))
  have hmin : ∀ i, IsMinimalFace (qpFeasible G g H h) (F_fam i) :=
    fun i ↦ hfin.mem_toFinset.mp (e i).2
  have hcov : ∀ F₀, IsMinimalFace (qpFeasible G g H h) F₀ → ∃ i, F_fam i = F₀ := fun F₀ hF₀ ↦
    ⟨e.symm ⟨F₀, hfin.mem_toFinset.mpr hF₀⟩, by simp [F_fam]⟩
  choose v hv using fun i : Fin M.card ↦ (hmin i).isFace.nonempty
  exact ⟨M.card, F_fam, v, Finset.one_le_card.mpr ⟨F₀_wit, hfin.mem_toFinset.mpr hF₀_wit⟩,
    Subtype.val_injective.comp e.injective, hmin, hcov, hv,
    qpFeasible_eq_convexHull_add_qpRecession hne hmin hcov hv⟩

private lemma recessionCone_subset_singleton_zero_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hbdd : Bornology.IsBounded S) (hne : S.Nonempty) : (Set.recessionCone ℝ S : Set E) ⊆ {0} := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  intro d hd; rw [Set.mem_singleton_iff]; by_contra hd0
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  let t : ℝ := (max C 0 + 1) / ‖d‖; have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have hmem := hC (Set.mem_recessionCone.mp hd x₀ hx₀ t ht)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht, div_mul_cancel₀ _ hpos.ne'] at hmem; linarith [le_max_left C 0]

/-- A nonempty `qpFeasible G g H h` (`[Finite m]`) is bounded iff `qpRecession G H = {0}`. -/
theorem isBounded_qpFeasible_iff_qpRecession_eq_singleton_zero
    (hne : (qpFeasible G g H h).Nonempty) :
    Bornology.IsBounded (qpFeasible G g H h) ↔ qpRecession G H = {0} := by
  constructor
  · intro hbdd
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (zero_mem_qpRecession G H))
    rw [← recessionCone_qpFeasible_eq hne]
    exact recessionCone_subset_singleton_zero_of_isBounded hbdd hne
  · intro hrec
    obtain ⟨_, _, v, _, _, _, _, _, hdecomp⟩ := exists_minimalFace_reps_qpFeasible_decomp hne
    rw [hdecomp, hrec, show ({0} : Set (n → ℝ)) = 0 from rfl, add_zero]
    exact ((Set.finite_range v).isCompact_convexHull ℝ).isBounded

omit [Finite m] in
/-- Farkas conic-spanning characterization of polytope boundedness of `qpFeasible G g H h`
(Lemma 2.3). -/
theorem isBounded_qpFeasible_iff_forall_exists_nonneg_comb [Fintype m] [Fintype p]
    (hne : (qpFeasible G g H h).Nonempty) :
    Bornology.IsBounded (qpFeasible G g H h) ↔
      ∀ z : n → ℝ, ∃ (u : m → ℝ) (w : p → ℝ), 0 ≤ u ∧ G *ᵥ u + H *ᵥ w = z := by
  rw [isBounded_qpFeasible_iff_qpRecession_eq_singleton_zero hne]
  have hmul_tr (y : m ⊕ p ⊕ p → ℝ) :
      (qpConstraintMatrix G H)ᵀ *ᵥ y = G *ᵥ (fun i ↦ y (Sum.inl i)) +
        H *ᵥ (fun k ↦ y (Sum.inr (Sum.inl k)) - y (Sum.inr (Sum.inr k))) := by
    ext j; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      qpConstraintMatrix_apply_inl, qpConstraintMatrix_apply_inr_inl,
      qpConstraintMatrix_apply_inr_inr, Pi.add_apply, mul_sub, Finset.sum_sub_distrib,
      neg_mul, Finset.sum_neg_distrib]; ring
  have hfarkas (z : n → ℝ) :
      (∃ (u : m → ℝ) (w : p → ℝ), 0 ≤ u ∧ G *ᵥ u + H *ᵥ w = z) ↔
        ∀ d ∈ qpRecession G H, z ⬝ᵥ d ≤ 0 := by
    rw [qpRecession_eq_halfspacePolyhedron]; simp only [Matrix.mem_halfspacePolyhedron_iff]
    rw [← (qpConstraintMatrix G H).farkas_homogeneous z]
    refine ⟨?_, fun ⟨y, hy, hz⟩ ↦ ⟨fun i ↦ y (Sum.inl i),
      fun k ↦ y (Sum.inr (Sum.inl k)) - y (Sum.inr (Sum.inr k)),
      fun i ↦ hy (Sum.inl i), hz ▸ (hmul_tr y).symm⟩⟩
    rintro ⟨u, w, hu, rfl⟩
    refine ⟨Sum.elim u (Sum.elim (fun k ↦ max (w k) 0) (fun k ↦ max (-w k) 0)), ?_, ?_⟩
    · rintro (i | k | k)
      · exact hu i
      · simp
      · simp
    · rw [hmul_tr]; simp only [Sum.elim_inl, Sum.elim_inr]; congr 2; ext k
      by_cases hwk : 0 ≤ w k
      · simp [max_eq_left hwk, max_eq_right (neg_nonpos.mpr hwk)]
      · simp [max_eq_right (le_of_not_ge hwk), max_eq_left (neg_nonneg.mpr (le_of_not_ge hwk))]
  simp_rw [hfarkas]
  refine ⟨fun hrec z d hd ↦ by rw [hrec, Set.mem_singleton_iff] at hd; simp [hd], fun h ↦ ?_⟩
  ext d; rw [Set.mem_singleton_iff]; refine ⟨fun hd ↦ ?_, fun hd ↦ hd ▸ zero_mem_qpRecession G H⟩
  have hsum0 := le_antisymm (h d d hd) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (d j))
  ext j; rw [Pi.zero_apply]
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_self_nonneg (d k)).mp hsum0 j (Finset.mem_univ j))

end DecompositionAndBounded

/-! ### Polyhedron and RLT decomposition / boundedness transfers -/

section PolyhedronAndRLTTransfers

section LinearEquivImage
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma isExtreme_image_linearEquiv_iff (e : E ≃ₗ[ℝ] F) (P F₀ : Set E) :
    IsExtreme ℝ (e '' P) (e '' F₀) ↔ IsExtreme ℝ P F₀ := by
  refine ⟨fun he ↦ ⟨fun x hx ↦ e.injective.mem_set_image.mp (he.1 ⟨x, hx, rfl⟩),
    fun x₁ hx₁ x₂ hx₂ x hx ⟨a, b, ha, hb, hab, hcomb⟩ ↦
      e.injective.mem_set_image.mp (he.2 ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨x, hx, rfl⟩
        ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩)⟩, fun hP ↦ ?_⟩
  refine ⟨Set.image_mono hP.1, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x, hx, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  exact ⟨x₁, hP.2 hx₁ hx₂ hx
    ⟨a, b, ha, hb, hab, e.injective (by simpa only [map_add, map_smul] using hcomb)⟩, rfl⟩

private lemma isFace_image_linearEquiv_iff (e : E ≃ₗ[ℝ] F) (P F₀ : Set E) :
    IsFace (e '' P) (e '' F₀) ↔ IsFace P F₀ := by
  rw [isFace_iff, isFace_iff, Set.image_nonempty, isExtreme_image_linearEquiv_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun hconv ↦ ?_, fun hconv ↦ hconv.linear_image e.toLinearMap⟩
  rw [show F₀ = e.symm '' (e '' F₀) by ext x; simp]; exact hconv.linear_image e.symm.toLinearMap

private lemma isMinimalFace_image_linearEquiv_iff (e : E ≃ₗ[ℝ] F) (P F₀ : Set E) :
    IsMinimalFace (e '' P) (e '' F₀) ↔ IsMinimalFace P F₀ := by
  rw [isMinimalFace_iff, isMinimalFace_iff, isFace_image_linearEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin F₁ hF₁ hsub ↦ ?_, fun hmin Q₁ hQ₁ hsub ↦ ?_⟩
  · have hEq := hmin (e '' F₁) ((isFace_image_linearEquiv_iff e P F₁).mpr hF₁) (Set.image_mono hsub)
    ext x; exact ⟨fun hx ↦ e.injective.mem_set_image.mp (hEq ▸ ⟨x, hx, rfl⟩),
      fun hx ↦ e.injective.mem_set_image.mp (hEq.symm ▸ ⟨x, hx, rfl⟩)⟩
  · have himg : e '' (e.symm '' Q₁) = Q₁ := by ext y; simp
    have hpre_face := (isFace_image_linearEquiv_iff e P (e.symm '' Q₁)).mp (himg.symm ▸ hQ₁)
    have hpre_sub : e.symm '' Q₁ ⊆ F₀ := by
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, rfl⟩ := hsub hy; simpa using hx
    have hEq := hmin (e.symm '' Q₁) hpre_face hpre_sub
    ext y; refine ⟨fun hy ↦ hsub hy, fun hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy; rw [← hEq] at hx
    obtain ⟨z, hz, hzeq⟩ := hx; exact (e.symm_apply_eq.mp hzeq) ▸ hz

private lemma mem_extremePoints_image_linearEquiv_iff (e : E ≃ₗ[ℝ] F) {P : Set E} {x : E} :
    e x ∈ Set.extremePoints ℝ (e '' P) ↔ x ∈ Set.extremePoints ℝ P := by
  rw [← isFace_singleton_iff_mem_extremePoints, ← isFace_singleton_iff_mem_extremePoints,
    ← Set.image_singleton, isFace_image_linearEquiv_iff]

private lemma image_linearEquiv_add (e : E ≃ₗ[ℝ] F) (A B : Set E) :
    e '' (A + B) = e '' A + e '' B := by
  ext y; constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_add e a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add e a b⟩

end LinearEquivImage

section PolyhedronCoords
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

private lemma mem_recessionCone_polyhedron_iff {f : ι → Module.Dual ℝ E} {c : ι → ℝ}
    (hne : (TauCeti.polyhedron f c).Nonempty) {v : E} :
    v ∈ Set.recessionCone ℝ (TauCeti.polyhedron f c) ↔ ∀ i, 0 ≤ f i v := by
  rw [Set.mem_recessionCone]; refine ⟨fun hv i ↦ ?_, fun hv x hx t ht ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne; have hx₀' := (TauCeti.mem_polyhedron.mp hx₀) i; by_contra hlt
    have hpos : 0 < -f i v := neg_pos.mpr (lt_of_not_ge hlt)
    let t : ℝ := (f i x₀ - c i + 1) / (-f i v)
    have hle := (TauCeti.mem_polyhedron.mp (hv x₀ hx₀ t (div_nonneg (by linarith) hpos.le))) i
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hmul : t * (-f i v) = f i x₀ - c i + 1 := div_mul_cancel₀ _ hpos.ne'
    have hmul' : t * f i v = -(f i x₀ - c i + 1) := by linear_combination -hmul
    linarith
  · rw [TauCeti.mem_polyhedron] at hx ⊢; intro i; rw [map_add, map_smul, smul_eq_mul]
    exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht (hv i)))

private def polyhedronCoordMatrix {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ)) (f : ι → Module.Dual ℝ E) :
    Matrix (Fin d) ι ℝ := Matrix.of fun k i ↦ -f i (e.symm (Pi.single k 1))

private def emptyConstraintMatrix (n : Type*) : Matrix n Empty ℝ := Matrix.of fun _ k ↦ k.elim

private lemma polyhedronCoordMatrix_transpose_mulVec {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ))
    (f : ι → Module.Dual ℝ E) (y : Fin d → ℝ) (i : ι) :
    ((polyhedronCoordMatrix e f)ᵀ *ᵥ y) i = -f i (e.symm y) := by
  conv_rhs => rw [show y = ∑ k : Fin d, y k • Pi.single k (1 : ℝ) by ext k; simp [Pi.single_apply]]
  simp only [polyhedronCoordMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, map_sum, map_smul, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma image_polyhedron_eq_qpFeasible {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ))
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    e '' TauCeti.polyhedron f c =
      qpFeasible (polyhedronCoordMatrix e f) (-c) (emptyConstraintMatrix (Fin d)) Empty.elim := by
  have hmem (x : E) : x ∈ TauCeti.polyhedron f c ↔
      e x ∈ qpFeasible (polyhedronCoordMatrix e f) (-c) (emptyConstraintMatrix (Fin d))
        Empty.elim := by
    rw [TauCeti.mem_polyhedron, mem_qpFeasible_iff]
    have hH : (emptyConstraintMatrix (Fin d))ᵀ *ᵥ e x = Empty.elim := funext fun k ↦ k.elim
    simp only [Pi.le_def, polyhedronCoordMatrix_transpose_mulVec, e.symm_apply_apply,
      Pi.neg_apply, neg_le_neg_iff, hH, and_true]
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hmem x).mp hx,
    fun hy ↦ ⟨e.symm y, (hmem (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩⟩

private lemma image_recessionCone_polyhedron_eq_qpRecession {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ))
    {f : ι → Module.Dual ℝ E} {c : ι → ℝ} (hne : (TauCeti.polyhedron f c).Nonempty) :
    e '' (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) =
      qpRecession (polyhedronCoordMatrix e f) (emptyConstraintMatrix (Fin d)) := by
  ext y; rw [mem_qpRecession_iff]
  have hH : (emptyConstraintMatrix (Fin d))ᵀ *ᵥ y = 0 := funext fun k ↦ k.elim
  simp only [Pi.le_def, polyhedronCoordMatrix_transpose_mulVec, Pi.zero_apply, neg_nonpos, hH,
    and_true]
  exact ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ by simpa using (mem_recessionCone_polyhedron_iff hne).mp hv,
    fun hy ↦ ⟨e.symm y, (mem_recessionCone_polyhedron_iff hne).mpr hy, e.apply_symm_apply y⟩⟩

section PolyhedronFiniteDim
variable [FiniteDimensional ℝ E] [Finite ι] {f : ι → Module.Dual ℝ E} {c : ι → ℝ}

/-- Minimal-face Minkowski decomposition for any nonempty finite-dimensional real polyhedron
`TauCeti.polyhedron f c` (`[Finite ι]`). -/
theorem exists_minimalFace_reps_polyhedron_decomp (hne : (TauCeti.polyhedron f c).Nonempty) :
    ∃ (s : ℕ) (F_fam : Fin s → Set E) (v : Fin s → E),
      1 ≤ s ∧ Function.Injective F_fam ∧
      (∀ i, IsMinimalFace (TauCeti.polyhedron f c) (F_fam i)) ∧
      (∀ F₀, IsMinimalFace (TauCeti.polyhedron f c) F₀ → ∃ i, F_fam i = F₀) ∧
      (∀ i, v i ∈ F_fam i) ∧
      TauCeti.polyhedron f c =
        convexHull ℝ (Set.range v) + (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) := by
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  have himg := image_polyhedron_eq_qpFeasible e f c
  obtain ⟨s, Q_fam, w, hs, hinjQ, hminQ, hcovQ, hw, hdecompQ⟩ :=
    exists_minimalFace_reps_qpFeasible_decomp (himg ▸ hne.image e)
  let F_fam : Fin s → Set E := fun i ↦ e.symm '' Q_fam i
  let v : Fin s → E := fun i ↦ e.symm (w i)
  have hQ_img (i : Fin s) : e '' F_fam i = Q_fam i := by ext y; simp [F_fam]
  have hminF : ∀ i, IsMinimalFace (TauCeti.polyhedron f c) (F_fam i) := fun i ↦
    (isMinimalFace_image_linearEquiv_iff e (TauCeti.polyhedron f c) (F_fam i)).mp
      (by rw [himg, hQ_img i]; exact hminQ i)
  have hcovF : ∀ F₀, IsMinimalFace (TauCeti.polyhedron f c) F₀ → ∃ i, F_fam i = F₀ := by
    intro F₀ hF₀
    obtain ⟨i, hi⟩ := hcovQ (e '' F₀)
      (himg ▸ (isMinimalFace_image_linearEquiv_iff e (TauCeti.polyhedron f c) F₀).mpr hF₀)
    exact ⟨i, by ext x; simp [F_fam, hi]⟩
  have hrec_pre : e.symm '' qpRecession (polyhedronCoordMatrix e f) (emptyConstraintMatrix _) =
      (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) := by
    rw [← image_recessionCone_polyhedron_eq_qpRecession e hne]; ext x; simp
  have hP_pre : TauCeti.polyhedron f c = e.symm '' (e '' TauCeti.polyhedron f c) := by ext x; simp
  refine ⟨s, F_fam, v, hs, fun i j hij ↦ hinjQ (by rw [← hQ_img i, ← hQ_img j, hij]),
    hminF, hcovF, fun i ↦ ⟨w i, hw i, rfl⟩, ?_⟩
  conv_lhs => rw [hP_pre, himg, hdecompQ, image_linearEquiv_add e.symm, hrec_pre]
  refine congrArg (· + (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E)) ?_
  change e.symm.toLinearMap '' convexHull ℝ (Set.range w) = convexHull ℝ (Set.range v)
  rw [e.symm.toLinearMap.image_convexHull]; exact congrArg (convexHull ℝ) (by ext x; simp [v])

/-- A nonempty finite-dimensional polyhedron `TauCeti.polyhedron f c` (`[Finite ι]`) has no extreme
points iff its recession cone contains a nonzero line. -/
theorem extremePoints_polyhedron_eq_empty_iff_exists_line_recession
    (hne : (TauCeti.polyhedron f c).Nonempty) :
    Set.extremePoints ℝ (TauCeti.polyhedron f c) = ∅ ↔
      ∃ d : E, d ≠ 0 ∧ (∀ i, 0 ≤ f i d) ∧ (∀ i, 0 ≤ f i (-d)) := by
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  have himg := image_polyhedron_eq_qpFeasible e f c
  have hext_emp : Set.extremePoints ℝ (TauCeti.polyhedron f c) = ∅ ↔
      Set.extremePoints ℝ (qpFeasible (polyhedronCoordMatrix e f) (-c)
        (emptyConstraintMatrix _) Empty.elim) = ∅ := by
    rw [← himg, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
    refine ⟨fun h y hy ↦ ?_,
      fun h x hx ↦ h (e x) ((mem_extremePoints_image_linearEquiv_iff e).mpr hx)⟩
    obtain ⟨x, rfl⟩ := e.surjective y; exact h x ((mem_extremePoints_image_linearEquiv_iff e).mp hy)
  rw [hext_emp, extremePoints_qpFeasible_eq_empty_iff_exists_line_qpRecession (himg ▸ hne.image e)]
  constructor
  · rintro ⟨w, hw0, hw, hnw⟩
    refine ⟨e.symm w, fun h0 ↦ hw0 (by simpa using congrArg e h0), fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : ((polyhedronCoordMatrix e f)ᵀ *ᵥ w) i ≤ 0 := hw.1 i
      rwa [polyhedronCoordMatrix_transpose_mulVec, neg_nonpos] at hi
    · have hi : ((polyhedronCoordMatrix e f)ᵀ *ᵥ (-w)) i ≤ 0 := hnw.1 i
      rwa [polyhedronCoordMatrix_transpose_mulVec, map_neg, neg_nonpos] at hi
  · rintro ⟨d, hd0, hd, hnd⟩
    have hH : (emptyConstraintMatrix _)ᵀ *ᵥ e d = 0 := funext fun k ↦ k.elim
    refine ⟨e d, fun h0 ↦ hd0 (e.injective (by simpa using h0)), ⟨fun i ↦ ?_, hH⟩,
      ⟨fun i ↦ ?_, by rw [Matrix.mulVec_neg, hH, neg_zero]⟩⟩
    · rw [polyhedronCoordMatrix_transpose_mulVec, e.symm_apply_apply, Pi.zero_apply, neg_nonpos]
      exact hd i
    · rw [← map_neg, polyhedronCoordMatrix_transpose_mulVec, e.symm_apply_apply, Pi.zero_apply,
        neg_nonpos]; exact hnd i

end PolyhedronFiniteDim
end PolyhedronCoords

section RLTTransfers
variable {n m p : Type*} [Fintype n] [Finite m] [Finite p]
  {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}

/-- Minimal-face Minkowski decomposition of a nonempty RLT feasible region `rltFeasible G g H h`. -/
theorem exists_minimalFace_reps_rltFeasible_decomp (hne : (rltFeasible G g H h).Nonempty) :
    ∃ (s : ℕ) (F_fam : Fin s → Set ((n → ℝ) × Matrix.SymmFrobenius n))
      (v : Fin s → (n → ℝ) × Matrix.SymmFrobenius n),
      1 ≤ s ∧ Function.Injective F_fam ∧
      (∀ i, IsMinimalFace (rltFeasible G g H h) (F_fam i)) ∧
      (∀ F₀, IsMinimalFace (rltFeasible G g H h) F₀ → ∃ i, F_fam i = F₀) ∧
      (∀ i, v i ∈ F_fam i) ∧
      rltFeasible G g H h = convexHull ℝ (Set.range v) + rltRecession G g H h := by
  obtain ⟨s, F_fam, v, hs, hinj, hmin, hcov, hv, hdecomp⟩ :=
    exists_minimalFace_reps_polyhedron_decomp (rltFeasible_eq_polyhedron G g H h ▸ hne)
  rw [← rltFeasible_eq_polyhedron G g H h] at hmin hcov hdecomp
  rw [recessionCone_rltFeasible_eq hne] at hdecomp
  exact ⟨s, F_fam, v, hs, hinj, hmin, hcov, hv, hdecomp⟩

/-- A nonempty `rltFeasible G g H h` (`[Finite m] [Finite p]`) is bounded iff
`rltRecession G g H h = {0}`. -/
theorem isBounded_rltFeasible_iff_rltRecession_eq_singleton_zero
    (hne : (rltFeasible G g H h).Nonempty) :
    Bornology.IsBounded (rltFeasible G g H h) ↔ rltRecession G g H h = {0} := by
  constructor
  · intro hbdd; refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr (zero_mem_rltRecession G g H h))
    rw [← recessionCone_rltFeasible_eq hne]
    exact recessionCone_subset_singleton_zero_of_isBounded hbdd hne
  · intro hrec
    obtain ⟨_, _, v, _, _, _, _, _, hdecomp⟩ := exists_minimalFace_reps_rltFeasible_decomp hne
    rw [hdecomp, hrec, show ({0} : Set ((n → ℝ) × Matrix.SymmFrobenius n)) = 0 from rfl, add_zero]
    exact ((Set.finite_range v).isCompact_convexHull ℝ).isBounded

/-- A nonempty `rltFeasible G g H h` has no extreme points iff `rltRecession G g H h` contains a
nonzero line (`w ∈ rltRecession G g H h` and `-w ∈ rltRecession G g H h`). -/
theorem extremePoints_rltFeasible_eq_empty_iff_exists_line_rltRecession
    (hne : (rltFeasible G g H h).Nonempty) :
    Set.extremePoints ℝ (rltFeasible G g H h) = ∅ ↔
      ∃ w : (n → ℝ) × Matrix.SymmFrobenius n,
        w ≠ 0 ∧ w ∈ rltRecession G g H h ∧ -w ∈ rltRecession G g H h := by
  have hne_poly := rltFeasible_eq_polyhedron G g H h ▸ hne
  have hrec_mem (w : (n → ℝ) × Matrix.SymmFrobenius n) :
      (∀ i, 0 ≤ rltConstraintFun G g H h i w) ↔ w ∈ rltRecession G g H h := by
    rw [← mem_recessionCone_polyhedron_iff hne_poly, ← SetLike.mem_coe,
      ← rltFeasible_eq_polyhedron, recessionCone_rltFeasible_eq hne]
  rw [rltFeasible_eq_polyhedron,
    extremePoints_polyhedron_eq_empty_iff_exists_line_recession hne_poly]; simp_rw [hrec_mem]

end RLTTransfers
end PolyhedronAndRLTTransfers

/-! ### RLT recession cone lifting and boundedness equivalence (Lemmas 3.1 and 3.2) -/

section RLTRecessionAndBoundedness

/-- Lifted symmetric matrix direction
$\hat{D} = \hat{x}\hat{d}^\top + \hat{d}\hat{x}^\top + P \hat{K} P^\top \in \mathbb{S}^n$
constructed from `x, d : n → ℝ`, generator matrix `P : Matrix n t ℝ`, and symmetric matrix
`K : Matrix.SymmFrobenius t` (Lemma 3.1). -/
noncomputable def recessionLift {n t : Type*} [Fintype t]
    (x d : n → ℝ) (P : Matrix n t ℝ) (K : Matrix.SymmFrobenius t) :
    Matrix.SymmFrobenius n :=
  (2 : ℝ) • symmCross x d +
    Matrix.SymmFrobenius.ofIsSymm (P * K.toMatrix * Pᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        K.transpose_toMatrix, Matrix.mul_assoc])

lemma recessionLift_def {n t : Type*} [Fintype t]
    (x d : n → ℝ) (P : Matrix n t ℝ) (K : Matrix.SymmFrobenius t) :
    (recessionLift x d P K).toMatrix =
      Matrix.vecMulVec x d + Matrix.vecMulVec d x + P * K.toMatrix * Pᵀ := by
  ext i j
  simp only [recessionLift, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    toMatrix_symmCross_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  ring

/-- Constructing recession directions of $\mathcal{F}$ from recession directions of $F$
(Lemma 3.1): for `d ∈ qpRecession G H`, `x ∈ qpFeasible G g H h`, `P` whose columns lie in
`qpRecession G H`, and entrywise nonnegative `K : Matrix.SymmFrobenius t`, the pair
`(d, recessionLift x d P K)` belongs to `rltRecession G g H h`. -/
theorem recessionLift_mem_rltRecession {n m p t : Type*} [Fintype n] [Fintype t]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {P : Matrix n t ℝ} (hP : ∀ j : t, (fun i ↦ P i j) ∈ qpRecession G H)
    {d : n → ℝ} (hd : d ∈ qpRecession G H)
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h)
    {K : Matrix.SymmFrobenius t} (hK : ∀ j₁ j₂ : t, 0 ≤ K.toMatrix j₁ j₂) :
    (d, recessionLift x d P K) ∈ rltRecession G g H h := by
  have hHP : Hᵀ * P = 0 := by
    ext k j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hP j).2 k
  have hGP_nonpos : ∀ i : m, ∀ j : t, (Gᵀ * P) i j ≤ 0 := fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (hP j).1 i
  refine ⟨hd.1, hd.2, ?_, fun i j ↦ ?_⟩
  · ext k r
    have hmul : Hᵀ * (recessionLift x d P K).toMatrix =
        Hᵀ * Matrix.vecMulVec x d + Hᵀ * Matrix.vecMulVec d x + (Hᵀ * P) * (K.toMatrix * Pᵀ) := by
      rw [recessionLift_def, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.sub_apply, hmul, hHP, Matrix.zero_mul, add_zero]
    have h1 : (Hᵀ * Matrix.vecMulVec x d) k r = h k * d r := by
      have hkx := congrFun hx.2 k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct] at hkx ⊢
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hkx]
    have h2 : (Hᵀ * Matrix.vecMulVec d x) k r = 0 := by
      have hkd := congrFun hd.2 k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct] at hkd ⊢
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hkd]
      simp only [Pi.zero_apply, zero_mul]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, h1, h2, add_zero, sub_self,
      Matrix.zero_apply]
  · have hquad : rltQuadLin G g d (recessionLift x d P K) =
        Matrix.vecMulVec (Gᵀ *ᵥ x - g) (Gᵀ *ᵥ d) + Matrix.vecMulVec (Gᵀ *ᵥ d) (Gᵀ *ᵥ x - g) +
          (Gᵀ * P) * K.toMatrix * (Gᵀ * P)ᵀ := by
      have h1 : Gᵀ * (recessionLift x d P K).toMatrix * G =
          Matrix.vecMulVec (Gᵀ *ᵥ x) (Gᵀ *ᵥ d) + Matrix.vecMulVec (Gᵀ *ᵥ d) (Gᵀ *ᵥ x) +
            (Gᵀ * P) * K.toMatrix * (Gᵀ * P)ᵀ := by
        rw [recessionLift_def, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
        have hv (u w : n → ℝ) : Gᵀ * Matrix.vecMulVec u w * G =
            Matrix.vecMulVec (Gᵀ *ᵥ u) (Gᵀ *ᵥ w) := by
          ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hv, hv, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      ext a b; simp only [rltQuadLin_apply, h1, Matrix.add_apply,
        Matrix.vecMulVec_apply, Pi.sub_apply]; ring
    rw [hquad, Matrix.add_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.sub_apply]
    have ht1 : 0 ≤ ((Gᵀ *ᵥ x) i - g i) * (Gᵀ *ᵥ d) j :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx.1 i)) (hd.1 j)
    have ht2 : 0 ≤ (Gᵀ *ᵥ d) i * ((Gᵀ *ᵥ x) j - g j) :=
      mul_nonneg_of_nonpos_of_nonpos (hd.1 i) (sub_nonpos.mpr (hx.1 j))
    have ht3 : 0 ≤ ((Gᵀ * P) * K.toMatrix * (Gᵀ * P)ᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_nonneg fun j₂ _ ↦ Finset.sum_nonneg fun j₁ _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hp1 : (∑ r, G r i * P r j₁) ≤ 0 := hGP_nonpos i j₁
      have hp2 : (∑ r, G r j * P r j₂) ≤ 0 := hGP_nonpos j j₂
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hp1 (hK j₁ j₂)) hp2
    linarith

/-- Special case `K = 0` of `recessionLift_mem_rltRecession`: for `x ∈ qpFeasible G g H h` and
`d ∈ qpRecession G H`, `(d, (2 : ℝ) • symmCross x d) ∈ rltRecession G g H h`. -/
theorem two_smul_symmCross_mem_rltRecession {n m p : Type*} [Fintype n]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) {d : n → ℝ} (hd : d ∈ qpRecession G H) :
    (d, (2 : ℝ) • symmCross x d) ∈ rltRecession G g H h := by
  have hmem := recessionLift_mem_rltRecession (P := (0 : Matrix n Empty ℝ))
    (fun j ↦ j.elim) hd hx (K := 0) (fun j₁ _ ↦ j₁.elim)
  have heq : recessionLift x d (0 : Matrix n Empty ℝ) 0 = (2 : ℝ) • symmCross x d := by
    ext i j; simp [recessionLift]
  rwa [heq] at hmem

/-- `qpFeasible G g H h` is nonempty and bounded if and only if `rltFeasible G g H h` is nonempty
and bounded (Lemma 3.2). -/
theorem nonempty_and_isBounded_qpFeasible_iff_rltFeasible {n m p : Type*}
    [Fintype n] [Finite m] [Finite p]
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    ((qpFeasible G g H h).Nonempty ∧ Bornology.IsBounded (qpFeasible G g H h)) ↔
      ((rltFeasible G g H h).Nonempty ∧ Bornology.IsBounded (rltFeasible G g H h)) := by
  cases nonempty_fintype m
  cases nonempty_fintype p
  constructor
  · rintro ⟨hne, hbdd⟩
    have hne_rlt : (rltFeasible G g H h).Nonempty := (nonempty_rltFeasible_iff G g H h).mpr hne
    refine ⟨hne_rlt, (isBounded_rltFeasible_iff_rltRecession_eq_singleton_zero hne_rlt).mpr ?_⟩
    have hrec_qp : qpRecession G H = {0} :=
      (isBounded_qpFeasible_iff_qpRecession_eq_singleton_zero hne).mp hbdd
    have hspan := (isBounded_qpFeasible_iff_forall_exists_nonneg_comb hne).mp hbdd
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (zero_mem_rltRecession G g H h))
    rintro ⟨d, D⟩ hrec
    have hd0 : d = 0 := Set.mem_singleton_iff.mp
      (hrec_qp ▸ fst_mem_qpRecession_of_mem_rltRecession hrec)
    rw [Set.mem_singleton_iff, Prod.mk_eq_zero]
    refine ⟨hd0, ?_⟩
    subst hd0
    obtain ⟨_, _, hHD0, hGDG⟩ := mem_rltRecession_iff.mp hrec
    have hHD : Hᵀ * D.toMatrix = 0 := by
      ext k r; simpa [Matrix.vecMulVec] using congrFun (congrFun hHD0 k) r
    have hDH : D.toMatrix * H = 0 := by
      calc D.toMatrix * H
        _ = D.toMatrixᵀ * Hᵀᵀ := by rw [D.transpose_toMatrix, Matrix.transpose_transpose]
        _ = (Hᵀ * D.toMatrix)ᵀ := (Matrix.transpose_mul Hᵀ D.toMatrix).symm
        _ = 0 := by rw [hHD, Matrix.transpose_zero]
    have hGDG_nn : ∀ i j : m, 0 ≤ (Gᵀ * D.toMatrix * G) i j := fun i j ↦ by
      simpa [rltQuadLin_apply] using hGDG i j
    have hquad_nn (z₁ z₂ : n → ℝ) : 0 ≤ z₁ ⬝ᵥ (D.toMatrix *ᵥ z₂) := by
      obtain ⟨u₁, w₁, hu₁, rfl⟩ := hspan z₁
      obtain ⟨u₂, w₂, hu₂, rfl⟩ := hspan z₂
      have hpair : (G *ᵥ u₁ + H *ᵥ w₁) ⬝ᵥ (D.toMatrix *ᵥ (G *ᵥ u₂ + H *ᵥ w₂)) =
          u₁ ⬝ᵥ ((Gᵀ * D.toMatrix * G) *ᵥ u₂) := by
        have hDHw : D.toMatrix *ᵥ (H *ᵥ w₂) = 0 := by
          rw [Matrix.mulVec_mulVec, hDH, Matrix.zero_mulVec]
        have hHDw : (H *ᵥ w₁) ⬝ᵥ (D.toMatrix *ᵥ (G *ᵥ u₂)) = 0 := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hHD,
            Matrix.vecMul_zero, zero_dotProduct]
        rw [Matrix.mulVec_add, hDHw, add_zero, add_dotProduct, hHDw, add_zero,
          Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [hpair]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu₁ i) ?_
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hGDG_nn i j) (hu₂ j)
    classical
    ext a b
    have hpos := hquad_nn (Pi.single a 1) (Pi.single b 1)
    have hneg := hquad_nn (-(Pi.single a 1)) (Pi.single b 1)
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] at hpos hneg
    change D.toMatrix a b = 0
    exact le_antisymm (by linarith) hpos
  · rintro ⟨hne_rlt, hbdd_rlt⟩
    rw [← image_fst_rltFeasible G g H h]
    exact ⟨hne_rlt.image Prod.fst,
      (LipschitzWith.prod_fst (α := n → ℝ) (β := Matrix.SymmFrobenius n)).isBounded_image hbdd_rlt⟩

end RLTRecessionAndBoundedness

end Papers.arxiv_2303_15073
