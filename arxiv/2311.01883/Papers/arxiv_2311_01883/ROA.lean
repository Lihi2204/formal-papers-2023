module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.DichotomicMinmax
public import Papers.arxiv_2311_01883.MultiObjOptPessExistence

/-!
# Pareto-Front Reconstruction and Robust Optimizer's Approach (ROA)

This module formalizes the Section 5 introduction and Section 5.1 (`\label{sec:ROA}`, and
early-stopping upper setless approximation bounds)
of Chlumsky-Harttmann, Schmidt, and Schöbel, *Approaches for Biobjective Integer Linear Robust
Optimization* (`arXiv:2311.01883v1`).

## Main declarations

- **Full Pareto-front reconstruction from extreme supported nondominated points**:
  `Papers.arxiv_2311_01883.robustObj_convex_comb_le`,
  `Papers.arxiv_2311_01883.lem_construct_paretofront_from_esnPoints`.
- **Robust optimizer's approach**:
  `Papers.arxiv_2311_01883.IsROAStep`, `Papers.arxiv_2311_01883.IsROARun`,
  `Papers.arxiv_2311_01883.IsROAExtremeRun`,
  `Papers.arxiv_2311_01883.IsROARun.isMultiOptPessRun`,
  `Papers.arxiv_2311_01883.lem_roa_works_finite`,
  `Papers.arxiv_2311_01883.lem_roa_works_polytope`,
  `Papers.arxiv_2311_01883.exists_roaRun_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_roaExtremeRun_of_isBRO_polytope`,
  `Papers.arxiv_2311_01883.roa_early_stop_upperSetless_bounds`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Sections `\label{sec:Algos}` and
`\label{sec:ROA}`:

- `\label{lem:Construct_Paretofront_from_ESN-Points}`:
  `Papers.arxiv_2311_01883.lem_construct_paretofront_from_esnPoints`.
- `\label{algo:ROA}`: `Papers.arxiv_2311_01883.IsROAStep`,
  `Papers.arxiv_2311_01883.IsROARun`, `Papers.arxiv_2311_01883.IsROAExtremeRun`.
- `\label{lem:ROA-works}`: `Papers.arxiv_2311_01883.lem_roa_works_finite`,
  `Papers.arxiv_2311_01883.lem_roa_works_polytope`,
  `Papers.arxiv_2311_01883.exists_roaRun_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_roaExtremeRun_of_isBRO_polytope`.
- Early-stopping upper setless approximation bounds:
  `Papers.arxiv_2311_01883.roa_early_stop_upperSetless_bounds`.

## Formalization Notes

1. In `arXiv:2311.01883v1`, Lemma `\label{lem:Construct_Paretofront_from_ESN-Points}` writes
   open segments
   `\bigcup_{i=1}^{n-1} \{\lambda y^{(i)} + (1-\lambda) y^{(i+1)} : \lambda \in (0,1)\}`
   without taking the union with the extreme supported points `\cY_{\mathrm{ESN}}` and
   `\cX_{\mathrm{ESE}}` themselves (which are omitted for all `n \ge 1`, and for `n = 1` the union
   over `i = 1, \dots, 0` is empty). We state the exact reconstruction
   `\mathcal{Y}_{\mathrm{N}} = \mathrm{range}(y) \cup \bigcup_{i < r - 1} (y_i, y_{i+1})`
   (i.e. `lowerBoundarySet y`) and the corresponding representative set
   `Set.range x ∪ ⋃ j, openSegment ℝ (x j) (x (j + 1))`.
2. Lemma `\label{lem:ROA-works}`(ii) claims at most `|\ext(\cU)|` iterations without requiring
   `\cU^{(0)} \cap \ext(\cU) \neq \emptyset`; when `\cU^{(0)} \cap \ext(\cU) = \emptyset`, `ROA`
   can take `|\ext(\cU)| + 1` outer iterations. Both the sharp general bound
   `K + 1 ≤ (U.extremePoints ℝ).ncard + 1` and the `(U₀ ∩ U.extremePoints ℝ).Nonempty` bound
   `K + 1 ≤ (U.extremePoints ℝ).ncard` are proved below.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set
open scoped Pointwise

/-! ### Pareto-front reconstruction (`lem:Construct_Paretofront_from_ESN-Points`) -/

section ParetoReconstruction

/-- Sublinearity of `robustObj f U` on convex combinations when `f · ξ i` is `ℝ`-linear in `x`
for every `ξ ∈ U`, `U` is nonempty, and `f x₁ · i`, `f x₂ · i` are bounded above on `U`. -/
theorem robustObj_convex_comb_le {n m : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU_ne : U.Nonempty) (hlin : ∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i))
    {x₁ x₂ : Fin n → ℝ}
    (hbdd₁ : ∀ i, BddAbove ((fun ξ ↦ f x₁ ξ i) '' U))
    (hbdd₂ : ∀ i, BddAbove ((fun ξ ↦ f x₂ ξ i) '' U))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    robustObj f U (a • x₁ + b • x₂) ≤ a • robustObj f U x₁ + b • robustObj f U x₂ := by
  intro i
  rw [robustObj_apply]
  refine csSup_le (hU_ne.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  have hlin_eq : f (a • x₁ + b • x₂) ξ i = a * f x₁ ξ i + b * f x₂ ξ i := by
    rw [(hlin ξ hξ i).map_add, (hlin ξ hξ i).map_smul, (hlin ξ hξ i).map_smul,
      smul_eq_mul, smul_eq_mul]
  rw [hlin_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_robustObj_of_mem (hbdd₁ i) hξ) ha)
    (mul_le_mul_of_nonneg_left (le_robustObj_of_mem (hbdd₂ i) hξ) hb)

/-- Lemma `lem:Construct_Paretofront_from_ESN-Points` (repaired to include extreme supported
endpoints and `r = 1`): for a continuous-decision (`k = 0`, `X = P` polytope) `(BRO)` problem
`IsBRO P 0 U f`, if `y : Fin r → Fin 2 → ℝ` enumerates
`extremeSupportedNondominatedSet (robustObj f U '' P)` with `StrictMono (fun i ↦ y i 0)` and
`x : Fin r → Fin n → ℝ` satisfies `∀ i, x i ∈ P ∧ robustObj f U (x i) = y i`, then:
(i) every convex combination `(1 - t) • x ⟨j, _⟩ + t • x ⟨j + 1, hj⟩` (`t ∈ Ioo 0 1`) lies in `P`,
has objective value `(1 - t) • y ⟨j, _⟩ + t • y ⟨j + 1, hj⟩`, and is Pareto efficient;
(ii) `paretoFrontSet (robustObj f U '' P) = lowerBoundarySet y`
(`= Set.range y ∪ ⋃ j hj, openSegment ℝ (y ⟨j, _⟩) (y ⟨j + 1, hj⟩)`); and
(iii) `Set.range x ∪ ⋃ j : Fin (r - 1), openSegment ℝ (x ⟨j.1, _⟩) (x ⟨j.1 + 1, _⟩)`
is a representative set of Pareto efficient solutions for `BRO(U)`. -/
theorem lem_construct_paretofront_from_esnPoints {n m r : ℕ} {P : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P 0 U f) {y : Fin r → Fin 2 → ℝ} {x : Fin r → Fin n → ℝ}
    (hy_range : Set.range y = extremeSupportedNondominatedSet (robustObj f U '' P))
    (hy_mono : StrictMono (fun i ↦ y i 0))
    (hx_spec : ∀ i : Fin r, x i ∈ P ∧ robustObj f U (x i) = y i) :
    (∀ (j : ℕ) (hj : j + 1 < r) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      let x_t := (1 - t) • x ⟨j, by omega⟩ + t • x ⟨j + 1, hj⟩
      let y_t := (1 - t) • y ⟨j, by omega⟩ + t • y ⟨j + 1, hj⟩
      x_t ∈ P ∧ robustObj f U x_t = y_t ∧ IsEfficient P (robustObj f U) x_t) ∧
    paretoFrontSet (robustObj f U '' P) = lowerBoundarySet y ∧
    IsRepresentativeSet P (robustObj f U)
      (Set.range x ∪
        ⋃ j : Fin (r - 1), openSegment ℝ (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) := by
  have hbro' := isBRO_iff.mp hbro
  have hfin_obj := isBROFiniteObj_iff.mp hbro.isBROFiniteObj
  let Y := robustObj f U '' P
  have hP_eq : broFeasibleSet P 0 = P := broFeasibleSet_zero P
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2) (P ×ˢ U) := by
    rw [← hP_eq]
    exact continuousOn_prod_of_isLinearMap_continuousOn hfin_obj.1 hfin_obj.2
  have hY_comp : IsCompact Y := hbro'.1.isCompact.image_of_continuousOn
    (continuousOn_robustObj_of_isCompact hbro.nonempty_U hbro.isCompact_U hjoint)
  have hY_ne : Y.Nonempty := (hP_eq ▸ hbro.feasible_nonempty).image (robustObj f U)
  have hESN_fin : (extremeSupportedNondominatedSet Y).Finite := by
    rw [← hy_range]
    exact Set.finite_range y
  have hESN_ne : (extremeSupportedNondominatedSet Y).Nonempty :=
    exists_mem_extremeSupportedNondominatedSet_of_isCompact hY_ne hY_comp
  have hr : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have hemp : extremeSupportedNondominatedSet Y = ∅ := by
      rw [← hy_range, Set.range_eq_empty_iff]
      exact Fin.isEmpty
    exact hESN_ne.ne_empty hemp
  have hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) +
      {d : Fin 2 → ℝ | (0 : Fin 2 → ℝ) ≤ d} :=
    subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne
  have hbdd : ∀ z ∈ P, ∀ i, BddAbove ((fun ξ ↦ f z ξ i) '' U) := fun z hz i ↦
    hbro.isCompact_U.bddAbove_image (hfin_obj.2 z (hP_eq.symm ▸ hz) i)
  have hseg_prop : ∀ (j : ℕ) (hj : j + 1 < r) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      let x_t := (1 - t) • x ⟨j, by omega⟩ + t • x ⟨j + 1, hj⟩
      let y_t := (1 - t) • y ⟨j, by omega⟩ + t • y ⟨j + 1, hj⟩
      x_t ∈ P ∧ robustObj f U x_t = y_t ∧ IsEfficient P (robustObj f U) x_t := by
    intro j hj t ht
    dsimp only
    let x_t := (1 - t) • x ⟨j, by omega⟩ + t • x ⟨j + 1, hj⟩
    let y_t := (1 - t) • y ⟨j, by omega⟩ + t • y ⟨j + 1, hj⟩
    have hx_t_mem : x_t ∈ P :=
      hbro'.1.convex (hx_spec _).1 (hx_spec _).1 (by linarith [ht.2]) ht.1.le
        (sub_add_cancel _ _)
    have hrob_le : robustObj f U x_t ≤ y_t := by
      have hsub := robustObj_convex_comb_le hbro.nonempty_U hfin_obj.1
        (hbdd _ (hx_spec ⟨j, by omega⟩).1) (hbdd _ (hx_spec ⟨j + 1, hj⟩).1)
        (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1.le
      rwa [(hx_spec ⟨j, by omega⟩).2, (hx_spec ⟨j + 1, hj⟩).2] at hsub
    have hr2 : 2 ≤ r := by omega
    have hyt_seg : y_t ∈ segment ℝ (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) :=
      ⟨1 - t, t, by linarith [ht.2], ht.1.le, sub_add_cancel _ _, rfl⟩
    obtain ⟨hcn_pos, hmin_cn⟩ :=
      isMinOn_chordNormal_convexHull_add_nonneg hr2 hy_range hy_mono hHull hj hyt_seg
    have hrob_mem_hull : robustObj f U x_t ∈
        convexHull ℝ (Set.range y) + {d : Fin 2 → ℝ | 0 ≤ d} := by
      rw [hy_range]
      exact hHull ⟨x_t, hx_t_mem, rfl⟩
    have hdot_ge : ∑ i, chordNormal (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) i * y_t i ≤
        ∑ i, chordNormal (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) i * robustObj f U x_t i :=
      hmin_cn hrob_mem_hull
    have hrob_eq : robustObj f U x_t = y_t := by
      ext i
      by_contra hne
      have hlt_i : robustObj f U x_t i < y_t i := lt_of_le_of_ne (hrob_le i) hne
      have hsum_lt :
          ∑ l : Fin 2, chordNormal (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) l * robustObj f U x_t l <
          ∑ l : Fin 2, chordNormal (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) l * y_t l :=
        Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (hrob_le l) (hcn_pos l).le)
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt_i (hcn_pos i)⟩
      linarith
    have heff : IsEfficient P (robustObj f U) x_t := by
      refine ⟨hx_t_mem, fun x' hx' hlt ↦ ?_⟩
      have hx'_hull : robustObj f U x' ∈
          convexHull ℝ (Set.range y) + {d : Fin 2 → ℝ | 0 ≤ d} := by
        rw [hy_range]
        exact hHull ⟨x', hx', rfl⟩
      have hdot_lt :
          ∑ l, chordNormal (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) l * robustObj f U x' l <
          ∑ l, chordNormal (y ⟨j, by omega⟩) (y ⟨j + 1, hj⟩) l * y_t l := by
        rw [← hrob_eq]
        obtain ⟨i₀, hi₀⟩ := (Pi.lt_def.mp hlt).2
        exact Finset.sum_lt_sum
          (fun l _ ↦ mul_le_mul_of_nonneg_left ((Pi.lt_def.mp hlt).1 l) (hcn_pos l).le)
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hcn_pos i₀)⟩
      exact absurd (hmin_cn hx'_hull) (not_le_of_gt hdot_lt)
    exact ⟨hx_t_mem, hrob_eq, heff⟩
  have hlb_sub_pf : lowerBoundarySet y ⊆ paretoFrontSet Y := by
    by_cases hr1 : r = 1
    · subst hr1
      rw [lowerBoundarySet_one]
      rintro _ rfl
      exact extremeSupportedNondominatedSet_subset_paretoFrontSet Y (hy_range ▸ ⟨0, rfl⟩)
    · have hr2 : 2 ≤ r := by omega
      rw [lowerBoundarySet_eq_range_union_openSegment hr2]
      rintro z (⟨i, rfl⟩ | hz)
      · exact extremeSupportedNondominatedSet_subset_paretoFrontSet Y (hy_range ▸ ⟨i, rfl⟩)
      · rw [Set.mem_iUnion] at hz
        obtain ⟨j, hz_open⟩ := hz
        have hj : j.1 + 1 < r := by omega
        rw [openSegment_eq_image] at hz_open
        obtain ⟨t, ht, rfl⟩ := hz_open
        obtain ⟨_, hrob_eq, heff⟩ := hseg_prop j.1 hj ht
        rw [← paretoFront_eq_paretoFrontSet]
        exact mem_paretoFront_iff.mpr ⟨_, heff, hrob_eq⟩
  have hpf_sub_lb : paretoFrontSet Y ⊆ lowerBoundarySet y := by
    intro z hz
    obtain ⟨u, hu, d, hd, hzd⟩ := hHull hz.1
    rw [← hy_range] at hu
    obtain ⟨w, hw_lb, hw_le, -⟩ :=
      exists_mem_lowerBoundarySet_le_of_mem_convexHull hr hy_range hy_mono hHull hu
    have hw_le_z : w ≤ z := by
      rw [← hzd]
      exact hw_le.trans (le_add_of_nonneg_right hd)
    have hw_eq : w = z := by
      by_contra hne
      exact hz.2 w (hlb_sub_pf hw_lb).1 (lt_of_le_of_ne hw_le_z hne)
    rwa [← hw_eq]
  have hpf_eq : paretoFrontSet Y = lowerBoundarySet y :=
    Set.Subset.antisymm hpf_sub_lb hlb_sub_pf
  have hrep : IsRepresentativeSet P (robustObj f U)
      (Set.range x ∪
        ⋃ j : Fin (r - 1), openSegment ℝ (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) := by
    rw [isRepresentativeSet_iff, paretoFront_eq_paretoFrontSet, hpf_eq]
    by_cases hr1 : r = 1
    · subst hr1
      rw [lowerBoundarySet_one]
      have hemp_u : (⋃ j : Fin (1 - 1),
          openSegment ℝ (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) = ∅ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro j; exact Fin.elim0 j
      rw [hemp_u, Set.union_empty]
      refine ⟨by rintro _ ⟨i, rfl⟩; exact (hx_spec i).1, ?_⟩
      ext z
      simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff, exists_exists_eq_and]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Fin.eq_zero i, (hx_spec 0).2]
      · rintro rfl
        exact ⟨0, (hx_spec 0).2⟩
    · have hr2 : 2 ≤ r := by omega
      rw [lowerBoundarySet_eq_range_union_openSegment hr2]
      refine ⟨?_, ?_⟩
      · rintro z (⟨i, rfl⟩ | hz)
        · exact (hx_spec i).1
        · rw [Set.mem_iUnion] at hz
          obtain ⟨j, hz_open⟩ := hz
          rw [openSegment_eq_image] at hz_open
          obtain ⟨t, ht, rfl⟩ := hz_open
          exact (hseg_prop j.1 (by omega) ht).1
      · ext z
        simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_iUnion]
        constructor
        · rintro ⟨w, ⟨i, rfl⟩ | ⟨j, hw_open⟩, rfl⟩
          · exact Or.inl ⟨i, (hx_spec i).2.symm⟩
          · rw [openSegment_eq_image] at hw_open
            obtain ⟨t, ht, rfl⟩ := hw_open
            refine Or.inr ⟨j, ?_⟩
            rw [openSegment_eq_image]
            exact ⟨t, ht, (hseg_prop j.1 (by omega) ht).2.1.symm⟩
        · rintro (⟨i, rfl⟩ | ⟨j, hz_open⟩)
          · exact ⟨x i, Or.inl ⟨i, rfl⟩, (hx_spec i).2⟩
          · rw [openSegment_eq_image] at hz_open
            obtain ⟨t, ht, rfl⟩ := hz_open
            refine ⟨(1 - t) • x ⟨j.1, by omega⟩ + t • x ⟨j.1 + 1, by omega⟩,
              Or.inr ⟨j, ?_⟩, (hseg_prop j.1 (by omega) ht).2.1⟩
            rw [openSegment_eq_image]
            exact ⟨t, ht, rfl⟩
  exact ⟨hseg_prop, hpf_eq, hrep⟩

end ParetoReconstruction

/-! ### Robust optimizer's approach (`algo:ROA`, `lem:ROA-works`) -/

section ROA

/-- One outer iteration of Algorithm `algo:ROA` on `BRO(U)`: at scenario set `U_k`, solve
`BRO(U_k)` via a terminating dichotomic search run `(L_sub, Y_sub, X_sub, T_sub)`, filter
`Y_k = dichotomicCornerFilter (Y_sub T_sub)` and
`R_k = {x ∈ X_sub T_sub | robustObj f U_k x ∈ dichotomicCornerFilter (Y_sub T_sub)}`,
and augment `U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i}` with worst-case scenarios
`ξ_k x i ∈ U`. -/
def IsROAStep {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ)
    (U_k U_next : Set (Fin m → ℝ)) (R_k : Set (Fin n → ℝ))
    (Y_k : Set (Fin 2 → ℝ)) (ξ_k : (Fin n → ℝ) → Fin 2 → Fin m → ℝ) : Prop :=
  ∃ (T_sub : ℕ) (L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y_sub : ℕ → Finset (Fin 2 → ℝ)) (X_sub : ℕ → Finset (Fin n → ℝ)),
    IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U_k) L_sub Y_sub X_sub T_sub ∧
    R_k = {x ∈ (X_sub T_sub : Set (Fin n → ℝ)) |
      robustObj f U_k x ∈ dichotomicCornerFilter (Y_sub T_sub)} ∧
    Y_k = (dichotomicCornerFilter (Y_sub T_sub) : Set (Fin 2 → ℝ)) ∧
    (∀ x ∈ R_k, ∀ i, ξ_k x i ∈ U ∧ IsMaxOn (fun ξ ↦ f x ξ i) U (ξ_k x i)) ∧
    U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i}

/-- Definitional equality for `Papers.arxiv_2311_01883.IsROAStep`. -/
theorem isROAStep_def {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ)
    (U_k U_next : Set (Fin m → ℝ)) (R_k : Set (Fin n → ℝ))
    (Y_k : Set (Fin 2 → ℝ)) (ξ_k : (Fin n → ℝ) → Fin 2 → Fin m → ℝ) :
    IsROAStep P k_int U f U_k U_next R_k Y_k ξ_k =
      ∃ (T_sub : ℕ) (L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (Y_sub : ℕ → Finset (Fin 2 → ℝ)) (X_sub : ℕ → Finset (Fin n → ℝ)),
        IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U_k) L_sub Y_sub X_sub T_sub ∧
        R_k = {x ∈ (X_sub T_sub : Set (Fin n → ℝ)) |
          robustObj f U_k x ∈ dichotomicCornerFilter (Y_sub T_sub)} ∧
        Y_k = (dichotomicCornerFilter (Y_sub T_sub) : Set (Fin 2 → ℝ)) ∧
        (∀ x ∈ R_k, ∀ i, ξ_k x i ∈ U ∧ IsMaxOn (fun ξ ↦ f x ξ i) U (ξ_k x i)) ∧
        U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i} := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsROAStep`. -/
@[simp, grind =]
theorem isROAStep_iff {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U_k U_next : Set (Fin m → ℝ)} {R_k : Set (Fin n → ℝ)}
    {Y_k : Set (Fin 2 → ℝ)} {ξ_k : (Fin n → ℝ) → Fin 2 → Fin m → ℝ} :
    IsROAStep P k_int U f U_k U_next R_k Y_k ξ_k ↔
      ∃ (T_sub : ℕ) (L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (Y_sub : ℕ → Finset (Fin 2 → ℝ)) (X_sub : ℕ → Finset (Fin n → ℝ)),
        IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U_k) L_sub Y_sub X_sub T_sub ∧
        R_k = {x ∈ (X_sub T_sub : Set (Fin n → ℝ)) |
          robustObj f U_k x ∈ dichotomicCornerFilter (Y_sub T_sub)} ∧
        Y_k = (dichotomicCornerFilter (Y_sub T_sub) : Set (Fin 2 → ℝ)) ∧
        (∀ x ∈ R_k, ∀ i, ξ_k x i ∈ U ∧ IsMaxOn (fun ξ ↦ f x ξ i) U (ξ_k x i)) ∧
        U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i} := by exact Iff.rfl

/-- Every `IsROAStep` on a `(BRO)` instance with nonempty finite `U_k ⊆ U` is an instance of
`IsMultiOptPessStep`. -/
theorem IsROAStep.isMultiOptPessStep {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U_k U_next : Set (Fin m → ℝ)} {R_k : Set (Fin n → ℝ)}
    {Y_k : Set (Fin 2 → ℝ)} {ξ_k : (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    (hbro : IsBRO P k_int U f) (hsub : U_k ⊆ U) (hUk_fin : U_k.Finite) (hUk_ne : U_k.Nonempty)
    (hstep : IsROAStep P k_int U f U_k U_next R_k Y_k ξ_k) :
    IsMultiOptPessStep (broFeasibleSet P k_int) U f U_k U_next R_k Y_k ξ_k := by
  have hbro' := isBRO_iff.mp hbro
  have hfin_obj := isBROFiniteObj_iff.mp hbro.isBROFiniteObj
  obtain ⟨T_sub, L_sub, Y_sub, X_sub, hrun_sub, hRk, hYk, hpess, hnext⟩ := isROAStep_iff.mp hstep
  have hf_k : IsBROFiniteObj (broFeasibleSet P k_int) U_k f :=
    isBROFiniteObj_iff.mpr ⟨fun ξ hξ i ↦ hfin_obj.1 ξ (hsub hξ) i,
      fun x hx i ↦ (hfin_obj.2 x hx i).mono hsub⟩
  have hcorr := lem_dichotomicSearch_bro_finiteU hbro'.1 hbro'.2.1 hbro.feasible_nonempty
    hUk_fin hUk_ne hf_k hrun_sub
  have hRk_fin : R_k.Finite := by
    rw [hRk]
    exact (X_sub T_sub).finite_toSet.subset fun x hx ↦ hx.1
  have hYk_eq : Y_k = robustObj f U_k '' R_k := by
    rw [hYk, hcorr.2.2.1, ← hcorr.2.2.2.1.image_eq, hRk]
  exact isMultiOptPessStep_iff.mpr ⟨hRk_fin, hRk ▸ hcorr.2.2.2.1, hYk_eq, hpess, hnext⟩

/-- A terminating `0`-indexed run of Algorithm `algo:ROA` starting from a nonempty finite scenario
subset `U₀ ⊆ U`. -/
def IsROARun {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
    (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (K : ℕ) : Prop :=
  U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
    (∀ k ≤ K, IsROAStep P k_int U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k)) ∧
    (∀ k < K, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x) ∧
    (∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x)

/-- Definitional equality for `Papers.arxiv_2311_01883.IsROARun`. -/
theorem isROARun_def {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
    (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (K : ℕ) :
    IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K =
      (U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
        (∀ k ≤ K, IsROAStep P k_int U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k)) ∧
        (∀ k < K, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x) ∧
        (∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x)) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsROARun`. -/
@[simp, grind =]
theorem isROARun_iff {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {U_seq : ℕ → Set (Fin m → ℝ)} {R_seq : ℕ → Set (Fin n → ℝ)}
    {Y_seq : ℕ → Set (Fin 2 → ℝ)} {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    {K : ℕ} :
    IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ↔
      U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
        (∀ k ≤ K, IsROAStep P k_int U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k)) ∧
        (∀ k < K, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x) ∧
        (∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x) := by exact Iff.rfl

/-- An extreme-point run of `algo:ROA` in which every pessimization call returns an extreme point
of `U`. -/
def IsROAExtremeRun {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
    (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (K : ℕ) : Prop :=
  IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
    ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ U.extremePoints ℝ

/-- Definitional equality for `Papers.arxiv_2311_01883.IsROAExtremeRun`. -/
theorem isROAExtremeRun_def {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
    (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ)
    (K : ℕ) :
    IsROAExtremeRun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K =
      (IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ U.extremePoints ℝ) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsROAExtremeRun`. -/
@[simp, grind =]
theorem isROAExtremeRun_iff {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {U_seq : ℕ → Set (Fin m → ℝ)} {R_seq : ℕ → Set (Fin n → ℝ)}
    {Y_seq : ℕ → Set (Fin 2 → ℝ)} {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ}
    {K : ℕ} :
    IsROAExtremeRun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ↔
      IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ U.extremePoints ℝ := by exact Iff.rfl

/-- Every `IsROARun` on a `(BRO)` instance `IsBRO P k_int U f` is an `IsMultiOptPessRun`. -/
theorem IsROARun.isMultiOptPessRun {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)} {U_seq : ℕ → Set (Fin m → ℝ)}
    {R_seq : ℕ → Set (Fin n → ℝ)} {Y_seq : ℕ → Set (Fin 2 → ℝ)}
    {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ} {K : ℕ}
    (hbro : IsBRO P k_int U f)
    (hrun : IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    IsMultiOptPessRun (broFeasibleSet P k_int) U f U₀ U_seq R_seq Y_seq ξ_seq K := by
  have hrun' := isROARun_iff.mp hrun
  have hinv : ∀ k ≤ K, U_seq k ⊆ U ∧ (U_seq k).Finite ∧ (U_seq k).Nonempty ∧
      IsMultiOptPessStep (broFeasibleSet P k_int) U f (U_seq k) (U_seq (k + 1))
        (R_seq k) (Y_seq k) (ξ_seq k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hstep0 := (hrun'.2.2.2.2.1 0 hk).isMultiOptPessStep hbro
        (hrun'.1 ▸ hrun'.2.2.2.1) (hrun'.1 ▸ hrun'.2.1) (hrun'.1 ▸ hrun'.2.2.1)
      exact ⟨hrun'.1 ▸ hrun'.2.2.2.1, hrun'.1 ▸ hrun'.2.1, hrun'.1 ▸ hrun'.2.2.1, hstep0⟩
    | succ k ih =>
      intro hk
      obtain ⟨hsub_k, hfin_k, hne_k, hstep_k⟩ := ih (Nat.le_of_succ_le hk)
      rw [isMultiOptPessStep_iff] at hstep_k
      have hadd_eq :
          {ξ | ∃ x ∈ R_seq k, ∃ i, ξ = ξ_seq k x i} =
            (fun p : (Fin n → ℝ) × Fin 2 ↦ ξ_seq k p.1 p.2) ''
              (R_seq k ×ˢ (Set.univ : Set (Fin 2))) := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
          Prod.exists]
        exact ⟨fun ⟨x, hx, i, h⟩ ↦ ⟨x, i, hx, h.symm⟩, fun ⟨x, i, hx, h⟩ ↦ ⟨x, hx, i, h.symm⟩⟩
      have hsub_s : U_seq (k + 1) ⊆ U := by
        rw [hstep_k.2.2.2.2]
        refine Set.union_subset hsub_k ?_
        rintro _ ⟨x, hxR, i, rfl⟩
        exact (hstep_k.2.2.2.1 x hxR i).1
      have hfin_s : (U_seq (k + 1)).Finite := by
        rw [hstep_k.2.2.2.2, hadd_eq]
        exact hfin_k.union ((hstep_k.1.prod Set.finite_univ).image _)
      have hne_s : (U_seq (k + 1)).Nonempty := by
        rw [hstep_k.2.2.2.2]
        exact hne_k.mono Set.subset_union_left
      exact ⟨hsub_s, hfin_s, hne_s,
        (hrun'.2.2.2.2.1 (k + 1) hk).isMultiOptPessStep hbro hsub_s hfin_s hne_s⟩
  exact isMultiOptPessRun_iff.mpr ⟨hrun'.1, hrun'.2.1, hrun'.2.2.1, hrun'.2.2.2.1,
    fun k hk ↦ (hinv k hk).2.2.2, hrun'.2.2.2.2.2.1, hrun'.2.2.2.2.2.2⟩

/-- Part (i) of Lemma `lem:ROA-works`: for a `(BRO)` instance with nonempty finite `U`, any
terminating run of `algo:ROA` returns an extreme supported representative set and the exact set of
extreme supported nondominated points of `BRO(U)` in at most `U.ncard` iterations. -/
theorem lem_roa_works_finite {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)} {U_seq : ℕ → Set (Fin m → ℝ)}
    {R_seq : ℕ → Set (Fin n → ℝ)} {Y_seq : ℕ → Set (Fin 2 → ℝ)}
    {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ} {K : ℕ}
    (hbro : IsBRO P k_int U f) (hU_fin : U.Finite)
    (hrun : IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int) ∧
      K + 1 ≤ U.ncard := by
  have hm := hrun.isMultiOptPessRun hbro
  have hcorr := lem_optPessMultiobjective_of_isBRO hbro hm
  have hrun' := isROARun_iff.mp hrun
  have hpos : 1 ≤ U₀.ncard := (Set.ncard_pos hrun'.2.1).mpr hrun'.2.2.1
  have hcardK := hm.add_le_ncard K le_rfl
  have hle_U : (U_seq K).ncard ≤ U.ncard :=
    Set.ncard_le_ncard (hm.subset_U K (Nat.le_succ K)) hU_fin
  exact ⟨hcorr.2.2.1, hcorr.2.2.2, by omega⟩

/-- Part (ii) of Lemma `lem:ROA-works`: for any `(BRO)` instance `IsBRO P k_int U f`, any
extreme-point run of `algo:ROA` returns an extreme supported representative set and image of
`BRO(U)` in at most `(U.extremePoints ℝ).ncard + 1` iterations, and in at most
`(U.extremePoints ℝ).ncard` iterations when `(U₀ ∩ U.extremePoints ℝ).Nonempty`. -/
theorem lem_roa_works_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)} {U_seq : ℕ → Set (Fin m → ℝ)}
    {R_seq : ℕ → Set (Fin n → ℝ)} {Y_seq : ℕ → Set (Fin 2 → ℝ)}
    {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ} {K : ℕ}
    (hbro : IsBRO P k_int U f)
    (hrun : IsROAExtremeRun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hrun' := isROAExtremeRun_iff.mp hrun
  have hextrun : IsMultiOptPessExtremeRun (broFeasibleSet P k_int) U f
      U₀ U_seq R_seq Y_seq ξ_seq K :=
    isMultiOptPessExtremeRun_iff.mpr ⟨hrun'.1.isMultiOptPessRun hbro, hrun'.2⟩
  have hcorr := lem_optPessMultiobjective_extreme_of_isBRO hbro hextrun
  exact ⟨hcorr.2.2.1, hcorr.2.2.2.1, hcorr.2.2.2.2.1, hcorr.2.2.2.2.2⟩

private lemma exists_roaRun_in_finite_pessSet {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U S : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)}
    (hbro : IsBRO P k_int U f) (hS_sub : S ⊆ U) (hS_fin : S.Finite)
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hpess : ∀ x ∈ broFeasibleSet P k_int, ∀ i, ∃ ξ ∈ S, IsMaxOn (fun η ↦ f x η i) U ξ) :
    ∃ (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ) (K : ℕ),
      IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ S := by
  classical
  have hbro' := isBRO_iff.mp hbro
  have hfin_obj := isBROFiniteObj_iff.mp hbro.isBROFiniteObj
  let X := broFeasibleSet P k_int
  let Sub := {W : Set (Fin m → ℝ) // W ⊆ U ∧ W.Finite ∧ W.Nonempty}
  let ξ₀ : Fin m → ℝ := hU₀_ne.some
  let hDich : ∀ W : Sub,
      ∃ (T_sub : ℕ) (L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (Y_sub : ℕ → Finset (Fin 2 → ℝ)) (X_sub : ℕ → Finset (Fin n → ℝ)),
        IsDichotomicRun X (robustObj f W.1) L_sub Y_sub X_sub T_sub := fun W ↦ by
    have hfW : IsBROFiniteObj X W.1 f :=
      isBROFiniteObj_iff.mpr ⟨fun ξ hξ i ↦ hfin_obj.1 ξ (W.2.1 hξ) i,
        fun x hx i ↦ (hfin_obj.2 x hx i).mono W.2.1⟩
    exact exists_dichotomicRun_bro_finiteU hbro'.1 hbro'.2.1 hbro.feasible_nonempty
      W.2.2.1 W.2.2.2 hfW
  let nextTuple : Sub → Sub × Set (Fin n → ℝ) × Set (Fin 2 → ℝ) ×
      ((Fin n → ℝ) → Fin 2 → Fin m → ℝ) := fun W ↦
    let T_sub := (hDich W).choose
    let Y_sub := (hDich W).choose_spec.choose_spec.choose
    let X_sub := (hDich W).choose_spec.choose_spec.choose_spec.choose
    let R : Set (Fin n → ℝ) := {x ∈ (X_sub T_sub : Set (Fin n → ℝ)) |
      robustObj f W.1 x ∈ dichotomicCornerFilter (Y_sub T_sub)}
    let Y : Set (Fin 2 → ℝ) := (dichotomicCornerFilter (Y_sub T_sub) : Set (Fin 2 → ℝ))
    let ξ : (Fin n → ℝ) → Fin 2 → Fin m → ℝ := fun x i ↦
      if hx : x ∈ X then (hpess x hx i).choose else ξ₀
    have hR_fin : R.Finite := (X_sub T_sub).finite_toSet.subset fun x hx ↦ hx.1
    have hR_sub : R ⊆ X := by
      have hfW : IsBROFiniteObj X W.1 f :=
        isBROFiniteObj_iff.mpr ⟨fun ξ hξ i ↦ hfin_obj.1 ξ (W.2.1 hξ) i,
          fun x hx i ↦ (hfin_obj.2 x hx i).mono W.2.1⟩
      have hcorr := lem_dichotomicSearch_bro_finiteU hbro'.1 hbro'.2.1 hbro.feasible_nonempty
        W.2.2.1 W.2.2.2 hfW (hDich W).choose_spec.choose_spec.choose_spec.choose_spec
      exact hcorr.2.2.2.1.subset
    have hadd_eq :
        {η | ∃ x ∈ R, ∃ i, η = ξ x i} =
          (fun p : (Fin n → ℝ) × Fin 2 ↦ ξ p.1 p.2) '' (R ×ˢ (Set.univ : Set (Fin 2))) := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
        Prod.exists]
      exact ⟨fun ⟨x, hx, i, h⟩ ↦ ⟨x, i, hx, h.symm⟩, fun ⟨x, i, hx, h⟩ ↦ ⟨x, hx, i, h.symm⟩⟩
    have hadd_sub : {η | ∃ x ∈ R, ∃ i, η = ξ x i} ⊆ U := by
      rintro _ ⟨x, hxR, i, rfl⟩
      have hxX : x ∈ X := hR_sub hxR
      simpa only [ξ, hxX, ↓reduceDIte] using hS_sub (hpess x hxX i).choose_spec.1
    have hadd_fin : {η | ∃ x ∈ R, ∃ i, η = ξ x i}.Finite := by
      rw [hadd_eq]
      exact (hR_fin.prod Set.finite_univ).image _
    (⟨W.1 ∪ {η | ∃ x ∈ R, ∃ i, η = ξ x i},
      Set.union_subset W.2.1 hadd_sub, W.2.2.1.union hadd_fin,
      W.2.2.2.mono Set.subset_union_left⟩,
      R, Y, ξ)
  let W_seq : ℕ → Sub := Nat.rec ⟨U₀, hU₀_sub, hU₀_fin, hU₀_ne⟩ fun _ W ↦ (nextTuple W).1
  let U_seq : ℕ → Set (Fin m → ℝ) := fun k ↦ (W_seq k).1
  let R_seq : ℕ → Set (Fin n → ℝ) := fun k ↦ (nextTuple (W_seq k)).2.1
  let Y_seq : ℕ → Set (Fin 2 → ℝ) := fun k ↦ (nextTuple (W_seq k)).2.2.1
  let ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ := fun k ↦ (nextTuple (W_seq k)).2.2.2
  have hstep_all : ∀ k : ℕ,
      IsROAStep P k_int U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k) ∧
      ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ S := fun k ↦ by
    let W := W_seq k
    have hfW : IsBROFiniteObj X W.1 f :=
      isBROFiniteObj_iff.mpr ⟨fun ξ hξ i ↦ hfin_obj.1 ξ (W.2.1 hξ) i,
        fun x hx i ↦ (hfin_obj.2 x hx i).mono W.2.1⟩
    have hrun_sub := (hDich W).choose_spec.choose_spec.choose_spec.choose_spec
    have hcorr := lem_dichotomicSearch_bro_finiteU hbro'.1 hbro'.2.1 hbro.feasible_nonempty
      W.2.2.1 W.2.2.2 hfW hrun_sub
    have hR_sub : R_seq k ⊆ X := hcorr.2.2.2.1.subset
    refine ⟨isROAStep_iff.mpr ⟨(hDich W).choose, (hDich W).choose_spec.choose,
      (hDich W).choose_spec.choose_spec.choose,
      (hDich W).choose_spec.choose_spec.choose_spec.choose,
      hrun_sub, rfl, rfl, fun x hxR i ↦ ?_, rfl⟩, fun x hxR i ↦ ?_⟩
    · have hxX : x ∈ X := hR_sub hxR
      have hξ := (hpess x hxX i).choose_spec
      simpa only [ξ_seq, nextTuple, hxX, ↓reduceDIte] using And.intro (hS_sub hξ.1) hξ.2
    · have hxX : x ∈ X := hR_sub hxR
      simpa only [ξ_seq, nextTuple, hxX, ↓reduceDIte] using (hpess x hxX i).choose_spec.1
  have hex_term : ∃ k : ℕ, ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x := by
    by_contra hno
    have hnot : ∀ k : ℕ, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x :=
      not_exists.mp hno
    have hcard : ∀ k : ℕ, (U₀ ∩ S).ncard + k ≤ (U_seq k ∩ S).ncard := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hm_step := isMultiOptPessStep_iff.mp ((hstep_all k).1.isMultiOptPessStep hbro
          (W_seq k).2.1 (W_seq k).2.2.1 (W_seq k).2.2.2)
        have hnk := hnot k
        push Not at hnk
        obtain ⟨x, hxR, hnw⟩ := hnk
        rw [hasWorstCaseIncluded_iff_forall_robustObj] at hnw
        push Not at hnw
        obtain ⟨i, hne_rob⟩ := hnw
        obtain ⟨hξ_U, hmax⟩ := hm_step.2.2.2.1 x hxR i
        have hbddU : BddAbove ((fun ξ ↦ f x ξ i) '' U) :=
          ⟨f x (ξ_seq k x i) i, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
        have hU_eq : robustObj f U x i = f x (ξ_seq k x i) i := by
          have hgreat : IsGreatest ((fun ξ ↦ f x ξ i) '' U) (f x (ξ_seq k x i) i) :=
            ⟨⟨ξ_seq k x i, hξ_U, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
          rw [robustObj_apply]; exact hgreat.csSup_eq
        have hle : robustObj f (U_seq k) x i ≤ robustObj f U x i :=
          robustObj_le_of_subset (W_seq k).2.1 (W_seq k).2.2.2 hbddU
        have hlt : robustObj f (U_seq k) x i < f x (ξ_seq k x i) i :=
          lt_of_le_of_ne (hle.trans_eq hU_eq) (hne_rob.trans_eq hU_eq)
        have hnotMem : ξ_seq k x i ∉ U_seq k := by
          intro hmem
          have hle' : f x (ξ_seq k x i) i ≤ robustObj f (U_seq k) x i :=
            le_robustObj_of_mem (hbddU.mono (Set.image_mono (W_seq k).2.1)) hmem
          linarith
        have hmem_next : ξ_seq k x i ∈ U_seq (k + 1) := by
          rw [hm_step.2.2.2.2]
          exact Or.inr ⟨x, hxR, i, rfl⟩
        have hsub_inter : U_seq k ∩ S ⊆ U_seq (k + 1) ∩ S := by
          refine Set.inter_subset_inter_left S ?_
          rw [hm_step.2.2.2.2]
          exact Set.subset_union_left
        have hmem_S : ξ_seq k x i ∈ U_seq (k + 1) ∩ S := ⟨hmem_next, (hstep_all k).2 x hxR i⟩
        have hnot_S : ξ_seq k x i ∉ U_seq k ∩ S := fun h ↦ hnotMem h.1
        have hne : U_seq k ∩ S ≠ U_seq (k + 1) ∩ S := fun heq ↦ hnot_S (heq ▸ hmem_S)
        have hlt_card := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub_inter, hne⟩)
          (hS_fin.subset Set.inter_subset_right)
        omega
    have hle_S : (U_seq (S.ncard + 1) ∩ S).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right hS_fin
    have heq_S := hcard (S.ncard + 1)
    omega
  let K : ℕ := Nat.find hex_term
  exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K,
    isROARun_iff.mpr ⟨rfl, hU₀_fin, hU₀_ne, hU₀_sub, fun k _ ↦ (hstep_all k).1,
      fun k hk ↦ Nat.find_min hex_term hk, Nat.find_spec hex_term⟩,
    fun k _ ↦ (hstep_all k).2⟩

/-- Existence and finite termination of `algo:ROA` for any `(BRO)` instance `IsBRO P k_int U f`
and nonempty finite initial subset `U₀ ⊆ U`. -/
theorem exists_roaRun_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)}
    (hbro : IsBRO P k_int U f) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ) (K : ℕ),
      IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U) (R_seq K) ∧
        Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int) := by
  rcases (isBRO_iff.mp hbro).2.2.2 with ⟨hU_fin, hU_ne, -⟩ | ⟨hU_poly, hf_poly⟩
  · have hpess : ∀ x ∈ broFeasibleSet P k_int, ∀ i, ∃ ξ ∈ U, IsMaxOn (fun η ↦ f x η i) U ξ :=
      fun x _ i ↦ by
        obtain ⟨ξ, hξ, heq⟩ := exists_eq_robustObj_of_finite (f := f) hU_fin hU_ne x i
        refine ⟨ξ, hξ, fun η hη ↦ ?_⟩
        change f x η i ≤ f x ξ i
        rw [heq]
        exact le_robustObj_of_mem (hU_fin.image _).bddAbove hη
    obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, -⟩ :=
      exists_roaRun_in_finite_pessSet hbro Subset.rfl hU_fin hU₀_fin hU₀_ne hU₀_sub hpess
    have hcorr := lem_roa_works_finite hbro hU_fin hrun
    exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hcorr.1, hcorr.2.1⟩
  · have hExt_fin : (U.extremePoints ℝ).Finite :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU_poly).2.extremePoints_finite
    have hqc : ∀ x ∈ broFeasibleSet P k_int, ∀ i,
        QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i) := fun x hx i ↦
      hf_poly.quasiconvexOn_of_convex hU_poly.convex hx i
    obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hξ_ext⟩ :=
      exists_roaRun_in_finite_pessSet hbro extremePoints_subset hExt_fin
        hU₀_fin hU₀_ne hU₀_sub fun x hx i ↦
          exists_mem_extremePoints_isMaxOn_of_quasiconvexOn hU_poly (hqc x hx i)
    have hcorr := lem_roa_works_polytope hbro (isROAExtremeRun_iff.mpr ⟨hrun, hξ_ext⟩)
    exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hcorr.1, hcorr.2.1⟩

/-- Existence and finite termination of an extreme-point run of `algo:ROA` when `U` is a compact
convex polyhedron and `f` satisfies `IsBROPolytopeObj`. -/
theorem exists_roaExtremeRun_of_isBRO_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)}
    (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty)
    (hU : Convex.IsCompactPolyhedron U)
    (hf : IsBROPolytopeObj (broFeasibleSet P k_int) U f)
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ) (K : ℕ),
      IsROAExtremeRun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U) (R_seq K) ∧
        Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int) ∧
        K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
        ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hbro : IsBRO P k_int U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  have hExt_fin : (U.extremePoints ℝ).Finite :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU).2.extremePoints_finite
  have hqc : ∀ x ∈ broFeasibleSet P k_int, ∀ i,
      QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i) := fun x hx i ↦
    hf.quasiconvexOn_of_convex hU.convex hx i
  obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hξ_ext⟩ :=
    exists_roaRun_in_finite_pessSet hbro extremePoints_subset hExt_fin
      hU₀_fin hU₀_ne hU₀_sub fun x hx i ↦
        exists_mem_extremePoints_isMaxOn_of_quasiconvexOn hU (hqc x hx i)
  have hextrun : IsROAExtremeRun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K :=
    isROAExtremeRun_iff.mpr ⟨hrun, hξ_ext⟩
  have hcorr := lem_roa_works_polytope hbro hextrun
  exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hextrun, hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2⟩

/-- Early-stopping upper setless approximation bounds for `algo:ROA` (Section `\label{sec:ROA}`):
after any outer iteration `k ≤ K`, the relaxed Pareto front
`robustObj f (U_seq k) '' paretoSet (broFeasibleSet P k_int) (robustObj f (U_seq k))` and its
pessimization image
`robustObj f U '' paretoSet (broFeasibleSet P k_int) (robustObj f (U_seq k))` bracket
`paretoFront (broFeasibleSet P k_int) (robustObj f U)` in the upper setless order; moreover,
`convexHull ℝ (Y_seq k) ≤_{u} paretoFrontSet (robustObj f U '' broFeasibleSet P k_int)` and
`paretoFrontSet (robustObj f U '' broFeasibleSet P k_int) ≤_{u} robustObj f U '' R_seq k`. -/
theorem roa_early_stop_upperSetless_bounds {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)} {U_seq : ℕ → Set (Fin m → ℝ)}
    {R_seq : ℕ → Set (Fin n → ℝ)} {Y_seq : ℕ → Set (Fin 2 → ℝ)}
    {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ} {K : ℕ}
    (hbro : IsBRO P k_int U f)
    (hrun : IsROARun P k_int U f U₀ U_seq R_seq Y_seq ξ_seq K)
    {k : ℕ} (hk : k ≤ K) :
    UpperSetlessLe
        (robustObj f (U_seq k) '' paretoSet (broFeasibleSet P k_int) (robustObj f (U_seq k)))
        (paretoFront (broFeasibleSet P k_int) (robustObj f U)) ∧
      UpperSetlessLe
        (paretoFront (broFeasibleSet P k_int) (robustObj f U))
        (robustObj f U '' paretoSet (broFeasibleSet P k_int) (robustObj f (U_seq k))) ∧
      UpperSetlessLe (convexHull ℝ (Y_seq k))
        (paretoFrontSet (robustObj f U '' broFeasibleSet P k_int)) ∧
      UpperSetlessLe
        (paretoFrontSet (robustObj f U '' broFeasibleSet P k_int))
        (robustObj f U '' R_seq k) := by
  have hfin_obj := isBROFiniteObj_iff.mp hbro.isBROFiniteObj
  have hm := hrun.isMultiOptPessRun hbro
  have hsub_k : U_seq k ⊆ U := hm.subset_U k (Nat.le_succ_of_le hk)
  have hfin_k : (U_seq k).Finite := hm.finite k (Nat.le_succ_of_le hk)
  have hne_k : (U_seq k).Nonempty := hm.nonempty k (Nat.le_succ_of_le hk)
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k_int ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hfin_obj.1 hfin_obj.2
  have hbounds := lem_upperSetlessBounds_of_isCompact_isCompact hsub_k hne_k
    hbro.isCompact_feasible hfin_k.isCompact hbro.isCompact_U hjoint
  have hstep := isMultiOptPessStep_iff.mp ((isMultiOptPessRun_iff.mp hm).2.2.2.2.1 k hk)
  have hYk_eq : Y_seq k = extremeSupportedNondominatedSet
      (robustObj f (U_seq k) '' broFeasibleSet P k_int) :=
    hstep.2.2.1.trans hstep.2.1.image_eq
  have hESN_fin : (extremeSupportedNondominatedSet
      (robustObj f (U_seq k) '' broFeasibleSet P k_int)).Finite :=
    finite_extremeSupportedNondominatedSet_of_isBRO hbro hsub_k hfin_k hne_k
  have hjoint_k : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k_int ×ˢ U_seq k) :=
    hjoint.mono (Set.prod_mono_right hsub_k)
  have hYk_comp : IsCompact (robustObj f (U_seq k) '' broFeasibleSet P k_int) :=
    hbro.isCompact_feasible.image_of_continuousOn
      (continuousOn_robustObj_of_isCompact hne_k hfin_k.isCompact hjoint_k)
  have hYk_ne : (robustObj f (U_seq k) '' broFeasibleSet P k_int).Nonempty :=
    hbro.feasible_nonempty.image _
  have hESN_ne : (extremeSupportedNondominatedSet
      (robustObj f (U_seq k) '' broFeasibleSet P k_int)).Nonempty :=
    exists_mem_extremeSupportedNondominatedSet_of_isCompact hYk_ne hYk_comp
  have hHull := subset_convexHull_extremeSupportedNondominatedSet_add_orthant
    hYk_comp hESN_fin hESN_ne
  have hlow_hull : UpperSetlessLe (convexHull ℝ (Y_seq k))
      (paretoFrontSet (robustObj f U '' broFeasibleSet P k_int)) := by
    rw [upperSetlessLe_iff]
    intro y hy
    rw [← paretoFront_eq_paretoFrontSet] at hy
    obtain ⟨y', hy', hy'_le⟩ := (upperSetlessLe_iff.mp hbounds.1) y hy
    obtain ⟨x', hx'_ps, rfl⟩ := hy'
    have hmem_im : robustObj f (U_seq k) x' ∈
        robustObj f (U_seq k) '' broFeasibleSet P k_int :=
      ⟨x', hx'_ps.mem, rfl⟩
    obtain ⟨u, hu, d, hd, hsum⟩ := hHull hmem_im
    refine ⟨u, hYk_eq ▸ hu, ?_⟩
    exact (le_add_of_nonneg_right hd).trans (hsum.le.trans hy'_le)
  have hupp_R : UpperSetlessLe
      (paretoFrontSet (robustObj f U '' broFeasibleSet P k_int))
      (robustObj f U '' R_seq k) := by
    rw [← paretoFront_eq_paretoFrontSet]
    refine hbounds.2.mono Subset.rfl (Set.image_mono fun x hxR ↦ ?_)
    have hmem_esn : robustObj f (U_seq k) x ∈
        extremeSupportedNondominatedSet (robustObj f (U_seq k) '' broFeasibleSet P k_int) := by
      rw [← hstep.2.1.image_eq]
      exact ⟨x, hxR, rfl⟩
    have hpf := extremeSupportedNondominatedSet_subset_paretoFrontSet _ hmem_esn
    exact ⟨hstep.2.1.subset hxR, fun x' hx' hlt ↦ hpf.2 _ ⟨x', hx', rfl⟩ hlt⟩
  exact ⟨hbounds.1, hbounds.2, hlow_hull, hupp_R⟩

end ROA

/-! ### Non-degenerate multi-iteration `algo:ROA` witness -/

section Witness

private lemma isCompactPolyhedron_Icc_roa {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    Convex.IsCompactPolyhedron (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hcomp : IsCompact (Set.Icc a b) := by
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let A : Matrix (Fin (n + n)) (Fin n) ℝ := Matrix.of fun r j ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr i => if i = j then -1 else 0
  let rhs : Fin (n + n) → ℝ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => b i
    | Sum.inr i => -a i
  have heq : Set.Icc a b = Matrix.matrixPolyhedron A rhs := by
    ext x
    simp only [Set.mem_Icc, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec,
      dotProduct]
    constructor
    · intro ⟨hax, hxb⟩ r
      dsimp only [A, rhs, Matrix.of_apply]
      cases hr : finSumFinEquiv.symm r with
      | inl i =>
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hxb i
      | inr i =>
        simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, neg_le_neg_iff]
        exact hax i
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (finSumFinEquiv (Sum.inr i))
        simp only [A, rhs, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_le_neg_iff] at hi
        exact hi
      · have hi := h (finSumFinEquiv (Sum.inl i))
        simp only [A, rhs, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
        exact hi
  exact isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr
    ⟨hne, hcomp.isBounded, n + n, A, rhs, heq⟩

/-- Non-degenerate mixed-integer bilinear `(BRO)` witness on `P = [1, 2] × [0, 1]` (`k_int = 1`)
and `U = [-1, 1]` starting at `U₀ = {0}` (`U₀ ∩ ext(U) = ∅`), terminating in `K + 1 = 3`
iterations (`= |ext(U)| + 1`) with an explicit `IsROARun`. -/
theorem exists_nontrivial_roa_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (U : Set (Fin 1 → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin 1 → ℝ))
      (U_seq : ℕ → Set (Fin 1 → ℝ)) (R_seq : ℕ → Set (Fin 2 → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ),
      IsBRO P 1 U f ∧
        IsROARun P 1 U f U₀ U_seq R_seq Y_seq ξ_seq 2 ∧
        (U₀ ∩ U.extremePoints ℝ) = ∅ ∧
        2 + 1 = (U.extremePoints ℝ).ncard + 1 := by
  let P : Set (Fin 2 → ℝ) := Set.Icc ![1, 0] ![2, 1]
  let U : Set (Fin 1 → ℝ) := Set.Icc ![-1] ![1]
  let X : Set (Fin 2 → ℝ) := broFeasibleSet P 1
  let xiZero : Fin 1 → ℝ := ![0]
  let xiNeg : Fin 1 → ℝ := ![-1]
  let xiPos : Fin 1 → ℝ := ![1]
  let U₀ : Set (Fin 1 → ℝ) := {xiZero}
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x ξ ↦
    ![x 0 - 2 * x 1 - 3 * ξ 0 * x 1, x 0 - 2 * x 1 + 3 * ξ 0 * (x 0 - x 1)]
  let U_seq : ℕ → Set (Fin 1 → ℝ) := fun k ↦
    if k = 0 then {xiZero} else if k = 1 then {xiZero, xiNeg} else {xiZero, xiNeg, xiPos}
  let Y_seq : ℕ → Set (Fin 2 → ℝ) := fun k ↦
    if k = 0 then {![-1, -1]}
    else if k = 1 then {![1, 1], ![2, -1]}
    else {![1, 4], ![2, -1]}
  let R_seq : ℕ → Set (Fin 2 → ℝ) := fun k ↦
    if k = 0 then {![1, 1]} else {![1, 0], ![1, 1]}
  let ξ_seq : ℕ → (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ := fun k x i ↦
    if k = 0 then xiNeg
    else if k = 1 then (if x = ![1, 0] ∧ i = 1 then xiPos else xiNeg)
    else (if i = 0 then xiNeg else xiPos)
  have hP : Convex.IsCompactPolyhedron P :=
    isCompactPolyhedron_Icc_roa (by intro i; fin_cases i <;> norm_num)
  have hU : Convex.IsCompactPolyhedron U :=
    isCompactPolyhedron_Icc_roa (by intro i; fin_cases i; norm_num)
  have hX_char : ∀ x : Fin 2 → ℝ,
      x ∈ X ↔ (x 0 = 1 ∨ x 0 = 2) ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := fun x ↦ by
    rw [mem_broFeasibleSet_iff]
    simp only [P, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨⟨⟨hx0_l, hx1_l⟩, ⟨hx0_u, hx1_u⟩⟩, hz0, -⟩
      obtain ⟨z, hz⟩ := hz0 (by decide)
      rw [← hz] at hx0_l hx0_u
      norm_cast at hx0_l hx0_u
      have hz_cases : z = 1 ∨ z = 2 := by omega
      exact ⟨hz_cases.imp (fun h ↦ by rw [← hz, h]; norm_num)
        (fun h ↦ by rw [← hz, h]; norm_num), hx1_l, hx1_u⟩
    · rintro ⟨h0, hx1_l, hx1_u⟩
      rcases h0 with h0 | h0
      · exact ⟨⟨⟨by linarith, hx1_l⟩, ⟨by linarith, hx1_u⟩⟩,
          fun _ ↦ ⟨1, by norm_num [h0]⟩, fun h ↦ by omega⟩
      · exact ⟨⟨⟨by linarith, hx1_l⟩, ⟨by linarith, hx1_u⟩⟩,
          fun _ ↦ ⟨2, by norm_num [h0]⟩, fun h ↦ by omega⟩
  have hneg_U : xiNeg ∈ U :=
    ⟨fun i ↦ by fin_cases i; norm_num [xiNeg], fun i ↦ by fin_cases i; norm_num [xiNeg]⟩
  have hpos_U : xiPos ∈ U :=
    ⟨fun i ↦ by fin_cases i; norm_num [xiPos], fun i ↦ by fin_cases i; norm_num [xiPos]⟩
  have hzero_U : xiZero ∈ U :=
    ⟨fun i ↦ by fin_cases i; norm_num [xiZero], fun i ↦ by fin_cases i; norm_num [xiZero]⟩
  have hExt_eq : U.extremePoints ℝ = {xiNeg, xiPos} := by
    ext ξ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hξ
      have hξ_l : -1 ≤ ξ 0 := by simpa using hξ.1.1 0
      have hξ_u : ξ 0 ≤ 1 := by simpa using hξ.1.2 0
      by_cases h1 : ξ 0 = -1
      · left; ext i; fin_cases i; exact h1
      · by_cases h2 : ξ 0 = 1
        · right; ext i; fin_cases i; exact h2
        · exfalso
          have hgt : -1 < ξ 0 := lt_of_le_of_ne hξ_l (Ne.symm h1)
          have hlt : ξ 0 < 1 := lt_of_le_of_ne hξ_u h2
          let t : ℝ := (ξ 0 + 1) / 2
          have ht0 : 0 < 1 - t := by dsimp [t]; linarith
          have ht1 : 0 < t := by dsimp [t]; linarith
          have hcomb : (1 - t) • xiNeg + t • xiPos = ξ := by
            ext i; fin_cases i; simp [t, xiNeg, xiPos]; ring
          have heq := hξ.2 hneg_U hpos_U ⟨1 - t, t, ht0, ht1, sub_add_cancel _ _, hcomb⟩
          have heq0 : -1 = ξ 0 := by simpa [xiNeg] using congrFun heq 0
          exact h1 heq0.symm
    · rintro (rfl | rfl)
      · refine ⟨hneg_U, fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
        have h0 : a * x 0 + b * y 0 = -1 := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xiNeg] using congrFun hxy 0
        have hx0 : -1 ≤ x 0 := by simpa using hx.1 0
        have hy0 : -1 ≤ y 0 := by simpa using hy.1 0
        have hxa : x 0 = -1 := by nlinarith
        ext i; fin_cases i; exact hxa
      · refine ⟨hpos_U, fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
        have h0 : a * x 0 + b * y 0 = 1 := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xiPos] using congrFun hxy 0
        have hx0 : x 0 ≤ 1 := by simpa using hx.2 0
        have hy0 : y 0 ≤ 1 := by simpa using hy.2 0
        have hxa : x 0 = 1 := by nlinarith
        ext i; fin_cases i; exact hxa
  have hU₀_disj : U₀ ∩ U.extremePoints ℝ = ∅ := by
    rw [hExt_eq]
    ext ξ
    simp only [U₀, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl (h | h)
    · have := congrFun h 0; norm_num [xiZero, xiNeg] at this
    · have := congrFun h 0; norm_num [xiZero, xiPos] at this
  have hExt_card : (U.extremePoints ℝ).ncard = 2 := by
    rw [hExt_eq, Set.ncard_pair (fun h ↦ by have := congrFun h 0; norm_num [xiNeg, xiPos] at this)]
  have hlin_f : ∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i) := fun ξ _ i ↦ by
    fin_cases i <;> exact
      { map_add := fun x y ↦ by simp [f]; ring
        map_smul := fun c x ↦ by simp [f]; ring }
  have hqc_f : ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := by
    intro x _ i
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_convexHull ℝ U, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    have haff : f x (a • ξ₁ + b • ξ₂) i = a * f x ξ₁ i + b * f x ξ₂ i := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      fin_cases i <;> (simp [f]; ring)
    rw [haff]
    calc
      a * f x ξ₁ i + b * f x ξ₂ i
          ≤ a * max (f x ξ₁ i) (f x ξ₂ i) + b * max (f x ξ₁ i) (f x ξ₂ i) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (f x ξ₁ i) (f x ξ₂ i) := (add_mul a b _).symm
      _ = max (f x ξ₁ i) (f x ξ₂ i) := by rw [hab, one_mul]
  have hcont_f : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) := fun x _ i ↦ by
    have hcont : Continuous (fun ξ : Fin 1 → ℝ ↦ f x ξ i) := by
      fin_cases i <;> (dsimp [f]; fun_prop)
    exact hcont.continuousOn
  have hbro : IsBRO P 1 U f := by
    rw [isBRO_iff]
    exact ⟨hP, by omega, ⟨![1, 1], (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩⟩,
      Or.inr ⟨hU, isBROPolytopeObj_iff.mpr ⟨hlin_f, fun x hx i ↦ ⟨hqc_f x hx i, hcont_f x hx i⟩⟩⟩⟩
  let g₀ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0 - 2 * x 1, x 0 - 2 * x 1]
  let g₁ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0 + x 1, x 0 - 2 * x 1]
  let g₂ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0 + x 1, 4 * x 0 - 5 * x 1]
  have hX_ge : ∀ x ∈ X, 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := fun x hx ↦ by
    obtain ⟨hx0, hx1_0, hx1_1⟩ := (hX_char x).mp hx
    exact ⟨by rcases hx0 with h | h <;> linarith, hx1_0, hx1_1⟩
  have hrob0 : Set.EqOn (robustObj f (U_seq 0)) g₀ X := fun x _ ↦ by
    ext i
    rw [robustObj_apply]
    have hIm : (fun ξ ↦ f x ξ i) '' U_seq 0 = {f x xiZero i} := by
      ext r; simp [U_seq]
    rw [hIm, csSup_singleton]
    fin_cases i <;> simp [f, g₀, xiZero]
  have hrob1 : Set.EqOn (robustObj f (U_seq 1)) g₁ X := fun x hx ↦ by
    obtain ⟨hx0_1, hx1_0, hx1_1⟩ := hX_ge x hx
    ext i
    rw [robustObj_apply]
    have hIm : (fun ξ ↦ f x ξ i) '' U_seq 1 = {f x xiZero i, f x xiNeg i} := by
      ext r; simp [U_seq]
    rw [hIm, csSup_pair]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h0 : f x xiZero 0 = x 0 - 2 * x 1 := by simp [f, xiZero]
      have h1 : f x xiNeg 0 = x 0 + x 1 := by simp [f, xiNeg]; ring
      rw [h0, h1, max_eq_right (by linarith)]
      rfl
    · have h0 : f x xiZero 1 = x 0 - 2 * x 1 := by simp [f, xiZero]
      have h1 : f x xiNeg 1 = -2 * x 0 + x 1 := by simp [f, xiNeg]; ring
      rw [h0, h1, max_eq_left (by linarith)]
      rfl
  have hrob2 : Set.EqOn (robustObj f (U_seq 2)) g₂ X := fun x hx ↦ by
    obtain ⟨hx0_1, hx1_0, hx1_1⟩ := hX_ge x hx
    ext i
    rw [robustObj_apply]
    have hIm : (fun ξ ↦ f x ξ i) '' U_seq 2 = {f x xiZero i, f x xiNeg i, f x xiPos i} := by
      ext r; simp [U_seq]
    rw [hIm, csSup_insert ((Set.finite_singleton _).insert _).bddAbove (Set.insert_nonempty _ _),
      csSup_pair]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h0 : f x xiZero 0 = x 0 - 2 * x 1 := by simp [f, xiZero]
      have h1 : f x xiNeg 0 = x 0 + x 1 := by simp [f, xiNeg]; ring
      have h2 : f x xiPos 0 = x 0 - 5 * x 1 := by simp [f, xiPos]; ring
      have hm1 : max (x 0 + x 1) (x 0 - 5 * x 1) = x 0 + x 1 := max_eq_left (by linarith)
      rw [h0, h1, h2, hm1, max_eq_right (by linarith)]
      rfl
    · have h0 : f x xiZero 1 = x 0 - 2 * x 1 := by simp [f, xiZero]
      have h1 : f x xiNeg 1 = -2 * x 0 + x 1 := by simp [f, xiNeg]; ring
      have h2 : f x xiPos 1 = 4 * x 0 - 5 * x 1 := by simp [f, xiPos]; ring
      have hm1 : max (-2 * x 0 + x 1) (4 * x 0 - 5 * x 1) = 4 * x 0 - 5 * x 1 :=
        max_eq_right (by linarith)
      rw [h0, h1, h2, hm1, max_eq_right (by linarith)]
      rfl
  have htwo_dich : ∀ (k : ℕ) (xL xR yL yR w : Fin 2 → ℝ),
      xL ∈ X → xR ∈ X →
      robustObj f (U_seq k) xL = yL → robustObj f (U_seq k) xR = yR →
      yL 0 < yR 0 → yR 1 < yL 1 →
      (∀ x ∈ X, yL 0 ≤ robustObj f (U_seq k) x 0) →
      (∀ x ∈ X, yR 1 ≤ robustObj f (U_seq k) x 1) →
      (∀ x ∈ X, robustObj f (U_seq k) x 0 ≤ yL 0 → yL 1 ≤ robustObj f (U_seq k) x 1) →
      (∀ x ∈ X, robustObj f (U_seq k) x 1 ≤ yR 1 → yR 0 ≤ robustObj f (U_seq k) x 0) →
      (∀ i, 0 < w i) →
      (∀ x ∈ X, ∑ i, w i * yL i ≤ ∑ i, w i * robustObj f (U_seq k) x i) →
      ∑ i, w i * yL i = ∑ i, w i * yR i →
      (∃ (T_sub : ℕ) (L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (Y_sub : ℕ → Finset (Fin 2 → ℝ)) (X_sub : ℕ → Finset (Fin 2 → ℝ)),
        IsDichotomicRun X (robustObj f (U_seq k)) L_sub Y_sub X_sub T_sub ∧
        {x ∈ (X_sub T_sub : Set (Fin 2 → ℝ)) |
          robustObj f (U_seq k) x ∈ dichotomicCornerFilter (Y_sub T_sub)} = {xL, xR} ∧
        (dichotomicCornerFilter (Y_sub T_sub) : Set (Fin 2 → ℝ)) = {yL, yR}) := by
    intro k xL xR yL yR w hxL hxR hyL hyR hlt0 hlt1 hle0 hle1 htie0 htie1 hw_pos hmin_w hw_eq
    have hy_ne : yL ≠ yR := fun h ↦ absurd (congrFun h 0) (ne_of_lt hlt0)
    let L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := fun t ↦ if t = 0 then [(yL, yR)] else []
    let Y_sub : ℕ → Finset (Fin 2 → ℝ) := fun _ ↦ {yL, yR}
    let X_sub : ℕ → Finset (Fin 2 → ℝ) := fun _ ↦ {xL, xR}
    have hlexL : IsLexMinLeft (robustObj f (U_seq k) '' X) (robustObj f (U_seq k) xL) := by
      rw [isLexMinLeft_iff, hyL]
      refine ⟨⟨xL, hxL, hyL⟩, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hle0 x hx
      · rintro _ ⟨x, hx, rfl⟩ hz0; exact htie0 x hx hz0
    have hlexR : IsLexMinRight (robustObj f (U_seq k) '' X) (robustObj f (U_seq k) xR) := by
      rw [isLexMinRight_iff, hyR]
      refine ⟨⟨xR, hxR, hyR⟩, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hle1 x hx
      · rintro _ ⟨x, hx, rfl⟩ hz1; exact htie1 x hx hz1
    have hinit : IsDichotomicInit X (robustObj f (U_seq k)) xL xR
        (L_sub 0) (Y_sub 0) (X_sub 0) := by
      rw [isDichotomicInit_iff]
      refine ⟨hxL, hxR, hlexL, hlexR, ?_, ?_, ?_⟩
      · intro heq
        rw [hyL, hyR] at heq
        exact absurd heq hy_ne
      · intro _
        simp [L_sub, X_sub, hyL, hyR]
      · simp [Y_sub, hyL, hyR]
    have hstep0 : IsDichotomicStep X (robustObj f (U_seq k))
        (L_sub 0) (Y_sub 0) (X_sub 0) (L_sub 1) (Y_sub 1) (X_sub 1) := by
      rw [isDichotomicStep_iff]
      refine ⟨yL, yR, [], xL, by simp [L_sub], hxL, ?_, ?_, ?_⟩
      · have hcn : chordNormal yL yR = ((yL 1 - yR 1) / w 0) • w := by
          have hscale : w 1 * (yL 1 - yR 1) = w 0 * (yR 0 - yL 0) := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two] at hw_eq
            linarith
          have hw0 : w 0 ≠ 0 := ne_of_gt (hw_pos 0)
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, chordNormal_zero, Pi.smul_apply, smul_eq_mul]
            exact (div_mul_cancel₀ (yL 1 - yR 1) hw0).symm
          · simp only [Fin.mk_one, chordNormal_one, Pi.smul_apply, smul_eq_mul]
            field_simp [hw0]
            linarith
        have hratio_pos : 0 < (yL 1 - yR 1) / w 0 := div_pos (sub_pos.mpr hlt1) (hw_pos 0)
        intro x hx
        change ∑ i, chordNormal yL yR i * robustObj f (U_seq k) xL i ≤
          ∑ i, chordNormal yL yR i * robustObj f (U_seq k) x i
        rw [hcn, hyL]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hmin_w x hx) hratio_pos.le
      · intro hlt_cn
        rw [hyL] at hlt_cn
        exact absurd hlt_cn (lt_irrefl _)
      · intro _
        simp [L_sub, Y_sub, X_sub]
    have hrun_sub : IsDichotomicRun X (robustObj f (U_seq k)) L_sub Y_sub X_sub 1 :=
      isDichotomicRun_iff.mpr ⟨⟨xL, xR, hinit⟩,
        fun t ht ↦ by interval_cases t; exact hstep0, by simp [L_sub]⟩
    have hfilt_eq : (dichotomicCornerFilter (Y_sub 1) : Set (Fin 2 → ℝ)) = {yL, yR} := by
      ext y
      simp only [Finset.mem_coe, mem_dichotomicCornerFilter_iff, Y_sub, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h ↦ h.1
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro ⟨yl, rfl | rfl, yr, rfl | rfl, h1, h2, -⟩ <;> linarith
        · refine ⟨Or.inr rfl, ?_⟩
          rintro ⟨yl, rfl | rfl, yr, rfl | rfl, h1, h2, -⟩ <;> linarith
    have hR_eq : {x ∈ (X_sub 1 : Set (Fin 2 → ℝ)) |
        robustObj f (U_seq k) x ∈ dichotomicCornerFilter (Y_sub 1)} = {xL, xR} := by
      ext x
      simp only [X_sub, Finset.coe_insert, Finset.coe_singleton, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h ↦ h.1
      · rintro (hxeq | hxeq)
        · refine ⟨Or.inl hxeq, ?_⟩
          change robustObj f (U_seq k) x ∈ (dichotomicCornerFilter (Y_sub 1) : Set (Fin 2 → ℝ))
          rw [hxeq, hfilt_eq, hyL]; exact Or.inl rfl
        · refine ⟨Or.inr hxeq, ?_⟩
          change robustObj f (U_seq k) x ∈ (dichotomicCornerFilter (Y_sub 1) : Set (Fin 2 → ℝ))
          rw [hxeq, hfilt_eq, hyR]; exact Or.inr rfl
    exact ⟨1, L_sub, Y_sub, X_sub, hrun_sub, hR_eq, hfilt_eq⟩
  have hstep0_roa : IsROAStep P 1 U f (U_seq 0) (U_seq 1) (R_seq 0) (Y_seq 0) (ξ_seq 0) := by
    have hx0 : (![1, 1] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hy0 : robustObj f (U_seq 0) ![1, 1] = ![-1, -1] := by
      rw [hrob0 hx0]; ext i; fin_cases i <;> simp [g₀] <;> norm_num
    let L_sub : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := fun _ ↦ []
    let Y_sub : ℕ → Finset (Fin 2 → ℝ) := fun _ ↦ {![-1, -1]}
    let X_sub : ℕ → Finset (Fin 2 → ℝ) := fun _ ↦ {![1, 1]}
    have hlexL : IsLexMinLeft (robustObj f (U_seq 0) '' X) (robustObj f (U_seq 0) ![1, 1]) := by
      rw [isLexMinLeft_iff, hy0]
      refine ⟨⟨![1, 1], hx0, hy0⟩, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [hrob0 hx]; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
        simp only [g₀, Matrix.cons_val_zero]; linarith
      · rintro _ ⟨x, hx, rfl⟩ _
        rw [hrob0 hx]; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
        simp only [g₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    have hlexR : IsLexMinRight (robustObj f (U_seq 0) '' X) (robustObj f (U_seq 0) ![1, 1]) := by
      rw [isLexMinRight_iff, hy0]
      refine ⟨⟨![1, 1], hx0, hy0⟩, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [hrob0 hx]; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
        simp only [g₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      · rintro _ ⟨x, hx, rfl⟩ _
        rw [hrob0 hx]; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
        simp only [g₀, Matrix.cons_val_zero]; linarith
    have hinit : IsDichotomicInit X (robustObj f (U_seq 0)) ![1, 1] ![1, 1]
        (L_sub 0) (Y_sub 0) (X_sub 0) := by
      rw [isDichotomicInit_iff]
      refine ⟨hx0, hx0, hlexL, hlexR, fun _ ↦ ⟨rfl, by simp [X_sub]⟩,
        fun hne ↦ absurd rfl hne, by simp [Y_sub, hy0]⟩
    have hrun_sub : IsDichotomicRun X (robustObj f (U_seq 0)) L_sub Y_sub X_sub 0 :=
      isDichotomicRun_iff.mpr ⟨⟨![1, 1], ![1, 1], hinit⟩, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim,
        rfl⟩
    have hY_eq : (dichotomicCornerFilter (Y_sub 0) : Set (Fin 2 → ℝ)) = {![-1, -1]} := by
      ext y
      simp only [Finset.mem_coe, mem_dichotomicCornerFilter_iff, Y_sub, Finset.mem_singleton,
        Set.mem_singleton_iff]
      constructor
      · exact fun h ↦ h.1
      · rintro rfl
        refine ⟨rfl, ?_⟩
        rintro ⟨_, rfl, _, rfl, hlt, -⟩
        exact lt_irrefl _ hlt
    have hR_eq : {x ∈ (X_sub 0 : Set (Fin 2 → ℝ)) |
        robustObj f (U_seq 0) x ∈ dichotomicCornerFilter (Y_sub 0)} = {![1, 1]} := by
      ext x
      simp only [X_sub, Finset.coe_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · exact fun h ↦ h.1
      · rintro rfl
        refine ⟨rfl, ?_⟩
        change robustObj f (U_seq 0) ![1, 1] ∈ (dichotomicCornerFilter (Y_sub 0) : Set (Fin 2 → ℝ))
        rw [hY_eq, hy0]; rfl
    rw [isROAStep_iff]
    refine ⟨0, L_sub, Y_sub, X_sub, hrun_sub, by simpa [R_seq] using hR_eq.symm,
      by simpa [Y_seq] using hY_eq.symm, fun x hx i ↦ ?_, ?_⟩
    · simp only [R_seq, ↓reduceIte, Set.mem_singleton_iff] at hx
      subst hx
      simp only [ξ_seq, ↓reduceIte]
      refine ⟨hneg_U, fun ξ hξ ↦ ?_⟩
      have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
      fin_cases i <;> simp [f, xiNeg]; linarith
    · ext ξ
      simp only [U_seq, one_ne_zero, ↓reduceIte, R_seq, ξ_seq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨![1, 1], rfl, 0, rfl⟩
      · rintro (rfl | ⟨_, _, _, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hstep1_roa : IsROAStep P 1 U f (U_seq 1) (U_seq 2) (R_seq 1) (Y_seq 1) (ξ_seq 1) := by
    have hxL : (![1, 0] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hxR : (![1, 1] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    obtain ⟨T_sub, L_sub, Y_sub, X_sub, hrun_sub, hR_eq, hY_eq⟩ :=
      htwo_dich 1 ![1, 0] ![1, 1] ![1, 1] ![2, -1] ![2, 1] hxL hxR
        (by rw [hrob1 hxL]; ext i; fin_cases i <;> simp [g₁])
        (by rw [hrob1 hxR]; ext i; fin_cases i <;> simp [g₁] <;> norm_num)
        (by norm_num) (by norm_num)
        (fun x hx ↦ by
          rw [hrob1 hx]; obtain ⟨hx0_1, hx1_0, _⟩ := hX_ge x hx
          simp only [g₁, Matrix.cons_val_zero]; linarith)
        (fun x hx ↦ by
          rw [hrob1 hx]; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
          simp only [g₁, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
        (fun x hx hle0 ↦ by
          rw [hrob1 hx] at hle0 ⊢; obtain ⟨hx0_1, hx1_0, _⟩ := hX_ge x hx
          simp only [g₁, Matrix.cons_val_zero] at hle0
          simp only [g₁, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
        (fun x hx hle1 ↦ by
          rw [hrob1 hx] at hle1 ⊢; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
          simp only [g₁, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle1
          simp only [g₁, Matrix.cons_val_zero]; linarith)
        (fun i ↦ by fin_cases i <;> norm_num)
        (fun x hx ↦ by
          rw [hrob1 hx]; obtain ⟨hx0_1, _, _⟩ := hX_ge x hx
          simp only [Fin.sum_univ_two, g₁, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; linarith)
        (by simp [Fin.sum_univ_two]; norm_num)
    rw [isROAStep_iff]
    refine ⟨T_sub, L_sub, Y_sub, X_sub, hrun_sub, by simpa [R_seq] using hR_eq.symm,
      by simpa [Y_seq] using hY_eq.symm, fun x hx i ↦ ?_, ?_⟩
    · simp only [R_seq, one_ne_zero, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · fin_cases i
        · simp only [Fin.zero_eta, ξ_seq, one_ne_zero, ↓reduceIte, zero_ne_one, and_false]
          exact ⟨hneg_U, fun ξ _ ↦ by simp [f]⟩
        · simp only [Fin.mk_one, ξ_seq, one_ne_zero, ↓reduceIte, and_self]
          refine ⟨hpos_U, fun ξ hξ ↦ ?_⟩
          have hξ1 : ξ 0 ≤ 1 := by simpa using hξ.2 0
          simp [f, xiPos]; linarith
      · have hne : (![1, 1] : Fin 2 → ℝ) ≠ ![1, 0] := fun h ↦ by
          have := congrFun h 1; norm_num at this
        simp only [ξ_seq, one_ne_zero, ↓reduceIte, hne, false_and]
        refine ⟨hneg_U, fun ξ hξ ↦ ?_⟩
        have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
        fin_cases i <;> simp [f, xiNeg]; linarith
    · ext ξ
      simp only [U_seq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero,
        R_seq, ξ_seq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨![1, 0], Or.inl rfl, 1, by simp⟩
      · rintro ((rfl | rfl) | ⟨x, hx, i, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · by_cases hc : x = ![1, 0] ∧ i = 1 <;> simp [hc]
  have hstep2_roa : IsROAStep P 1 U f (U_seq 2) (U_seq 3) (R_seq 2) (Y_seq 2) (ξ_seq 2) := by
    have hxL : (![1, 0] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hxR : (![1, 1] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    obtain ⟨T_sub, L_sub, Y_sub, X_sub, hrun_sub, hR_eq, hY_eq⟩ :=
      htwo_dich 2 ![1, 0] ![1, 1] ![1, 4] ![2, -1] ![5, 1] hxL hxR
        (by rw [hrob2 hxL]; ext i; fin_cases i <;> simp [g₂])
        (by rw [hrob2 hxR]; ext i; fin_cases i <;> simp [g₂] <;> norm_num)
        (by norm_num) (by norm_num)
        (fun x hx ↦ by
          rw [hrob2 hx]; obtain ⟨hx0_1, hx1_0, _⟩ := hX_ge x hx
          simp only [g₂, Matrix.cons_val_zero]; linarith)
        (fun x hx ↦ by
          rw [hrob2 hx]; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
          simp only [g₂, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
        (fun x hx hle0 ↦ by
          rw [hrob2 hx] at hle0 ⊢; obtain ⟨hx0_1, hx1_0, _⟩ := hX_ge x hx
          simp only [g₂, Matrix.cons_val_zero] at hle0
          simp only [g₂, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
        (fun x hx hle1 ↦ by
          rw [hrob2 hx] at hle1 ⊢; obtain ⟨hx0_1, _, hx1_1⟩ := hX_ge x hx
          simp only [g₂, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle1
          simp only [g₂, Matrix.cons_val_zero]; linarith)
        (fun i ↦ by fin_cases i <;> norm_num)
        (fun x hx ↦ by
          rw [hrob2 hx]; obtain ⟨hx0_1, _, _⟩ := hX_ge x hx
          simp only [Fin.sum_univ_two, g₂, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; linarith)
        (by simp [Fin.sum_univ_two]; norm_num)
    rw [isROAStep_iff]
    refine ⟨T_sub, L_sub, Y_sub, X_sub, hrun_sub, by simpa [R_seq] using hR_eq.symm,
      by simpa [Y_seq] using hY_eq.symm, fun x hx i ↦ ?_, ?_⟩
    · simp only [R_seq, OfNat.ofNat_ne_zero, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      fin_cases i
      · simp only [Fin.zero_eta, ξ_seq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        refine ⟨hneg_U, fun ξ hξ ↦ ?_⟩
        have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
        rcases hx with rfl | rfl <;> simp [f, xiNeg]; linarith
      · simp only [Fin.mk_one, ξ_seq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero,
          ↓reduceIte]
        refine ⟨hpos_U, fun ξ hξ ↦ ?_⟩
        have hξ1 : ξ 0 ≤ 1 := by simpa using hξ.2 0
        rcases hx with rfl | rfl <;> simp [f, xiPos]; linarith
    · ext ξ
      simp only [U_seq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        R_seq, ξ_seq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, _, i, rfl⟩)
        · exact h
        · fin_cases i <;> simp
  have hnot0 : ¬ ∀ x ∈ R_seq 0, HasWorstCaseIncluded f (U_seq 0) U x := by
    intro hall
    have hw := hall ![1, 1] (by simp [R_seq])
    have hxL : (![1, 1] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hle : f ![1, 1] xiNeg 0 ≤ robustObj f U ![1, 1] 0 :=
      le_robustObj_of_mem
        (hbro.isCompact_U.bddAbove_image ((isBROFiniteObj_iff.mp hbro.isBROFiniteObj).2 _ hxL 0))
        hneg_U
    rw [← hw.apply 0, hrob0 hxL] at hle
    simp [f, g₀, xiNeg] at hle
    linarith
  have hnot1 : ¬ ∀ x ∈ R_seq 1, HasWorstCaseIncluded f (U_seq 1) U x := by
    intro hall
    have hw := hall ![1, 0] (by simp [R_seq])
    have hxL : (![1, 0] : Fin 2 → ℝ) ∈ X :=
      (hX_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hle : f ![1, 0] xiPos 1 ≤ robustObj f U ![1, 0] 1 :=
      le_robustObj_of_mem
        (hbro.isCompact_U.bddAbove_image ((isBROFiniteObj_iff.mp hbro.isBROFiniteObj).2 _ hxL 1))
        hpos_U
    rw [← hw.apply 1, hrob1 hxL] at hle
    simp [f, g₁, xiPos] at hle
    linarith
  have hterm2 : ∀ x ∈ R_seq 2, HasWorstCaseIncluded f (U_seq 2) U x := by
    intro x hx
    simp only [R_seq, OfNat.ofNat_ne_zero, ↓reduceIte,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hxX : x ∈ X := by
      rcases hx with rfl | rfl <;> exact (hX_char _).mpr ⟨by simp, by norm_num, by norm_num⟩
    have hsub : U_seq 2 ⊆ U := by
      rintro ξ (rfl | rfl | rfl) <;> assumption
    rw [hasWorstCaseIncluded_iff]
    refine le_antisymm ?_ ?_
    · intro i
      exact robustObj_le_of_subset hsub ⟨xiZero, by simp [U_seq]⟩
        (hbro.isCompact_U.bddAbove_image ((isBROFiniteObj_iff.mp hbro.isBROFiniteObj).2 x hxX i))
    · rw [hrob2 hxX]
      intro i
      rw [robustObj_apply]
      refine csSup_le (hbro.nonempty_U.image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
      have hξ1 : ξ 0 ≤ 1 := by simpa using hξ.2 0
      rcases hx with rfl | rfl <;> fin_cases i <;> simp [f, g₂] <;> linarith
  have hrun : IsROARun P 1 U f U₀ U_seq R_seq Y_seq ξ_seq 2 :=
    isROARun_iff.mpr ⟨by simp [U_seq, U₀], Set.finite_singleton _, Set.singleton_nonempty _,
      Set.singleton_subset_iff.mpr hzero_U,
      fun k hk ↦ by
        interval_cases k
        · exact hstep0_roa
        · exact hstep1_roa
        · exact hstep2_roa,
      fun k hk ↦ by
        interval_cases k
        · exact hnot0
        · exact hnot1,
      hterm2⟩
  exact ⟨P, U, f, U₀, U_seq, R_seq, Y_seq, ξ_seq, hbro, hrun, hU₀_disj, by omega⟩

end Witness

end Papers.arxiv_2311_01883
