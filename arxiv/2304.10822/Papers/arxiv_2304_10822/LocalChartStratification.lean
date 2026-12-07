module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v1),
https://arxiv.org/abs/2304.10822v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_10822.WhitneyStratification

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Local Transverse Curve Charts, Canonical Whitney Stratification, and Relaxed Stratification

This module constructs local smooth curve charts around a pairwise transverse intersection point
`p_s` of `N` planar algebraic curves `V(F 0), …, V(F (N - 1))`, establishes the canonical
`(2N + 1)`-stratum Whitney stratification `̃𝔛` (`5` strata for `N = 2`), proves Jacobian rank
constancy along 1-dimensional Whitney strata, constructs the `(2N - 1)`-stratum relaxed
stratification `𝔛` (`3` strata for `N = 2`), and proves that `𝔛` violates Whitney Condition (A).

## Main declarations

- **Local smooth curve charts and half-branch decompositions**:
  - `LocalTransverseChart`, `exists_localTransverseChart`,
    `LocalTransverseChart.curveSet`, `LocalTransverseChart.critSet`,
    `LocalTransverseChart.halfBranch`, `LocalTransverseChart.closure_halfBranch_inter_critSet`.
- **Canonical Whitney stratification and Jacobian rank constancy**:
  - `WhitneyIndex`, `whitneyDim`, `LocalTransverseChart.whitneyStrata`,
    `LocalTransverseChart.isSmoothStratification_whitneyStrata`,
    `LocalTransverseChart.isWhitneyStratification_whitneyStrata`,
    `LocalTransverseChart.erratum_stratification_frontier_index_slip`,
    `finrank_fderiv_eq_one_of_common_factor`, `fderiv_eval_eq_zero_at_inter`.
- **Relaxed stratification and failure of Whitney regularity**:
  - `RelaxedIndex`, `relaxedDim`, `LocalTransverseChart.relaxedStrata`,
    `LocalTransverseChart.isSmoothManifoldPartition_relaxedStrata`,
    `LocalTransverseChart.not_satisfiesWhitneyA_relaxedStrata`.

## Source correspondence

- `sections/stratification.tex` (Section 2, `arXiv:2304.10822v1`):
  - Canonical 5-stratum (resp. `(2N + 1)`-stratum) Whitney stratification and maximal Jacobian rank
    along strata: `LocalTransverseChart.whitneyStrata`,
    `LocalTransverseChart.isWhitneyStratification_whitneyStrata`,
    `finrank_fderiv_eq_one_of_common_factor`.
  - Relaxed stratification `𝔛` merging two 1-dimensional branches with `{p_s}`:
    `LocalTransverseChart.relaxedStrata`,
    `LocalTransverseChart.isSmoothManifoldPartition_relaxedStrata`,
    `LocalTransverseChart.not_satisfiesWhitneyA_relaxedStrata`.

## Formalization Notes

- `sections/stratification.tex` (Section 2, line 53,
  `arXiv:2304.10822v1`): Item (2) of the stratification definition prints the frontier condition as
  $\overline{\mathcal{S}} \cap \mathcal{C} = \mathcal{S} \cup \{ \mathcal{S}' \in \mathfrak{X} \mid
  \dim(\mathcal{S}) = 0 \}$ (typographical index slip for $\dim(\mathcal{S}') < \dim(\mathcal{S})$).
  `LocalTransverseChart.erratum_stratification_frontier_index_slip` proves that for `1 ≤ N`, the
  canonical Whitney stratification `C.whitneyStrata` violates this literal condition.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2304_10822

/-! ### 1. Local smooth curve charts and half-branch decompositions -/

/-- A local smooth curve chart around a pairwise transverse intersection point `p_s` of `N`
planar algebraic curves `V(F 0), …, V(F (N - 1))`. Each branch `V(F i) ∩ branchOpen i` is
globally parametrized by a smooth regular curve `param i : (-radius i, radius i) → ℝ²` passing
through `p_s` at `0`, with continuous projection coordinate `coord i : ℝ² → ℝ`. -/
structure LocalTransverseChart {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ) (p_s : ℝ × ℝ) where
  /-- Ambient open neighborhood of `p_s`. -/
  U : Set (ℝ × ℝ)
  /-- `U` is open in `ℝ²`. -/
  isOpen_U : IsOpen U
  /-- `p_s` lies in `U`. -/
  mem_U : p_s ∈ U
  /-- Open neighborhood `branchOpen i ⊆ U` isolating branch `i`. -/
  branchOpen : Fin N → Set (ℝ × ℝ)
  /-- Each `branchOpen i` is open in `ℝ²`. -/
  isOpen_branchOpen : ∀ i, IsOpen (branchOpen i)
  /-- `p_s` lies in every `branchOpen i`. -/
  mem_branchOpen : ∀ i, p_s ∈ branchOpen i
  /-- Each `branchOpen i` is contained in `U`. -/
  branchOpen_subset : ∀ i, branchOpen i ⊆ U
  /-- Parameter interval radius `radius i > 0` for branch `i`. -/
  radius : Fin N → ℝ
  /-- Positivity of `radius i`. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Smooth local parametrization `(-radius i, radius i) → ℝ²` of branch `i`. -/
  param : Fin N → ℝ → ℝ × ℝ
  /-- Each parametrization passes through `p_s` at `t = 0`. -/
  param_zero : ∀ i, param i 0 = p_s
  /-- Each parametrization is `C^ω` (real-analytic, hence `C^∞`) on `(-radius i, radius i)`. -/
  param_contDiff : ∀ i, ContDiffOn ℝ ⊤ (param i) (Set.Ioo (-radius i) (radius i))
  /-- Each parametrization has nonvanishing velocity along `(-radius i, radius i)`. -/
  param_deriv_ne_zero : ∀ i, ∀ t ∈ Set.Ioo (-radius i) (radius i), deriv (param i) t ≠ 0
  /-- Globally continuous linear coordinate `q ↦ ⟪polyTangentVec (F i) p_s, q - p_s⟫`. -/
  coord : Fin N → (ℝ × ℝ) → ℝ
  /-- Continuity of `coord i` on `ℝ²`. -/
  continuous_coord : ∀ i, Continuous (coord i)
  /-- `coord i` is a left inverse to `param i` on `(-radius i, radius i)`. -/
  coord_param : ∀ i, ∀ t ∈ Set.Ioo (-radius i) (radius i), coord i (param i t) = t
  /-- `param i` maps `(-radius i, radius i)` into `zeroLocus (F i) ∩ branchOpen i`. -/
  param_mapsTo : ∀ i, Set.MapsTo (param i) (Set.Ioo (-radius i) (radius i))
    (zeroLocus (F i) ∩ branchOpen i)
  /-- `coord i q` lies in `(-radius i, radius i)` for `q ∈ zeroLocus (F i) ∩ branchOpen i`. -/
  coord_mem_Ioo : ∀ i, ∀ q ∈ zeroLocus (F i) ∩ branchOpen i,
    coord i q ∈ Set.Ioo (-radius i) (radius i)
  /-- `param i (coord i q) = q` for every `q ∈ zeroLocus (F i) ∩ branchOpen i`. -/
  param_coord : ∀ i, ∀ q ∈ zeroLocus (F i) ∩ branchOpen i, param i (coord i q) = q
  /-- Every branch `V(F i)` is smooth inside `U`. -/
  smooth_on_U : ∀ i, singularLocus (F i) ∩ U = ∅
  /-- Distinct curves intersect inside `U` exclusively at `p_s`. -/
  inter_U_eq : ∀ i j : Fin N, i ≠ j → zeroLocus (F i) ∩ zeroLocus (F j) ∩ U = {p_s}

section LocalChartAPI

variable {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}

/-- The `i`-th localized smooth curve branch `V(F i) ∩ branchOpen i`. -/
@[expose] def LocalTransverseChart.curveSet (C : LocalTransverseChart F p_s) (i : Fin N) :
    Set (ℝ × ℝ) :=
  zeroLocus (F i) ∩ C.branchOpen i

/-- The localized critical variety `⋃ i, curveSet i` around `p_s`. -/
@[expose] def LocalTransverseChart.critSet (C : LocalTransverseChart F p_s) : Set (ℝ × ℝ) :=
  ⋃ i : Fin N, C.curveSet i

/-- The negative (`b = false`) or positive (`b = true`) smooth half-branch of `curveSet i`
obtained by removing `p_s`. -/
@[expose] def LocalTransverseChart.halfBranch (C : LocalTransverseChart F p_s) (i : Fin N)
    (b : Bool) : Set (ℝ × ℝ) :=
  C.param i '' (if b then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)

/-- `p_s` lies on every localized curve branch `curveSet i`. -/
theorem LocalTransverseChart.mem_curveSet_self (C : LocalTransverseChart F p_s) (i : Fin N) :
    p_s ∈ C.curveSet i := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-C.radius i) (C.radius i) :=
    ⟨neg_lt_zero.mpr (C.radius_pos i), C.radius_pos i⟩
  simpa [LocalTransverseChart.curveSet, C.param_zero i] using C.param_mapsTo i h0

/-- Every point of `curveSet i` has nonvanishing gradient `polyGrad (F i) q ≠ 0`. -/
theorem LocalTransverseChart.polyGrad_ne_zero_of_mem_curveSet (C : LocalTransverseChart F p_s)
    {i : Fin N} {q : ℝ × ℝ} (hq : q ∈ C.curveSet i) : polyGrad (F i) q ≠ 0 := by
  intro h0
  have hmem : q ∈ singularLocus (F i) ∩ C.U := ⟨⟨hq.1, h0⟩, C.branchOpen_subset i hq.2⟩
  rw [C.smooth_on_U i] at hmem
  exact hmem

/-- Every localized curve branch `curveSet i` is a 1-dimensional `C^ω` (hence `C^∞`) embedded
submanifold of `ℝ²`. -/
theorem LocalTransverseChart.isEmbeddedSubmanifold_curveSet (C : LocalTransverseChart F p_s)
    (i : Fin N) : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ⊤ 1 (C.curveSet i) :=
  isEmbeddedSubmanifold_zeroLocus_inter_open (C.isOpen_branchOpen i)
    fun _ hq ↦ C.polyGrad_ne_zero_of_mem_curveSet hq

/-- Characterization of `halfBranch i b` as the intersection of `curveSet i` with an open
half-space in `ℝ²`. -/
theorem LocalTransverseChart.halfBranch_eq_inter_open (C : LocalTransverseChart F p_s)
    (i : Fin N) (b : Bool) :
    C.halfBranch i b =
      C.curveSet i ∩
        C.coord i ⁻¹' (if b then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0) := by
  ext q
  simp only [LocalTransverseChart.halfBranch, mem_image, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht_full : t ∈ Set.Ioo (-C.radius i) (C.radius i) := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht
      · exact ⟨ht.1, lt_trans ht.2 (C.radius_pos i)⟩
      · exact ⟨lt_trans (neg_lt_zero.mpr (C.radius_pos i)) ht.1, ht.2⟩
    exact ⟨C.param_mapsTo i ht_full, by rwa [C.coord_param i t ht_full]⟩
  · rintro ⟨hq, hcoord⟩
    exact ⟨C.coord i q, hcoord, C.param_coord i q hq⟩

/-- Every `halfBranch i b` is a 1-dimensional `C^ω` (hence `C^∞`) embedded submanifold of `ℝ²`. -/
theorem LocalTransverseChart.isEmbeddedSubmanifold_halfBranch (C : LocalTransverseChart F p_s)
    (i : Fin N) (b : Bool) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ⊤ 1 (C.halfBranch i b) := by
  rw [C.halfBranch_eq_inter_open]
  refine Manifold.isEmbeddedSubmanifold_inter_isOpen (C.isEmbeddedSubmanifold_curveSet i) ?_
  refine (C.continuous_coord i).isOpen_preimage _ ?_
  cases b <;> simp [isOpen_Ioo]

/-- Every `halfBranch i b` is nonempty. -/
theorem LocalTransverseChart.halfBranch_nonempty (C : LocalTransverseChart F p_s)
    (i : Fin N) (b : Bool) : (C.halfBranch i b).Nonempty := by
  cases b
  · refine ⟨C.param i (-(C.radius i / 2)), -(C.radius i / 2), ?_, rfl⟩
    have hr := C.radius_pos i
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    constructor <;> linarith
  · refine ⟨C.param i (C.radius i / 2), C.radius i / 2, ?_, rfl⟩
    have hr := C.radius_pos i
    simp only [↓reduceIte, mem_Ioo]
    constructor <;> linarith

/-- `p_s` does not belong to any open half-branch `halfBranch i b`. -/
theorem LocalTransverseChart.not_mem_halfBranch (C : LocalTransverseChart F p_s)
    (i : Fin N) (b : Bool) : p_s ∉ C.halfBranch i b := by
  rw [C.halfBranch_eq_inter_open]
  rintro ⟨_, hcoord⟩
  have h0 : C.coord i p_s = 0 := by
    calc
      C.coord i p_s = C.coord i (C.param i 0) := by rw [C.param_zero i]
      _ = 0 := C.coord_param i 0 ⟨neg_lt_zero.mpr (C.radius_pos i), C.radius_pos i⟩
  rw [mem_preimage, h0] at hcoord
  cases b <;> simp at hcoord

/-- Every `curveSet i` decomposes into `halfBranch i false ∪ halfBranch i true ∪ {p_s}`. -/
theorem LocalTransverseChart.curveSet_eq_union (C : LocalTransverseChart F p_s) (i : Fin N) :
    C.curveSet i = C.halfBranch i false ∪ C.halfBranch i true ∪ {p_s} := by
  ext q
  constructor
  · intro hq
    by_cases hqp : q = p_s
    · exact Or.inr hqp
    · left
      have hcoord_mem := C.coord_mem_Ioo i q hq
      have hcoord_ne : C.coord i q ≠ 0 := by
        intro h0
        apply hqp
        calc
          q = C.param i (C.coord i q) := (C.param_coord i q hq).symm
          _ = C.param i 0 := by rw [h0]
          _ = p_s := C.param_zero i
      rcases lt_or_gt_of_ne hcoord_ne with hneg | hpos
      · left
        rw [C.halfBranch_eq_inter_open]
        exact ⟨hq, ⟨hcoord_mem.1, hneg⟩⟩
      · right
        rw [C.halfBranch_eq_inter_open]
        exact ⟨hq, ⟨hpos, hcoord_mem.2⟩⟩
  · rintro ((hfalse | htrue) | rfl)
    · rw [C.halfBranch_eq_inter_open] at hfalse
      exact hfalse.1
    · rw [C.halfBranch_eq_inter_open] at htrue
      exact htrue.1
    · exact C.mem_curveSet_self i

/-- The closure of `halfBranch i b` inside `critSet` is `halfBranch i b ∪ {p_s}`. -/
theorem LocalTransverseChart.closure_halfBranch_inter_critSet (C : LocalTransverseChart F p_s)
    (i : Fin N) (b : Bool) :
    closure (C.halfBranch i b) ∩ C.critSet = C.halfBranch i b ∪ {p_s} := by
  ext q
  simp only [mem_inter_iff, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨hq_cl, hq_crit⟩
    have hq_zero_i : q ∈ zeroLocus (F i) := by
      refine (isClosed_zeroLocus (F i)).closure_subset_iff.mpr ?_ hq_cl
      intro x hx
      rw [C.halfBranch_eq_inter_open] at hx
      exact hx.1.1
    rw [LocalTransverseChart.critSet, mem_iUnion] at hq_crit
    obtain ⟨j, hqj⟩ := hq_crit
    by_cases hji : j = i
    · subst hji
      rw [C.curveSet_eq_union] at hqj
      rcases hqj with (hfalse | htrue) | rfl
      · cases b
        · exact Or.inl hfalse
        · exfalso
          have hcoord_cl : C.coord j q ∈ closure (Set.Ioo 0 (C.radius j)) := by
            have himg : C.coord j '' C.halfBranch j true ⊆ Set.Ioo 0 (C.radius j) := by
              rintro _ ⟨x, hx, rfl⟩
              rw [C.halfBranch_eq_inter_open] at hx
              exact hx.2
            exact closure_mono himg (image_closure_subset_closure_image (C.continuous_coord j)
              (mem_image_of_mem _ hq_cl))
          have hcoord_icc := closure_minimal Ioo_subset_Icc_self isClosed_Icc hcoord_cl
          rw [C.halfBranch_eq_inter_open] at hfalse
          have hlt := hfalse.2.2
          linarith [hcoord_icc.1]
      · cases b
        · exfalso
          have hcoord_cl : C.coord j q ∈ closure (Set.Ioo (-C.radius j) 0) := by
            have himg : C.coord j '' C.halfBranch j false ⊆ Set.Ioo (-C.radius j) 0 := by
              rintro _ ⟨x, hx, rfl⟩
              rw [C.halfBranch_eq_inter_open] at hx
              exact hx.2
            exact closure_mono himg (image_closure_subset_closure_image (C.continuous_coord j)
              (mem_image_of_mem _ hq_cl))
          have hcoord_icc := closure_minimal Ioo_subset_Icc_self isClosed_Icc hcoord_cl
          rw [C.halfBranch_eq_inter_open] at htrue
          have hgt := htrue.2.1
          linarith [hcoord_icc.2]
        · exact Or.inl htrue
      · exact Or.inr rfl
    · right
      have hmem_inter : q ∈ zeroLocus (F i) ∩ zeroLocus (F j) ∩ C.U :=
        ⟨⟨hq_zero_i, hqj.1⟩, C.branchOpen_subset j hqj.2⟩
      rwa [C.inter_U_eq i j (Ne.symm hji), mem_singleton_iff] at hmem_inter
  · rintro (hmem | hqp)
    · refine ⟨subset_closure hmem, ?_⟩
      rw [LocalTransverseChart.critSet, mem_iUnion]
      refine ⟨i, ?_⟩
      rw [C.curveSet_eq_union]
      cases b
      · exact Or.inl (Or.inl hmem)
      · exact Or.inl (Or.inr hmem)
    · subst q
      refine ⟨?_, mem_iUnion.mpr ⟨i, C.mem_curveSet_self i⟩⟩
      let seq : ℕ → ℝ := fun k ↦
        if b then C.radius i / (k + 2 : ℝ) else -(C.radius i / (k + 2 : ℝ))
      have hseq_mem : ∀ k, C.param i (seq k) ∈ C.halfBranch i b := fun k ↦ by
        refine ⟨seq k, ?_, rfl⟩
        have hr := C.radius_pos i
        have hk : (0 : ℝ) < k + 2 := by positivity
        have hlt : C.radius i / (k + 2 : ℝ) < C.radius i := by
          rw [div_lt_iff₀ hk]
          nlinarith
        cases b <;> simp only [seq, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
        · exact ⟨by linarith, neg_lt_zero.mpr (div_pos hr hk)⟩
        · exact ⟨div_pos hr hk, hlt⟩
      have hseq_lim : Tendsto seq atTop (𝓝 0) := by
        have hdiv : Tendsto (fun k : ℕ ↦ C.radius i / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        cases b <;> simp only [seq, Bool.false_eq_true, ↓reduceIte]
        · simpa using hdiv.neg
        · exact hdiv
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (-C.radius i) (C.radius i) :=
        ⟨neg_lt_zero.mpr (C.radius_pos i), C.radius_pos i⟩
      have hcont0 : ContinuousAt (C.param i) 0 :=
        ((C.param_contDiff i 0 h0_mem).continuousWithinAt).continuousAt
          (isOpen_Ioo.mem_nhds h0_mem)
      have hparam_lim : Tendsto (fun k ↦ C.param i (seq k)) atTop (𝓝 p_s) := by
        have hlim0 : Tendsto (fun k ↦ C.param i (seq k)) atTop (𝓝 (C.param i 0)) :=
          hcont0.tendsto.comp hseq_lim
        exact (congrArg (Tendsto (fun k ↦ C.param i (seq k)) atTop)
          (congrArg 𝓝 (C.param_zero i))).mp hlim0
      exact mem_closure_of_tendsto hparam_lim (Eventually.of_forall hseq_mem)

end LocalChartAPI

private lemma exists_local_curve_chart_single {f : MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}
    {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hzero : evalPlane p_s f = 0) (hgrad : polyGrad f p_s ≠ 0) :
    ∃ (V : Set (ℝ × ℝ)) (r : ℝ) (γ : ℝ → ℝ × ℝ),
      IsOpen V ∧ p_s ∈ V ∧ V ⊆ U₀ ∧ 0 < r ∧
      γ 0 = p_s ∧
      ContDiffOn ℝ ⊤ γ (Set.Ioo (-r) r) ∧
      (∀ t ∈ Set.Ioo (-r) r, deriv γ t ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-r) r,
        (polyTangentVec f p_s).1 * ((γ t).1 - p_s.1) +
          (polyTangentVec f p_s).2 * ((γ t).2 - p_s.2) = t) ∧
      Set.MapsTo γ (Set.Ioo (-r) r) (zeroLocus f ∩ V) ∧
      (∀ q ∈ zeroLocus f ∩ V,
        (polyTangentVec f p_s).1 * (q.1 - p_s.1) +
          (polyTangentVec f p_s).2 * (q.2 - p_s.2) ∈ Set.Ioo (-r) r) ∧
      (∀ q ∈ zeroLocus f ∩ V,
        γ ((polyTangentVec f p_s).1 * (q.1 - p_s.1) +
          (polyTangentVec f p_s).2 * (q.2 - p_s.2)) = q) := by
  let τ := polyTangentVec f p_s
  let g := polyGrad f p_s
  have hnorm_pos : 0 < g.1 ^ 2 + g.2 ^ 2 := by
    by_contra hle
    push Not at hle
    have ha : g.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    have hb : g.2 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    exact hgrad (Prod.ext ha hb)
  set S : ℝ := g.1 ^ 2 + g.2 ^ 2
  have hS : S ≠ 0 := hnorm_pos.ne'
  let coordFn : (ℝ × ℝ) → ℝ := fun q ↦ τ.1 * (q.1 - p_s.1) + τ.2 * (q.2 - p_s.2)
  let Ψ : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (coordFn q, evalPlane q f)
  let D1 : (ℝ × ℝ) →L[ℝ] ℝ :=
    τ.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + τ.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := D1.prod (evalPlaneDeriv f p_s)
  let Dinv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((τ.1 / S) • ContinuousLinearMap.fst ℝ ℝ ℝ + (g.1 / S) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((τ.2 / S) • ContinuousLinearMap.fst ℝ ℝ ℝ + (g.2 / S) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hleft : ∀ v : ℝ × ℝ, Dinv (D v) = v := fun v ↦ by
    apply Prod.ext
    · simp only [Dinv, D, D1, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul, τ, polyTangentVec_fst, polyTangentVec_snd, g]
      field_simp [hS]
      simp only [S, g]
      ring
    · simp only [Dinv, D, D1, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul, τ, polyTangentVec_fst, polyTangentVec_snd, g]
      field_simp [hS]
      simp only [S, g]
      ring
  have hright : ∀ w : ℝ × ℝ, D (Dinv w) = w := fun w ↦ by
    apply Prod.ext
    · simp only [Dinv, D, D1, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul, τ, polyTangentVec_fst, polyTangentVec_snd, g]
      field_simp [hS]
      simp only [S, g]
      ring
    · simp only [Dinv, D, D1, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        evalPlaneDeriv_apply, smul_eq_mul, τ, polyTangentVec_fst, polyTangentVec_snd, g]
      field_simp [hS]
      simp only [S, g]
      ring
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse D Dinv hleft hright
  have hcoord_cd : ContDiff ℝ ⊤ coordFn :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).add
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have hΨ_cd : ContDiff ℝ ⊤ Ψ := hcoord_cd.prodMk (contDiff_evalPlane f ⊤)
  have hcoord_fd_at : ∀ q : ℝ × ℝ, HasFDerivAt coordFn D1 q := fun q ↦ by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const p_s.1).const_mul τ.1
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const p_s.2).const_mul τ.2
    convert h1.add h2 using 1
  have hΨ_fd : HasFDerivAt Ψ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p_s :=
    (hcoord_fd_at p_s).prodMk (hasFDerivAt_evalPlane f p_s)
  have hΨ_strict : HasStrictFDerivAt Ψ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p_s := by
    have hs := hΨ_cd.hasStrictFDerivAt (x := p_s) (by simp)
    rwa [hΨ_fd.fderiv] at hs
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have hp_src : p_s ∈ e.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  have he_ps : e p_s = (0, 0) := by
    have hcoe : e p_s = Ψ p_s := hΨ_strict.toOpenPartialHomeomorph_coe ▸ rfl
    rw [hcoe]
    refine Prod.ext ?_ hzero
    simp [Ψ, coordFn]
  have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ e.target := by
    rw [← he_ps]
    exact e.map_source hp_src
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp e.open_target (0, 0) h0_tgt
  let γ : ℝ → ℝ × ℝ := fun t ↦ e.symm (t, 0)
  have hbox_tgt : ∀ t ∈ Set.Ioo (-δ) δ, ((t : ℝ), (0 : ℝ)) ∈ e.target := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_zero]
    exact max_lt (abs_lt.mpr ht) hδ_pos
  have hγ_cd : ContDiffOn ℝ ⊤ γ (Set.Ioo (-δ) δ) := by
    have hsymm_cd : ContDiffOn ℝ ⊤ e.symm e.target :=
      hΨ_strict.contDiffOn_toOpenPartialHomeomorph_symm hΨ_cd.contDiffOn
    have hline : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ ((t : ℝ), (0 : ℝ))) (Set.Ioo (-δ) δ) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact hsymm_cd.comp hline hbox_tgt
  have hγ_zero : γ 0 = p_s := by
    dsimp only [γ]
    rw [← he_ps]
    exact e.left_inv hp_src
  have hW_open : IsOpen (U₀ ∩ e.source) := hU₀.inter e.open_source
  have h0_mem_δ : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hγ_cont0 : ContinuousAt γ 0 :=
    ((hγ_cd 0 h0_mem_δ).continuousWithinAt).continuousAt (isOpen_Ioo.mem_nhds h0_mem_δ)
  have hγ0_W : γ 0 ∈ U₀ ∩ e.source := by
    rw [hγ_zero]
    exact ⟨hpU₀, hp_src⟩
  have hnhds0 : γ ⁻¹' (U₀ ∩ e.source) ∈ 𝓝 (0 : ℝ) :=
    hγ_cont0.preimage_mem_nhds (hW_open.mem_nhds hγ0_W)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds0
  let r : ℝ := min δ r₀
  have hr_pos : 0 < r := lt_min hδ_pos hr₀_pos
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_le_r₀ : r ≤ r₀ := min_le_right _ _
  have hIoo_sub : Set.Ioo (-r) r ⊆ Set.Ioo (-δ) δ :=
    Set.Ioo_subset_Ioo (neg_le_neg hr_le_δ) hr_le_δ
  have hγ_mem_W : ∀ t ∈ Set.Ioo (-r) r, γ t ∈ U₀ ∩ e.source := fun t ht ↦ by
    refine hr₀_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (abs_lt.mpr ht) hr_le_r₀
  let V : Set (ℝ × ℝ) :=
    U₀ ∩ e.source ∩ e ⁻¹' (Set.Ioo (-r) r ×ˢ Set.Ioo (-δ) δ)
  have hV_open : IsOpen V := by
    simpa only [V, Set.inter_assoc] using
      hU₀.inter (e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo))
  have hpV : p_s ∈ V := by
    refine ⟨⟨hpU₀, hp_src⟩, ?_⟩
    rw [mem_preimage, he_ps]
    exact ⟨⟨neg_lt_zero.mpr hr_pos, hr_pos⟩, ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩⟩
  refine ⟨V, r, γ, hV_open, hpV, fun _ hq ↦ hq.1.1, hr_pos, hγ_zero,
    hγ_cd.mono hIoo_sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht_δ := hIoo_sub ht
    have hdiff_γ : DifferentiableAt ℝ γ t :=
      ((hγ_cd t ht_δ).differentiableWithinAt (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds ht_δ)
    have he_eq : ∀ s ∈ Set.Ioo (-δ) δ, Ψ (γ s) = (s, 0) := fun s hs ↦ by
      have hcoe : Ψ (γ s) = e (e.symm (s, 0)) := hΨ_strict.toOpenPartialHomeomorph_coe ▸ rfl
      rw [hcoe, e.right_inv (hbox_tgt s hs)]
    have hcomp_deriv : HasDerivAt (fun s ↦ Ψ (γ s)) (1, 0) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ ((s : ℝ), (0 : ℝ))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      exact hline.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_δ) he_eq)
    let Jt : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := D1.prod (evalPlaneDeriv f (γ t))
    have hΨ_at : HasFDerivAt Ψ Jt (γ t) :=
      (hcoord_fd_at (γ t)).prodMk (hasFDerivAt_evalPlane f (γ t))
    have hchain : HasDerivAt (fun s ↦ Ψ (γ s)) (Jt (deriv γ t)) t :=
      hΨ_at.comp_hasDerivAt t hdiff_γ.hasDerivAt
    have hJ_eq : Jt (deriv γ t) = (1, 0) := hchain.unique hcomp_deriv
    intro h0
    rw [h0, map_zero] at hJ_eq
    exact one_ne_zero (congrArg Prod.fst hJ_eq).symm
  · intro t ht
    have ht_δ := hIoo_sub ht
    have hcoe : Ψ (γ t) = e (e.symm (t, 0)) := hΨ_strict.toOpenPartialHomeomorph_coe ▸ rfl
    have hpair : Ψ (γ t) = (t, 0) := hcoe.trans (e.right_inv (hbox_tgt t ht_δ))
    exact congrArg Prod.fst hpair
  · intro t ht
    have ht_δ := hIoo_sub ht
    have hcoe : Ψ (γ t) = e (e.symm (t, 0)) := hΨ_strict.toOpenPartialHomeomorph_coe ▸ rfl
    have hpair : Ψ (γ t) = (t, 0) := hcoe.trans (e.right_inv (hbox_tgt t ht_δ))
    have hW := hγ_mem_W t ht
    refine ⟨congrArg Prod.snd hpair, ⟨hW, ?_⟩⟩
    rw [mem_preimage]
    have he_γ : e (γ t) = (t, 0) := e.right_inv (hbox_tgt t ht_δ)
    rw [he_γ]
    exact ⟨ht, h0_mem_δ⟩
  · intro q ⟨_, hqV⟩
    have hcoe : e q = Ψ q := hΨ_strict.toOpenPartialHomeomorph_coe ▸ rfl
    have hmem := hqV.2
    rw [mem_preimage, hcoe] at hmem
    exact hmem.1
  · intro q ⟨hqf, hqV⟩
    have hcoe : e q = Ψ q := hΨ_strict.toOpenPartialHomeomorph_coe ▸ rfl
    have heq : e q = (coordFn q, 0) := by
      rw [hcoe]
      exact Prod.ext rfl hqf
    dsimp only [γ]
    rw [← heq]
    exact e.left_inv hqV.1.2

/-- **Existence of local smooth curve charts** around a pairwise transverse intersection point
`p_s` of `N` planar algebraic curves `V(F 0), …, V(F (N - 1))`. -/
theorem exists_localTransverseChart {N : ℕ} (F : Fin N → MvPolynomial (Fin 2) ℝ)
    {p_s : ℝ × ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hpU₀ : p_s ∈ U₀)
    (hzero : ∀ i : Fin N, evalPlane p_s (F i) = 0)
    (hgrad : ∀ i : Fin N, polyGrad (F i) p_s ≠ 0)
    (hsmooth : ∀ i : Fin N, singularLocus (F i) ∩ U₀ = ∅)
    (hinter : ∀ i j : Fin N, i ≠ j → zeroLocus (F i) ∩ zeroLocus (F j) ∩ U₀ = {p_s}) :
    Nonempty (LocalTransverseChart F p_s) := by
  choose V r γ hV_open hpV hV_sub hr_pos hγ_zero hγ_cd hγ_deriv hcoord_γ hγ_maps hcoord_mem hγ_coord
    using fun i ↦ exists_local_curve_chart_single hU₀ hpU₀ (hzero i) (hgrad i)
  refine ⟨{
    U := U₀
    isOpen_U := hU₀
    mem_U := hpU₀
    branchOpen := V
    isOpen_branchOpen := hV_open
    mem_branchOpen := hpV
    branchOpen_subset := hV_sub
    radius := r
    radius_pos := hr_pos
    param := γ
    param_zero := hγ_zero
    param_contDiff := hγ_cd
    param_deriv_ne_zero := hγ_deriv
    coord := fun i q ↦ (polyTangentVec (F i) p_s).1 * (q.1 - p_s.1) +
      (polyTangentVec (F i) p_s).2 * (q.2 - p_s.2)
    continuous_coord := fun i ↦
      (continuous_const.mul (continuous_fst.sub continuous_const)).add
        (continuous_const.mul (continuous_snd.sub continuous_const))
    coord_param := hcoord_γ
    param_mapsTo := hγ_maps
    coord_mem_Ioo := hcoord_mem
    param_coord := hγ_coord
    smooth_on_U := hsmooth
    inter_U_eq := hinter
  }⟩

/-! ### 2. Canonical Whitney stratification and Jacobian rank constancy -/

/-- Index type for the canonical `(2N + 1)`-stratum Whitney stratification of `N` curves meeting at
`p_s`: `2N` open half-branches `(i, b)` and `1` zero-dimensional singular stratum `()`. -/
abbrev WhitneyIndex (N : ℕ) : Type :=
  (Fin N × Bool) ⊕ Unit

/-- Dimension assignment (`1` on each half-branch, `0` at `{p_s}`) for `WhitneyIndex N`. -/
@[expose] def whitneyDim {N : ℕ} : WhitneyIndex N → ℕ
  | Sum.inl _ => 1
  | Sum.inr () => 0

/-- The canonical `(2N + 1)`-stratum Whitney stratification `̃𝔛` of `C.critSet` (`5` strata for
`N = 2`). -/
@[expose] def LocalTransverseChart.whitneyStrata {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) : WhitneyIndex N → Set (ℝ × ℝ)
  | Sum.inl (i, b) => C.halfBranch i b
  | Sum.inr () => {p_s}

section WhitneyStratificationTheorems

variable {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}

/-- Pairwise disjointness of the strata in `C.whitneyStrata`. -/
theorem LocalTransverseChart.pairwiseDisjoint_whitneyStrata (C : LocalTransverseChart F p_s) :
    Pairwise (Disjoint on C.whitneyStrata) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro q hqa hqb
  rcases a with ⟨i, bi⟩ | ⟨⟩ <;> rcases b with ⟨j, bj⟩ | ⟨⟩
  · by_cases hij : i = j
    · subst hij
      have hbi_ne : bi ≠ bj := fun h ↦ hab (by rw [h])
      change q ∈ C.halfBranch i bi at hqa
      change q ∈ C.halfBranch i bj at hqb
      rw [C.halfBranch_eq_inter_open] at hqa hqb
      have hci := hqa.2
      have hcj := hqb.2
      cases bi <;> cases bj <;> simp at hbi_ne hci hcj <;> linarith
    · change q ∈ C.halfBranch i bi at hqa
      change q ∈ C.halfBranch j bj at hqb
      rw [C.halfBranch_eq_inter_open] at hqa hqb
      have hmem : q ∈ zeroLocus (F i) ∩ zeroLocus (F j) ∩ C.U :=
        ⟨⟨hqa.1.1, hqb.1.1⟩, C.branchOpen_subset i hqa.1.2⟩
      rw [C.inter_U_eq i j hij, mem_singleton_iff] at hmem
      rw [hmem] at hqa
      exact C.not_mem_halfBranch i bi (by rwa [C.halfBranch_eq_inter_open])
  · change q ∈ {p_s} at hqb
    rw [mem_singleton_iff] at hqb
    subst hqb
    exact C.not_mem_halfBranch i bi hqa
  · change q ∈ {p_s} at hqa
    rw [mem_singleton_iff] at hqa
    subst hqa
    exact C.not_mem_halfBranch j bj hqb
  · exact hab rfl

/-- The canonical `(2N + 1)`-stratum family `C.whitneyStrata` forms a smooth stratification of
`C.critSet` whenever `1 ≤ N`. -/
theorem LocalTransverseChart.isSmoothStratification_whitneyStrata
    (C : LocalTransverseChart F p_s) (hN : 1 ≤ N) :
    IsSmoothStratification C.critSet C.whitneyStrata whitneyDim := by
  have hi0 : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hsub_emb : ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ (whitneyDim a)
      (C.whitneyStrata a) := by
    rintro (⟨i, b⟩ | ⟨⟩)
    · exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top
        (C.isEmbeddedSubmanifold_halfBranch i b)
    · exact Manifold.isEmbeddedSubmanifold_singleton p_s
  have hunion : (⋃ a, C.whitneyStrata a) = C.critSet := by
    ext q
    simp only [mem_iUnion, LocalTransverseChart.critSet]
    constructor
    · rintro ⟨⟨i, b⟩ | ⟨⟩, hq⟩
      · refine ⟨i, ?_⟩
        rw [C.curveSet_eq_union]
        cases b
        · exact Or.inl (Or.inl hq)
        · exact Or.inl (Or.inr hq)
      · obtain ⟨i⟩ := hi0
        change q ∈ {p_s} at hq
        rw [mem_singleton_iff] at hq
        subst hq
        exact ⟨i, C.mem_curveSet_self i⟩
    · rintro ⟨i, hq⟩
      rw [C.curveSet_eq_union] at hq
      rcases hq with (hfalse | htrue) | rfl
      · exact ⟨Sum.inl (i, false), hfalse⟩
      · exact ⟨Sum.inl (i, true), htrue⟩
      · exact ⟨Sum.inr (), rfl⟩
  have hstrat : Topology.IsStratification C.critSet C.whitneyStrata := by
    refine {
      locallyFinite := fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      nonempty_stratum := by
        rintro (⟨i, b⟩ | ⟨⟩)
        · exact C.halfBranch_nonempty i b
        · exact singleton_nonempty p_s
      isLocallyClosed_stratum := fun a ↦ (hsub_emb a).isLocallyClosed
      pairwiseDisjoint := C.pairwiseDisjoint_whitneyStrata
      iUnion_eq := hunion
      frontier_cond := by
        rintro (⟨i, b⟩ | ⟨⟩)
        · refine ⟨{Sum.inl (i, b), Sum.inr ()}, ?_⟩
          change closure (C.halfBranch i b) ∩ C.critSet = _
          rw [C.closure_halfBranch_inter_critSet, Topology.strataUnion_def]
          ext q
          simp [LocalTransverseChart.whitneyStrata]
        · refine ⟨{Sum.inr ()}, ?_⟩
          rw [Topology.strataUnion_singleton]
          ext q
          simp only [LocalTransverseChart.whitneyStrata, closure_singleton, mem_inter_iff,
            mem_singleton_iff, and_iff_left_iff_imp]
          rintro rfl
          obtain ⟨i⟩ := hi0
          exact mem_iUnion.mpr ⟨i, C.mem_curveSet_self i⟩
    }
  have hidx : IsSubsetIndexStratification C.critSet C.whitneyStrata
      (fun a ↦ (whitneyDim a : ℤ)) 1 := by
    rw [isSubsetIndexStratification_iff]
    refine ⟨hunion, C.pairwiseDisjoint_whitneyStrata, ?_, ?_⟩
    · rintro (⟨i, b⟩ | ⟨⟩) <;> simp [whitneyDim]
    · intro a q ⟨⟨hq_cl, hq_crit⟩, hqa⟩
      rw [← hunion, mem_iUnion] at hq_crit
      obtain ⟨b, hqb⟩ := hq_crit
      have hab : a ≠ b := by
        rintro rfl
        exact hqa hqb
      have hdim_lt : (whitneyDim b : ℤ) < whitneyDim a := by
        rcases a with ⟨i, bi⟩ | ⟨⟩
        · have hmem : q ∈ C.halfBranch i bi ∪ {p_s} := by
            rw [← C.closure_halfBranch_inter_critSet]
            exact ⟨hq_cl, hunion ▸ mem_iUnion.mpr ⟨b, hqb⟩⟩
          rcases hmem with hq_hb | rfl
          · exact absurd hq_hb hqa
          · rcases b with ⟨j, bj⟩ | ⟨⟩
            · exact absurd hqb (C.not_mem_halfBranch j bj)
            · simp [whitneyDim]
        · simp only [LocalTransverseChart.whitneyStrata, closure_singleton,
            mem_singleton_iff] at hq_cl
          subst hq_cl
          rcases b with ⟨j, bj⟩ | ⟨⟩
          · exact absurd hqb (C.not_mem_halfBranch j bj)
          · exact absurd rfl hab
      exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hdim_lt, hqb⟩⟩
  exact ⟨hstrat, hidx, hsub_emb⟩

/-- **Counterexample to the literal printed frontier condition (`sections/stratification.tex:53`)**:
Item (2) of the stratification definition in `arXiv:2304.10822v1` prints the frontier condition as
`closure S ∩ C = S ∪ ⋃ {S' | dim S = 0}` (typographical index slip for `dim S' < dim S`). For any
`1 ≤ N`, the canonical `(2N + 1)`-stratum Whitney stratification `C.whitneyStrata` violates this
literal condition both for `S = {p_s}` (whose closure in `C.critSet` is `{p_s}` rather than all of
`C.critSet`) and for every 1-dimensional half-branch `S = C.halfBranch i b` (whose closure in
`C.critSet` contains `p_s ∉ C.halfBranch i b`). -/
theorem LocalTransverseChart.erratum_stratification_frontier_index_slip
    (C : LocalTransverseChart F p_s) (hN : 1 ≤ N) :
    ¬ (∀ a : WhitneyIndex N,
      closure (C.whitneyStrata a) ∩ C.critSet =
        C.whitneyStrata a ∪ ⋃ (b : WhitneyIndex N) (_ : whitneyDim a = 0), C.whitneyStrata b) := by
  intro hlit
  have h0 := hlit (Sum.inr ())
  have hi0 : Fin N := ⟨0, by omega⟩
  obtain ⟨q, hq⟩ := C.halfBranch_nonempty hi0 true
  have hq_rhs : q ∈ C.whitneyStrata (Sum.inr ()) ∪
      ⋃ (b : WhitneyIndex N) (_ : whitneyDim (Sum.inr () : WhitneyIndex N) = 0),
        C.whitneyStrata b := by
    right
    refine mem_iUnion.mpr ⟨Sum.inl (hi0, true), mem_iUnion.mpr ⟨rfl, hq⟩⟩
  rw [← h0] at hq_rhs
  simp only [LocalTransverseChart.whitneyStrata, closure_singleton, mem_inter_iff,
    mem_singleton_iff] at hq_rhs
  exact C.not_mem_halfBranch hi0 true (hq_rhs.1 ▸ hq)

private lemma tangentGrassmannian_congr {d : ℕ} {Z₁ Z₂ : Set (ℝ × ℝ)} (hZ : Z₁ = Z₂)
    (h₁ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ d Z₁)
    (h₂ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ d Z₂)
    {q : ℝ × ℝ} (hq₁ : q ∈ Z₁) (hq₂ : q ∈ Z₂) :
    tangentGrassmannian d h₁ hq₁ = tangentGrassmannian d h₂ hq₂ := by
  subst hZ
  rfl

/-- **Main Whitney Stratification Theorem**: For `1 ≤ N`, the `(2N + 1)`-stratum decomposition
`C.whitneyStrata` of `C.critSet` satisfies both Whitney regularity Conditions (A) and (B). -/
theorem LocalTransverseChart.isWhitneyStratification_whitneyStrata
    (C : LocalTransverseChart F p_s) (hN : 1 ≤ N) :
    IsWhitneyStratification C.critSet C.whitneyStrata whitneyDim := by
  have hs := C.isSmoothStratification_whitneyStrata hN
  refine ⟨hs, fun a b ↦ ?_⟩
  rcases a with ⟨i, bi⟩ | ⟨⟩
  · have hopen_i : IsOpen (C.branchOpen i ∩
        C.coord i ⁻¹' (if bi then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)) :=
      (C.isOpen_branchOpen i).inter
        ((C.continuous_coord i).isOpen_preimage _ (by cases bi <;> simp [isOpen_Ioo]))
    have hreg_i : ∀ q ∈ zeroLocus (F i) ∩ C.branchOpen i, polyGrad (F i) q ≠ 0 :=
      fun _ hq ↦ C.polyGrad_ne_zero_of_mem_curveSet hq
    have hsub_eq : C.whitneyStrata (Sum.inl (i, bi)) =
        zeroLocus (F i) ∩ C.branchOpen i ∩
          (C.branchOpen i ∩
            C.coord i ⁻¹' (if bi then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)) := by
      ext q
      simp only [LocalTransverseChart.whitneyStrata, C.halfBranch_eq_inter_open,
        LocalTransverseChart.curveSet, mem_inter_iff]
      tauto
    rcases b with ⟨j, bj⟩ | ⟨⟩
    · by_cases hij : i = j
      · subst hij
        by_cases hbij : bi = bj
        · subst hbij
          refine ⟨?_, ?_⟩
          · intro y hy x hx hx_lim τ hτ
            have hy_curve : y ∈ C.curveSet i := (hsub_eq ▸ hy.1).1
            have hy_grad : polyGrad (F i) y ≠ 0 := C.polyGrad_ne_zero_of_mem_curveSet hy_curve
            have hx' : ∀ k, x k ∈ zeroLocus (F i) ∩ C.branchOpen i ∩
                (C.branchOpen i ∩
                  C.coord i ⁻¹' (if bi then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)) :=
              fun k ↦ hsub_eq ▸ hx k
            have hlim1 := tendsto_tangentGrassmannian_subCurve (C.isOpen_branchOpen i) hopen_i
              hreg_i (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) hy_grad hx' hx_lim
            have hτ' : Tendsto (fun k ↦ tangentGrassmannian 1
                (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx' k)) atTop (𝓝 τ) :=
              hτ.congr fun k ↦ tangentGrassmannian_congr (d := 1) hsub_eq
                (hs.2.2 (Sum.inl (i, bi))) (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx k) (hx' k)
            let τ1 : TauCeti.finiteGrassmannian ℝ 1 2 := τ
            have hτ1 : Tendsto (fun k ↦ tangentGrassmannian 1
                (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx' k)) atTop (𝓝 τ1) := hτ'
            have heq_τ : τ1 = toGrassmannian2 1 (polyTangentLine (F i) y)
                (finrank_polyTangentLine hy_grad) :=
              tendsto_nhds_unique hτ1 hlim1
            have hτ_val : τ.1 = τ1.1 := rfl
            have htsub : tangentSubspace2 (C.whitneyStrata (Sum.inl (i, bi))) y =
                polyTangentLine (F i) y := by
              rw [hsub_eq, tangentSubspace2_inter_isOpen hopen_i (hsub_eq ▸ hy.1).2]
              exact submanifoldTangentSubspace_zeroLocus_inter_open (C.isOpen_branchOpen i)
                hreg_i hy_curve
            rw [htsub, hτ_val, heq_τ, coe_toGrassmannian2]
            intro v hv
            exact Submodule.mem_map_of_mem hv
          · intro y hy x yk hx hyk hne hx_lim hyk_lim τ ℓ hτ hℓ
            have hy_curve : y ∈ C.curveSet i := (hsub_eq ▸ hy.1).1
            have hy_grad : polyGrad (F i) y ≠ 0 := C.polyGrad_ne_zero_of_mem_curveSet hy_curve
            have hx' : ∀ k, x k ∈ zeroLocus (F i) ∩ C.branchOpen i ∩
                (C.branchOpen i ∩
                  C.coord i ⁻¹' (if bi then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)) :=
              fun k ↦ hsub_eq ▸ hx k
            have hlim1 := tendsto_tangentGrassmannian_subCurve (C.isOpen_branchOpen i) hopen_i
              hreg_i (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) hy_grad hx' hx_lim
            have hτ' : Tendsto (fun k ↦ tangentGrassmannian 1
                (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx' k)) atTop (𝓝 τ) :=
              hτ.congr fun k ↦ tangentGrassmannian_congr (d := 1) hsub_eq
                (hs.2.2 (Sum.inl (i, bi))) (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx k) (hx' k)
            have hlim2 := secant_tendsto_polyTangentLine hy_grad
              (fun k ↦ (hsub_eq ▸ hx k).1.1) (fun k ↦ (hsub_eq ▸ hyk k).1.1)
              hne hx_lim hyk_lim
            let τ1 : TauCeti.finiteGrassmannian ℝ 1 2 := τ
            have hτ1 : Tendsto (fun k ↦ tangentGrassmannian 1
                (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx' k)) atTop (𝓝 τ1) := hτ'
            have heq_τ : τ1 = toGrassmannian2 1 (polyTangentLine (F i) y)
                (finrank_polyTangentLine hy_grad) :=
              tendsto_nhds_unique hτ1 hlim1
            have hτ_val : τ.1 = τ1.1 := rfl
            have heq_ℓ : ℓ = toGrassmannian2 1 (polyTangentLine (F i) y)
                (finrank_polyTangentLine hy_grad) :=
              tendsto_nhds_unique hℓ hlim2
            rw [heq_ℓ, hτ_val, heq_τ]
        · have hab : (Sum.inl (i, bi) : WhitneyIndex N) ≠ Sum.inl (i, bj) := by
            intro h
            cases h
            exact hbij rfl
          have hemp : C.whitneyStrata (Sum.inl (i, bj)) ∩
              closure (C.whitneyStrata (Sum.inl (i, bi))) = ∅ := by
            ext q
            simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
            rintro ⟨hqb, hq_cl⟩
            have hqb' : q ∈ C.halfBranch i bj := hqb
            have hqb_crit : q ∈ C.critSet :=
              mem_iUnion.mpr ⟨i, (C.halfBranch_eq_inter_open i bj ▸ hqb').1⟩
            have hmem : q ∈ C.halfBranch i bi ∪ {p_s} := by
              rw [← C.closure_halfBranch_inter_critSet]
              exact ⟨hq_cl, hqb_crit⟩
            rcases hmem with hq_hb | rfl
            · exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hab) hq_hb hqb
            · exact C.not_mem_halfBranch i bj hqb'
          exact ⟨satisfiesWhitneyA_of_empty (hs.2.2 _) (hs.2.2 _) hemp,
            satisfiesWhitneyB_of_empty (hs.2.2 _) (hs.2.2 _) hemp⟩
      · have hab : (Sum.inl (i, bi) : WhitneyIndex N) ≠ Sum.inl (j, bj) := by
          intro h
          cases h
          exact hij rfl
        have hemp : C.whitneyStrata (Sum.inl (j, bj)) ∩
            closure (C.whitneyStrata (Sum.inl (i, bi))) = ∅ := by
          ext q
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hqb, hq_cl⟩
          have hqb' : q ∈ C.halfBranch j bj := hqb
          have hqb_crit : q ∈ C.critSet :=
            mem_iUnion.mpr ⟨j, (C.halfBranch_eq_inter_open j bj ▸ hqb').1⟩
          have hmem : q ∈ C.halfBranch i bi ∪ {p_s} := by
            rw [← C.closure_halfBranch_inter_critSet]
            exact ⟨hq_cl, hqb_crit⟩
          rcases hmem with hq_hb | rfl
          · exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hab) hq_hb hqb
          · exact C.not_mem_halfBranch j bj hqb'
        exact ⟨satisfiesWhitneyA_of_empty (hs.2.2 _) (hs.2.2 _) hemp,
          satisfiesWhitneyB_of_empty (hs.2.2 _) (hs.2.2 _) hemp⟩
    · refine ⟨?_, ?_⟩
      · intro y hy _ _ _ τ _
        rw [tangentSubspace2_of_dim_zero (hs.2.2 (Sum.inr ())) hy.1]
        exact bot_le
      · intro y hy x yk hx hyk hne hx_lim hyk_lim τ ℓ hτ hℓ
        have hy_eq : y = p_s := hy.1
        subst y
        have hy_grad : polyGrad (F i) p_s ≠ 0 :=
          C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i)
        have hx' : ∀ k, x k ∈ zeroLocus (F i) ∩ C.branchOpen i ∩
            (C.branchOpen i ∩
              C.coord i ⁻¹' (if bi then Set.Ioo 0 (C.radius i) else Set.Ioo (-C.radius i) 0)) :=
          fun k ↦ hsub_eq ▸ hx k
        have hlim1 := tendsto_tangentGrassmannian_subCurve (C.isOpen_branchOpen i) hopen_i
          hreg_i (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) hy_grad hx' hx_lim
        have hτ' : Tendsto (fun k ↦ tangentGrassmannian 1
            (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx' k)) atTop (𝓝 τ) :=
          hτ.congr fun k ↦ tangentGrassmannian_congr (d := 1) hsub_eq
            (hs.2.2 (Sum.inl (i, bi))) (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx k) (hx' k)
        have hlim2 := secant_tendsto_polyTangentLine hy_grad
          (fun k ↦ (hsub_eq ▸ hx k).1.1) (fun k ↦ by
            have hyk_eq : yk k = p_s := hyk k
            rw [hyk_eq]
            exact (C.mem_curveSet_self i).1) hne hx_lim hyk_lim
        let τ1 : TauCeti.finiteGrassmannian ℝ 1 2 := τ
        have hτ1 : Tendsto (fun k ↦ tangentGrassmannian 1
            (hsub_eq ▸ hs.2.2 (Sum.inl (i, bi))) (hx' k)) atTop (𝓝 τ1) := hτ'
        have heq_τ : τ1 = toGrassmannian2 1 (polyTangentLine (F i) p_s)
            (finrank_polyTangentLine hy_grad) :=
          tendsto_nhds_unique hτ1 hlim1
        have hτ_val : τ.1 = τ1.1 := rfl
        have heq_ℓ : ℓ = toGrassmannian2 1 (polyTangentLine (F i) p_s)
            (finrank_polyTangentLine hy_grad) :=
          tendsto_nhds_unique hℓ hlim2
        rw [heq_ℓ, hτ_val, heq_τ]
  · refine satisfiesWhitney_singleton_left p_s (hs.2.2 (Sum.inr ())) (hs.2.2 b) ?_
    rcases b with ⟨j, bj⟩ | ⟨⟩
    · exact Or.inl (C.not_mem_halfBranch j bj)
    · exact Or.inr rfl

/-- **Maximal Jacobian rank along 1-dimensional Whitney strata**: If `X₀ = (F_i * A₁, F_i * B₁)`
vanishes along `V(F_i)`, then at every smooth point `q ∈ V(F_i)` where `(A₁(q), B₁(q)) ≠ 0`,
the Jacobian `fderiv ℝ X₀.eval q` has rank `1` and range `ℝ · (A₁(q), B₁(q))`. -/
theorem finrank_fderiv_eq_one_of_common_factor (X₀ : PlanarPolyVF)
    (F_i A₁ B₁ : MvPolynomial (Fin 2) ℝ) (hA : X₀.A = F_i * A₁) (hB : X₀.B = F_i * B₁)
    {q : ℝ × ℝ} (hq : evalPlane q F_i = 0) (hgrad : polyGrad F_i q ≠ 0)
    (hw : (evalPlane q A₁, evalPlane q B₁) ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ X₀.eval q).toLinearMap) = 1 := by
  let w₀ : ℝ × ℝ := (evalPlane q A₁, evalPlane q B₁)
  have hfd_A : HasFDerivAt (fun p : ℝ × ℝ ↦ evalPlane p X₀.A)
      (evalPlane q A₁ • evalPlaneDeriv F_i q) q := by
    have h := (hasFDerivAt_evalPlane F_i q).fun_mul (hasFDerivAt_evalPlane A₁ q)
    have hfun : (fun p : ℝ × ℝ ↦ evalPlane p X₀.A) =
        fun p ↦ evalPlane p F_i * evalPlane p A₁ := by
      ext p
      rw [hA, evalPlane_mul]
    rw [hfun]
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hq, mul_comm]
  have hfd_B : HasFDerivAt (fun p : ℝ × ℝ ↦ evalPlane p X₀.B)
      (evalPlane q B₁ • evalPlaneDeriv F_i q) q := by
    have h := (hasFDerivAt_evalPlane F_i q).fun_mul (hasFDerivAt_evalPlane B₁ q)
    have hfun : (fun p : ℝ × ℝ ↦ evalPlane p X₀.B) =
        fun p ↦ evalPlane p F_i * evalPlane p B₁ := by
      ext p
      rw [hB, evalPlane_mul]
    rw [hfun]
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hq, mul_comm]
  let Lq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (evalPlane q A₁ • evalPlaneDeriv F_i q).prod (evalPlane q B₁ • evalPlaneDeriv F_i q)
  have hfd : HasFDerivAt X₀.eval Lq q := hfd_A.prodMk hfd_B
  rw [hfd.fderiv]
  have hrange : LinearMap.range Lq.toLinearMap = Submodule.span ℝ {w₀} := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Lq,
      ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨evalPlaneDeriv F_i q v, Prod.ext ?_ ?_⟩
      · simp [w₀, mul_comm]
      · simp [w₀, mul_comm]
    · rintro ⟨c, rfl⟩
      set a := (polyGrad F_i q).1
      set b := (polyGrad F_i q).2
      have hnorm : a ^ 2 + b ^ 2 ≠ 0 := by
        intro h0
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact hgrad (Prod.ext ha hb)
      have hnorm' : (polyGrad F_i q).1 ^ 2 + (polyGrad F_i q).2 ^ 2 ≠ 0 := hnorm
      refine ⟨(c * a / (a ^ 2 + b ^ 2), c * b / (a ^ 2 + b ^ 2)), Prod.ext ?_ ?_⟩
      · simp only [evalPlaneDeriv_apply, w₀, a, b, Prod.smul_fst, smul_eq_mul]
        field_simp [hnorm']
      · simp only [evalPlaneDeriv_apply, w₀, a, b, Prod.smul_snd, smul_eq_mul]
        field_simp [hnorm']
  rw [hrange]
  exact finrank_span_singleton hw

/-- At an intersection point `p_s` where two factors `F_i` and `F_j` of both `X₀.A` and `X₀.B`
vanish, the Jacobian `fderiv ℝ X₀.eval p_s` vanishes identically (rank `0`). -/
theorem fderiv_eval_eq_zero_at_inter (X₀ : PlanarPolyVF)
    (F_i F_j A₂ B₂ : MvPolynomial (Fin 2) ℝ)
    (hA : X₀.A = F_i * F_j * A₂) (hB : X₀.B = F_i * F_j * B₂)
    {p_s : ℝ × ℝ} (hi : evalPlane p_s F_i = 0) (hj : evalPlane p_s F_j = 0) :
    fderiv ℝ X₀.eval p_s = 0 := by
  have hgradA : polyGrad X₀.A p_s = 0 := by
    rw [hA, polyGrad_mul, polyGrad_mul]
    simp [hi, hj]
  have hgradB : polyGrad X₀.B p_s = 0 := by
    rw [hB, polyGrad_mul, polyGrad_mul]
    simp [hi, hj]
  have hfdA : HasFDerivAt (fun p : ℝ × ℝ ↦ evalPlane p X₀.A) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p_s := by
    convert hasFDerivAt_evalPlane X₀.A p_s using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hgradA]
  have hfdB : HasFDerivAt (fun p : ℝ × ℝ ↦ evalPlane p X₀.B) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p_s := by
    convert hasFDerivAt_evalPlane X₀.B p_s using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hgradB]
  exact (hfdA.prodMk hfdB).fderiv

end WhitneyStratificationTheorems

/-! ### 3. Relaxed stratification and failure of Whitney regularity -/

/-- Index type for the `(2N - 1)`-stratum relaxed stratification `𝔛` obtained by merging the two
half-branches of branch `i₀` with `{p_s}` into a single smooth curve stratum (`3` strata for
`N = 2`). -/
abbrev RelaxedIndex (N : ℕ) (i₀ : Fin N) : Type :=
  {p : Fin N × Bool // p.1 ≠ i₀} ⊕ Unit

/-- Dimension assignment (`1` on every stratum) for `RelaxedIndex N i₀`. -/
@[expose] def relaxedDim {N : ℕ} {i₀ : Fin N} : RelaxedIndex N i₀ → ℕ
  | _ => 1

/-- The relaxed stratification `𝔛` merging `halfBranch i₀ false`, `halfBranch i₀ true`, and
`{p_s}` into the single smooth curve `curveSet i₀`. -/
@[expose] def LocalTransverseChart.relaxedStrata {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ}
    {p_s : ℝ × ℝ} (C : LocalTransverseChart F p_s) (i₀ : Fin N) :
    RelaxedIndex N i₀ → Set (ℝ × ℝ)
  | Sum.inl p => C.halfBranch p.1.1 p.1.2
  | Sum.inr () => C.curveSet i₀

section RelaxedStratificationTheorems

variable {N : ℕ} {F : Fin N → MvPolynomial (Fin 2) ℝ} {p_s : ℝ × ℝ}

/-- Every relaxed stratification `C.relaxedStrata i₀` is a partition of `C.critSet` into `2N - 1`
smooth 1-dimensional embedded submanifolds of `ℝ²`. -/
theorem LocalTransverseChart.isSmoothManifoldPartition_relaxedStrata
    (C : LocalTransverseChart F p_s) (i₀ : Fin N) :
    IsSmoothManifoldPartition C.critSet (C.relaxedStrata i₀) relaxedDim := by
  refine ⟨fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩, ?_, ?_, ?_, ?_⟩
  · rintro (⟨⟨i, b⟩, _⟩ | ⟨⟩)
    · exact C.halfBranch_nonempty i b
    · exact ⟨p_s, C.mem_curveSet_self i₀⟩
  · intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro q hqa hqb
    rcases a with ⟨⟨i, bi⟩, hi⟩ | ⟨⟩ <;> rcases b with ⟨⟨j, bj⟩, hj⟩ | ⟨⟩
    · have hne : (Sum.inl (i, bi) : WhitneyIndex N) ≠ Sum.inl (j, bj) := by
        intro h
        apply hab
        cases h
        rfl
      exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hne) hqa hqb
    · change q ∈ C.curveSet i₀ at hqb
      rw [C.curveSet_eq_union] at hqb
      rcases hqb with (hfalse | htrue) | rfl
      · have hne : (Sum.inl (i, bi) : WhitneyIndex N) ≠ Sum.inl (i₀, false) := by
          intro h
          cases h
          exact hi rfl
        exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hne) hqa hfalse
      · have hne : (Sum.inl (i, bi) : WhitneyIndex N) ≠ Sum.inl (i₀, true) := by
          intro h
          cases h
          exact hi rfl
        exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hne) hqa htrue
      · exact C.not_mem_halfBranch i bi hqa
    · change q ∈ C.curveSet i₀ at hqa
      rw [C.curveSet_eq_union] at hqa
      rcases hqa with (hfalse | htrue) | rfl
      · have hne : (Sum.inl (j, bj) : WhitneyIndex N) ≠ Sum.inl (i₀, false) := by
          intro h
          cases h
          exact hj rfl
        exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hne) hqb hfalse
      · have hne : (Sum.inl (j, bj) : WhitneyIndex N) ≠ Sum.inl (i₀, true) := by
          intro h
          cases h
          exact hj rfl
        exact Set.disjoint_left.mp (C.pairwiseDisjoint_whitneyStrata hne) hqb htrue
      · exact C.not_mem_halfBranch j bj hqb
    · exact hab rfl
  · ext q
    simp only [mem_iUnion, LocalTransverseChart.critSet]
    constructor
    · rintro ⟨⟨⟨i, b⟩, _⟩ | ⟨⟩, hq⟩
      · refine ⟨i, ?_⟩
        rw [C.curveSet_eq_union]
        cases b
        · exact Or.inl (Or.inl hq)
        · exact Or.inl (Or.inr hq)
      · exact ⟨i₀, hq⟩
    · rintro ⟨i, hq⟩
      by_cases hi : i = i₀
      · subst hi
        exact ⟨Sum.inr (), hq⟩
      · rw [C.curveSet_eq_union] at hq
        rcases hq with (hfalse | htrue) | rfl
        · exact ⟨Sum.inl ⟨(i, false), hi⟩, hfalse⟩
        · exact ⟨Sum.inl ⟨(i, true), hi⟩, htrue⟩
        · exact ⟨Sum.inr (), C.mem_curveSet_self i₀⟩
  · rintro (⟨⟨i, b⟩, _⟩ | ⟨⟩)
    · exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top
        (C.isEmbeddedSubmanifold_halfBranch i b)
    · exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top
        (C.isEmbeddedSubmanifold_curveSet i₀)

/-- **Failure of Whitney regularity on the relaxed stratification**: When `N ≥ 2` curves
intersect pairwise transversely at `p_s`, the relaxed stratification `C.relaxedStrata i₀` violates
Whitney Condition (A) along every half-branch `i₁ ≠ i₀` approaching `p_s ∈ curveSet i₀`. -/
theorem LocalTransverseChart.not_satisfiesWhitneyA_relaxedStrata
    (C : LocalTransverseChart F p_s) (hpt : IsPairwiseTransverseAt F p_s)
    {i₀ i₁ : Fin N} (hi₁ : i₁ ≠ i₀) (b : Bool) :
    ¬ SatisfiesWhitneyA
      (C.relaxedStrata i₀ (Sum.inl ⟨(i₁, b), hi₁⟩))
      (C.relaxedStrata i₀ (Sum.inr ()))
      ((C.isSmoothManifoldPartition_relaxedStrata i₀).2.2.2.2 _)
      ((C.isSmoothManifoldPartition_relaxedStrata i₀).2.2.2.2 _) := by
  intro hA
  have hopen_i₁ : IsOpen (C.branchOpen i₁ ∩
      C.coord i₁ ⁻¹' (if b then Set.Ioo 0 (C.radius i₁) else Set.Ioo (-C.radius i₁) 0)) :=
    (C.isOpen_branchOpen i₁).inter
      ((C.continuous_coord i₁).isOpen_preimage _ (by cases b <;> simp [isOpen_Ioo]))
  have hreg_i₁ : ∀ q ∈ zeroLocus (F i₁) ∩ C.branchOpen i₁, polyGrad (F i₁) q ≠ 0 :=
    fun _ hq ↦ C.polyGrad_ne_zero_of_mem_curveSet hq
  have hsub_eq : C.relaxedStrata i₀ (Sum.inl ⟨(i₁, b), hi₁⟩) =
      zeroLocus (F i₁) ∩ C.branchOpen i₁ ∩
        (C.branchOpen i₁ ∩
          C.coord i₁ ⁻¹' (if b then Set.Ioo 0 (C.radius i₁) else Set.Ioo (-C.radius i₁) 0)) := by
    ext q
    simp only [LocalTransverseChart.relaxedStrata, C.halfBranch_eq_inter_open,
      LocalTransverseChart.curveSet, mem_inter_iff]
    tauto
  let seq : ℕ → ℝ := fun k ↦
    if b then C.radius i₁ / (k + 2 : ℝ) else -(C.radius i₁ / (k + 2 : ℝ))
  let x : ℕ → ℝ × ℝ := fun k ↦ C.param i₁ (seq k)
  have hx : ∀ k, x k ∈ C.relaxedStrata i₀ (Sum.inl ⟨(i₁, b), hi₁⟩) := fun k ↦ by
    refine ⟨seq k, ?_, rfl⟩
    have hr := C.radius_pos i₁
    have hk : (0 : ℝ) < k + 2 := by positivity
    have hlt : C.radius i₁ / (k + 2 : ℝ) < C.radius i₁ := by
      rw [div_lt_iff₀ hk]
      nlinarith
    cases b <;> simp only [seq, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
    · exact ⟨by linarith, neg_lt_zero.mpr (div_pos hr hk)⟩
    · exact ⟨div_pos hr hk, hlt⟩
  have hseq_lim : Tendsto seq atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ C.radius i₁ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    cases b <;> simp only [seq, Bool.false_eq_true, ↓reduceIte]
    · simpa using hdiv.neg
    · exact hdiv
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-C.radius i₁) (C.radius i₁) :=
    ⟨neg_lt_zero.mpr (C.radius_pos i₁), C.radius_pos i₁⟩
  have hcont0 : ContinuousAt (C.param i₁) 0 :=
    ((C.param_contDiff i₁ 0 h0_mem).continuousWithinAt).continuousAt
      (isOpen_Ioo.mem_nhds h0_mem)
  have hx_lim : Tendsto x atTop (𝓝 p_s) := by
    rw [← C.param_zero i₁]
    exact hcont0.tendsto.comp hseq_lim
  have hy_mem : p_s ∈ C.relaxedStrata i₀ (Sum.inr ()) ∩
      closure (C.relaxedStrata i₀ (Sum.inl ⟨(i₁, b), hi₁⟩)) :=
    ⟨C.mem_curveSet_self i₀, mem_closure_of_tendsto hx_lim (Eventually.of_forall hx)⟩
  have hgrad_i₁ : polyGrad (F i₁) p_s ≠ 0 :=
    C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₁)
  have hx' : ∀ k, x k ∈ zeroLocus (F i₁) ∩ C.branchOpen i₁ ∩
      (C.branchOpen i₁ ∩
        C.coord i₁ ⁻¹' (if b then Set.Ioo 0 (C.radius i₁) else Set.Ioo (-C.radius i₁) 0)) :=
    fun k ↦ hsub_eq ▸ hx k
  have hlim1 := tendsto_tangentGrassmannian_subCurve (C.isOpen_branchOpen i₁) hopen_i₁
    hreg_i₁ (hsub_eq ▸ (C.isSmoothManifoldPartition_relaxedStrata i₀).2.2.2.2 _)
    hgrad_i₁ hx' hx_lim
  have hτ_lim : Tendsto (fun k ↦ tangentGrassmannian
      (relaxedDim (Sum.inl ⟨(i₁, b), hi₁⟩))
      ((C.isSmoothManifoldPartition_relaxedStrata i₀).2.2.2.2 _) (hx k)) atTop
      (𝓝 (toGrassmannian2 1 (polyTangentLine (F i₁) p_s) (finrank_polyTangentLine hgrad_i₁))) :=
    hlim1.congr fun k ↦ tangentGrassmannian_congr (d := 1) hsub_eq.symm
      (hsub_eq ▸ (C.isSmoothManifoldPartition_relaxedStrata i₀).2.2.2.2 _)
      ((C.isSmoothManifoldPartition_relaxedStrata i₀).2.2.2.2 _) (hx' k) (hx k)
  have hle := hA p_s hy_mem x hx hx_lim
    (toGrassmannian2 1 (polyTangentLine (F i₁) p_s) (finrank_polyTangentLine hgrad_i₁)) hτ_lim
  have htsub_i₀ : tangentSubspace2 (C.relaxedStrata i₀ (Sum.inr ())) p_s =
      polyTangentLine (F i₀) p_s :=
    submanifoldTangentSubspace_zeroLocus_inter_open (C.isOpen_branchOpen i₀)
      (fun _ hq ↦ C.polyGrad_ne_zero_of_mem_curveSet hq) (C.mem_curveSet_self i₀)
  rw [htsub_i₀, coe_toGrassmannian2] at hle
  have hsub_lines : polyTangentLine (F i₀) p_s ≤ polyTangentLine (F i₁) p_s := by
    intro v hv
    have hmap : prodFinTwoEquiv v ∈
        (polyTangentLine (F i₁) p_s).map prodFinTwoEquiv.toLinearMap := hle hv
    rcases Submodule.mem_map.mp hmap with ⟨w, hw, hwv⟩
    have hweq : w = v := prodFinTwoEquiv.injective hwv
    rwa [← hweq]
  have hbot := (hpt i₀ i₁ hi₁.symm).inf_polyTangentLine_eq_bot
  have hinf_eq : polyTangentLine (F i₀) p_s ⊓ polyTangentLine (F i₁) p_s =
      polyTangentLine (F i₀) p_s := inf_of_le_left hsub_lines
  rw [hinf_eq] at hbot
  have hgrad_i₀ : polyGrad (F i₀) p_s ≠ 0 :=
    C.polyGrad_ne_zero_of_mem_curveSet (C.mem_curveSet_self i₀)
  have hfr := finrank_polyTangentLine hgrad_i₀
  rw [hbot, finrank_bot] at hfr
  omega

end RelaxedStratificationTheorems

end Papers.arxiv_2304_10822
