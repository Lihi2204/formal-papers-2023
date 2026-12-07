module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Shirandami, "Dense forests
   constructed from grids", arXiv:2303.14719 (arXiv:2303.14719v2),
   https://arxiv.org/abs/2303.14719, DOI: https://doi.org/10.1007/s00209-023-03331-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Dynamics.Torus.KroneckerContinuous
import PaperLib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Cardinality

/-!
# Dense Forests Constructed from Grids: Necessary and Sufficient Conditions

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the Introduction and
Section 2 of Victor Shirandami, *Dense Forests Constructed from Grids*
(`arXiv:2303.14719v2`, `main.tex`, lines 65–300).

## Main declarations

- **Core dense-forest and density API**: `lineSegment`, `IsVisibilityFunction`, `IsDenseForest`,
  `isDenseForest_iff_eventually`, `isDenseForest_univ`, `not_isDenseForest_empty`,
  `HasFiniteDensity`, `not_hasFiniteDensity_univ`, `hasFiniteDensity_of_isUniformlyDiscrete`,
  `exists_hasFiniteDensity_not_isUniformlyDiscrete`, `HasDirectionalVisibility`,
  `directionalVisibility`, `directionalVisibility_lt_top_iff`, `directionalVisibility_iUnion`,
  `isDenseForest_iff_directionalVisibility_bdd`.
- **Grids and double-coset space `𝒮_n^k`**: `matrixGrid`, `gridUnion`,
  `isUniformlyDiscrete_matrixGrid`, `GridCosetRel`, `equivalence_gridCosetRel`,
  `GridCosetSetoid`, `GridSpace`, `gridSpaceMk`, `gridSpaceMk_eq_iff`,
  `linearIndependent_inv_mulVec_iff_of_gridCosetRel`.
- **Directional visibility & grids characterization**:
  `tfae_hasDirectionalVisibility_gridUnion`, `exists_open_nhds_directionalVisibility_le`,
  `tfae_isDenseForest_gridUnion`, `isDenseForest_gridUnion_iff`, `not_isDenseForest_matrixGrid`,
  `linearIndependent_one_sqrt_two_sqrt_three`, `gridsTheorem_literal_item1_counterexample`.
- **Honeycomb lattice problem**: `honeycombMatrix`, `honeycombLattice`, `rotPiDivFour`,
  `not_isDenseForest_single_honeycomb`, `exists_two_rotations_honeycomb_isDenseForest`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.14719v2`, lines 65–300):
- Introduction (`\label{introduction}`, lines 72–90): `IsVisibilityFunction`, `IsDenseForest`,
  `isDenseForest_iff_eventually`, `HasFiniteDensity`, `Metric.IsUniformlyDiscrete`,
  `hasFiniteDensity_of_isUniformlyDiscrete`, `exists_hasFiniteDensity_not_isUniformlyDiscrete`.
- Honeycomb problem (`\label{Honeycomb prob}`, lines 92–98, 124): `honeycombMatrix`,
  `honeycombLattice`, `rotPiDivFour`, `not_isDenseForest_single_honeycomb`,
  `exists_two_rotations_honeycomb_isDenseForest`.
- Grid double-coset space (lines 104–108): `matrixGrid`, `gridUnion`, `GridCosetRel`,
  `GridCosetSetoid`, `GridSpace`, `gridSpaceMk`, `gridSpaceMk_eq_iff`.
- Grids theorem (`\label{grids theorem}`, lines 109–122, 229–298):
  `tfae_isDenseForest_gridUnion`, `isDenseForest_gridUnion_iff`,
  `gridsTheorem_literal_item1_counterexample`.
- Section 2 (`\label{DFP}`, lines 220–299): `lineSegment`, `HasDirectionalVisibility`,
  `directionalVisibility`, `isDenseForest_iff_directionalVisibility_bdd`,
  `tfae_hasDirectionalVisibility_gridUnion`, `exists_open_nhds_directionalVisibility_le`.

## Formalization Notes

- **Erratum 1 (`\label{grids theorem}`, lines 112–115)**: Literal item (1) omits `v_i ≠ 0`
  (needed for `v_i ↦ v_i / ‖M_1 v_1‖_2` on line 246), so `v_1 = ... = v_k = 0` falsifies literal
  item (1) even when item (2) holds. Verified by `gridsTheorem_literal_item1_counterexample` and
  repaired in `tfae_isDenseForest_gridUnion` and `isDenseForest_gridUnion_iff`.
-/

@[expose] public section

open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2303_14719

/-! ### Private Euclidean norm and algebraic helpers -/

private lemma euclideanSpace_norm_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ j : Fin n, |x j| := by
  have hsq : ∀ s : Finset (Fin n), ∑ j ∈ s, |x j| ^ 2 ≤ (∑ j ∈ s, |x j|) ^ 2 := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have := abs_nonneg (x a)
      have := Finset.sum_nonneg (s := s) fun i _ ↦ abs_nonneg (x i)
      nlinarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    by simpa [Real.norm_eq_abs] using hsq Finset.univ⟩

private lemma norm_toLp_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    {δ : ℝ} (hv : ∀ j, |v j| ≤ δ) :
    ‖WithLp.toLp 2 (M.mulVec v)‖ ≤ (∑ j : Fin n, ∑ l : Fin n, |M j l|) * δ := by
  calc ‖WithLp.toLp 2 (M.mulVec v)‖ ≤ ∑ j : Fin n, |M.mulVec v j| :=
        euclideanSpace_norm_le_sum_abs _
    _ ≤ ∑ j : Fin n, ∑ l : Fin n, |M j l| * |v l| := Finset.sum_le_sum fun j _ ↦ by
        rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin n, ∑ l : Fin n, |M j l| * δ := Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hv l) (abs_nonneg _)
    _ = (∑ j : Fin n, ∑ l : Fin n, |M j l|) * δ := by simp_rw [← Finset.sum_mul]

private lemma toLp_mulVec_inv_mulVec {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : WithLp.toLp 2 (M.1.mulVec (M⁻¹.1.mulVec x)) = x := by
  ext j
  change (M.1.mulVec (M⁻¹.1.mulVec (WithLp.ofLp x))) j = WithLp.ofLp x j
  rw [Matrix.mulVec_mulVec, show M.1 * M⁻¹.1 = 1 from by
    change (M * M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).1 = 1; simp, Matrix.one_mulVec]

private lemma inv_mulVec_toLp_mulVec {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (v : Fin n → ℝ) : M⁻¹.1.mulVec (WithLp.toLp 2 (M.1.mulVec v)) = v := by
  change M⁻¹.1.mulVec (M.1.mulVec v) = v
  rw [Matrix.mulVec_mulVec, show M⁻¹.1 * M.1 = 1 from by
    change (M⁻¹ * M : Matrix.GeneralLinearGroup (Fin n) ℝ).1 = 1; simp, Matrix.one_mulVec]

private lemma norm_toLp_single_one {n : ℕ} (i₀ : Fin n) :
    ‖(WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin n, ‖(Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  change Real.sqrt (∑ j : Fin n, ‖(Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j‖ ^ 2) = 1
  rw [hsum]; simp

/-! ### Section 1: Core Definitions and Basic Properties -/

section CoreDefs

variable {n : ℕ}

/-- The closed Euclidean line segment `L(a, b, l)` of length `2 * l` centered at `a` in unit
direction `b`. -/
def lineSegment (a : EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (l : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ t ∈ Set.Icc (-l) l, x = a + t • (b : EuclideanSpace ℝ (Fin n))}

theorem lineSegment_def (a : EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (l : ℝ) :
    lineSegment a b l =
      {x | ∃ t ∈ Set.Icc (-l) l, x = a + t • (b : EuclideanSpace ℝ (Fin n))} := rfl

@[simp, grind =]
theorem mem_lineSegment_iff {a x : EuclideanSpace ℝ (Fin n)}
    {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {l : ℝ} :
    x ∈ lineSegment a b l ↔
      ∃ t : ℝ, -l ≤ t ∧ t ≤ l ∧ x = a + t • (b : EuclideanSpace ℝ (Fin n)) := by
  simp [lineSegment, Set.mem_Icc, and_assoc]

/-- Monotonicity of `lineSegment` with respect to the half-length parameter `l`. -/
theorem lineSegment_mono (a : EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {l₁ l₂ : ℝ} (h : l₁ ≤ l₂) :
    lineSegment a b l₁ ⊆ lineSegment a b l₂ := fun _ hx ↦ by
  rcases mem_lineSegment_iff.mp hx with ⟨t, hlo, hhi, rfl⟩
  exact mem_lineSegment_iff.mpr ⟨t, by linarith, by linarith, rfl⟩

/-- `V : ℝ → ℝ` is a visibility function for `F ⊆ ℝ^n` if for every `ε > 0`, `0 < V ε` and every
line segment of length `V ε` intersects `⋃ f ∈ F, B_2(f, ε)`. -/
def IsVisibilityFunction (F : Set (EuclideanSpace ℝ (Fin n))) (V : ℝ → ℝ) : Prop :=
  ∀ ε > 0, 0 < V ε ∧
    ∀ (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (lineSegment a b (V ε / 2) ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty

theorem isVisibilityFunction_def (F : Set (EuclideanSpace ℝ (Fin n))) (V : ℝ → ℝ) :
    IsVisibilityFunction F V =
      ∀ ε > 0, 0 < V ε ∧
        ∀ (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          (lineSegment a b (V ε / 2) ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty := rfl

@[simp, grind =]
theorem isVisibilityFunction_iff {F : Set (EuclideanSpace ℝ (Fin n))} {V : ℝ → ℝ} :
    IsVisibilityFunction F V ↔
      ∀ ε, 0 < ε → 0 < V ε ∧
        ∀ (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          (lineSegment a b (V ε / 2) ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty := Iff.rfl

/-- `F ⊆ ℝ^n` is a dense forest if it admits a visibility function. -/
def IsDenseForest (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ V : ℝ → ℝ, IsVisibilityFunction F V

theorem isDenseForest_def (F : Set (EuclideanSpace ℝ (Fin n))) :
    IsDenseForest F = ∃ V : ℝ → ℝ, IsVisibilityFunction F V := rfl

@[grind =]
theorem isDenseForest_iff {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsDenseForest F ↔ ∃ V : ℝ → ℝ, IsVisibilityFunction F V := Iff.rfl

/-- Equivalence between `IsDenseForest` (all `ε > 0`) and the eventually-small `ε > 0`
formulation. -/
theorem isDenseForest_iff_eventually {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsDenseForest F ↔
      ∃ V : ℝ → ℝ, (∀ ε > 0, 0 < V ε) ∧
        ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
          ∀ (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
            (lineSegment a b (V ε / 2) ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty := by
  refine ⟨fun ⟨V, hV⟩ ↦ ⟨V, fun ε hε ↦ (hV ε hε).1, 1, zero_lt_one, fun ε hε _ ↦ (hV ε hε).2⟩,
    fun ⟨V, hVpos, ε₀, hε₀, hsmall⟩ ↦ ?_⟩
  classical
  refine ⟨fun ε ↦ if ε < ε₀ then V ε else V (ε₀ / 2), fun ε hε ↦ ?_⟩
  by_cases hlt : ε < ε₀
  · simp only [hlt, ↓reduceIte]; exact ⟨hVpos ε hε, hsmall ε hε hlt⟩
  · simp only [hlt, ↓reduceIte]
    refine ⟨hVpos (ε₀ / 2) (half_pos hε₀), fun a b ↦ ?_⟩
    obtain ⟨x, hxL, hxB⟩ := hsmall (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀) a b
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp hxB
    exact ⟨x, hxL, Set.mem_iUnion₂.mpr ⟨f, hf, Metric.ball_subset_ball (by linarith) hxf⟩⟩

/-- `F ⊆ ℝ^n` has finite density if `limsup_{T → ∞} #(F ∩ B_2(0, T)) / T^n < ∞`, formulated in
`ℝ≥0∞` via `Set.encard` so infinite intersections in finite balls yield `⊤`. -/
def HasFiniteDensity (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Filter.limsup (fun T : ℝ ↦
    ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞) /
      ENNReal.ofReal (T ^ n)) Filter.atTop < ⊤

theorem hasFiniteDensity_def (F : Set (EuclideanSpace ℝ (Fin n))) :
    HasFiniteDensity F = (Filter.limsup (fun T : ℝ ↦
      ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞) /
        ENNReal.ofReal (T ^ n)) Filter.atTop < ⊤) := rfl

@[grind =]
theorem hasFiniteDensity_iff {F : Set (EuclideanSpace ℝ (Fin n))} :
    HasFiniteDensity F ↔ Filter.limsup (fun T : ℝ ↦
      ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞) /
        ENNReal.ofReal (T ^ n)) Filter.atTop < ⊤ := Iff.rfl

/-- Characterization of `HasFiniteDensity F` as existence of a nonnegative asymptotic bound
`#(F ∩ B_2(0, T)) / T^n ≤ C` for all sufficiently large `T`. -/
theorem hasFiniteDensity_iff_exists_bound {F : Set (EuclideanSpace ℝ (Fin n))} :
    HasFiniteDensity F ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
        ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞) /
          ENNReal.ofReal (T ^ n) ≤ ENNReal.ofReal C := by
  constructor
  · intro h
    set L := Filter.limsup (fun T : ℝ ↦
      ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞) /
        ENNReal.ofReal (T ^ n)) Filter.atTop
    have hlt : L < ENNReal.ofReal (L.toReal + 1) := by
      calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal h.ne).symm
        _ < ENNReal.ofReal (L.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
    exact ⟨L.toReal + 1, by positivity, T₀, fun T hT ↦ (hT₀ T hT).le⟩
  · rintro ⟨C, _, T₀, hbound⟩
    exact lt_of_le_of_lt (Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ bot_le)
      (Filter.eventually_atTop.mpr ⟨T₀, hbound⟩)) ENNReal.ofReal_lt_top

/-- Negative witness for `HasFiniteDensity`: the full space `ℝ^n` (`1 ≤ n`) does not have finite
density. -/
theorem not_hasFiniteDensity_univ (hn : 1 ≤ n) :
    ¬ HasFiniteDensity (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨C, _, T₀, hT₀⟩ := hasFiniteDensity_iff_exists_bound.mp h
  let T : ℝ := max 1 T₀
  have hT1 : 1 ≤ T := le_max_left 1 T₀
  have hbound := hT₀ T (le_max_right 1 T₀)
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (1 / ((m : ℝ) + 2)) • e₀
  have hinf : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := seq) (fun m₁ m₂ heq ↦ ?_) (fun m ↦ ?_)
    · have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) heq
      simp only [seq, e₀, PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, one_div] at hc
      have hinv := inv_injective hc
      have hnat : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact_mod_cast hnat
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_toLp_single_one, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
  rw [Set.univ_inter, hinf.encard_eq] at hbound
  have htop : ((⊤ : ℕ∞) : ℝ≥0∞) / ENNReal.ofReal (T ^ n) = ⊤ := by
    rw [ENat.toENNReal_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  rw [htop] at hbound
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hbound)

/-- Every uniformly discrete subset of `ℝ^n` has finite density (via integer-box packing). -/
theorem hasFiniteDensity_of_isUniformlyDiscrete {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : Metric.IsUniformlyDiscrete F) : HasFiniteDensity F := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isUniformlyDiscrete_iff.mp hF
  set h : ℝ := δ / ((n : ℝ) + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos hδ hn1
  rw [hasFiniteDensity_iff_exists_bound]
  refine ⟨(5 / h) ^ n, by positivity, h, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le hh hT
  have hTh_ge : 1 ≤ T / h := (one_le_div hh).mpr hT
  set M : ℕ := ⌈T / h⌉₊
  have hM_ge : T / h ≤ (M : ℝ) := Nat.le_ceil (T / h)
  have hM_lt : (M : ℝ) < T / h + 1 := Nat.ceil_lt_add_one (by positivity)
  let box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let quant : EuclideanSpace ℝ (Fin n) → (Fin n → ℤ) := fun x j ↦ ⌊x j / h⌋
  have hinj : Set.InjOn quant (F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T) := by
    intro x hx y hy hxy; by_contra hne
    have hcoord : ∀ j : Fin n, |x j - y j| ≤ h := fun j ↦ by
      have hfj : ⌊x j / h⌋ = ⌊y j / h⌋ := congr_fun hxy j
      have hx1 := Int.floor_le (x j / h); have hx2 := Int.lt_floor_add_one (x j / h)
      have hy1 := Int.floor_le (y j / h); have hy2 := Int.lt_floor_add_one (y j / h)
      rw [hfj] at hx1 hx2
      have habs : |x j / h - y j / h| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at habs; exact habs.le
    have hdist_lt : dist x y < δ := calc
      dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ∑ j : Fin n, |(x - y) j| := euclideanSpace_norm_le_sum_abs (x - y)
      _ ≤ ∑ _j : Fin n, h := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (n : ℝ) * h := by simp
      _ < ((n : ℝ) + 1) * h := by nlinarith
      _ = δ := mul_div_cancel₀ δ hn1.ne'
    exact not_lt_of_ge (hsep x hx.1 y hy.1 hne) hdist_lt
  have hmaps :
      Set.MapsTo quant (F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T) (box : Set _) := by
    intro x hx
    simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc, quant]; intro j
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (lt_of_le_of_lt
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx.2))
    refine ⟨Int.le_floor.mpr ?_, ?_⟩
    · have h1 := (div_lt_div_iff_of_pos_right hh).mpr hlo; rw [neg_div] at h1; push_cast; linarith
    · have hlt : (⌊x j / h⌋ : ℝ) < (M : ℝ) := by
        have := Int.floor_le (x j / h); have := (div_lt_div_iff_of_pos_right hh).mpr hhi; linarith
      exact_mod_cast hlt.le
  have hencard_le :
      (F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard ≤ (box.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hinj.encard_image]
    exact Set.encard_le_encard hmaps.image_subset
  have hcard_eq : box.card = (2 * M + 1) ^ n := by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Int.card_Icc]; omega
  have hreal_bound : ((box.card : ℕ) : ℝ) ≤ (5 / h) ^ n * T ^ n := by
    rw [hcard_eq, Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n; push_cast
    calc (2 : ℝ) * (M : ℝ) + 1 ≤ 5 * (T / h) := by linarith
      _ = (5 / h) * T := by ring
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pow_pos hTpos n)).ne' ENNReal.ofReal_ne_top]
  calc ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞)
      ≤ ((box.card : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hencard_le
    _ = ENNReal.ofReal ((box.card : ℕ) : ℝ) := by simp
    _ ≤ ENNReal.ofReal ((5 / h) ^ n * T ^ n) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal ((5 / h) ^ n) * ENNReal.ofReal (T ^ n) := ENNReal.ofReal_mul (by positivity)

/-- Existence of a finite-density set in `ℝ^n` (`1 ≤ n`) that is not uniformly discrete. -/
theorem exists_hasFiniteDensity_not_isUniformlyDiscrete (hn : 1 ≤ n) :
    ∃ F : Set (EuclideanSpace ℝ (Fin n)), HasFiniteDensity F ∧ ¬ Metric.IsUniformlyDiscrete F := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have he₀ : ‖e₀‖ = 1 := norm_toLp_single_one i₀
  let F : Set (EuclideanSpace ℝ (Fin n)) := Set.range (fun m : ℕ ↦ (m : ℝ) • e₀) ∪
    Set.range (fun m : ℕ ↦ ((m : ℝ) + 1 / ((m : ℝ) + 2)) • e₀)
  refine ⟨F, ?_, ?_⟩
  · rw [hasFiniteDensity_iff_exists_bound]; refine ⟨4, by norm_num, 1, fun T hT ↦ ?_⟩
    set M : ℕ := ⌈T⌉₊
    have hM_lt : (M : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    have hsub : F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T ⊆
        (fun m : ℕ ↦ (m : ℝ) • e₀) '' (Finset.range M : Set ℕ) ∪
        (fun m : ℕ ↦ ((m : ℝ) + 1 / ((m : ℝ) + 2)) • e₀) '' (Finset.range M : Set ℕ) := by
      rintro x ⟨hxF, hxB⟩
      have hxnorm : ‖x‖ < T := by simpa only [Metric.mem_ball, dist_zero_right] using hxB
      rcases hxF with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; refine ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_)), rfl⟩
        rwa [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)] at hxnorm
      · right; refine ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_)), rfl⟩
        rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hxnorm
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith
    have hencard_le :
        (F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard ≤ (2 * M : ℕ∞) := calc
      (F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard
        ≤ _ := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
      _ ≤ (Finset.range M : Set ℕ).encard + (Finset.range M : Set ℕ).encard :=
        add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)
      _ = (2 * M : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, two_mul]
    have hTpow : T ≤ T ^ n := (pow_one T).symm.trans_le (pow_le_pow_right₀ hT hn)
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) n)).ne'
      ENNReal.ofReal_ne_top]
    calc ((F ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) T).encard : ℝ≥0∞)
        ≤ ((2 * M : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hencard_le
      _ = ENNReal.ofReal ((2 * M : ℕ) : ℝ) := by simp
      _ ≤ ENNReal.ofReal (4 * T ^ n) := ENNReal.ofReal_le_ofReal (by push_cast; linarith)
      _ = ENNReal.ofReal 4 * ENNReal.ofReal (T ^ n) := ENNReal.ofReal_mul (by norm_num)
  · rw [Metric.isUniformlyDiscrete_iff]; rintro ⟨δ, hδ, hsep⟩
    set m : ℕ := ⌈1 / δ⌉₊
    let x : EuclideanSpace ℝ (Fin n) := (m : ℝ) • e₀
    let y : EuclideanSpace ℝ (Fin n) := ((m : ℝ) + 1 / ((m : ℝ) + 2)) • e₀
    have hxy_ne : x ≠ y := fun heq ↦ by
      have hc := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) heq
      simp only [x, y, e₀, PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hc
      have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have hdist_eq : dist x y = 1 / ((m : ℝ) + 2) := by
      rw [dist_eq_norm, show x - y = (-(1 / ((m : ℝ) + 2))) • e₀ from by
        ext j; simp only [x, y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hdist_lt : dist x y < δ := by
      rw [hdist_eq, div_lt_iff₀ (by positivity)]
      have := (div_le_iff₀ hδ).mp (Nat.le_ceil (1 / δ)); linarith
    exact not_lt_of_ge (hsep x (Or.inl ⟨m, rfl⟩) y (Or.inr ⟨m, rfl⟩) hxy_ne) hdist_lt

/-- `F` has directional visibility at `(a, b)` for radius `ε` if some segment `L(a, b, l)` with
`l > 0` meets the open `ε`-neighborhood of `F`. -/
def HasDirectionalVisibility (F : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Prop :=
  ∃ l > 0, (lineSegment a b l ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty

theorem hasDirectionalVisibility_def (F : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasDirectionalVisibility F ε a b =
      ∃ l > 0, (lineSegment a b l ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty := rfl

@[grind =]
theorem hasDirectionalVisibility_iff {F : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    HasDirectionalVisibility F ε a b ↔
      ∃ l > 0, (lineSegment a b l ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty := Iff.rfl

/-- Monotonicity of `HasDirectionalVisibility` with respect to set inclusion `F₁ ⊆ F₂`. -/
theorem HasDirectionalVisibility.mono {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hF : F₁ ⊆ F₂) (h : HasDirectionalVisibility F₁ ε a b) : HasDirectionalVisibility F₂ ε a b := by
  obtain ⟨l, hl, x, hxL, hxB⟩ := h; obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp hxB
  exact ⟨l, hl, x, hxL, Set.mem_iUnion₂.mpr ⟨f, hF hf, hxf⟩⟩

/-- Extended-real directional visibility `φ_ε[F](a, b) ∈ [0, ∞]`, equal to `⊤` precisely when
`HasDirectionalVisibility F ε a b` fails (avoiding totalized `sInf ∅ = 0`). -/
noncomputable def directionalVisibility (F : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ≥0∞ :=
  ⨅ (l : ℝ) (_ : 0 < l) (_ : (lineSegment a b l ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty),
    ENNReal.ofReal l

theorem directionalVisibility_def (F : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    directionalVisibility F ε a b =
      ⨅ (l : ℝ) (_ : 0 < l) (_ : (lineSegment a b l ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty),
        ENNReal.ofReal l := rfl

/-- Any witness segment `L(a, b, l)` (`l > 0`) intersecting the open `ε`-neighborhood of `F` yields
the upper bound `directionalVisibility F ε a b ≤ ENNReal.ofReal l`. -/
theorem directionalVisibility_le_of_nonempty {F : Set (EuclideanSpace ℝ (Fin n))} {ε l : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hl : 0 < l)
    (hne : (lineSegment a b l ∩ ⋃ f ∈ F, Metric.ball f ε).Nonempty) :
    directionalVisibility F ε a b ≤ ENNReal.ofReal l :=
  iInf₂_le_of_le l hl (iInf_le _ hne)

@[simp, grind =]
theorem directionalVisibility_lt_top_iff {F : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    directionalVisibility F ε a b < ⊤ ↔ HasDirectionalVisibility F ε a b := by
  refine ⟨fun h ↦ by_contra fun hno ↦ (lt_irrefl (⊤ : ℝ≥0∞)) ?_,
    fun ⟨l, hl, hne⟩ ↦ lt_of_le_of_lt (directionalVisibility_le_of_nonempty hl hne)
      ENNReal.ofReal_lt_top⟩
  have heq : directionalVisibility F ε a b = ⊤ := by
    rw [directionalVisibility_def, iInf_eq_top]; intro l
    rw [iInf_eq_top]; intro hl; rw [iInf_eq_top]; intro hne; exact absurd ⟨l, hl, hne⟩ hno
  exact heq ▸ h

/-- Directional visibility of an indexed union `⋃ i, S i` equals the infimum of the individual
directional visibilities `⨅ i, directionalVisibility (S i) ε a b`. -/
theorem directionalVisibility_iUnion {ι : Type*} (S : ι → Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    directionalVisibility (⋃ i : ι, S i) ε a b = ⨅ i : ι, directionalVisibility (S i) ε a b := by
  refine le_antisymm
    (le_iInf fun i ↦ le_iInf fun l ↦ le_iInf fun hl ↦ le_iInf fun ⟨x, hxL, hxB⟩ ↦ ?_)
    (le_iInf fun l ↦ le_iInf fun hl ↦ le_iInf fun ⟨x, hxL, hxB⟩ ↦ ?_)
  · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp hxB
    exact directionalVisibility_le_of_nonempty hl
      ⟨x, hxL, Set.mem_iUnion₂.mpr ⟨f, Set.mem_iUnion.mpr ⟨i, hf⟩, hxf⟩⟩
  · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp hxB; obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
    exact iInf_le_of_le i
      (directionalVisibility_le_of_nonempty hl ⟨x, hxL, Set.mem_iUnion₂.mpr ⟨f, hfi, hxf⟩⟩)

/-- Translation equivariance of `directionalVisibility` under a common shift by `c`. -/
theorem directionalVisibility_translate (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    directionalVisibility ((fun x ↦ x + c) '' S) ε (a + c) b = directionalVisibility S ε a b := by
  have hiff : ∀ l : ℝ,
      (lineSegment (a + c) b l ∩ ⋃ f ∈ (fun x ↦ x + c) '' S, Metric.ball f ε).Nonempty ↔
        (lineSegment a b l ∩ ⋃ f ∈ S, Metric.ball f ε).Nonempty := fun l ↦ by
    have hcomm : ∀ t : ℝ, a + c + t • (b : EuclideanSpace ℝ (Fin n)) =
        (a + t • (b : EuclideanSpace ℝ (Fin n))) + c := fun _ ↦ by abel
    refine ⟨fun ⟨_, hxL, hxB⟩ ↦ ?_, fun ⟨_, hxL, hxB⟩ ↦ ?_⟩
    · rcases mem_lineSegment_iff.mp hxL with ⟨t, hlo, hhi, rfl⟩
      obtain ⟨_, ⟨f, hf, rfl⟩, hball⟩ := Set.mem_iUnion₂.mp hxB
      rw [Metric.mem_ball, hcomm, dist_add_right] at hball
      exact ⟨_, mem_lineSegment_iff.mpr ⟨t, hlo, hhi, rfl⟩, Set.mem_iUnion₂.mpr ⟨f, hf, hball⟩⟩
    · rcases mem_lineSegment_iff.mp hxL with ⟨t, hlo, hhi, rfl⟩
      obtain ⟨f, hf, hball⟩ := Set.mem_iUnion₂.mp hxB
      exact ⟨_, mem_lineSegment_iff.mpr ⟨t, hlo, hhi, rfl⟩, Set.mem_iUnion₂.mpr
        ⟨f + c, ⟨f, hf, rfl⟩, by rwa [Metric.mem_ball, hcomm, dist_add_right]⟩⟩
  simp only [directionalVisibility_def, hiff]

/-- A set `F ⊆ ℝ^n` is a dense forest iff `directionalVisibility F ε` is uniformly bounded above
on `ℝ^n × S^{n-1}` for every `ε > 0`. -/
theorem isDenseForest_iff_directionalVisibility_bdd {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsDenseForest F ↔
      ∀ ε > 0, ∃ M : ℝ, 0 < M ∧
        ∀ (a : EuclideanSpace ℝ (Fin n)) (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          directionalVisibility F ε a b ≤ ENNReal.ofReal M := by
  refine ⟨fun ⟨V, hV⟩ ε hε ↦ ⟨V ε / 2, half_pos (hV ε hε).1, fun a b ↦
    directionalVisibility_le_of_nonempty (half_pos (hV ε hε).1) ((hV ε hε).2 a b)⟩,
    fun hbdd ↦ ?_⟩
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then 2 * (Classical.choose (hbdd ε h) + 1) else 1, fun ε hε ↦ ?_⟩
  simp only [hε, ↓reduceDIte]
  set M := Classical.choose (hbdd ε hε)
  obtain ⟨hMpos, hMle⟩ := Classical.choose_spec (hbdd ε hε)
  refine ⟨by linarith, fun a b ↦ ?_⟩
  have hlt : directionalVisibility F ε a b < ENNReal.ofReal (M + 1) :=
    lt_of_le_of_lt (hMle a b) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [directionalVisibility_def, iInf_lt_iff] at hlt; obtain ⟨l, hl⟩ := hlt
  rw [iInf_lt_iff] at hl; obtain ⟨_, hlne⟩ := hl
  rw [iInf_lt_iff] at hlne; obtain ⟨hne, hofReal⟩ := hlne
  rw [show 2 * (M + 1) / 2 = M + 1 by ring]
  exact hne.mono (Set.inter_subset_inter_left _ (lineSegment_mono a b
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hofReal).le))

/-- Positive witness for `IsDenseForest`: the full space `ℝ^n` is a dense forest. -/
theorem isDenseForest_univ : IsDenseForest (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨fun _ ↦ 2, fun ε hε ↦ ⟨by norm_num, fun a _ ↦
    ⟨a, mem_lineSegment_iff.mpr ⟨0, by norm_num, by norm_num, by simp⟩,
      Set.mem_iUnion₂.mpr ⟨a, Set.mem_univ a, Metric.mem_ball_self hε⟩⟩⟩⟩

/-- Negative witness for `IsDenseForest`: the empty set in `ℝ^n` (`1 ≤ n`) is not a dense
forest. -/
theorem not_isDenseForest_empty (hn : 1 ≤ n) :
    ¬ IsDenseForest (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  rintro ⟨V, hV⟩
  let b₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have hb₀ : b₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact norm_toLp_single_one ⟨0, hn⟩
  obtain ⟨_, _, hxB⟩ := (hV 1 zero_lt_one).2 0 ⟨b₀, hb₀⟩; simp at hxB

end CoreDefs

/-! ### Section 2: Grids and the Double Coset Space `𝒮_n^k` -/

section GridSpaceSection

variable {n k : ℕ}

/-- The grid `M · ℤ^n + g ⊆ ℝ^n` generated by an `n × n` real matrix `M` and translation `g`. -/
def matrixGrid (M : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ q : Fin n → ℤ, x = WithLp.toLp 2 (M.mulVec fun i ↦ (q i : ℝ)) + g}

theorem matrixGrid_def (M : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    matrixGrid M g =
      {x | ∃ q : Fin n → ℤ, x = WithLp.toLp 2 (M.mulVec fun i ↦ (q i : ℝ)) + g} := rfl

@[simp, grind =]
theorem mem_matrixGrid_iff {M : Matrix (Fin n) (Fin n) ℝ} {g x : EuclideanSpace ℝ (Fin n)} :
    x ∈ matrixGrid M g ↔
      ∃ q : Fin n → ℤ, x = WithLp.toLp 2 (M.mulVec fun i ↦ (q i : ℝ)) + g := Iff.rfl

/-- Every invertible-matrix grid `M · ℤ^n + g` is uniformly discrete. -/
theorem isUniformlyDiscrete_matrixGrid (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Metric.IsUniformlyDiscrete (matrixGrid M.1 g) := by
  set C : ℝ := 1 + ∑ j : Fin n, ∑ l : Fin n, |M⁻¹.1 j l|
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin n, ∑ l : Fin n, |M⁻¹.1 j l| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  rw [Metric.isUniformlyDiscrete_iff]
  refine ⟨1 / C, one_div_pos.mpr hC_pos, fun x hx y hy hxy ↦ ?_⟩
  rcases mem_matrixGrid_iff.mp hx with ⟨q₁, rfl⟩; rcases mem_matrixGrid_iff.mp hy with ⟨q₂, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, q₁ j ≠ q₂ j := by
    by_contra hall; push Not at hall; exact hxy (by rw [funext hall])
  set dvec : EuclideanSpace ℝ (Fin n) :=
    (WithLp.toLp 2 (M.1.mulVec fun i ↦ (q₁ i : ℝ)) + g) -
      (WithLp.toLp 2 (M.1.mulVec fun i ↦ (q₂ i : ℝ)) + g)
  have hdvec : dvec = WithLp.toLp 2 (M.1.mulVec fun i ↦ ((q₁ i - q₂ i : ℤ) : ℝ)) := by
    ext i; simp [dvec, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  have hle_norm : (1 : ℝ) ≤ ‖WithLp.toLp 2 (M⁻¹.1.mulVec dvec)‖ := calc
    (1 : ℝ) ≤ |(M⁻¹.1.mulVec dvec) j| := by
      rw [hdvec, inv_mulVec_toLp_mulVec]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (M⁻¹.1.mulVec dvec)) j
  have hbound : ‖WithLp.toLp 2 (M⁻¹.1.mulVec dvec)‖ ≤ C * ‖dvec‖ :=
    (norm_toLp_mulVec_le M⁻¹.1 dvec fun l ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le dvec l).trans (by gcongr; linarith)
  rw [dist_eq_norm, div_le_iff₀ hC_pos]; linarith

/-- Finite union `⋃ i, (M i · ℤ^n + g i)` of `k` grids in `ℝ^n`. -/
def gridUnion (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin k, matrixGrid (M i).1 (g i)

theorem gridUnion_def (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n)) :
    gridUnion M g = ⋃ i : Fin k, matrixGrid (M i).1 (g i) := rfl

@[grind =]
theorem mem_gridUnion_iff {M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ}
    {g : Fin k → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ gridUnion M g ↔ ∃ i : Fin k, x ∈ matrixGrid (M i).1 (g i) := Set.mem_iUnion

/-- Each constituent grid `matrixGrid (M i).1 (g i)` is contained in `gridUnion M g`. -/
theorem matrixGrid_subset_gridUnion (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    matrixGrid (M i).1 (g i) ⊆ gridUnion M g :=
  Set.subset_iUnion (fun j ↦ matrixGrid (M j).1 (g j)) i

/-- Double-coset equivalence relation on `GL_n(ℝ)` corresponding to `ℝˣ \ GL_n(ℝ) / GL_n(ℚ)`. -/
def GridCosetRel (M M' : Matrix.GeneralLinearGroup (Fin n) ℝ) : Prop :=
  ∃ (c : ℝˣ) (Q : Matrix.GeneralLinearGroup (Fin n) ℚ),
    (M' : Matrix (Fin n) (Fin n) ℝ) =
      (c : ℝ) • ((M : Matrix (Fin n) (Fin n) ℝ) * Q.1.map (Rat.cast : ℚ → ℝ))

theorem gridCosetRel_def (M M' : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    GridCosetRel M M' =
      ∃ (c : ℝˣ) (Q : Matrix.GeneralLinearGroup (Fin n) ℚ),
        (M' : Matrix (Fin n) (Fin n) ℝ) =
          (c : ℝ) • ((M : Matrix (Fin n) (Fin n) ℝ) * Q.1.map (Rat.cast : ℚ → ℝ)) := rfl

@[grind =]
theorem gridCosetRel_iff {M M' : Matrix.GeneralLinearGroup (Fin n) ℝ} :
    GridCosetRel M M' ↔
      ∃ (c : ℝˣ) (Q : Matrix.GeneralLinearGroup (Fin n) ℚ),
        (M' : Matrix (Fin n) (Fin n) ℝ) =
          (c : ℝ) • ((M : Matrix (Fin n) (Fin n) ℝ) * Q.1.map (Rat.cast : ℚ → ℝ)) := Iff.rfl

private lemma map_ratCast_one : (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.cast : ℚ → ℝ) = 1 :=
  (RingHom.mapMatrix (Rat.castHom ℝ)).map_one

private lemma map_ratCast_mul (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) :=
  (RingHom.mapMatrix (Rat.castHom ℝ)).map_mul A B

/-- `GridCosetRel` is an equivalence relation on `GL_n(ℝ)`. -/
theorem equivalence_gridCosetRel (n : ℕ) : Equivalence (@GridCosetRel n) := by
  refine ⟨fun M ↦ ⟨1, 1, by simp⟩, fun ⟨c, Q, h⟩ ↦ ⟨c⁻¹, Q⁻¹, ?_⟩,
    fun ⟨c₁, Q₁, h₁⟩ ⟨c₂, Q₂, h₂⟩ ↦ ⟨c₂ * c₁, Q₁ * Q₂, ?_⟩⟩
  · rw [h, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul, Matrix.mul_assoc, ← map_ratCast_mul,
      show Q.1 * (Q⁻¹).1 = 1 from by
        change (Q * Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℚ).1 = 1; simp,
      map_ratCast_one, Matrix.mul_one]
  · rw [h₂, h₁, Matrix.smul_mul, smul_smul, Units.val_mul, Matrix.mul_assoc]
    congr 2; exact (map_ratCast_mul Q₁.1 Q₂.1).symm

/-- The `Setoid` on `GL_n(ℝ)` given by `GridCosetRel`. -/
def GridCosetSetoid (n : ℕ) : Setoid (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  r := GridCosetRel
  iseqv := equivalence_gridCosetRel n

/-- The grid parameter double-coset space `𝒮_n^k = (ℝˣ \ GL_n(ℝ) / GL_n(ℚ))^k`. -/
abbrev GridSpace (n k : ℕ) : Type := Fin k → Quotient (GridCosetSetoid n)

/-- The canonical projection `π_k : GL_n(ℝ)^k → 𝒮_n^k`. -/
def gridSpaceMk (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ) : GridSpace n k :=
  fun i ↦ Quotient.mk (GridCosetSetoid n) (M i)

theorem gridSpaceMk_def (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ) :
    gridSpaceMk M = fun i ↦ Quotient.mk (GridCosetSetoid n) (M i) := rfl

@[simp, grind =]
theorem gridSpaceMk_apply (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ) (i : Fin k) :
    gridSpaceMk M i = Quotient.mk (GridCosetSetoid n) (M i) := rfl

@[simp, grind =]
theorem gridSpaceMk_eq_iff {M M' : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ} :
    gridSpaceMk M' = gridSpaceMk M ↔ ∀ i : Fin k, GridCosetRel (M' i) (M i) :=
  ⟨fun h i ↦ Quotient.exact (congr_fun h i), fun h ↦ funext fun i ↦ Quotient.sound (h i)⟩

private lemma linearIndependent_smul_iff {c : ℝ} (hc : c ≠ 0) (v : Fin n → ℝ) :
    LinearIndependent ℚ (fun j ↦ c * v j) ↔ LinearIndependent ℚ v := by
  have hmul : ∀ r : Fin n → ℚ,
      ∑ j : Fin n, (r j : ℝ) * (c * v j) = c * ∑ j : Fin n, (r j : ℝ) * v j := fun r ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Fintype.linearIndependent_iff, Rat.smul_def]
  exact ⟨fun h r hr ↦ h r (by rw [hmul, hr, mul_zero]),
    fun h r hr ↦ h r ((mul_eq_zero.mp (by rwa [hmul] at hr)).resolve_left hc)⟩

private lemma linearIndependent_ratMatrix_mulVec_iff (Q : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (v : Fin n → ℝ) :
    LinearIndependent ℚ ((Q.1.map (Rat.cast : ℚ → ℝ)).mulVec v) ↔ LinearIndependent ℚ v := by
  have hsum : ∀ (P : Matrix (Fin n) (Fin n) ℚ) (r : Fin n → ℚ) (w : Fin n → ℝ),
      ∑ j : Fin n, (r j : ℝ) * ((P.map (Rat.cast : ℚ → ℝ)).mulVec w) j =
        ∑ l : Fin n, ((Pᵀ.mulVec r l : ℚ) : ℝ) * w l := fun P r w ↦ by
    change dotProduct (fun j ↦ (r j : ℝ)) ((P.map (Rat.cast : ℚ → ℝ)).mulVec w) = _
    rw [Matrix.dotProduct_mulVec]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hQinv : ∀ (P : Matrix.GeneralLinearGroup (Fin n) ℚ) (r : Fin n → ℚ),
      P.1ᵀ.mulVec r = 0 → r = 0 := fun P r hr ↦ by
    have h := congr_arg (fun u ↦ (P⁻¹).1ᵀ.mulVec u) hr
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec_zero, show P.1 * (P⁻¹).1 = 1
      from by change (P * P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℚ).1 = 1; simp] at h
    simpa using h
  simp only [Fintype.linearIndependent_iff, Rat.smul_def]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦
    fun j ↦ congr_fun (hQinv Q r (funext (h (Q.1ᵀ.mulVec r) (by rwa [← hsum])))) j⟩
  let s : Fin n → ℚ := (Q⁻¹).1ᵀ.mulVec r
  have hs0 : ∀ j, s j = 0 := h s (by
    rw [hsum, show Q.1ᵀ.mulVec s = r from by
      dsimp [s]; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, show (Q⁻¹).1 * Q.1 = 1 from by
        change (Q⁻¹ * Q : Matrix.GeneralLinearGroup (Fin n) ℚ).1 = 1; simp,
        Matrix.transpose_one, Matrix.one_mulVec]]
    exact hr)
  exact fun j ↦ congr_fun (hQinv Q⁻¹ r (funext hs0)) j

/-- `ℚ`-linear independence of `M⁻¹ v` depends only on the `GridCosetRel` equivalence class of
`M`. -/
theorem linearIndependent_inv_mulVec_iff_of_gridCosetRel
    {M M' : Matrix.GeneralLinearGroup (Fin n) ℝ} (hrel : GridCosetRel M M') (v : Fin n → ℝ) :
    LinearIndependent ℚ (M⁻¹.1.mulVec v) ↔ LinearIndependent ℚ (M'⁻¹.1.mulVec v) := by
  obtain ⟨c, Q, hM'⟩ := hrel
  set Rmat := (c.1⁻¹ : ℝ) • ((Q⁻¹).1.map (Rat.cast : ℚ → ℝ) * M⁻¹.1)
  have hinv : M'⁻¹.1 = Rmat := by
    have hprod : M'.1 * Rmat = 1 := by
      dsimp [Rmat]
      rw [hM', Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (Q.1.map _), ← map_ratCast_mul,
        show Q.1 * (Q⁻¹).1 = 1 from by
          change (Q * Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℚ).1 = 1; simp,
        map_ratCast_one, Matrix.one_mul, show M.1 * M⁻¹.1 = 1 from by
          change (M * M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).1 = 1; simp]
    calc M'⁻¹.1 = M'⁻¹.1 * (M'.1 * Rmat) := by rw [hprod, Matrix.mul_one]
      _ = (M'⁻¹.1 * M'.1) * Rmat := (Matrix.mul_assoc _ _ _).symm
      _ = Rmat := by rw [show M'⁻¹.1 * M'.1 = 1 from by
        change (M'⁻¹ * M' : Matrix.GeneralLinearGroup (Fin n) ℝ).1 = 1; simp, Matrix.one_mul]
  rw [hinv]; dsimp [Rmat]
  rw [Matrix.smul_mulVec, (Matrix.mulVec_mulVec v _ _).symm]
  change LinearIndependent ℚ (M⁻¹.1.mulVec v) ↔
    LinearIndependent ℚ (fun j ↦ c.1⁻¹ * ((Q⁻¹).1.map (Rat.cast : ℚ → ℝ)).mulVec
      (M⁻¹.1.mulVec v) j)
  rw [linearIndependent_smul_iff (inv_ne_zero c.ne_zero),
    linearIndependent_ratMatrix_mulVec_iff Q⁻¹]

end GridSpaceSection

/-! ### Section 3: Directional Visibility of a Finite Union of Grids -/

section LemmaDFP1

variable {n k : ℕ}

private lemma exists_int_relation_of_not_linearIndependent {v : Fin n → ℝ}
    (hv : ¬ LinearIndependent ℚ v) :
    ∃ m : Fin n → ℤ, m ≠ 0 ∧ ∑ j : Fin n, (m j : ℝ) * v j = 0 := by
  rw [Fintype.linearIndependent_iff] at hv; push Not at hv
  obtain ⟨c, hcsum, j₀, hj₀⟩ := hv
  let D : ℕ := ∏ j : Fin n, (c j).den
  let m : Fin n → ℤ := fun j ↦ (c j).num * ((∏ l ∈ Finset.univ.erase j, (c l).den : ℕ) : ℤ)
  have hm_cast : ∀ j : Fin n, (m j : ℝ) = (D : ℝ) * (c j : ℝ) := fun j ↦ by
    have hD_eq : D = (c j).den * ∏ l ∈ Finset.univ.erase j, (c l).den :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ (c l).den) (Finset.mem_univ j)).symm
    dsimp [m]; rw [hD_eq, Rat.cast_def]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (c j).den_nz]
  refine ⟨m, fun hm0 ↦ ?_, ?_⟩
  · have h0 : (m j₀ : ℝ) = 0 := by simp [hm0]
    rw [hm_cast j₀] at h0
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (c j).pos).ne'
    exact hj₀ (by exact_mod_cast (mul_eq_zero.mp h0).resolve_left hD_ne)
  · simp_rw [hm_cast, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ j : Fin n, (c j : ℝ) * v j = 0 by simpa only [Rat.smul_def] using hcsum, mul_zero]

private lemma exists_vec_forall_inner_ne_zero {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) (hv : ∀ i ∈ s, v i ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin n), ∀ i ∈ s, ⟪v i, w⟫ ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    by_cases haw : ⟪v a, w⟫ ≠ 0
    · exact ⟨w, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ haw) (hw i)⟩
    · push Not at haw
      have hua : ⟪v a, v a⟫ ≠ 0 :=
        inner_self_ne_zero.mpr (hv a (Finset.mem_insert_self a s))
      obtain ⟨t, ht⟩ :=
        Infinite.exists_notMem_finset (insert 0 (s.image fun i ↦ -⟪v i, w⟫ / ⟪v i, v a⟫))
      have ht0 : t ≠ 0 := fun h ↦ ht (Finset.mem_insert.mpr (Or.inl h))
      refine ⟨w + t • v a, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [inner_add_right, inner_smul_right, haw, zero_add]; exact mul_ne_zero ht0 hua
      · rw [inner_add_right, inner_smul_right]
        by_cases hiu : ⟪v i, v a⟫ = 0
        · rw [hiu, mul_zero, add_zero]; exact hw i his
        · intro heq; apply ht
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, his, ?_⟩))
          rw [div_eq_iff hiu]; linarith

private lemma exists_pos_le_abs_add_int {r : ℝ} (hr : ∀ z : ℤ, r ≠ (z : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℤ, d ≤ |r + (z : ℝ)| := by
  set d := min (r - (⌊r⌋ : ℝ)) ((⌊r⌋ : ℝ) + 1 - r)
  have h1 : 0 < r - (⌊r⌋ : ℝ) := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le r) (hr ⌊r⌋).symm)
  refine ⟨d, lt_min h1 (by linarith [Int.lt_floor_add_one r]), fun z ↦ ?_⟩
  by_cases hz : -z ≤ ⌊r⌋
  · have hz' : (-(z : ℝ)) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast hz
    exact (show d ≤ r + (z : ℝ) by
      linarith [min_le_left (r - (⌊r⌋ : ℝ)) ((⌊r⌋ : ℝ) + 1 - r)]).trans (le_abs_self _)
  · push Not at hz
    have hz1' : (⌊r⌋ : ℝ) + 1 ≤ -(z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz
    exact (show d ≤ -(r + (z : ℝ)) by
      linarith [min_le_right (r - (⌊r⌋ : ℝ)) ((⌊r⌋ : ℝ) + 1 - r)]).trans (neg_le_abs _)

private lemma hasDirectionalVisibility_matrixGrid_of_linearIndependent
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hi : LinearIndependent ℚ (M⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)))) :
    ∀ ε > 0, ∀ x, HasDirectionalVisibility (matrixGrid M.1 g) ε x b := by
  intro ε hε x
  set C : ℝ := 1 + ∑ j : Fin n, ∑ l : Fin n, |M.1 j l|
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin n, ∑ l : Fin n, |M.1 j l| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let α : Fin n → ℝ := M⁻¹.1.mulVec (g - x)
  obtain ⟨r, p, hr_pos, hrp⟩ :=
    UnitAddTorus.exists_pos_abs_mul_sub_sub_lt hi α (div_pos hε hC_pos)
  let pt : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.1.mulVec fun j ↦ (p j : ℝ)) + g
  refine ⟨r, hr_pos, x + r • (b : EuclideanSpace ℝ (Fin n)),
    mem_lineSegment_iff.mpr ⟨r, by linarith, le_rfl, rfl⟩,
    Set.mem_iUnion₂.mpr ⟨pt, mem_matrixGrid_iff.mpr ⟨p, rfl⟩, ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let diff : Fin n → ℝ :=
    fun j ↦ r * (M⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n))) j - (p j : ℝ) - α j
  have hdiff_eq :
      x + r • (b : EuclideanSpace ℝ (Fin n)) - pt = WithLp.toLp 2 (M.1.mulVec diff) := by
    have hvec : diff = M⁻¹.1.mulVec (x + r • (b : EuclideanSpace ℝ (Fin n)) - pt) := by
      ext j
      have hpt : M⁻¹.1.mulVec pt = (fun l ↦ (p l : ℝ)) + M⁻¹.1.mulVec g := by
        change M⁻¹.1.mulVec (M.1.mulVec (fun l ↦ (p l : ℝ)) + WithLp.ofLp g) = _
        rw [Matrix.mulVec_add]; congr 1; exact inv_mulVec_toLp_mulVec M (fun l ↦ (p l : ℝ))
      have hlin : M⁻¹.1.mulVec (x + r • (b : EuclideanSpace ℝ (Fin n)) - pt) =
          M⁻¹.1.mulVec x + r • M⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)) - M⁻¹.1.mulVec pt := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hα : α = M⁻¹.1.mulVec g - M⁻¹.1.mulVec x := by
        change M⁻¹.1.mulVec (WithLp.ofLp g - WithLp.ofLp x) = _; rw [Matrix.mulVec_sub]
      rw [hlin, hpt]; dsimp [diff]; rw [congr_fun hα j]; simp only [Pi.sub_apply]; ring
    rw [hvec]; exact (toLp_mulVec_inv_mulVec M _).symm
  rw [hdiff_eq]
  have hmul_lt : (∑ j : Fin n, ∑ l : Fin n, |M.1 j l|) * (ε / C) < ε := by
    have := mul_lt_mul_of_pos_right (show ∑ j : Fin n, ∑ l : Fin n, |M.1 j l| < C by
      dsimp [C]; linarith) (div_pos hε hC_pos)
    rwa [mul_div_cancel₀ ε hC_pos.ne'] at this
  exact lt_of_le_of_lt (norm_toLp_mulVec_le M.1 diff fun j ↦ (hrp j).le) hmul_lt

private lemma exists_linearIndependent_of_hasDirectionalVisibility_gridUnion
    (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ) (g : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h1 : ∀ ε > 0, ∀ x, HasDirectionalVisibility (gridUnion M g) ε x b) :
    ∃ i : Fin k, LinearIndependent ℚ ((M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n))) := by
  by_cases hk : k = 0
  · subst hk; obtain ⟨_, _, _, _, hxB⟩ := h1 1 zero_lt_one 0
    obtain ⟨_, hf, _⟩ := Set.mem_iUnion₂.mp hxB
    obtain ⟨i, _⟩ := mem_gridUnion_iff.mp hf; exact Fin.elim0 i
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    by_contra hno; push Not at hno
    choose m hm_ne hm_sum using
      fun i : Fin k ↦ exists_int_relation_of_not_linearIndependent (hno i)
    let v : Fin k → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ WithLp.toLp 2 (((M i)⁻¹.1)ᵀ.mulVec fun j ↦ (m i j : ℝ))
    have hinner : ∀ (i : Fin k) (y : EuclideanSpace ℝ (Fin n)),
        ⟪v i, y⟫ = ∑ j : Fin n, (m i j : ℝ) * ((M i)⁻¹.1.mulVec y) j := fun i y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change dotProduct (WithLp.ofLp y) (((M i)⁻¹.1)ᵀ.mulVec fun j ↦ (m i j : ℝ)) =
        dotProduct (fun j ↦ (m i j : ℝ)) ((M i)⁻¹.1.mulVec (WithLp.ofLp y))
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hv_ne : ∀ i ∈ (Finset.univ : Finset (Fin k)), v i ≠ 0 := fun i _ hvi0 ↦ by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, m i j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hm_ne i (funext hall)
      have h0 := hinner i (WithLp.toLp 2 ((M i).1.mulVec (Pi.single j₀ (1 : ℝ))))
      rw [hvi0, inner_zero_left, inv_mulVec_toLp_mulVec, Finset.sum_eq_single j₀] at h0
      · simp only [Pi.single_eq_same, mul_one] at h0; exact hj₀ (by exact_mod_cast h0.symm)
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    obtain ⟨w, hw⟩ := exists_vec_forall_inner_ne_zero Finset.univ v hv_ne
    let badS : Set ℝ := Set.range fun p : Fin k × ℤ ↦ (⟪v p.1, g p.1⟫ - (p.2 : ℝ)) / ⟪v p.1, w⟫
    have huniv : ¬ (Set.univ : Set ℝ).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ, Cardinal.mk_real, not_le]
      exact Cardinal.aleph0_lt_continuum
    obtain ⟨s, -, hs_not⟩ := Set.not_subset.mp
      (show ¬ (Set.univ : Set ℝ) ⊆ badS from fun h ↦ huniv ((Set.countable_range _).mono h))
    let x : EuclideanSpace ℝ (Fin n) := s • w
    have hnot_int : ∀ i : Fin k, ∀ z : ℤ, ⟪v i, g i - x⟫ ≠ (z : ℝ) := fun i z heq ↦ by
      apply hs_not; refine ⟨(i, z), ?_⟩
      rw [inner_sub_right, inner_smul_right] at heq
      change (⟪v i, g i⟫ - (z : ℝ)) / ⟪v i, w⟫ = s
      rw [div_eq_iff (hw i (Finset.mem_univ i))]; linarith
    choose d hd_pos hd_le using fun i : Fin k ↦ exists_pos_le_abs_add_int (hnot_int i)
    have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
    set ε : ℝ := Finset.univ.inf' hne_fin fun i ↦ d i / (‖v i‖ + 1)
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ div_pos (hd_pos i) (by positivity)
    obtain ⟨_, _, _, hyL, hyB⟩ := h1 ε hε_pos x
    rcases mem_lineSegment_iff.mp hyL with ⟨t, _, _, rfl⟩
    obtain ⟨pt, hpt, hball⟩ := Set.mem_iUnion₂.mp hyB
    obtain ⟨i, hpti⟩ := mem_gridUnion_iff.mp hpt; rcases mem_matrixGrid_iff.mp hpti with ⟨q, rfl⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
    let delta := (WithLp.toLp 2 ((M i).1.mulVec fun j ↦ (q j : ℝ)) + g i) -
      (x + t • (b : EuclideanSpace ℝ (Fin n)))
    have hinner_delta : ⟪v i, delta⟫ = ⟪v i, g i - x⟫ + ((∑ j : Fin n, m i j * q j : ℤ) : ℝ) := by
      have hdecomp : delta = WithLp.toLp 2 ((M i).1.mulVec fun j ↦ (q j : ℝ)) + (g i - x) -
          t • (b : EuclideanSpace ℝ (Fin n)) := by dsimp [delta]; abel
      rw [hdecomp, inner_sub_right, inner_add_right, inner_smul_right, hinner i b.1, hm_sum i,
        mul_zero, sub_zero, add_comm,
        hinner i (WithLp.toLp 2 ((M i).1.mulVec fun j ↦ (q j : ℝ))), inv_mulVec_toLp_mulVec]
      push_cast; rfl
    have hlt : |⟪v i, delta⟫| < d i := calc
      |⟪v i, delta⟫| ≤ ‖v i‖ * ‖delta‖ := abs_real_inner_le_norm (v i) delta
      _ ≤ (‖v i‖ + 1) * ‖delta‖ := by gcongr; linarith
      _ < (‖v i‖ + 1) * ε := mul_lt_mul_of_pos_left hball (by positivity)
      _ ≤ (‖v i‖ + 1) * (d i / (‖v i‖ + 1)) := mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun j ↦ d j / (‖v j‖ + 1)) (Finset.mem_univ i)) (by positivity)
      _ = d i := mul_div_cancel₀ (d i) (by positivity)
    exact not_lt_of_ge (by rw [hinner_delta]; exact hd_le i (∑ j, m i j * q j)) hlt

/-- Three-way characterization of directional visibility for a finite union of grids along a
fixed unit direction `b`:
1. `gridUnion M g` has directional visibility from every point `x` at every radius `ε > 0`;
2. some individual grid `M i · ℤ^n + g i` has directional visibility from every `x` at every
   `ε > 0`;
3. some vector `(M i)⁻¹ b` has `ℚ`-linearly independent components. -/
theorem tfae_hasDirectionalVisibility_gridUnion
    (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    List.TFAE [
      ∀ ε > 0, ∀ x, HasDirectionalVisibility (gridUnion M g) ε x b,
      ∃ i : Fin k, ∀ ε > 0, ∀ x, HasDirectionalVisibility (matrixGrid (M i).1 (g i)) ε x b,
      ∃ i : Fin k, LinearIndependent ℚ ((M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)))
    ] := by
  tfae_have 3 → 2 := fun ⟨i, hi⟩ ↦
    ⟨i, hasDirectionalVisibility_matrixGrid_of_linearIndependent (M i) (g i) b hi⟩
  tfae_have 2 → 1 := fun ⟨i, hi⟩ ε hε x ↦ (hi ε hε x).mono (matrixGrid_subset_gridUnion M g i)
  tfae_have 1 → 3 := exists_linearIndependent_of_hasDirectionalVisibility_gridUnion M g b
  tfae_finish

end LemmaDFP1

/-! ### Section 4: Necessary and Sufficient Condition for a Dense Forest of Grids -/

section GridsTheorem

variable {n k : ℕ}

/-- Local boundedness (openness) of directional visibility: if `HasDirectionalVisibility S ε a₀ b₀`
holds, then `directionalVisibility S ε` is uniformly bounded on an open neighborhood of `(a₀, b₀)`
in `ℝ^n × S^{n-1}`. -/
theorem exists_open_nhds_directionalVisibility_le
    (S : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (a₀ : EuclideanSpace ℝ (Fin n)) (b₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h : HasDirectionalVisibility S ε a₀ b₀) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (l : ℝ), IsOpen U ∧ (a₀, b₀) ∈ U ∧ 0 < l ∧
      ∀ p ∈ U, directionalVisibility S ε p.1 p.2 ≤ ENNReal.ofReal l := by
  obtain ⟨l, hl, _, hxL, hxB⟩ := h
  rcases mem_lineSegment_iff.mp hxL with ⟨t, hlo, hhi, rfl⟩
  obtain ⟨s, hs, hdist⟩ := Set.mem_iUnion₂.mp hxB
  let f : EuclideanSpace ℝ (Fin n) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun p ↦ dist (p.1 + t • (p.2 : EuclideanSpace ℝ (Fin n))) s
  refine ⟨f ⁻¹' Set.Iio ε, l, isOpen_Iio.preimage (by fun_prop), hdist, hl, fun p hp ↦
    directionalVisibility_le_of_nonempty hl
      ⟨_, mem_lineSegment_iff.mpr ⟨t, hlo, hhi, rfl⟩, Set.mem_iUnion₂.mpr ⟨s, hs, hp⟩⟩⟩

private lemma exists_closedBall_directionalVisibility_eq
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (∑ j : Fin n, ∑ l : Fin n, |M.1 j l|),
      ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        directionalVisibility (matrixGrid M.1 g) ε x b =
          directionalVisibility (matrixGrid M.1 g) ε y b := by
  let u : Fin n → ℝ := M⁻¹.1.mulVec x
  let q : Fin n → ℤ := fun j ↦ ⌊u j⌋
  let r : Fin n → ℝ := fun j ↦ u j - (q j : ℝ)
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.1.mulVec fun j ↦ (q j : ℝ))
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.1.mulVec r)
  have hr_abs : ∀ j : Fin n, |r j| ≤ 1 := fun j ↦ by
    have h1 : 0 ≤ u j - (⌊u j⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (u j))
    have h2 : u j - (⌊u j⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one (u j)]
    change |u j - (⌊u j⌋ : ℝ)| ≤ 1; rwa [abs_of_nonneg h1]
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (∑ j : Fin n, ∑ l : Fin n, |M.1 j l|) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [mul_one] using norm_toLp_mulVec_le M.1 r hr_abs
  have hx_eq : x = y + c := by
    have hrc : M.1.mulVec r + M.1.mulVec (fun j ↦ (q j : ℝ)) = M.1.mulVec u := by
      rw [← Matrix.mulVec_add]; congr 1; ext j; simp [r]
    rw [← toLp_mulVec_inv_mulVec M x]; ext j; exact (congr_fun hrc j).symm
  have hshift : ∀ p : Fin n → ℤ,
      WithLp.toLp 2 (M.1.mulVec fun i ↦ (p i : ℝ)) + g + c =
        WithLp.toLp 2 (M.1.mulVec fun i ↦ ((p + q) i : ℝ)) + g := fun p ↦ by
    ext j
    have hadd := congr_fun (Matrix.mulVec_add M.1 (fun i ↦ (p i : ℝ)) (fun i ↦ (q i : ℝ))) j
    simp only [Pi.add_apply] at hadd
    change (M.1.mulVec fun i ↦ (p i : ℝ)) j + g j + (M.1.mulVec fun i ↦ (q i : ℝ)) j =
      (M.1.mulVec fun i ↦ ((p + q) i : ℝ)) j + g j
    rw [show (fun i ↦ ((p + q) i : ℝ)) = (fun i ↦ (p i : ℝ)) + (fun i ↦ (q i : ℝ)) from
      funext fun i ↦ by simp, hadd]; ring
  have hgrid_inv : (fun z ↦ z + c) '' matrixGrid M.1 g = matrixGrid M.1 g := by
    ext z; constructor
    · rintro ⟨_, hw, rfl⟩
      rcases mem_matrixGrid_iff.mp hw with ⟨p, rfl⟩
      exact mem_matrixGrid_iff.mpr ⟨p + q, hshift p⟩
    · intro hz
      rcases mem_matrixGrid_iff.mp hz with ⟨p, rfl⟩
      exact ⟨_, mem_matrixGrid_iff.mpr ⟨p - q, rfl⟩,
        by dsimp only; rw [hshift (p - q), sub_add_cancel]⟩
  exact ⟨y, hy_mem, fun b ↦ by
    rw [hx_eq, ← directionalVisibility_translate (matrixGrid M.1 g) c ε y b, hgrid_inv]⟩

private lemma isDenseForest_gridUnion_of_forall_linearIndependent
    (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hA : ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ i : Fin k, LinearIndependent ℚ ((M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n))))
    (g : Fin k → EuclideanSpace ℝ (Fin n)) : IsDenseForest (gridUnion M g) := by
  rw [isDenseForest_iff_directionalVisibility_bdd]; intro ε hε
  set ρ : ℝ := ∑ i : Fin k, ∑ j : Fin n, ∑ l : Fin n, |(M i).1 j l|
  have hρ_ge : ∀ i : Fin k, ∑ j : Fin n, ∑ l : Fin n, |(M i).1 j l| ≤ ρ := fun i ↦
    Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n, ∑ l : Fin n, |(M i).1 j l|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let Ω := (Fin k → K) × S
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ρ)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let ξ : Ω → ℝ≥0∞ :=
    fun p ↦ ⨅ i : Fin k, directionalVisibility (matrixGrid (M i).1 (g i)) ε (p.1 i).1 p.2
  have hloc : ∀ p : Ω, ∃ U : Set Ω, ∃ l : ℝ,
      IsOpen U ∧ p ∈ U ∧ 0 < l ∧ ∀ q ∈ U, ξ q ≤ ENNReal.ofReal l := fun p ↦ by
    obtain ⟨i, hi⟩ := hA p.2
    obtain ⟨V, l, hVopen, hpV, hlpos, hVle⟩ := exists_open_nhds_directionalVisibility_le
      (matrixGrid (M i).1 (g i)) ε (p.1 i).1 p.2
      (hasDirectionalVisibility_matrixGrid_of_linearIndependent (M i) (g i) p.2 hi ε hε (p.1 i).1)
    let proj : Ω → EuclideanSpace ℝ (Fin n) × S := fun q ↦ ((q.1 i).1, q.2)
    have hproj_cont : Continuous proj :=
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).prodMk continuous_snd
    exact ⟨proj ⁻¹' V, l, hVopen.preimage hproj_cont, hpV, hlpos,
      fun q hq ↦ le_trans (iInf_le _ i) (hVle (proj q) hq)⟩
  choose U l hUopen hpU hlpos hUle using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen fun p _ ↦
    Set.mem_iUnion.mpr ⟨p, hpU p⟩
  set B : ℝ := 1 + ∑ p ∈ s, l p
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ p ∈ s, l p := Finset.sum_nonneg fun p _ ↦ (hlpos p).le; linarith
  refine ⟨B, hB_pos, fun x b ↦ ?_⟩
  have hchoice : ∀ i : Fin k, ∃ y : K,
      directionalVisibility (matrixGrid (M i).1 (g i)) ε x b =
        directionalVisibility (matrixGrid (M i).1 (g i)) ε y.1 b := fun i ↦ by
    obtain ⟨y, hy, heq⟩ := exists_closedBall_directionalVisibility_eq (M i) (g i) ε x
    exact ⟨⟨y, Metric.closedBall_subset_closedBall (hρ_ge i) hy⟩, heq b⟩
  choose y hy_eq using hchoice
  obtain ⟨q, hqs, hpUq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ ((y, b) : Ω)))
  have hlq_le : l q ≤ B := by
    have := Finset.single_le_sum (fun r _ ↦ (hlpos r).le) hqs; linarith
  calc directionalVisibility (gridUnion M g) ε x b
      = ⨅ i : Fin k, directionalVisibility (matrixGrid (M i).1 (g i)) ε x b :=
        directionalVisibility_iUnion (fun i ↦ matrixGrid (M i).1 (g i)) ε x b
    _ = ξ (y, b) := by simp only [ξ, hy_eq]
    _ ≤ ENNReal.ofReal (l q) := hUle q (y, b) hpUq
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hlq_le

/-- Four-way characterization of when a finite union of `k ≥ 1` grids in `ℝ^n` is a dense forest
for all translations (and all double-coset equivalent tuples), incorporating the repaired nonzero
hypothesis `v i ≠ 0` in item (3). -/
theorem tfae_isDenseForest_gridUnion (hk : 1 ≤ k)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ) :
    List.TFAE [
      ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∃ i : Fin k, LinearIndependent ℚ ((M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n))),
      ∀ g : Fin k → EuclideanSpace ℝ (Fin n), IsDenseForest (gridUnion M g),
      ¬ ∃ v : Fin k → EuclideanSpace ℝ (Fin n),
        (∀ i, v i ≠ 0) ∧
        (∀ i, ¬ LinearIndependent ℚ (v i : Fin n → ℝ)) ∧
        ∀ i j, (M i).1.mulVec (v i) = (M j).1.mulVec (v j),
      ∀ (g : Fin k → EuclideanSpace ℝ (Fin n))
        (M' : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ),
        gridSpaceMk M' = gridSpaceMk M → IsDenseForest (gridUnion M' g)
    ] := by
  tfae_have 1 → 4 := fun hA g M' hMk ↦
    isDenseForest_gridUnion_of_forall_linearIndependent M' (fun b ↦
      let ⟨i, hi⟩ := hA b
      ⟨i, (linearIndependent_inv_mulVec_iff_of_gridCosetRel
        ((equivalence_gridCosetRel n).symm ((gridSpaceMk_eq_iff.mp hMk) i)) _).mp hi⟩) g
  tfae_have 4 → 2 := fun h4 g ↦ h4 g M rfl
  tfae_have 2 → 1 := by
    intro hB b
    have hvis : ∀ ε > 0, ∀ x, HasDirectionalVisibility (gridUnion M 0) ε x b := fun ε hε x ↦ by
      obtain ⟨V, hV⟩ := hB 0; exact ⟨V ε / 2, half_pos (hV ε hε).1, (hV ε hε).2 x b⟩
    exact ((tfae_hasDirectionalVisibility_gridUnion M 0 b).out 1 3).mp hvis
  tfae_have 1 ↔ 3 := by
    refine ⟨fun hA ⟨v, hv_ne, hv_dep, hv_eq⟩ ↦ ?_, fun h3 b ↦ by_contra fun hno ↦ ?_⟩
    · let i₀ : Fin k := ⟨0, hk⟩
      let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((M i₀).1.mulVec (v i₀))
      have hu_ne : u ≠ 0 := fun hu0 ↦ hv_ne i₀ (by
        have hmul : (M i₀)⁻¹.1.mulVec u = 0 := by
          change (M i₀)⁻¹.1.mulVec (WithLp.ofLp u) = 0; rw [hu0]; simp
        ext j; have := congr_fun hmul j; dsimp [u] at this; rwa [inv_mulVec_toLp_mulVec] at this)
      have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
      let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_ne]⟩
      obtain ⟨i, hi⟩ := hA b
      have hbi : (M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)) =
          fun j ↦ ‖u‖⁻¹ * (v i : Fin n → ℝ) j := by
        have hbval : WithLp.ofLp (b : EuclideanSpace ℝ (Fin n)) =
            ‖u‖⁻¹ • (M i).1.mulVec (v i) := by
          change ‖u‖⁻¹ • WithLp.ofLp u = _; dsimp [u]; rw [hv_eq i i₀]
        change (M i)⁻¹.1.mulVec (WithLp.ofLp (b : EuclideanSpace ℝ (Fin n))) = _
        rw [hbval, Matrix.mulVec_smul, inv_mulVec_toLp_mulVec (M i) (v i)]; rfl
      rw [hbi, linearIndependent_smul_iff (inv_ne_zero hnorm_ne)] at hi; exact hv_dep i hi
    · push Not at hno; apply h3
      let v : Fin k → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ WithLp.toLp 2 ((M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)))
      refine ⟨v, ?_, fun i ↦ hno i, fun i j ↦ ?_⟩
      · intro i hv0
        have hb_eq : (b : EuclideanSpace ℝ (Fin n)) = 0 := by
          have := toLp_mulVec_inv_mulVec (M i) (b : EuclideanSpace ℝ (Fin n))
          have hv0' : (M i)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)) = 0 :=
            funext fun l ↦ congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z l) hv0
          rw [hv0', Matrix.mulVec_zero] at this; exact this.symm
        have h1 : ‖(b : EuclideanSpace ℝ (Fin n))‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using b.2
        rw [hb_eq, norm_zero] at h1; norm_num at h1
      · have hM : ∀ r : Fin k, (M r).1.mulVec (v r) = (b : EuclideanSpace ℝ (Fin n)) := fun r ↦
          funext fun l ↦ congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z l)
            (toLp_mulVec_inv_mulVec (M r) (b : EuclideanSpace ℝ (Fin n)))
        rw [hM i, hM j]
  tfae_finish

/-- Exact repaired statement of the grids theorem for `2 ≤ k`: a tuple of `k` invertible `n × n`
matrices generates a dense forest for all translations and all double-coset equivalent tuples iff
no common image `M_1 v_1 = ... = M_k v_k` arises from nonzero rationally dependent vectors `v_i`. -/
theorem isDenseForest_gridUnion_iff (hk : 2 ≤ k)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (¬ ∃ v : Fin k → EuclideanSpace ℝ (Fin n),
        (∀ i, v i ≠ 0) ∧
        (∀ i, ¬ LinearIndependent ℚ (v i : Fin n → ℝ)) ∧
        ∀ i j, (M i).1.mulVec (v i) = (M j).1.mulVec (v j)) ↔
      ∀ (g : Fin k → EuclideanSpace ℝ (Fin n))
        (M' : Fin k → Matrix.GeneralLinearGroup (Fin n) ℝ),
        gridSpaceMk M' = gridSpaceMk M → IsDenseForest (gridUnion M' g) :=
  (tfae_isDenseForest_gridUnion (by omega) M).out 3 4

/-- A single invertible-matrix grid in `ℝ^n` (`2 ≤ n`) is never a dense forest. -/
theorem not_isDenseForest_matrixGrid (hn : 2 ≤ n)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    ¬ IsDenseForest (matrixGrid M.1 g) := by
  intro hdf
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M.1.mulVec e₀)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hmul : M⁻¹.1.mulVec u = 0 := by change M⁻¹.1.mulVec (WithLp.ofLp u) = 0; rw [hu0]; simp
    have h0 := congr_fun hmul ⟨0, by omega⟩
    dsimp [u] at h0; rw [inv_mulVec_toLp_mulVec] at h0; simp [e₀] at h0
  have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  let b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖u‖⁻¹ • u, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_ne]⟩
  obtain ⟨_, hli⟩ :=
    ((tfae_hasDirectionalVisibility_gridUnion (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ g) b).out 1 3).mp
      fun ε hε x ↦ by
        obtain ⟨V, hV⟩ := hdf
        rw [show gridUnion (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ g) = matrixGrid M.1 g from by
          ext z; simp [mem_gridUnion_iff]]
        exact ⟨V ε / 2, half_pos (hV ε hε).1, (hV ε hε).2 x b⟩
  have hcoord1 : (M⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n))) ⟨1, hn⟩ = 0 := by
    change (M⁻¹.1.mulVec (‖u‖⁻¹ • M.1.mulVec e₀)) ⟨1, hn⟩ = 0
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mulVec_toLp_mulVec M e₀]; simp [e₀]
  exact hli.ne_zero (⟨1, hn⟩ : Fin n) hcoord1

/-! ### Erratum 1 Counterexample -/

private lemma exists_rat_smul_of_not_linearIndependent_fin_two {v : EuclideanSpace ℝ (Fin 2)}
    (hv_ne : v ≠ 0) (hv_dep : ¬ LinearIndependent ℚ (v : Fin 2 → ℝ)) :
    ∃ (lam : ℝ) (u₀ u₁ : ℚ),
      lam ≠ 0 ∧ (u₀ ≠ 0 ∨ u₁ ≠ 0) ∧ v 0 = lam * (u₀ : ℝ) ∧ v 1 = lam * (u₁ : ℝ) := by
  rw [Fintype.linearIndependent_iff] at hv_dep; push Not at hv_dep
  obtain ⟨p, hp_sum, jp, hjp⟩ := hv_dep
  have hp_eq : (p 0 : ℝ) * v 0 + (p 1 : ℝ) * v 1 = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hp_sum
  by_cases hp0 : p 0 ≠ 0
  · have hp0r : (p 0 : ℝ) ≠ 0 := by exact_mod_cast hp0
    refine ⟨v 1 / (p 0 : ℝ), -p 1, p 0, fun h0 ↦ ?_, Or.inr hp0, ?_, ?_⟩
    · have hv1 : v 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right hp0r
      rw [hv1, mul_zero, add_zero] at hp_eq
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hp_eq).resolve_left hp0r
      exact hv_ne (by ext j; fin_cases j <;> assumption)
    · push_cast; rw [div_mul_eq_mul_div, eq_div_iff hp0r]; linarith
    · exact (div_mul_cancel₀ _ hp0r).symm
  · push Not at hp0
    have hp1 : p 1 ≠ 0 := by fin_cases jp <;> [exact absurd hp0 hjp; exact hjp]
    have hp1r : (p 1 : ℝ) ≠ 0 := by exact_mod_cast hp1
    rw [hp0, Rat.cast_zero, zero_mul, zero_add] at hp_eq
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hp_eq).resolve_left hp1r
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext j; fin_cases j <;> assumption)
    refine ⟨-v 0 / (p 1 : ℝ), -p 1, p 0, div_ne_zero (neg_ne_zero.mpr hv0) hp1r,
      Or.inl (neg_ne_zero.mpr hp1), by push_cast; field_simp [hp1r], by simp [hp0, hv1]⟩

/-- The real numbers `1`, `√2`, `√3` are linearly independent over `ℚ`. -/
theorem linearIndependent_one_sqrt_two_sqrt_three :
    LinearIndependent ℚ ![1, Real.sqrt 2, Real.sqrt 3] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 + (c 2 : ℝ) * Real.sqrt 3 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using hc
  have hc2 : c 2 = 0 := by
    by_contra h2
    have hsq : ((c 0 ^ 2 + 2 * c 1 ^ 2 - 3 * c 2 ^ 2 : ℚ) : ℝ) +
        ((2 * c 0 * c 1 : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
      have h1 : (c 2 : ℝ) * Real.sqrt 3 = -((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2) := by linarith
      have h2sq := congr_arg (fun t : ℝ ↦ t ^ 2) h1
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      push_cast; nlinarith
    have h01 : 2 * c 0 * c 1 = 0 :=
      (irrational_sqrt_two.ratCast_add_ratCast_mul_eq_zero_iff.mp hsq).2
    have hc01 : c 0 = 0 ∨ c 1 = 0 :=
      (mul_eq_zero.mp h01).imp_left fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num)
    rcases hc01 with hc0 | hc1
    · rw [hc0, Rat.cast_zero, zero_add] at hsum
      have hmul : ((2 * c 1 : ℚ) : ℝ) + (c 2 : ℝ) * Real.sqrt 6 = 0 := by
        have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        push_cast
        calc (2 : ℝ) * c 1 + c 2 * Real.sqrt 6
            = c 1 * (Real.sqrt 2 * Real.sqrt 2) + c 2 * (Real.sqrt 2 * Real.sqrt 3) := by
              rw [hsq2, h23]; ring
          _ = Real.sqrt 2 * (c 1 * Real.sqrt 2 + c 2 * Real.sqrt 3) := by ring
          _ = 0 := by rw [hsum, mul_zero]
      exact h2 (Real.irrational_sqrt_six.ratCast_add_ratCast_mul_eq_zero_iff.mp hmul).2
    · rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
      exact h2 (Real.irrational_sqrt_three.ratCast_add_ratCast_mul_eq_zero_iff.mp hsum).2
  rw [hc2, Rat.cast_zero, zero_mul, add_zero] at hsum
  obtain ⟨hc0, hc1⟩ := irrational_sqrt_two.ratCast_add_ratCast_mul_eq_zero_iff.mp hsum
  intro i; fin_cases i <;> assumption

/-- Counterexample showing that omitting the nonzero requirement `v i ≠ 0` breaks the
characterization of dense-forest grid unions: on `ℝ^2` with `k = 2`, the pair `M 0 = 1`,
`M 1 = [[1, √2], [√3, 2]]` generates a dense forest for all translations and all double-coset
equivalent pairs, yet admits rationally dependent vectors `v 0 = v 1 = 0` satisfying
`M 0 v 0 = M 1 v 1`. -/
theorem gridsTheorem_literal_item1_counterexample :
    ∃ M : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) ℝ,
      (∀ (g : Fin 2 → EuclideanSpace ℝ (Fin 2))
        (M' : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) ℝ),
        gridSpaceMk M' = gridSpaceMk M → IsDenseForest (gridUnion M' g)) ∧
      ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
        (∀ i, ¬ LinearIndependent ℚ (v i : Fin 2 → ℝ)) ∧
        ∀ i j, (M i).1.mulVec (v i) = (M j).1.mulVec (v j) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => Real.sqrt 2 | 1, 0 => Real.sqrt 3 | 1, 1 => 2
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [A, Matrix.of_apply]; intro heq
    have hsq : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 4 := by
      rw [show Real.sqrt 2 * Real.sqrt 3 = 2 by linarith]; norm_num
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
  let M : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    fun i ↦ match i with | 0 => 1 | 1 => Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
  refine ⟨M, ?_, fun _ ↦ 0, fun _ hli ↦ hli.ne_zero (0 : Fin 2) rfl, fun _ _ ↦ by simp⟩
  refine ((tfae_isDenseForest_gridUnion (by omega) M).out 3 4).mp ?_
  rintro ⟨v, hv_ne, hv_dep, hv_eq⟩
  obtain ⟨lam, u₀, u₁, hlam_ne, hu_ne, hv10, hv11⟩ :=
    exists_rat_smul_of_not_linearIndependent_fin_two (hv_ne 1) (hv_dep 1)
  have hv01 : (v 0 : Fin 2 → ℝ) = A.mulVec (v 1) := by simpa [M] using hv_eq 0 1
  have hv0_0 : v 0 0 = lam * ((u₀ : ℝ) + Real.sqrt 2 * (u₁ : ℝ)) := by
    have h := congr_fun hv01 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h
    rw [hv10, hv11] at h; linarith
  have hv0_1 : v 0 1 = lam * (Real.sqrt 3 * (u₀ : ℝ) + 2 * (u₁ : ℝ)) := by
    have h := congr_fun hv01 1
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h
    rw [hv10, hv11] at h; linarith
  have hdep0 := hv_dep 0; rw [Fintype.linearIndependent_iff] at hdep0; push Not at hdep0
  obtain ⟨a, ha_sum, ja, hja⟩ := hdep0
  have ha_eq : (a 0 : ℝ) * (v 0 0) + (a 1 : ℝ) * (v 0 1) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using ha_sum
  rw [hv0_0, hv0_1] at ha_eq
  have hcomb : ((a 0 * u₀ + 2 * a 1 * u₁ : ℚ) : ℝ) * 1 + ((a 0 * u₁ : ℚ) : ℝ) * Real.sqrt 2 +
      ((a 1 * u₀ : ℚ) : ℝ) * Real.sqrt 3 = 0 :=
    (mul_eq_zero.mp (by push_cast; linarith :
      lam * (((a 0 * u₀ + 2 * a 1 * u₁ : ℚ) : ℝ) * 1 + ((a 0 * u₁ : ℚ) : ℝ) * Real.sqrt 2 +
        ((a 1 * u₀ : ℚ) : ℝ) * Real.sqrt 3) = 0)).resolve_left hlam_ne
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_one_sqrt_two_sqrt_three
    ![a 0 * u₀ + 2 * a 1 * u₁, a 0 * u₁, a 1 * u₀]
    (by simpa [Fin.sum_univ_three, Rat.smul_def] using hcomb)
  have h0 : a 0 * u₀ + 2 * a 1 * u₁ = 0 := hli 0
  have h1 : a 0 * u₁ = 0 := hli 1
  have h2 : a 1 * u₀ = 0 := hli 2
  rcases hu_ne with hu0 | hu1
  · have ha1 : a 1 = 0 := (mul_eq_zero.mp h2).resolve_right hu0
    rw [ha1, mul_zero, zero_mul, add_zero] at h0
    have ha0 : a 0 = 0 := (mul_eq_zero.mp h0).resolve_right hu0
    fin_cases ja <;> exact hja ‹_›
  · have ha0 : a 0 = 0 := (mul_eq_zero.mp h1).resolve_right hu1
    rw [ha0, zero_mul, zero_add] at h0
    have ha1 : a 1 = 0 := by have := (mul_eq_zero.mp h0).resolve_right hu1; linarith
    fin_cases ja <;> exact hja ‹_›

end GridsTheorem

/-! ### Section 5: The Adiceam–Solomon–Weiss Honeycomb Lattice Problem -/

section HoneycombProblem

/-- The basis matrix `[[1, 1/2], [0, √3/2]] ∈ GL_2(ℝ)` of the Honeycomb lattice. -/
noncomputable def honeycombMatrix : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 1 / 2 | 1, 0 => 0 | 1, 1 => Real.sqrt 3 / 2)
    (by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, one_mul, mul_zero, sub_zero]
      exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num))

@[simp] theorem honeycombMatrix_apply_00 : honeycombMatrix.1 0 0 = 1 := rfl
@[simp] theorem honeycombMatrix_apply_01 : honeycombMatrix.1 0 1 = 1 / 2 := rfl
@[simp] theorem honeycombMatrix_apply_10 : honeycombMatrix.1 1 0 = 0 := rfl
@[simp] theorem honeycombMatrix_apply_11 : honeycombMatrix.1 1 1 = Real.sqrt 3 / 2 := rfl

/-- The Honeycomb lattice `span_ℤ {(1, 0), (1/2, √3/2)} ⊂ ℝ^2`. -/
noncomputable def honeycombLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  matrixGrid honeycombMatrix.1 0

theorem honeycombLattice_def : honeycombLattice = matrixGrid honeycombMatrix.1 0 := rfl

@[grind =]
theorem mem_honeycombLattice_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ honeycombLattice ↔
      ∃ q : Fin 2 → ℤ, x = WithLp.toLp 2 (honeycombMatrix.1.mulVec fun i ↦ (q i : ℝ)) := by
  simp [honeycombLattice]

/-- Counterclockwise rotation by `π / 4` in `SO(2)`. -/
noncomputable def rotPiDivFour : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 / Real.sqrt 2 | 0, 1 => -(1 / Real.sqrt 2)
      | 1, 0 => 1 / Real.sqrt 2 | 1, 1 => 1 / Real.sqrt 2,
    by
      rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
      refine ⟨rfl, by simp, ?_⟩
      simp only [Matrix.of_apply, neg_sq, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num⟩

theorem rotPiDivFour_def : rotPiDivFour.1 = Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 / Real.sqrt 2 | 0, 1 => -(1 / Real.sqrt 2)
    | 1, 0 => 1 / Real.sqrt 2 | 1, 1 => 1 / Real.sqrt 2 := rfl

private lemma rotated_translated_honeycomb_eq (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (R.1.mulVec x) + g) '' honeycombLattice =
      matrixGrid (R.1 * honeycombMatrix.1) g := by
  ext y; constructor
  · rintro ⟨_, hx, rfl⟩
    rcases mem_honeycombLattice_iff.mp hx with ⟨q, rfl⟩
    refine mem_matrixGrid_iff.mpr ⟨q, ?_⟩; ext j
    change (R.1.mulVec (honeycombMatrix.1.mulVec fun i ↦ (q i : ℝ))) j + g j =
      ((R.1 * honeycombMatrix.1).mulVec fun i ↦ (q i : ℝ)) j + g j
    rw [Matrix.mulVec_mulVec]
  · intro hy
    rcases mem_matrixGrid_iff.mp hy with ⟨q, rfl⟩
    refine ⟨_, mem_honeycombLattice_iff.mpr ⟨q, rfl⟩, ?_⟩; ext j
    change (R.1.mulVec (honeycombMatrix.1.mulVec fun i ↦ (q i : ℝ))) j + g j =
      ((R.1 * honeycombMatrix.1).mulVec fun i ↦ (q i : ℝ)) j + g j
    rw [Matrix.mulVec_mulVec]

/-- A single (`k = 1`) rotated and translated copy of the Honeycomb lattice is never a dense
forest. -/
theorem not_isDenseForest_single_honeycomb (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsDenseForest ((fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (R.1.mulVec x) + g) ''
      honeycombLattice) := by
  rw [rotated_translated_honeycomb_eq]
  have hdet : (R.1 * honeycombMatrix.1).det ≠ 0 := by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, one_mul]
    exact honeycombMatrix.det_ne_zero
  exact not_isDenseForest_matrixGrid le_rfl
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (R.1 * honeycombMatrix.1) hdet) g

/-- Two (`k = 2`) rotated copies of the Honeycomb lattice (namely the identity and a `π / 4`
rotation) form a dense forest for every pair of translations. -/
theorem exists_two_rotations_honeycomb_isDenseForest :
    ∃ R : Fin 2 → Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ∀ g : Fin 2 → EuclideanSpace ℝ (Fin 2),
        IsDenseForest (⋃ i : Fin 2,
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ((R i).1.mulVec x) + g i) ''
            honeycombLattice) := by
  let R : Fin 2 → Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    fun i ↦ match i with | 0 => 1 | 1 => rotPiDivFour
  have hdetRH : (rotPiDivFour.1 * honeycombMatrix.1).det ≠ 0 := by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp rotPiDivFour.2).2, one_mul]
    exact honeycombMatrix.det_ne_zero
  let M : Fin 2 → Matrix.GeneralLinearGroup (Fin 2) ℝ := fun i ↦
    match i with
    | 0 => honeycombMatrix
    | 1 => Matrix.GeneralLinearGroup.mkOfDetNeZero (rotPiDivFour.1 * honeycombMatrix.1) hdetRH
  refine ⟨R, fun g ↦ ?_⟩
  have heq : (⋃ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ((R i).1.mulVec x) + g i) '' honeycombLattice) = gridUnion M g := by
    rw [gridUnion_def]; congr 1; funext i
    rw [rotated_translated_honeycomb_eq]; fin_cases i <;> simp [R, M]
  rw [heq]
  have hcond : ∀ g' : Fin 2 → EuclideanSpace ℝ (Fin 2), IsDenseForest (gridUnion M g') := by
    refine ((tfae_isDenseForest_gridUnion (by omega) M).out 3 2).mp ?_
    rintro ⟨v, hv_ne, hv_dep, hv_eq⟩
    obtain ⟨lam, u₀, u₁, hlam_ne, hu_ne, hv10, hv11⟩ :=
      exists_rat_smul_of_not_linearIndependent_fin_two (hv_ne 1) (hv_dep 1)
    have hHv : honeycombMatrix.1.mulVec (v 0) =
        (rotPiDivFour.1 * honeycombMatrix.1).mulVec (v 1) := by simpa [M] using hv_eq 0 1
    have hdep0 := hv_dep 0; rw [Fintype.linearIndependent_iff] at hdep0; push Not at hdep0
    obtain ⟨a, ha_sum, ja, hja⟩ := hdep0
    have ha_eq : (a 0 : ℝ) * (v 0 0) + (a 1 : ℝ) * (v 0 1) = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using ha_sum
    have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hcoord0 := congr_fun hHv 0; have hcoord1 := congr_fun hHv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, rotPiDivFour_def,
      Matrix.of_apply, honeycombMatrix_apply_00, honeycombMatrix_apply_01,
      honeycombMatrix_apply_10, honeycombMatrix_apply_11] at hcoord0 hcoord1
    have hv01_eq : Real.sqrt 3 * Real.sqrt 2 * v 0 1 =
        lam * (2 * (u₀ : ℝ) + (u₁ : ℝ) + Real.sqrt 3 * (u₁ : ℝ)) := by
      rw [hv10, hv11] at hcoord1
      have hmul := congr_arg (fun t : ℝ ↦ 2 * Real.sqrt 2 * t) hcoord1
      field_simp [hs2_ne] at hmul; nlinarith
    have hv00_eq : Real.sqrt 3 * Real.sqrt 2 * v 0 0 =
        lam * (Real.sqrt 3 * (u₀ : ℝ) - (u₀ : ℝ) - 2 * (u₁ : ℝ)) := by
      rw [hv10, hv11] at hcoord0
      have hmul := congr_arg (fun t : ℝ ↦ 2 * Real.sqrt 2 * t) hcoord0
      field_simp [hs2_ne] at hmul
      have hmul3 := congr_arg (fun t : ℝ ↦ Real.sqrt 3 * t) hmul
      ring_nf at hmul3
      rw [show Real.sqrt 3 ^ 2 = 3 from Real.sq_sqrt (by norm_num)] at hmul3
      linarith
    have hrel : ((-a 0 * u₀ - 2 * a 0 * u₁ + 2 * a 1 * u₀ + a 1 * u₁ : ℚ) : ℝ) +
        ((a 0 * u₀ + a 1 * u₁ : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
      have h1 : (a 0 : ℝ) * (Real.sqrt 3 * Real.sqrt 2 * v 0 0) +
          (a 1 : ℝ) * (Real.sqrt 3 * Real.sqrt 2 * v 0 1) = 0 := calc
        _ = Real.sqrt 3 * Real.sqrt 2 * ((a 0 : ℝ) * v 0 0 + (a 1 : ℝ) * v 0 1) := by ring
        _ = 0 := by rw [ha_eq, mul_zero]
      rw [hv00_eq, hv01_eq] at h1
      exact (mul_eq_zero.mp (by push_cast; linarith :
        lam * (((-a 0 * u₀ - 2 * a 0 * u₁ + 2 * a 1 * u₀ + a 1 * u₁ : ℚ) : ℝ) +
          ((a 0 * u₀ + a 1 * u₁ : ℚ) : ℝ) * Real.sqrt 3) = 0)).resolve_left hlam_ne
    obtain ⟨hcoeff_one, hcoeff_sqrt3⟩ :=
      Real.irrational_sqrt_three.ratCast_add_ratCast_mul_eq_zero_iff.mp hrel
    have hdet_pos : 0 < u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2 := by
      rcases hu_ne with h0 | h1
      · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (u₀ + 2 * u₁)]
      · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (2 * u₀ + u₁)]
    have hpos : (2 : ℚ) * (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2) ≠ 0 := by linarith
    have ha0 : a 0 = 0 := (mul_eq_zero.mp (by
      have h1 : 2 * (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2) * a 0 = (2 * u₀ + u₁) * (a 0 * u₀ + a 1 * u₁) -
          u₁ * (-a 0 * u₀ - 2 * a 0 * u₁ + 2 * a 1 * u₀ + a 1 * u₁) := by ring
      rw [hcoeff_sqrt3, hcoeff_one, mul_zero, mul_zero, sub_zero] at h1
      exact h1)).resolve_left hpos
    have ha1 : a 1 = 0 := (mul_eq_zero.mp (by
      have h1 : 2 * (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2) * a 1 = (u₀ + 2 * u₁) * (a 0 * u₀ + a 1 * u₁) +
          u₀ * (-a 0 * u₀ - 2 * a 0 * u₁ + 2 * a 1 * u₀ + a 1 * u₁) := by ring
      rw [hcoeff_sqrt3, hcoeff_one, mul_zero, mul_zero, add_zero] at h1
      exact h1)).resolve_left hpos
    fin_cases ja <;> exact hja ‹_›
  exact hcond g

end HoneycombProblem

end Papers.arxiv_2303_14719
