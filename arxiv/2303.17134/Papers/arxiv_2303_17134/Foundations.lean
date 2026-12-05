module

public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
public import PaperLib.MeasureTheory.Geometric.VitaliPacking

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Foundations for Measure-Theoretic Laws of Rectangular Limsup Sets

This module formalizes the foundational definitions, product-measure geometry, and auxiliary
lemmas from Sections 1, 2, and 3 of Dmitry Kleinbock and Baowei Wang,
*Measure theoretic laws for limsup sets defined by rectangles* (`arXiv:2303.17134`).

## Main declarations

- Metric helpers: `Papers.arxiv_2303_17134.ball_pi_eq_univ_pi`,
  `Papers.arxiv_2303_17134.mem_thickening_iff_exists_mem_ball`.
- Regular systems and ball ubiquity (Section 1):
  `Papers.arxiv_2303_17134.IsRegularSystem`, `Papers.arxiv_2303_17134.isRegularSystem_def`,
  `Papers.arxiv_2303_17134.isRegularSystem_iff`, `Papers.arxiv_2303_17134.IsBallUbiquitous`,
  `Papers.arxiv_2303_17134.isBallUbiquitous_def`,
  `Papers.arxiv_2303_17134.isBallUbiquitous_iff`.
- Product rectangles, resonant neighborhoods, and rectangular limsup sets (Section 2.1):
  `Papers.arxiv_2303_17134.rectStageIndex`, `Papers.arxiv_2303_17134.rectBall`,
  `Papers.arxiv_2303_17134.rectNeighborhood`, `Papers.arxiv_2303_17134.rectLimsupSet`,
  their `_def`/`_iff`/membership, openness, measurability, product-measure, and limsup inclusion
  API (`Papers.arxiv_2303_17134.measurableSet_rectLimsupSet`,
  `Papers.arxiv_2303_17134.limsup_rectNeighborhood_subset_rectLimsupSet`,
  `Papers.arxiv_2303_17134.limsup_rectNeighborhood_subset_rectLimsupSet_of_eq`).
- Product Ahlfors regularity, doubling, and separability:
  `Papers.arxiv_2303_17134.isOpenBallAhlforsRegularWith_pi`,
  `Papers.arxiv_2303_17134.isLocallyDoublingOn_pi_of_ahlfors`,
  `Papers.arxiv_2303_17134.separableSpace_of_isOpenBallAhlforsRegularWith`.
- Scaling, regularity, and ubiquity for rectangles (Sections 2.1–2.2):
  `Papers.arxiv_2303_17134.HasKappaScaling`,
  `Papers.arxiv_2303_17134.hasKappaScaling_singleton_of_ahlfors`,
  `Papers.arxiv_2303_17134.IsLambdaRegular`,
  `Papers.arxiv_2303_17134.IsLambdaRegular.le_pow_mul`,
  `Papers.arxiv_2303_17134.IsTupleLambdaRegular`,
  `Papers.arxiv_2303_17134.IsTupleLambdaRegular.exists_uniform_n₀`,
  `Papers.arxiv_2303_17134.IsRectUbiquitous`,
  `Papers.arxiv_2303_17134.isBallUbiquitous_iff_isRectUbiquitous_finOne`.
- Auxiliary lemmas for the main theorem (Section 3):
  `Papers.arxiv_2303_17134.chung_erdos_offDiag_pos_eventually`,
  `Papers.arxiv_2303_17134.chung_erdos_limsup_ge`,
  `Papers.arxiv_2303_17134.chung_erdos_le_measureReal_limsup_of_frequently`,
  `Papers.arxiv_2303_17134.measure_compl_eq_zero_of_ball_density`,
  `Papers.arxiv_2303_17134.measure_eq_univ_of_ball_density`,
  `Papers.arxiv_2303_17134.AreUniformInSize`,
  `Papers.arxiv_2303_17134.exists_disjoint_subfamily_covering_five_rectBall`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 1, Definition (Regular system): `IsRegularSystem`.
  - Section 1,  /  (Ubiquity for balls): `IsBallUbiquitous`.
  - Section 2.1: `rectStageIndex`, `rectBall`, `rectNeighborhood`,
    `rectLimsupSet`, `HasKappaScaling`, `hasKappaScaling_singleton_of_ahlfors`,
    `IsLambdaRegular`, `IsTupleLambdaRegular`.
  - Section 2.2,  /  (Ubiquity for rectangles):
    `IsRectUbiquitous`, `isBallUbiquitous_iff_isRectUbiquitous_finOne`.
  - Section 3,  (Chung–Erdős inequality): `chung_erdos_offDiag_pos_eventually`,
    `chung_erdos_limsup_ge`, `chung_erdos_le_measureReal_limsup_of_frequently`.
  - Section 3,  (Local density lemma): `measure_compl_eq_zero_of_ball_density`,
    `measure_eq_univ_of_ball_density`.
  - Section 3, Lemma 3.3 ($5r$-covering lemma for aligned uniform-in-size rectangles):
    `AreUniformInSize`, `exists_disjoint_subfamily_covering_five_rectBall`.
  - Section 3,  (Limsup inclusion):
    `limsup_rectNeighborhood_subset_rectLimsupSet`,
    `limsup_rectNeighborhood_subset_rectLimsupSet_of_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Metric Helpers -/

section MetricHelpers

/-- An open ball of positive radius `r` in a finite `ℓ^∞` product of metric spaces equals the
product of the coordinate open balls of radius `r`. -/
theorem ball_pi_eq_univ_pi {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    {x : ∀ i : Fin d, X i} {r : ℝ} (hr : 0 < r) :
    Metric.ball x r = Set.univ.pi fun i ↦ Metric.ball (x i) r := ball_pi x hr

/-- A point belongs to the open `δ`-thickening of `E` if and only if it belongs to the open
`δ`-ball around some point of `E`. -/
theorem mem_thickening_iff_exists_mem_ball {Y : Type*} [PseudoMetricSpace Y] {E : Set Y}
    {δ : ℝ} {x : Y} :
    x ∈ Metric.thickening δ E ↔ ∃ z ∈ E, x ∈ Metric.ball z δ := by
  simp only [Metric.mem_thickening_iff, Metric.mem_ball]

end MetricHelpers

/-! ### Regular Systems and Ubiquity for Balls -/

section RegularAndBallUbiquity

/-- A *regular system* `(Γ, N)` on an interval `I ⊆ ℝ` (Baker–Schmidt): there exists `c > 0`
such that for every nontrivial subinterval `J ⊆ I` with endpoints `a < b`
(`Set.Ioo a b ⊆ J` and `J ⊆ Set.Icc a b`) there is a positive integer `K_J ≥ 1` so that for all
real `K ≥ K_J` one can select a finite `K⁻¹`-separated subset `S ⊆ Γ ∩ J` of cardinality at least
`c * (b - a) * K` with `N γ ≤ K` for every `γ ∈ S`. -/
def IsRegularSystem (I Γ : Set ℝ) (N : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∀ (J : Set ℝ) (a b : ℝ), a < b → Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b → J ⊆ I →
    ∃ K_J : ℕ, 1 ≤ K_J ∧ ∀ K : ℝ, (K_J : ℝ) ≤ K → ∃ S : Finset ℝ,
      (S : Set ℝ) ⊆ Γ ∩ J ∧ c * (b - a) * K ≤ (S.card : ℝ) ∧
      (∀ γ ∈ S, N γ ≤ K) ∧ (∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → K⁻¹ ≤ |γ₁ - γ₂|)

/-- Definitional unfolding of `IsRegularSystem`. -/
theorem isRegularSystem_def (I Γ : Set ℝ) (N : ℝ → ℝ) :
    IsRegularSystem I Γ N =
      (∃ c > 0, ∀ (J : Set ℝ) (a b : ℝ), a < b → Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b → J ⊆ I →
        ∃ K_J : ℕ, 1 ≤ K_J ∧ ∀ K : ℝ, (K_J : ℝ) ≤ K → ∃ S : Finset ℝ,
          (S : Set ℝ) ⊆ Γ ∩ J ∧ c * (b - a) * K ≤ (S.card : ℝ) ∧
          (∀ γ ∈ S, N γ ≤ K) ∧ (∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → K⁻¹ ≤ |γ₁ - γ₂|)) := rfl

/-- Characterization of `IsRegularSystem` by its defining condition. -/
@[simp, grind =]
theorem isRegularSystem_iff {I Γ : Set ℝ} {N : ℝ → ℝ} :
    IsRegularSystem I Γ N ↔
      ∃ c > 0, ∀ (J : Set ℝ) (a b : ℝ), a < b → Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b → J ⊆ I →
        ∃ K_J : ℕ, 1 ≤ K_J ∧ ∀ K : ℝ, (K_J : ℝ) ≤ K → ∃ S : Finset ℝ,
          (S : Set ℝ) ⊆ Γ ∩ J ∧ c * (b - a) * K ≤ (S.card : ℝ) ∧
          (∀ γ ∈ S, N γ ≤ K) ∧ (∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → K⁻¹ ≤ |γ₁ - γ₂|) :=
  Iff.rfl

/-- *Ubiquity for balls* (Beresnevich–Dickinson–Velani): there exists `c > 0` such that for every
open ball `B(x, r)` (`r > 0`) there is `n₀ : ℕ` so that for all `n ≥ n₀`, the union of
`ρ (u n)`-neighborhoods of resonant sets `R α` with `ℓ n ≤ β α ≤ u n` covers at least a `c`-fraction
of `ν (B(x, r))`. -/
def IsBallUbiquitous {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) (R : J → Set Y) (β : J → ℝ) (ρ : ℝ → ℝ) (ℓ u : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∀ (x : Y) (r : ℝ), 0 < r → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ENNReal.ofReal c * ν (Metric.ball x r) ≤ ν (Metric.ball x r ∩
      ⋃ α ∈ {α : J | ℓ n ≤ β α ∧ β α ≤ u n}, Metric.thickening (ρ (u n)) (R α))

/-- Definitional unfolding of `IsBallUbiquitous`. -/
theorem isBallUbiquitous_def {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) (R : J → Set Y) (β : J → ℝ) (ρ : ℝ → ℝ) (ℓ u : ℕ → ℝ) :
    IsBallUbiquitous ν R β ρ ℓ u = (∃ c > 0, ∀ (x : Y) (r : ℝ), 0 < r → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ENNReal.ofReal c * ν (Metric.ball x r) ≤ ν (Metric.ball x r ∩
        ⋃ α ∈ {α : J | ℓ n ≤ β α ∧ β α ≤ u n}, Metric.thickening (ρ (u n)) (R α))) := rfl

/-- Characterization of `IsBallUbiquitous` by its defining condition. -/
@[simp, grind =]
theorem isBallUbiquitous_iff {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {ν : Measure Y} {R : J → Set Y} {β : J → ℝ} {ρ : ℝ → ℝ} {ℓ u : ℕ → ℝ} :
    IsBallUbiquitous ν R β ρ ℓ u ↔ ∃ c > 0, ∀ (x : Y) (r : ℝ), 0 < r → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ENNReal.ofReal c * ν (Metric.ball x r) ≤ ν (Metric.ball x r ∩
        ⋃ α ∈ {α : J | ℓ n ≤ β α ∧ β α ≤ u n}, Metric.thickening (ρ (u n)) (R α)) := Iff.rfl

end RegularAndBallUbiquity

/-! ### Product Rectangles, Resonant Neighborhoods, and Rectangular Limsup Sets -/

section ProductRectangles

/-- The stage index set `J_n = {α ∈ J | ℓ n ≤ β α ≤ u n}` at level `n`. -/
def rectStageIndex {J : Type*} (β : J → ℝ) (ℓ u : ℕ → ℝ) (n : ℕ) : Set J :=
  {α : J | ℓ n ≤ β α ∧ β α ≤ u n}

/-- Definitional unfolding of `rectStageIndex`. -/
theorem rectStageIndex_def {J : Type*} (β : J → ℝ) (ℓ u : ℕ → ℝ) (n : ℕ) :
    rectStageIndex β ℓ u n = {α : J | ℓ n ≤ β α ∧ β α ≤ u n} := rfl

/-- Membership characterization for `rectStageIndex`. -/
@[simp, grind =]
theorem mem_rectStageIndex_iff {J : Type*} {β : J → ℝ} {ℓ u : ℕ → ℝ} {n : ℕ} {α : J} :
    α ∈ rectStageIndex β ℓ u n ↔ ℓ n ≤ β α ∧ β α ≤ u n := Iff.rfl

variable {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- An aligned product rectangle `∏ i, B(x i, r i)` in the product space `∀ i : Fin d, X i`. -/
def rectBall (x : ∀ i : Fin d, X i) (r : Fin d → ℝ) : Set (∀ i : Fin d, X i) :=
  Set.univ.pi fun i ↦ Metric.ball (x i) (r i)

/-- Definitional unfolding of `rectBall`. -/
theorem rectBall_def (x : ∀ i : Fin d, X i) (r : Fin d → ℝ) :
    rectBall x r = Set.univ.pi fun i ↦ Metric.ball (x i) (r i) := rfl

/-- Membership characterization for `rectBall`. -/
@[simp, grind =]
theorem mem_rectBall_iff {x y : ∀ i : Fin d, X i} {r : Fin d → ℝ} :
    y ∈ rectBall x r ↔ ∀ i : Fin d, y i ∈ Metric.ball (x i) (r i) := by
  simp [rectBall]

/-- An open ball of positive radius `r` in the product space equals `rectBall x (fun _ ↦ r)`. -/
theorem ball_eq_rectBall {x : ∀ i : Fin d, X i} {r : ℝ} (hr : 0 < r) :
    Metric.ball x r = rectBall x (fun _ ↦ r) :=
  ball_pi_eq_univ_pi hr

/-- Every aligned product rectangle `rectBall x r` is open. -/
theorem isOpen_rectBall (x : ∀ i : Fin d, X i) (r : Fin d → ℝ) :
    IsOpen (rectBall x r) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball

/-- The rectangular `r`-neighborhood `∏ i, Metric.thickening (r i) (R i)` of a product resonant set
`∏ i, R i` in `∀ i : Fin d, X i`. -/
def rectNeighborhood (R : ∀ i : Fin d, Set (X i)) (r : Fin d → ℝ) : Set (∀ i : Fin d, X i) :=
  Set.univ.pi fun i ↦ Metric.thickening (r i) (R i)

/-- Definitional unfolding of `rectNeighborhood`. -/
theorem rectNeighborhood_def (R : ∀ i : Fin d, Set (X i)) (r : Fin d → ℝ) :
    rectNeighborhood R r = Set.univ.pi fun i ↦ Metric.thickening (r i) (R i) := rfl

/-- Membership characterization for `rectNeighborhood`. -/
@[simp, grind =]
theorem mem_rectNeighborhood_iff {R : ∀ i : Fin d, Set (X i)} {r : Fin d → ℝ}
    {x : ∀ i : Fin d, X i} :
    x ∈ rectNeighborhood R r ↔ ∀ i : Fin d, x i ∈ Metric.thickening (r i) (R i) := by
  simp [rectNeighborhood]

/-- Every rectangular neighborhood `rectNeighborhood R r` is open. -/
theorem isOpen_rectNeighborhood (R : ∀ i : Fin d, Set (X i)) (r : Fin d → ℝ) :
    IsOpen (rectNeighborhood R r) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_thickening

/-- Coordinatewise monotonicity of `rectNeighborhood` in the radii `r`. -/
theorem rectNeighborhood_mono {R : ∀ i : Fin d, Set (X i)} {r₁ r₂ : Fin d → ℝ}
    (h : ∀ i, r₁ i ≤ r₂ i) : rectNeighborhood R r₁ ⊆ rectNeighborhood R r₂ :=
  fun _ hx ↦ mem_rectNeighborhood_iff.mpr fun i ↦
    Metric.thickening_mono (h i) (R i) (mem_rectNeighborhood_iff.mp hx i)

/-- The rectangular limsup set `W(Ψ)`: points belonging to
`rectNeighborhood (R α) (fun i ↦ ψ i (β α))` for infinitely many `α : J`. -/
def rectLimsupSet {J : Type*} (R : J → ∀ i : Fin d, Set (X i)) (β : J → ℝ)
    (ψ : Fin d → ℝ → ℝ) : Set (∀ i : Fin d, X i) :=
  {x | {α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}.Infinite}

/-- Definitional unfolding of `rectLimsupSet`. -/
theorem rectLimsupSet_def {J : Type*} (R : J → ∀ i : Fin d, Set (X i)) (β : J → ℝ)
    (ψ : Fin d → ℝ → ℝ) : rectLimsupSet R β ψ =
      {x | {α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}.Infinite} := rfl

/-- Membership characterization for `rectLimsupSet`. -/
@[simp, grind =]
theorem mem_rectLimsupSet_iff {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ}
    {ψ : Fin d → ℝ → ℝ} {x : ∀ i : Fin d, X i} : x ∈ rectLimsupSet R β ψ ↔
      {α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}.Infinite := Iff.rfl

/-- Under finite sublevel sets `{α | β α < M}.Finite`, the rectangular limsup set equals the
countable intersection over `N : ℕ` of the open unions over `{α | (N : ℝ) ≤ β α}`. -/
theorem rectLimsupSet_eq_iInter_biUnion {J : Type*} (R : J → ∀ i : Fin d, Set (X i)) (β : J → ℝ)
    (ψ : Fin d → ℝ → ℝ) (hβ_fin : ∀ M : ℝ, {α : J | β α < M}.Finite) :
    rectLimsupSet R β ψ = ⋂ N : ℕ, ⋃ α ∈ {α : J | (N : ℝ) ≤ β α},
      rectNeighborhood (R α) (fun i ↦ ψ i (β α)) := by
  ext x
  simp only [mem_rectLimsupSet_iff, mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · intro hinf N
    have hdiff : ({α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))} \
        {α : J | β α < (N : ℝ)}).Infinite := hinf.sdiff (hβ_fin (N : ℝ))
    obtain ⟨α, hαx, hαN⟩ := hdiff.nonempty
    exact ⟨α, not_lt.mp hαN, hαx⟩
  · intro hforall hfin
    by_cases hne : ({α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}).Nonempty
    · have himg : (β '' {α : J | x ∈ rectNeighborhood (R α) (fun i ↦ ψ i (β α))}).Finite :=
        hfin.image β
      obtain ⟨M, hM⟩ := himg.bddAbove
      obtain ⟨N, hN⟩ := exists_nat_gt M
      obtain ⟨α, hαN, hαx⟩ := hforall N
      have hle : β α ≤ M := hM ⟨α, hαx, rfl⟩
      linarith
    · obtain ⟨α, -, hαx⟩ := hforall 0
      exact hne ⟨α, hαx⟩

/-- Inclusion of the stagewise limsup set into `rectLimsupSet R β ψ ∩ B` when `ψ i` is antitone
on `Set.Ici 0` (Equation (3.1) of the paper). -/
theorem limsup_rectNeighborhood_subset_rectLimsupSet {J : Type*}
    {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ψ : Fin d → ℝ → ℝ} {ℓ u : ℕ → ℝ}
    (B : Set (∀ i : Fin d, X i)) (hβ_fin : ∀ M : ℝ, {α : J | β α < M}.Finite)
    (hℓ_top : Tendsto ℓ atTop atTop) (hℓu : ∀ n, ℓ n ≤ u n)
    (hψ_anti : ∀ i, AntitoneOn (ψ i) (Set.Ici 0)) :
    Filter.limsup (fun n ↦ B ∩ ⋃ α ∈ rectStageIndex β ℓ u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop ⊆ rectLimsupSet R β ψ ∩ B := by
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop] at hx
  refine ⟨?_, (hx 0).elim fun _ ⟨_, hxB, _⟩ ↦ hxB⟩
  rw [rectLimsupSet_eq_iInter_biUnion R β ψ hβ_fin]
  simp only [mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq]
  intro N
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hℓ_top.eventually_ge_atTop (max (N : ℝ) 0))
  obtain ⟨n, hn, -, hxU⟩ := hx n₀
  simp only [mem_iUnion, exists_prop] at hxU
  obtain ⟨α, hα_stage, hα_mem⟩ := hxU
  have hℓ_ge : max (N : ℝ) 0 ≤ ℓ n := hn₀ n hn
  refine ⟨α, (le_max_left _ _).trans (hℓ_ge.trans hα_stage.1), rectNeighborhood_mono (fun i ↦
    hψ_anti i ((le_max_right _ _).trans (hℓ_ge.trans hα_stage.1))
      ((le_max_right _ _).trans (hℓ_ge.trans (hℓu n))) hα_stage.2) hα_mem⟩

/-- Inclusion of the stagewise limsup set into `rectLimsupSet R β ψ ∩ B` when `ℓ = u`, requiring
no monotonicity hypothesis on `ψ`. -/
theorem limsup_rectNeighborhood_subset_rectLimsupSet_of_eq {J : Type*}
    {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ψ : Fin d → ℝ → ℝ} {u : ℕ → ℝ}
    (B : Set (∀ i : Fin d, X i)) (hβ_fin : ∀ M : ℝ, {α : J | β α < M}.Finite)
    (hu_top : Tendsto u atTop atTop) :
    Filter.limsup (fun n ↦ B ∩ ⋃ α ∈ rectStageIndex β u u n,
      rectNeighborhood (R α) (fun i ↦ ψ i (u n))) atTop ⊆ rectLimsupSet R β ψ ∩ B := by
  intro x hx
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop] at hx
  refine ⟨?_, (hx 0).elim fun _ ⟨_, hxB, _⟩ ↦ hxB⟩
  rw [rectLimsupSet_eq_iInter_biUnion R β ψ hβ_fin]
  simp only [mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq]
  intro N
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hu_top.eventually_ge_atTop (N : ℝ))
  obtain ⟨n, hn, -, hxU⟩ := hx n₀
  simp only [mem_iUnion, exists_prop] at hxU
  obtain ⟨α, hα_stage, hα_mem⟩ := hxU
  have hβα : β α = u n := le_antisymm hα_stage.2 hα_stage.1
  exact ⟨α, (hn₀ n hn).trans_eq hβα.symm, by simpa [hβα] using hα_mem⟩

end ProductRectangles

section ProductRectanglesMeasure

variable {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, MeasurableSpace (X i)]

/-- Every aligned product rectangle `rectBall x r` is measurable. -/
theorem measurableSet_rectBall [∀ i, OpensMeasurableSpace (X i)]
    (x : ∀ i : Fin d, X i) (r : Fin d → ℝ) : MeasurableSet (rectBall x r) :=
  MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet

/-- Every rectangular neighborhood `rectNeighborhood R r` is measurable. -/
theorem measurableSet_rectNeighborhood [∀ i, OpensMeasurableSpace (X i)]
    (R : ∀ i : Fin d, Set (X i)) (r : Fin d → ℝ) : MeasurableSet (rectNeighborhood R r) :=
  MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_thickening.measurableSet

/-- Under finite sublevel sets `{α | β α < M}.Finite`, the rectangular limsup set
`rectLimsupSet R β ψ` is a countable intersection of open sets and hence Borel measurable. -/
theorem measurableSet_rectLimsupSet {J : Type*} [OpensMeasurableSpace (∀ i : Fin d, X i)]
    (R : J → ∀ i : Fin d, Set (X i)) (β : J → ℝ) (ψ : Fin d → ℝ → ℝ)
    (hβ_fin : ∀ M : ℝ, {α : J | β α < M}.Finite) : MeasurableSet (rectLimsupSet R β ψ) := by
  rw [rectLimsupSet_eq_iInter_biUnion R β ψ hβ_fin]
  exact MeasurableSet.iInter fun _ ↦
    (isOpen_biUnion fun α _ ↦ isOpen_rectNeighborhood (R α) (fun i ↦ ψ i (β α))).measurableSet

/-- The product measure of an aligned product rectangle equals the product of the coordinate open
ball measures. -/
theorem measure_pi_rectBall (μ : ∀ i : Fin d, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (x : ∀ i : Fin d, X i) (r : Fin d → ℝ) :
    Measure.pi μ (rectBall x r) = ∏ i : Fin d, μ i (Metric.ball (x i) (r i)) :=
  Measure.pi_pi μ fun i ↦ Metric.ball (x i) (r i)

/-- The product measure of a rectangular neighborhood equals the product of the coordinate
thickening measures. -/
theorem measure_pi_rectNeighborhood (μ : ∀ i : Fin d, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (R : ∀ i : Fin d, Set (X i)) (r : Fin d → ℝ) :
    Measure.pi μ (rectNeighborhood R r) = ∏ i : Fin d, μ i (Metric.thickening (r i) (R i)) :=
  Measure.pi_pi μ fun i ↦ Metric.thickening (r i) (R i)

end ProductRectanglesMeasure

/-! ### Product Ahlfors Regularity, Doubling, and Separability -/

section ProductAhlforsAndSeparability

/-- A finite product of open-ball Ahlfors-regular sigma-finite measures is open-ball Ahlfors
regular with summed dimension `∑ i, δ i`, multiplied constant `∏ i, C i`, and any positive scale
`r₀` below all coordinate scales `r₀_i`. -/
theorem isOpenBallAhlforsRegularWith_pi {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {δ C r₀ : Fin d → ℝ} {r_min : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    (hr_pos : 0 < r_min) (hr_le : ∀ i : Fin d, r_min ≤ r₀ i) :
    IsOpenBallAhlforsRegularWith (Measure.pi μ) (∑ i, δ i) (∏ i, C i) r_min := by
  have hδ_nn : 0 ≤ ∑ i : Fin d, δ i := Finset.sum_nonneg fun i _ ↦ (hreg i).nonneg_dim
  have hC_ge1 : 1 ≤ ∏ i : Fin d, C i :=
    Finset.one_le_prod₀ fun i _ ↦ (hreg i).one_le_C
  refine ⟨hδ_nn, hC_ge1, hr_pos, fun x r hr hr_lt ↦ ?_⟩
  rw [ball_pi_eq_univ_pi hr, Measure.pi_pi]
  have hpow : r ^ (∑ i : Fin d, δ i) = ∏ i : Fin d, r ^ δ i := Real.rpow_sum_of_pos hr _ _
  have hlow_eq :
      ENNReal.ofReal ((∏ i : Fin d, C i)⁻¹ * r ^ (∑ i : Fin d, δ i)) =
        ∏ i : Fin d, ENNReal.ofReal ((C i)⁻¹ * r ^ δ i) := by
    rw [hpow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (hreg i).C_inv_pos.le (Real.rpow_nonneg hr.le _)]
  have hup_eq :
      ENNReal.ofReal ((∏ i : Fin d, C i) * r ^ (∑ i : Fin d, δ i)) =
        ∏ i : Fin d, ENNReal.ofReal (C i * r ^ δ i) := by
    rw [hpow, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (hreg i).C_pos.le (Real.rpow_nonneg hr.le _)]
  refine ⟨?_, ?_⟩
  · rw [hlow_eq]
    exact Finset.prod_le_prod fun i _ ↦
      (hreg i).le_measure_ball (x i) hr (hr_lt.trans_le (hr_le i))
  · rw [hup_eq]
    exact Finset.prod_le_prod fun i _ ↦
      (hreg i).measure_ball_le (x i) hr (hr_lt.trans_le (hr_le i))

/-- A finite product of open-ball Ahlfors-regular sigma-finite measures is locally doubling on
`Set.univ`. -/
theorem isLocallyDoublingOn_pi_of_ahlfors {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {δ C r₀ : Fin d → ℝ} {r_min : ℝ}
    (hreg : ∀ i : Fin d, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    (hr_pos : 0 < r_min) (hr_le : ∀ i : Fin d, r_min ≤ r₀ i) :
    IsLocallyDoublingOn (Measure.pi μ) (Set.univ : Set (∀ i : Fin d, X i)) := by
  have hpi := isOpenBallAhlforsRegularWith_pi hreg hr_pos hr_le
  exact hpi.isAhlforsRegularUpTo.isLocallyDoublingOn (by simp)

/-- Any metric space carrying a finite open-ball Ahlfors-regular Borel measure is separable. -/
theorem separableSpace_of_isOpenBallAhlforsRegularWith {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {δ C r₀ : ℝ} (hreg : IsOpenBallAhlforsRegularWith ν δ C r₀) :
    TopologicalSpace.SeparableSpace Y := by
  have hsc : SecondCountableTopology Y := by
    refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
    let r : ℝ := min (ε / 2) (r₀ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hreg.r₀_pos)
    have hr_lt : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hreg.r₀_pos)
    obtain ⟨u, -, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (Set.univ : Set Y) id
        (fun _ ↦ r / 5) r (fun _ _ ↦ by linarith) 5 (by norm_num)
    have hu_cnt : u.Countable :=
      hreg.countable_of_pairwiseDisjoint_ball_of_measure_lt_top (measure_lt_top ν Set.univ)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ Set.subset_univ _) hu_disj
    refine ⟨u, hu_cnt, fun x ↦ ?_⟩
    obtain ⟨y, hyu, hsub⟩ := hu_cov x (Set.mem_univ x)
    have hxmem : x ∈ Metric.ball y (5 * (r / 5)) := hsub (Metric.mem_ball_self (by positivity))
    rw [show (5 : ℝ) * (r / 5) = r by ring, Metric.mem_ball] at hxmem
    exact ⟨y, hyu, hxmem.le.trans ((min_le_left _ _).trans (by linarith))⟩
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

end ProductAhlforsAndSeparability

/-! ### `κ`-Scaling Property, `λ`-Regularity, and Ubiquity for Rectangles -/

section ScalingRegularityAndRectUbiquity

/-- The `κ`-scaling property for a family of resonant sets `{R α}_{α ∈ J}` with respect to a
`δ`-Ahlfors regular measure `μ`: `0 ≤ κ < 1`, and there exist `c > 0`, `r₀ > 0` such that for every
`α : J`, every `x ∈ R α`, and all `0 < ε < r < r₀`,
`c⁻¹ r^{δ κ} ε^{δ(1 - κ)} ≤ μ (B(x, r) ∩ thickening ε (R α)) ≤ c r^{δ κ} ε^{δ(1 - κ)}`. -/
def HasKappaScaling {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (δ κ : ℝ) (R : J → Set Y) : Prop :=
  0 ≤ κ ∧ κ < 1 ∧ ∃ c > 0, ∃ r₀ > 0, ∀ (α : J) (x : Y), x ∈ R α →
    ∀ (r ε : ℝ), 0 < ε → ε < r → r < r₀ →
      ENNReal.ofReal (c⁻¹ * r ^ (δ * κ) * ε ^ (δ * (1 - κ))) ≤
        μ (Metric.ball x r ∩ Metric.thickening ε (R α)) ∧
      μ (Metric.ball x r ∩ Metric.thickening ε (R α)) ≤
        ENNReal.ofReal (c * r ^ (δ * κ) * ε ^ (δ * (1 - κ)))

/-- Definitional unfolding of `HasKappaScaling`. -/
theorem hasKappaScaling_def {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (δ κ : ℝ) (R : J → Set Y) :
    HasKappaScaling μ δ κ R = (0 ≤ κ ∧ κ < 1 ∧ ∃ c > 0, ∃ r₀ > 0, ∀ (α : J) (x : Y),
      x ∈ R α → ∀ (r ε : ℝ), 0 < ε → ε < r → r < r₀ →
        ENNReal.ofReal (c⁻¹ * r ^ (δ * κ) * ε ^ (δ * (1 - κ))) ≤
          μ (Metric.ball x r ∩ Metric.thickening ε (R α)) ∧
        μ (Metric.ball x r ∩ Metric.thickening ε (R α)) ≤
          ENNReal.ofReal (c * r ^ (δ * κ) * ε ^ (δ * (1 - κ)))) := rfl

/-- Characterization of `HasKappaScaling` by its defining condition. -/
@[simp, grind =]
theorem hasKappaScaling_iff {Y J : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {δ κ : ℝ} {R : J → Set Y} :
    HasKappaScaling μ δ κ R ↔ 0 ≤ κ ∧ κ < 1 ∧ ∃ c > 0, ∃ r₀ > 0, ∀ (α : J) (x : Y),
      x ∈ R α → ∀ (r ε : ℝ), 0 < ε → ε < r → r < r₀ →
        ENNReal.ofReal (c⁻¹ * r ^ (δ * κ) * ε ^ (δ * (1 - κ))) ≤
          μ (Metric.ball x r ∩ Metric.thickening ε (R α)) ∧
        μ (Metric.ball x r ∩ Metric.thickening ε (R α)) ≤
          ENNReal.ofReal (c * r ^ (δ * κ) * ε ^ (δ * (1 - κ))) := Iff.rfl

/-- Example 1 of Section 2.1: if `μ` is open-ball Ahlfors `(δ, C)`-regular up to scale `r₀` and
every resonant set `R α` is a singleton `{y α}`, then `R` satisfies the `0`-scaling property. -/
theorem hasKappaScaling_singleton_of_ahlfors {Y J : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] {μ : Measure Y} {δ C r₀ : ℝ} {R : J → Set Y} {y : J → Y}
    (hreg : IsOpenBallAhlforsRegularWith μ δ C r₀) (hR : ∀ α, R α = {y α}) :
    HasKappaScaling μ δ 0 R := by
  refine ⟨le_rfl, zero_lt_one, C, hreg.C_pos, r₀, hreg.r₀_pos, fun α x hx r ε hε hεr hr ↦ ?_⟩
  rw [hR α] at hx ⊢
  obtain rfl : x = y α := Set.mem_singleton_iff.mp hx
  rw [Metric.thickening_singleton,
    Set.inter_eq_right.mpr (Metric.ball_subset_ball hεr.le)]
  simp only [mul_zero, Real.rpow_zero, mul_one, sub_zero]
  exact ⟨hreg.le_measure_ball (y α) hε (hεr.trans hr),
    hreg.measure_ball_le (y α) hε (hεr.trans hr)⟩

/-- A function `φ : ℝ → ℝ` is *`λ`-regular* with respect to `u : ℕ → ℝ` if `0 < λ < 1` and
`φ (u (n + 1)) ≤ λ * φ (u n)` for all sufficiently large `n`. -/
def IsLambdaRegular (lam : ℝ) (φ : ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, φ (u (n + 1)) ≤ lam * φ (u n)

/-- Definitional unfolding of `IsLambdaRegular`. -/
theorem isLambdaRegular_def (lam : ℝ) (φ : ℝ → ℝ) (u : ℕ → ℝ) :
    IsLambdaRegular lam φ u =
      (0 < lam ∧ lam < 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, φ (u (n + 1)) ≤ lam * φ (u n)) := rfl

/-- Characterization of `IsLambdaRegular` by its defining condition. -/
@[simp, grind =]
theorem isLambdaRegular_iff {lam : ℝ} {φ : ℝ → ℝ} {u : ℕ → ℝ} :
    IsLambdaRegular lam φ u ↔
      0 < lam ∧ lam < 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, φ (u (n + 1)) ≤ lam * φ (u n) := Iff.rfl

/-- Iterated geometric decay of a `λ`-regular function along `u`: beyond the threshold `n₀`,
`φ (u n) ≤ lam ^ (n - m) * φ (u m)` for all `n₀ ≤ m ≤ n`. -/
theorem IsLambdaRegular.le_pow_mul {lam : ℝ} {φ : ℝ → ℝ} {u : ℕ → ℝ}
    (h : IsLambdaRegular lam φ u) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → m ≤ n → φ (u n) ≤ lam ^ (n - m) * φ (u m) := by
  obtain ⟨hlam_pos, -, n₀, hstep⟩ := h
  refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hge : n₀ ≤ m + k := hm.trans (Nat.le_add_right m k)
    calc φ (u (m + (k + 1)))
        = φ (u ((m + k) + 1)) := by rw [Nat.add_assoc]
      _ ≤ lam * φ (u (m + k)) := hstep (m + k) hge
      _ ≤ lam * (lam ^ k * φ (u m)) := mul_le_mul_of_nonneg_left ih hlam_pos.le
      _ = lam ^ (k + 1) * φ (u m) := by rw [← mul_assoc, pow_succ']

/-- A `d`-tuple of functions `φ : Fin d → ℝ → ℝ` is *`λ`-regular* with respect to `u : ℕ → ℝ` if
`0 < λ < 1` and each coordinate `φ i` is `λ`-regular with respect to `u`. -/
def IsTupleLambdaRegular {d : ℕ} (lam : ℝ) (φ : Fin d → ℝ → ℝ) (u : ℕ → ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ ∀ i : Fin d, ∃ n₀ : ℕ, ∀ n ≥ n₀, φ i (u (n + 1)) ≤ lam * φ i (u n)

/-- Definitional unfolding of `IsTupleLambdaRegular`. -/
theorem isTupleLambdaRegular_def {d : ℕ} (lam : ℝ) (φ : Fin d → ℝ → ℝ) (u : ℕ → ℝ) :
    IsTupleLambdaRegular lam φ u =
      (0 < lam ∧ lam < 1 ∧ ∀ i : Fin d, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        φ i (u (n + 1)) ≤ lam * φ i (u n)) := rfl

/-- Characterization of `IsTupleLambdaRegular` by its defining condition. -/
@[simp, grind =]
theorem isTupleLambdaRegular_iff {d : ℕ} {lam : ℝ} {φ : Fin d → ℝ → ℝ} {u : ℕ → ℝ} :
    IsTupleLambdaRegular lam φ u ↔
      0 < lam ∧ lam < 1 ∧ ∀ i : Fin d, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        φ i (u (n + 1)) ≤ lam * φ i (u n) := Iff.rfl

/-- Since `Fin d` is finite, a `λ`-regular `d`-tuple admits a single uniform threshold `n₀`
valid simultaneously for all coordinates `i : Fin d`. -/
theorem IsTupleLambdaRegular.exists_uniform_n₀ {d : ℕ} {lam : ℝ} {φ : Fin d → ℝ → ℝ}
    {u : ℕ → ℝ} (h : IsTupleLambdaRegular lam φ u) :
    ∃ n₀ : ℕ, ∀ i : Fin d, ∀ n ≥ n₀, φ i (u (n + 1)) ≤ lam * φ i (u n) := by
  obtain ⟨-, -, hall⟩ := h
  choose f hf using hall
  refine ⟨Finset.univ.sup f, fun i n hn ↦ hf i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩

/-- *Ubiquity for rectangles* (Definition ): there exists `c > 0` such that for every
open ball `B(x, r)` (`r > 0`) in `∀ i : Fin d, X i`, there is `n₀ : ℕ` so that for all `n ≥ n₀`,
the stage-`n` rectangular neighborhoods `rectNeighborhood (R α) (fun i ↦ ρ i (u n))` cover at
least a `c`-fraction of `Measure.pi μ (B(x, r))`. -/
def IsRectUbiquitous {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {J : Type*}
    (μ : ∀ i : Fin d, Measure (X i)) (R : J → ∀ i : Fin d, Set (X i))
    (β : J → ℝ) (ρ : Fin d → ℝ → ℝ) (ℓ u : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∀ (x : ∀ i : Fin d, X i) (r : ℝ), 0 < r → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ENNReal.ofReal c * Measure.pi μ (Metric.ball x r) ≤
      Measure.pi μ (Metric.ball x r ∩
        ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ρ i (u n)))

/-- Definitional unfolding of `IsRectUbiquitous`. -/
theorem isRectUbiquitous_def {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {J : Type*} (μ : ∀ i : Fin d, Measure (X i))
    (R : J → ∀ i : Fin d, Set (X i)) (β : J → ℝ) (ρ : Fin d → ℝ → ℝ) (ℓ u : ℕ → ℝ) :
    IsRectUbiquitous μ R β ρ ℓ u = (∃ c > 0, ∀ (x : ∀ i : Fin d, X i) (r : ℝ), 0 < r →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ENNReal.ofReal c * Measure.pi μ (Metric.ball x r) ≤
        Measure.pi μ (Metric.ball x r ∩
          ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ρ i (u n)))) := rfl

/-- Characterization of `IsRectUbiquitous` by its defining condition. -/
@[simp, grind =]
theorem isRectUbiquitous_iff {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {J : Type*} {μ : ∀ i : Fin d, Measure (X i)}
    {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ρ : Fin d → ℝ → ℝ} {ℓ u : ℕ → ℝ} :
    IsRectUbiquitous μ R β ρ ℓ u ↔ ∃ c > 0, ∀ (x : ∀ i : Fin d, X i) (r : ℝ), 0 < r →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ENNReal.ofReal c * Measure.pi μ (Metric.ball x r) ≤
        Measure.pi μ (Metric.ball x r ∩
          ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ρ i (u n))) := Iff.rfl

/-- In dimension `d = 1`, ubiquity for balls on `(Y, ν)` is equivalent to ubiquity for rectangles on
the `Fin 1`-indexed product space `Fin 1 → Y` with `Measure.pi (fun _ ↦ ν)`. -/
theorem isBallUbiquitous_iff_isRectUbiquitous_finOne {Y J : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (ν : Measure Y)
    (R : J → Set Y) (β : J → ℝ) (ρ : ℝ → ℝ) (ℓ u : ℕ → ℝ) :
    IsBallUbiquitous ν R β ρ ℓ u ↔
      IsRectUbiquitous (fun _ : Fin 1 ↦ ν) (fun α _ ↦ R α) β (fun _ ↦ ρ) ℓ u := by
  let e : (Fin 1 → Y) ≃ᵐ Y := MeasurableEquiv.funUnique (Fin 1) Y
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin 1 ↦ ν)) ν :=
    measurePreserving_funUnique ν (Fin 1)
  have hpre : ∀ (s : Set Y), Measure.pi (fun _ : Fin 1 ↦ ν) (e ⁻¹' s) = ν s := fun s ↦ by
    have h1 := MeasurableEquiv.map_apply e (μ := Measure.pi (fun _ : Fin 1 ↦ ν)) s
    rw [hmp.map_eq] at h1
    exact h1.symm
  have hball_eq : ∀ (x : Fin 1 → Y) {r : ℝ}, 0 < r →
      Metric.ball x r = e ⁻¹' Metric.ball (x 0) r := fun x r hr ↦ by
    ext y
    simp only [ball_pi_eq_univ_pi hr, Set.mem_univ_pi, Fin.forall_fin_one, Set.mem_preimage, e,
      MeasurableEquiv.funUnique_apply]
    rfl
  have hunion_eq : ∀ (n : ℕ),
      (⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (fun _ : Fin 1 ↦ R α) (fun _ ↦ ρ (u n))) =
        e ⁻¹' (⋃ α ∈ {α : J | ℓ n ≤ β α ∧ β α ≤ u n}, Metric.thickening (ρ (u n)) (R α)) :=
    fun n ↦ by
      ext y
      simp only [Set.mem_iUnion, mem_rectStageIndex_iff, mem_rectNeighborhood_iff,
        Fin.forall_fin_one, Set.mem_preimage, Set.mem_ofPred_eq, e,
        MeasurableEquiv.funUnique_apply]
      rfl
  constructor
  · rintro ⟨c, hc, hub⟩
    refine ⟨c, hc, fun x r hr ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := hub (x 0) r hr
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [hball_eq x hr, hunion_eq n, ← Set.preimage_inter, hpre, hpre]; exact hn₀ n hn
  · rintro ⟨c, hc, hub⟩
    refine ⟨c, hc, fun x r hr ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := hub (fun _ ↦ x) r hr
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hstep := hn₀ n hn
    rw [hball_eq (fun _ ↦ x) hr, hunion_eq n, ← Set.preimage_inter, hpre, hpre] at hstep
    exact hstep

end ScalingRegularityAndRectUbiquity

/-! ### Lemma 3.1: Chung–Erdős Inequality -/

section ChungErdos

private lemma sum_inter_eq_diag_add_offDiag {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (E : ℕ → Set Ω) (s : Finset ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, ν.real (E i ∩ E j) = (∑ i ∈ s, ν.real (E i)) +
      ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then ν.real (E i ∩ E j) else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.add_sum_erase s (fun j ↦ ν.real (E i ∩ E j)) hi).symm, Set.inter_self]
  congr 1; rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp [Finset.mem_erase, Finset.mem_filter, ne_comm,
    and_comm]) fun _ _ ↦ rfl

private lemma measure_limsup_eq_iInf_biUnion_of_finite {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    ν (Filter.limsup E atTop) = ⨅ m : ℕ, ν (⋃ n ≥ m, E n) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion]
  exact Antitone.measure_iInter (fun _ _ hm ↦ iUnion₂_mono' fun n hn ↦ ⟨n, hm.trans hn, Subset.rfl⟩)
    (fun _ ↦ (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE n).nullMeasurableSet)
    ⟨0, measure_ne_top ν _⟩

/-- On a finite measure space `(Ω, ν)`, if `E : ℕ → Set Ω` are measurable and
`∑ ν.real (E n) = ∞`, then the off-diagonal pair-correlation sum
`∑_{i ≠ j < N} ν.real (E i ∩ E j)` is strictly positive for all sufficiently large `N`. -/
theorem chung_erdos_offDiag_pos_eventually {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hdiv : ¬ Summable (fun n ↦ ν.real (E n))) :
    ∀ᶠ N : ℕ in atTop, 0 < ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      if i ≠ j then ν.real (E i ∩ E j) else 0 := by
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ν.real (E n)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  refine (htend.eventually_gt_atTop (ν.real Set.univ)).mono fun N hN ↦ ?_
  have hce := ProbabilityTheory.sq_sum_measureReal_le_measureReal_biUnion_mul ν (Finset.range N) E
    (fun i _ ↦ hE i)
  rw [sum_inter_eq_diag_add_offDiag] at hce
  have hu : ν.real (⋃ i ∈ Finset.range N, E i) ≤ ν.real Set.univ :=
    measureReal_mono (Set.subset_univ _) (measure_ne_top ν _)
  have hpair_nn : 0 ≤ (∑ n ∈ Finset.range N, ν.real (E n)) +
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i ≠ j then ν.real (E i ∩ E j) else 0 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact measureReal_nonneg; exact le_rfl])
  have hce' := hce.trans (mul_le_mul_of_nonneg_right hu hpair_nn)
  set a := ∑ n ∈ Finset.range N, ν.real (E n)
  set b := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i ≠ j then ν.real (E i ∩ E j) else 0
  have hν_nn : 0 ≤ ν.real Set.univ := measureReal_nonneg
  have hsum_pos : 0 < a := lt_of_le_of_lt hν_nn hN
  nlinarith

private lemma chung_erdos_eventually_le_tail {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hdiv : ¬ Summable (fun n ↦ ν.real (E n)))
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, ν.real (E n)) ^ 2 /
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if i ≠ j then ν.real (E i ∩ E j) else 0) ≤
        ν.real (⋃ n ≥ m, E n) + ε := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, ν.real (E n)
  let D : ℕ → ℝ := fun N ↦
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i ≠ j then ν.real (E i ∩ E j) else 0
  have hS_top : Tendsto S atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hD_pos : ∀ᶠ N in atTop, 0 < D N := chung_erdos_offDiag_pos_eventually hE hdiv
  let Sm : ℝ := ∑ n ∈ Finset.range m, ν.real (E n)
  let u : ℝ := ν.real (⋃ n ≥ m, E n)
  have hu_nn : 0 ≤ u := measureReal_nonneg
  have hSm_nn : 0 ≤ Sm := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have h_ratio : Tendsto (fun N : ℕ ↦ (1 - Sm / S N) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N ↦ 1 - Sm / S N) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hS_top)
    simpa using h1.pow 2
  have h_comb : Tendsto (fun N : ℕ ↦ (1 - Sm / S N) ^ 2 - (u + ε) / S N) atTop (𝓝 1) := by
    simpa using h_ratio.sub (tendsto_const_nhds.div_atTop hS_top)
  have h_ev1 : ∀ᶠ N in atTop, u / (u + ε) < (1 - Sm / S N) ^ 2 - (u + ε) / S N :=
    (tendsto_order.mp h_comb).1 _ ((div_lt_one (by linarith)).mpr (by linarith))
  filter_upwards [hD_pos, h_ev1, hS_top.eventually_gt_atTop 0, eventually_ge_atTop m] with
    N hDN hcomb hSN hmN
  have hS_split : S N = Sm + ∑ i ∈ Finset.Ico m N, ν.real (E i) :=
    (Finset.sum_range_add_sum_Ico (fun i ↦ ν.real (E i)) hmN).symm
  let A : ℝ := ∑ i ∈ Finset.Ico m N, ν.real (E i)
  have hce_tail := ProbabilityTheory.sq_sum_measureReal_le_measureReal_biUnion_mul ν
    (Finset.Ico m N) E (fun i _ ↦ hE i)
  have hU_mono : ν.real (⋃ i ∈ Finset.Ico m N, E i) ≤ u :=
    measureReal_mono (iUnion₂_subset fun i hi ↦
      subset_iUnion₂ (s := fun n (_ : n ≥ m) ↦ E n) i (Finset.mem_Ico.mp hi).1)
      (measure_ne_top ν _)
  have hIco_sub : Finset.Ico m N ⊆ Finset.range N := fun i hi ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hD_tail_le : ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N,
      (if i ≠ j then ν.real (E i ∩ E j) else 0) ≤ D N :=
    (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ by
        split_ifs <;> [exact measureReal_nonneg; exact le_rfl])
  have hpair_tail_le : ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, ν.real (E i ∩ E j) ≤
      S N + D N := by
    have hsplit : ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, ν.real (E i ∩ E j) =
        A + ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N,
          if i ≠ j then ν.real (E i ∩ E j) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.add_sum_erase _ (fun j ↦ ν.real (E i ∩ E j)) hi).symm, Set.inter_self]
      congr 1; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp [Finset.mem_erase, Finset.mem_filter, ne_comm,
        and_comm]) fun _ _ ↦ rfl
    linarith
  have hA2_le : A ^ 2 ≤ u * (S N + D N) :=
    hce_tail.trans ((mul_le_mul_of_nonneg_right hU_mono
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)).trans
      (mul_le_mul_of_nonneg_left hpair_tail_le hu_nn))
  have h1 : (1 - Sm / S N) ^ 2 * S N ^ 2 ≤ u * (S N + D N) := by
    have hA_div : A / S N = 1 - Sm / S N := by
      rw [show A = S N - Sm by linarith, sub_div, div_self hSN.ne']
    rwa [show (1 - Sm / S N) ^ 2 * S N ^ 2 = A ^ 2 by
      rw [← hA_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hSN.ne')]]
  have h_ue_pos : 0 < u + ε := by linarith
  have h3 : u * S N ^ 2 < (u + ε) * ((1 - Sm / S N) ^ 2 * S N ^ 2 - (u + ε) * S N) := by
    have hmul := mul_lt_mul_of_pos_left hcomb h_ue_pos
    rw [mul_div_cancel₀ _ h_ue_pos.ne'] at hmul
    have hmul2 := mul_lt_mul_of_pos_right hmul (pow_pos hSN 2)
    have hsimp : (u + ε) * ((1 - Sm / S N) ^ 2 - (u + ε) / S N) * S N ^ 2 =
        (u + ε) * ((1 - Sm / S N) ^ 2 * S N ^ 2 - (u + ε) * S N) := by
      field_simp [hSN.ne']
    rwa [hsimp] at hmul2
  have hstep1 : u * S N ^ 2 < (u + ε) * (u * (S N + D N) - (u + ε) * S N) :=
    h3.trans_le (mul_le_mul_of_nonneg_left (by linarith) h_ue_pos.le)
  have hstep2 : (u + ε) * (u * (S N + D N) - (u + ε) * S N) ≤ u * ((u + ε) * D N) := by
    rw [show u * (S N + D N) - (u + ε) * S N = u * D N - ε * S N by ring]
    nlinarith [mul_pos hε hSN]
  have hstep3 : u * S N ^ 2 < u * ((u + ε) * D N) := hstep1.trans_le hstep2
  refine (div_le_iff₀ hDN).mpr ?_
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · rw [← hu0] at hstep3; linarith
  · exact (lt_of_mul_lt_mul_left hstep3 hu_pos.le).le

/-- **Chung–Erdős inequality (Lemma 3.1, )**: on a finite measure space `(Ω, ν)`,
if `E : ℕ → Set Ω` are measurable with `¬ Summable (fun n ↦ ν.real (E n))`, then the limsup of
`(∑_{n < N} ν.real (E n))² / (∑_{i ≠ j < N} ν.real (E i ∩ E j))` is at most
`ν.real (Filter.limsup E atTop)`. -/
theorem chung_erdos_limsup_ge {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hdiv : ¬ Summable (fun n ↦ ν.real (E n))) :
    Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.range N, ν.real (E n)) ^ 2 /
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if i ≠ j then ν.real (E i ∩ E j) else 0)) atTop ≤
      ν.real (Filter.limsup E atTop) := by
  let q : ℕ → ℝ := fun N ↦ (∑ n ∈ Finset.range N, ν.real (E n)) ^ 2 /
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i ≠ j then ν.real (E i ∩ E j) else 0)
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) q :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop <| Eventually.of_forall fun N ↦
      div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact measureReal_nonneg; exact le_rfl])
  have hle_tail : ∀ m : ℕ, Filter.limsup q atTop ≤ ν.real (⋃ n ≥ m, E n) := fun m ↦
    le_of_forall_pos_le_add fun ε hε ↦
      Filter.limsup_le_of_le hcob (chung_erdos_eventually_le_tail hE hdiv m hε)
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _),
    measure_limsup_eq_iInf_biUnion_of_finite hE]
  refine le_iInf fun m ↦ ?_
  rw [← ofReal_measureReal (h := measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal (hle_tail m)

/-- Frequent-bound corollary of Lemma 3.1: if `¬ Summable (fun n ↦ ν.real (E n))`
and for some `c : ℝ` we have frequently in `N` that
`c * ∑_{i ≠ j < N} ν.real (E i ∩ E j) ≤ (∑_{n < N} ν.real (E n))²`, then
`c ≤ ν.real (limsup E atTop)`. -/
theorem chung_erdos_le_measureReal_limsup_of_frequently {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hdiv : ¬ Summable (fun n ↦ ν.real (E n))) {c : ℝ}
    (hfreq : ∃ᶠ N : ℕ in atTop,
      c * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if i ≠ j then ν.real (E i ∩ E j) else 0) ≤
      (∑ n ∈ Finset.range N, ν.real (E n)) ^ 2) :
    c ≤ ν.real (Filter.limsup E atTop) := by
  let q : ℕ → ℝ := fun N ↦ (∑ n ∈ Finset.range N, ν.real (E n)) ^ 2 /
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, if i ≠ j then ν.real (E i ∩ E j) else 0)
  have hfreq_q : ∃ᶠ N in atTop, c ≤ q N :=
    (hfreq.and_eventually (chung_erdos_offDiag_pos_eventually hE hdiv)).mono fun _ ⟨hN, hpos⟩ ↦
      (le_div_iff₀ hpos).mpr hN
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) q :=
    ⟨ν.real (⋃ n ≥ 0, E n) + 1, by
      simpa only [eventually_map] using chung_erdos_eventually_le_tail hE hdiv 0 zero_lt_one⟩
  exact (Filter.le_limsup_of_frequently_le hfreq_q hbdd).trans (chung_erdos_limsup_ge hE hdiv)

end ChungErdos

/-! ### Lemma 3.2: Full-Measure Local Density Lemma -/

section LocalDensityLemma

private lemma separableSpace_of_doubling_ne_zero {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hν : ν ≠ 0) (hdoub : ∃ C > 0, ∀ (x : Ω) (r : ℝ), 0 < r →
      ν (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * ν (Metric.ball x r)) :
    TopologicalSpace.SeparableSpace Ω := by
  obtain ⟨C, hC, hC_doub⟩ := hdoub
  have hball_pos : ∀ (x : Ω) (r : ℝ), 0 < r → 0 < ν (Metric.ball x r) := fun x r hr ↦ by
    have hpow : ∀ k : ℕ, ν (Metric.ball x (2 ^ k * r)) ≤
        ENNReal.ofReal C ^ k * ν (Metric.ball x r) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc ν (Metric.ball x (2 ^ (k + 1) * r))
            = ν (Metric.ball x (2 * (2 ^ k * r))) := by ring_nf
          _ ≤ ENNReal.ofReal C * ν (Metric.ball x (2 ^ k * r)) :=
              hC_doub x (2 ^ k * r) (by positivity)
          _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C ^ k * ν (Metric.ball x r)) :=
              mul_le_mul_of_nonneg_left ih zero_le
          _ = ENNReal.ofReal C ^ (k + 1) * ν (Metric.ball x r) := by rw [← mul_assoc, pow_succ']
    by_contra h0
    have hzero : ν (Metric.ball x r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have huniv : (Set.univ : Set Ω) = ⋃ k : ℕ, Metric.ball x (2 ^ k * r) := by
      ext y; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, true_iff]
      obtain ⟨k, hk⟩ := exists_nat_gt (dist y x / r)
      refine ⟨k, ?_⟩
      have h1 : dist y x < (k : ℝ) * r := (div_lt_iff₀ hr).mp hk
      have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      exact h1.trans (mul_lt_mul_of_pos_right h2 hr)
    have hν0 : ν Set.univ = 0 := by
      rw [huniv]
      exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp ((hpow k).trans (by simp [hzero]))
    exact hν (Measure.measure_univ_eq_zero.mp hν0)
  have hsc : SecondCountableTopology Ω := by
    refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
    let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε
    obtain ⟨u, -, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (Set.univ : Set Ω) id
        (fun _ ↦ r / 5) r (fun _ _ ↦ by linarith) 5 (by norm_num)
    have hu_cnt : u.Countable := by
      have hsub : u ⊆ ⋃ n : ℕ,
          {x ∈ u | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ ν (Metric.ball x (r / 5))} := by
        intro x hx
        have hpos : 0 < (ν (Metric.ball x (r / 5))).toReal :=
          ENNReal.toReal_pos (hball_pos x (r / 5) (by positivity)).ne' (measure_ne_top ν _)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine Set.mem_iUnion.mpr ⟨n, hx, ?_⟩
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
        exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hn.le)
      refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
      have hfin : {x ∈ u | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ ν (Metric.ball x (r / 5))}.Finite := by
        by_contra hinf
        obtain ⟨N, hN⟩ := exists_nat_gt (ν.real Set.univ * (n + 1 : ℝ))
        obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
        have hdisj_s : (s : Set Ω).PairwiseDisjoint (fun x ↦ Metric.ball x (r / 5)) :=
          hu_disj.subset fun x hx ↦ (hs_sub hx).1
        have hle : (s.card : ℝ≥0∞) * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ ν Set.univ := calc
          (s.card : ℝ≥0∞) * ENNReal.ofReal ((n + 1 : ℝ)⁻¹)
              = ∑ _x ∈ s, ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ s, ν (Metric.ball x (r / 5)) := Finset.sum_le_sum fun x hx ↦ (hs_sub hx).2
          _ = ν (⋃ x ∈ s, Metric.ball x (r / 5)) :=
              (measure_biUnion_finset hdisj_s fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
          _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        have hreal := ENNReal.toReal_mono (measure_ne_top ν _) hle
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hs_card,
          ENNReal.toReal_ofReal (by positivity)] at hreal
        have hposn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hreal hposn.le
        rw [mul_assoc, inv_mul_cancel₀ hposn.ne', mul_one] at hmul
        rw [Measure.real_def] at hN
        linarith
      exact hfin.countable
    refine ⟨u, hu_cnt, fun x ↦ ?_⟩
    obtain ⟨y, hyu, hsub⟩ := hu_cov x (Set.mem_univ x)
    have hxmem : x ∈ Metric.ball y (5 * (r / 5)) := hsub (Metric.mem_ball_self (by positivity))
    rw [show (5 : ℝ) * (r / 5) = r by ring, Metric.mem_ball] at hxmem
    exact ⟨y, hyu, hxmem.le.trans (half_le_self hε.le)⟩
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- **Full-measure local density lemma (Lemma 3.2, )**: on a metric space `Ω`
equipped with a finite doubling Borel measure `ν`, any Borel set `E` with uniform positive lower
density on all sufficiently small open balls has null complement `ν Eᶜ = 0`. -/
theorem measure_compl_eq_zero_of_ball_density {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hdoub : ∃ C > 0, ∀ (x : Ω) (r : ℝ), 0 < r →
      ν (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * ν (Metric.ball x r))
    {E : Set Ω} (hE : MeasurableSet E)
    (hdens : ∃ r₀ > 0, ∃ c > 0, ∀ (x : Ω) (r : ℝ), 0 < r → r < r₀ →
      ENNReal.ofReal c * ν (Metric.ball x r) ≤ ν (E ∩ Metric.ball x r)) :
    ν Eᶜ = 0 := by
  by_cases hν : ν = 0
  · simp [hν]
  have : TopologicalSpace.SeparableSpace Ω := separableSpace_of_doubling_ne_zero hν hdoub
  obtain ⟨C, hC, hC_doub⟩ := hdoub; obtain ⟨r₀, hr₀, c, hc, hc_dens⟩ := hdens
  have hloc : IsLocallyDoublingOn ν (Set.univ : Set Ω) :=
    ⟨C, hC, fun x _ ↦ ⟨1, zero_lt_one, fun r hr _ ↦ hC_doub x r hr⟩⟩
  simpa [Set.compl_eq_univ_sdiff] using measure_diff_eq_zero_of_forall_pos_density hloc
    hE.nullMeasurableSet hc fun x _ ↦ ⟨r₀ / 2, half_pos hr₀, fun r hr hle ↦
      hc_dens x r hr (by linarith)⟩

/-- Full-measure form of Lemma 3.2: under the hypotheses of
`measure_compl_eq_zero_of_ball_density`, `ν E = ν Set.univ`. -/
theorem measure_eq_univ_of_ball_density {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hdoub : ∃ C > 0, ∀ (x : Ω) (r : ℝ), 0 < r →
      ν (Metric.ball x (2 * r)) ≤ ENNReal.ofReal C * ν (Metric.ball x r))
    {E : Set Ω} (hE : MeasurableSet E)
    (hdens : ∃ r₀ > 0, ∃ c > 0, ∀ (x : Ω) (r : ℝ), 0 < r → r < r₀ →
      ENNReal.ofReal c * ν (Metric.ball x r) ≤ ν (E ∩ Metric.ball x r)) :
    ν E = ν Set.univ := by
  by_cases hν : ν = 0
  · simp [hν]
  have : TopologicalSpace.SeparableSpace Ω := separableSpace_of_doubling_ne_zero hν hdoub
  obtain ⟨C, hC, hC_doub⟩ := hdoub; obtain ⟨r₀, hr₀, c, hc, hc_dens⟩ := hdens
  have hloc : IsLocallyDoublingOn ν (Set.univ : Set Ω) :=
    ⟨C, hC, fun x _ ↦ ⟨1, zero_lt_one, fun r hr _ ↦ hC_doub x r hr⟩⟩
  exact measure_eq_univ_of_forall_pos_density (by simp) hloc hE.nullMeasurableSet hc fun x _ ↦
    ⟨r₀ / 2, half_pos hr₀, fun r hr hle ↦ hc_dens x r hr (by linarith)⟩

end LocalDensityLemma

/-! ### Lemma 3.3: `5r`-Covering Lemma for Uniform-in-Size Aligned Rectangles -/

section UniformRectCovering

/-- A family of radius vectors `r : ι → Fin d → ℝ` indexed by `t : Set ι` is *uniform in size* if
whenever two rectangles `a, b ∈ t` satisfy `r b i ≤ r a i` in some coordinate `i`, the same
inequality holds in all coordinates. -/
def AreUniformInSize {d : ℕ} {ι : Type*} (r : ι → Fin d → ℝ) (t : Set ι) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, (∃ i : Fin d, r b i ≤ r a i) → ∀ i : Fin d, r b i ≤ r a i

/-- Definitional unfolding of `AreUniformInSize`. -/
theorem areUniformInSize_def {d : ℕ} {ι : Type*} (r : ι → Fin d → ℝ) (t : Set ι) :
    AreUniformInSize r t =
      (∀ a ∈ t, ∀ b ∈ t, (∃ i : Fin d, r b i ≤ r a i) → ∀ i : Fin d, r b i ≤ r a i) := rfl

/-- Characterization of `AreUniformInSize` by its defining condition. -/
@[simp, grind =]
theorem areUniformInSize_iff {d : ℕ} {ι : Type*} {r : ι → Fin d → ℝ} {t : Set ι} :
    AreUniformInSize r t ↔
      ∀ a ∈ t, ∀ b ∈ t, (∃ i : Fin d, r b i ≤ r a i) → ∀ i : Fin d, r b i ≤ r a i := Iff.rfl

private lemma exists_max_of_uniformInSize {d : ℕ} {ι : Type*} {r : ι → Fin d → ℝ} {t : Set ι}
    (huni : AreUniformInSize r t) {s : Finset ι} (hs_ne : s.Nonempty) (hs_sub : (s : Set ι) ⊆ t) :
    ∃ a ∈ s, ∀ b ∈ s, ∀ i : Fin d, r b i ≤ r a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs_ne).elim
  | @insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne'
    · exact ⟨x, Finset.mem_singleton_self x, fun b hb _ ↦ by rw [Finset.mem_singleton.mp hb]⟩
    · have hs_sub' : (s : Set ι) ⊆ t := fun b hb ↦ hs_sub (Finset.mem_insert_of_mem hb)
      obtain ⟨a, ha, hmax⟩ := ih hs_ne' hs_sub'
      by_cases hxa : ∀ i : Fin d, r x i ≤ r a i
      · exact ⟨a, Finset.mem_insert_of_mem ha, fun b hb i ↦
          (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ hxa i) (fun h ↦ hmax b h i)⟩
      · push Not at hxa
        obtain ⟨i₀, hi₀⟩ := hxa
        have hax := huni x (hs_sub (Finset.mem_insert_self x s)) a (hs_sub' ha) ⟨i₀, hi₀.le⟩
        exact ⟨x, Finset.mem_insert_self x s, fun b hb i ↦
          (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmax b h i).trans (hax i)⟩

/-- **5r-covering lemma for aligned uniform-in-size rectangles (Lemma 3.3)**: every bounded family
of positive-radius aligned rectangles `rectBall (x a) (r a)` (`a ∈ t`) that is uniform in size
admits a pairwise disjoint subfamily `u ⊆ t` whose `5`-fold dilations cover the union of the
entire family. -/
theorem exists_disjoint_subfamily_covering_five_rectBall {d : ℕ} {X : Fin d → Type*}
    [∀ i, PseudoMetricSpace (X i)] {ι : Type*} (x : ι → ∀ i : Fin d, X i)
    (r : ι → Fin d → ℝ) (t : Set ι)
    (hr_pos : ∀ a ∈ t, ∀ i : Fin d, 0 < r a i)
    (hr_bdd : ∃ R : ℝ, ∀ a ∈ t, ∀ i : Fin d, r a i ≤ R)
    (huni : AreUniformInSize r t) :
    ∃ u ⊆ t, u.PairwiseDisjoint (fun a ↦ rectBall (x a) (r a)) ∧
      (⋃ a ∈ t, rectBall (x a) (r a)) ⊆ ⋃ a ∈ u, rectBall (x a) (fun i ↦ 5 * r a i) := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · rcases t.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact ⟨∅, Subset.rfl, pairwiseDisjoint_empty, by simp⟩
    · refine ⟨{a₀}, singleton_subset_iff.mpr ha₀, pairwiseDisjoint_singleton _ _, ?_⟩
      refine iUnion₂_subset fun a _ z _ ↦ mem_biUnion (mem_singleton a₀) ?_
      exact mem_rectBall_iff.mpr fun i ↦ Fin.elim0 i
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  obtain ⟨R, hR⟩ := hr_bdd
  let B : ι → Set (∀ i : Fin d, X i) := fun a ↦ rectBall (x a) (r a)
  let T : Set (Set ι) := {u | u ⊆ t ∧ u.PairwiseDisjoint B ∧
    ∀ a ∈ t, ∀ b ∈ u, (B a ∩ B b).Nonempty →
      ∃ c ∈ u, (B a ∩ B c).Nonempty ∧ ∀ i : Fin d, r a i ≤ 2 * r c i}
  obtain ⟨u, hu⟩ : ∃ m, Maximal (fun s ↦ s ∈ T) m := by
    refine zorn_subset _ fun U UT hU ↦ ⟨⋃₀ U, ?_, fun _ hs ↦ subset_sUnion_of_mem hs⟩
    simp only [T, Set.sUnion_subset_iff, and_imp, forall_exists_index, mem_sUnion,
      Set.mem_ofPred_eq]
    refine ⟨fun u hu ↦ (UT hu).1, (pairwiseDisjoint_sUnion hU.directedOn).2 fun u hu ↦ (UT hu).2.1,
      fun a hat b u uU hbu hab ↦ ?_⟩
    obtain ⟨c, cu, ac, hc⟩ := (UT uU).2.2 a hat b hbu hab
    exact ⟨c, ⟨u, uU, cu⟩, ac, hc⟩
  have hcov : ∀ a ∈ t, ∃ b ∈ u, (B a ∩ B b).Nonempty ∧ ∀ i : Fin d, r a i ≤ 2 * r b i := by
    intro a hat
    by_contra! hcon
    have a_disj : ∀ c ∈ u, Disjoint (B a) (B c) := fun c hc ↦ by
      by_contra h
      rw [not_disjoint_iff_nonempty_inter] at h
      obtain ⟨d', d'u, ad', hd'⟩ := hu.prop.2.2 a hat c hc h
      obtain ⟨i, hi⟩ := hcon d' d'u ad'
      exact (hi.trans_le (hd' i)).false
    let A : Set ι := {a' | a' ∈ t ∧ ∀ c ∈ u, Disjoint (B a') (B c)}
    have hA_ne : A.Nonempty := ⟨a, hat, a_disj⟩
    have hbdd_i : ∀ i : Fin d, BddAbove ((fun c ↦ r c i) '' A) := fun i ↦
      ⟨R, by rintro _ ⟨c, hc, rfl⟩; exact hR c hc.1 i⟩
    have hchoose : ∀ i : Fin d, ∃ c ∈ A, sSup ((fun c ↦ r c i) '' A) / 2 ≤ r c i := fun i ↦ by
      let m := sSup ((fun c ↦ r c i) '' A)
      have hm_pos : 0 < m :=
        (hr_pos a hat i).trans_le (le_csSup (hbdd_i i) (mem_image_of_mem _ ⟨hat, a_disj⟩))
      obtain ⟨_, ⟨c, hcA, rfl⟩, hy⟩ :=
        exists_lt_of_lt_csSup (hA_ne.image _) (by linarith : m / 2 < m)
      exact ⟨c, hcA, hy.le⟩
    choose f hfA hf_ge using hchoose
    let S : Finset ι := Finset.univ.image f
    have hS_sub : (S : Set ι) ⊆ t := fun c hc ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc; exact (hfA i).1
    obtain ⟨a', ha'S, ha'_max⟩ :=
      exists_max_of_uniformInSize huni (Finset.univ_nonempty.image f) hS_sub
    obtain ⟨i_wit, -, rfl⟩ := Finset.mem_image.mp ha'S
    have ha'A : f i_wit ∈ A := hfA i_wit
    have ha'_two : ∀ c ∈ A, ∀ i : Fin d, r c i ≤ 2 * r (f i_wit) i := fun c hc i ↦ by
      have hle_sup := le_csSup (hbdd_i i) (mem_image_of_mem _ hc)
      have hfi_le := ha'_max (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i)) i
      linarith [hf_ge i]
    have ha'_ne : (B (f i_wit)).Nonempty :=
      ⟨x (f i_wit), mem_rectBall_iff.mpr fun i ↦ Metric.mem_ball_self (hr_pos _ ha'A.1 i)⟩
    refine (fun H ↦ ha'_ne.ne_empty (disjoint_self.1 (ha'A.2 _ H))) (hu.mem_of_prop_insert
      ⟨insert_subset_iff.mpr ⟨ha'A.1, hu.prop.1⟩, hu.prop.2.1.insert fun b bu _ ↦ ha'A.2 b bu,
        fun c ct b ba'u hcb ↦ ?_⟩)
    by_cases! H : ∃ d' ∈ u, (B c ∩ B d').Nonempty
    · obtain ⟨d', d'u, hd'⟩ := H
      obtain ⟨d'', d''u, hd''⟩ := hu.prop.2.2 c ct d' d'u hd'
      exact ⟨d'', mem_insert_of_mem _ d''u, hd''⟩
    · simp only [← disjoint_iff_inter_eq_empty] at H
      rcases mem_insert_iff.mp ba'u with rfl | H'
      · exact ⟨f i_wit, mem_insert _ _, hcb, ha'_two c ⟨ct, H⟩⟩
      · exact ((not_disjoint_iff_nonempty_inter.mpr hcb) (H _ H')).elim
  refine ⟨u, hu.prop.1, hu.prop.2.1, iUnion₂_subset fun a hat ↦ ?_⟩
  obtain ⟨b, hbu, ⟨z, hza, hzb⟩, hrad⟩ := hcov a hat
  refine Subset.trans ?_ (subset_biUnion_of_mem hbu)
  intro y hya
  rw [mem_rectBall_iff] at hza hzb hya ⊢
  intro i; rw [Metric.mem_ball]
  have h1 : dist (y i) (x a i) < r a i := Metric.mem_ball.mp (hya i)
  have h2 : dist (z i) (x a i) < r a i := Metric.mem_ball.mp (hza i)
  have h3 : dist (z i) (x b i) < r b i := Metric.mem_ball.mp (hzb i)
  have htri : dist (y i) (x b i) ≤
      dist (y i) (x a i) + dist (z i) (x a i) + dist (z i) (x b i) :=
    (dist_triangle _ (z i) _).trans (add_le_add_left (dist_triangle_right (y i) (z i) (x a i)) _)
  linarith [hrad i]

end UniformRectCovering

end Papers.arxiv_2303_17134
