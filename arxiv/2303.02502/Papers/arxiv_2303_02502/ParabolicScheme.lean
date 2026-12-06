module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.HolderNorm

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Spatial Discretization Grid, Fractional `p`-Laplace Scheme Weights, and `ℓ^∞` Well-Posedness

Uniform lattice `hℤ^d`, half-open cubes `Q_α^h`, fractional `p`-Laplacian tail weights
`W_{α,1}, W_{α,2}` and scheme weights `ω_α`, nonlocal discrete operators `-(-\Delta)_{p,i}^{s,h}`
and `\mathcal{L}_h`, moment scale `S_ν(r)` with the `r → 1⁻` counterexample and sharp repaired
bounds, bounded Hölder data predicates, and `ℓ^∞` well-posedness for the explicit parabolic scheme.

## Main declarations
* `gridPoint`, `gridCube`, `gridBallFinset`,
  `tailWeightInt`, `tailWeightMid`, `schemeWeightInt`,
  `schemeWeightMid`, `IsSchemeWeightFamily`.
* `discreteNonlocalOp`, `negDiscreteFracPLapInt`,
  `negDiscreteFracPLapMid`, `discreteFracPLapInt`,
  `discreteFracPLapMid`, `weightMomentScale`,
  `not_lem_propwe_verbatim_near_one`, `weightSumConst`,
  `weightSumConst_spec`.
* `supNorm`, `holderSeminorm`, `IsBoundedHolderData`,
  `dataConst`, `holderModulus`, `timeGridPoint`,
  `IsBoundedGridSeq`, `gridSupNorm`, `discreteGridOp`,
  `IsGridSchemeSol`, `gridSchemeSol`,
  `existsUnique_bounded_gridSchemeSol`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Subsection 2.2 (lines 481–490), Eq. (2.17) (lines 554–558), Lemma 5.1 (lines 1379–1388), and
  Lemma 5.2 / Eq. (5.1) (lines 1421–1428).

## Formalization notes
* At `ν = s * p` in Lemma 5.1(b), `S_ν(r) = |log r| → 0` as `r → 1⁻` while `α = 1`
  at `h = r / 4` gives `1 / 8` (`not_lem_propwe_verbatim_near_one`). Repaired with
  `1 + |log r|` on `(0, 1)` and with `S_ν(r)` on `(0, r₀]` for every `r₀ ∈ (0, 1)`.
-/

public section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2303_02502

open TauCeti TauCeti.PDE

/-! ### Section 1: Uniform Spatial Grid `hℤ^d` and Half-Open Cubes `Q_α^h` -/
section SpatialGrid
variable {d : ℕ}
/-- Uniform spatial grid point `y_α^h = h α ∈ ℝ^d` associated to `h : ℝ` and `α : Fin d → ℤ`. -/
def gridPoint (h : ℝ) (α : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ h * (α i : ℝ))
theorem gridPoint_def (h : ℝ) (α : Fin d → ℤ) :
    gridPoint h α = WithLp.toLp 2 (fun i ↦ h * (α i : ℝ)) := by rfl
@[simp, grind =] theorem gridPoint_apply (h : ℝ) (α : Fin d → ℤ) (i : Fin d) :
    gridPoint h α i = h * (α i : ℝ) := by rfl
@[simp, grind =] theorem gridPoint_zero (h : ℝ) : gridPoint h (0 : Fin d → ℤ) = 0 := by ext i; simp
@[simp, grind =] theorem gridPoint_neg (h : ℝ) (α : Fin d → ℤ) :
    gridPoint h (-α) = -gridPoint h α := by ext i; simp
/-- Additivity of `gridPoint h` in the lattice multi-index `α`. -/
theorem gridPoint_add (h : ℝ) (α β : Fin d → ℤ) :
    gridPoint h (α + β) = gridPoint h α + gridPoint h β := by ext i; simp [mul_add]
/-- Subtractivity of `gridPoint h` in the lattice multi-index `α`. -/
theorem gridPoint_sub (h : ℝ) (α β : Fin d → ℤ) :
    gridPoint h (α - β) = gridPoint h α - gridPoint h β := by ext i; simp [mul_sub]
/-- Euclidean norm of `gridPoint h α` in terms of the integer coordinate squares. -/
theorem norm_gridPoint (h : ℝ) (α : Fin d → ℤ) :
    ‖gridPoint h α‖ = |h| * Real.sqrt (∑ i : Fin d, (α i : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖gridPoint h α i‖ ^ 2 = h ^ 2 * ∑ i : Fin d, (α i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gridPoint_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq_eq_abs]
/-- For `h ≠ 0`, `gridPoint h α = 0` if and only if `α = 0`. -/
@[simp] theorem gridPoint_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {α : Fin d → ℤ} :
    gridPoint h α = 0 ↔ α = 0 := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun hα ↦ by simp [hα]⟩
  simpa [gridPoint_apply, hh] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h0
/-- For `0 ≤ h` and `α ≠ 0`, `h ≤ ‖gridPoint h α‖`. -/
theorem le_norm_gridPoint_of_ne_zero {h : ℝ} (hh : 0 ≤ h) {α : Fin d → ℤ} (hα : α ≠ 0) :
    h ≤ ‖gridPoint h α‖ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, α i ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  have h1 : (1 : ℝ) ≤ |(α i₀ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi₀
  have hsum : (1 : ℝ) ≤ ∑ i : Fin d, (α i : ℝ) ^ 2 :=
    (by nlinarith [sq_abs (α i₀ : ℝ)] : (1 : ℝ) ≤ (α i₀ : ℝ) ^ 2).trans
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (α i : ℝ)) (Finset.mem_univ i₀))
  rw [norm_gridPoint, abs_of_nonneg hh]
  exact le_mul_of_one_le_right hh (Real.one_le_sqrt.mpr hsum)
/-- Half-open spatial cube `Q_α^h = y_α^h + (h / 2) [-1, 1)^d` centered at `gridPoint h α`. -/
def gridCube (h : ℝ) (α : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, h * (α i : ℝ) - h / 2 ≤ y i ∧ y i < h * (α i : ℝ) + h / 2}
theorem gridCube_def (h : ℝ) (α : Fin d → ℤ) : gridCube h α =
    {y | ∀ i : Fin d, h * (α i : ℝ) - h / 2 ≤ y i ∧ y i < h * (α i : ℝ) + h / 2} := by rfl
@[simp, grind =] theorem mem_gridCube_iff {h : ℝ} {α : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ gridCube h α ↔
      ∀ i : Fin d, h * (α i : ℝ) - h / 2 ≤ y i ∧ y i < h * (α i : ℝ) + h / 2 := by rfl
/-- Every half-open grid cube `gridCube h α` is Borel measurable. -/
theorem measurableSet_gridCube (h : ℝ) (α : Fin d → ℤ) : MeasurableSet (gridCube h α) := by
  have heq : gridCube h α = ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹'
      Set.Ico (h * (α i : ℝ) - h / 2) (h * (α i : ℝ) + h / 2) := by ext y; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable measurableSet_Ico
/-- Translation formula `∫ y in gridCube h α, g y = ∫ z in gridCube h 0, g (y_α + z)`. -/
theorem setIntegral_gridCube_eq_zero (h : ℝ) (α : Fin d → ℤ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y in gridCube h α, g y = ∫ z in gridCube h 0, g (gridPoint h α + z) := by
  have hpre : (fun z ↦ gridPoint h α + z) ⁻¹' gridCube h α = gridCube h 0 := by
    ext z; simp only [mem_preimage, mem_gridCube_iff, PiLp.add_apply, gridPoint_apply,
      Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← (measurePreserving_add_left volume (gridPoint h α)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (gridPoint h α)).measurableEmbedding, hpre]
/-- Pairwise disjointness of the half-open cubes `gridCube h α` for `0 < h`. -/
theorem pairwise_disjoint_gridCube {h : ℝ} (hh : 0 < h) :
    Pairwise (Disjoint on (gridCube h : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))) := by
  intro α β hαβ; rw [Function.onFun, Set.disjoint_left]; intro y hyα hyβ
  obtain ⟨i, hi⟩ : ∃ i : Fin d, α i ≠ β i := by
    by_contra hall; push Not at hall; exact hαβ (funext hall)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [(hyα i).2, (hyβ i).1, mul_le_mul_of_nonneg_left hle hh.le]
  · have hle : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [(hyβ i).2, (hyα i).1, mul_le_mul_of_nonneg_left hle hh.le]
/-- The half-open cubes `gridCube h α` partition `EuclideanSpace ℝ (Fin d)` when `0 < h`. -/
theorem iUnion_gridCube {h : ℝ} (hh : 0 < h) :
    (⋃ α : Fin d → ℤ, gridCube h α) = Set.univ := by
  ext y; simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌊y i / h + 1 / 2⌋, fun i ↦ ?_⟩
  have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y i / h + 1 / 2)) hh.le
  have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y i / h + 1 / 2)) hh
  have heq : h * (y i / h + 1 / 2) = y i + h / 2 := by field_simp [hh.ne']
  constructor <;> linarith
/-- Lebesgue volume of `gridCube h α` in `ℝ≥0∞` equals `ENNReal.ofReal (h ^ d)` for `0 ≤ h`. -/
theorem volume_gridCube {h : ℝ} (hh : 0 ≤ h) (α : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h α) = ENNReal.ofReal (h ^ d) := by
  have htoLp : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' gridCube h α =
      Set.pi Set.univ (fun i ↦ Set.Ico (h * (α i : ℝ) - h / 2) (h * (α i : ℝ) + h / 2)) := by
    ext y; simp
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_gridCube h α).nullMeasurableSet, htoLp, Real.volume_pi_Ico]
  have hsub (i : Fin d) : (h * (α i : ℝ) + h / 2) - (h * (α i : ℝ) - h / 2) = h := by ring
  simp_rw [hsub]; simp [ENNReal.ofReal_pow hh]
/-- Real-valued Lebesgue volume of `gridCube h α` equals `h ^ d` for `0 ≤ h`. -/
theorem volume_real_gridCube {h : ℝ} (hh : 0 ≤ h) (α : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (gridCube h α) = h ^ d := by
  rw [measureReal_def, volume_gridCube hh α, ENNReal.toReal_ofReal (pow_nonneg hh d)]
/-- Euclidean offset bound `‖y - gridPoint h α‖ ≤ (√d / 2) * h` for every `y ∈ gridCube h α`. -/
theorem norm_sub_gridPoint_le_of_mem_gridCube {h : ℝ} {α : Fin d → ℤ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ gridCube h α) :
    ‖y - gridPoint h α‖ ≤ (Real.sqrt d / 2) * h := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (y - gridPoint h α) 0]; simp
  have hh : 0 ≤ h := by have hi := hy ⟨0, hd⟩; linarith
  have hcoord (i : Fin d) : ‖(y - gridPoint h α) i‖ ^ 2 ≤ (h / 2) ^ 2 := by
    have hi := hy i; rw [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]
    have habs : |y i - h * (α i : ℝ)| ≤ h / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (y i - h * (α i : ℝ))]
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (Real.sqrt d / 2) * h = (Real.sqrt d * h) / 2 by ring,
    div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
/-- Unconditional lower norm bound `‖gridPoint h α‖ / 2 ≤ ‖y‖` for every `y ∈ gridCube h α`. -/
theorem norm_gridPoint_div_two_le_norm_of_mem_gridCube {h : ℝ} (hh : 0 ≤ h) {α : Fin d → ℤ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ gridCube h α) :
    ‖gridPoint h α‖ / 2 ≤ ‖y‖ := by
  have hcoord (i : Fin d) : (‖gridPoint h α i‖ / 2) ^ 2 ≤ ‖y i‖ ^ 2 := by
    have hi := hy i; rw [gridPoint_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rcases lt_trichotomy (α i) 0 with hneg | h0 | hpos
    · have hk : (α i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hh (by linarith)),
        abs_of_nonpos (by nlinarith [hi.2.le])]; nlinarith [hi.2.le]
    · simp [h0]
    · have hk : (1 : ℝ) ≤ (α i : ℝ) := by exact_mod_cast hpos
      rw [abs_of_nonneg (mul_nonneg hh (by linarith)), abs_of_nonneg (by nlinarith [hi.1])]
      nlinarith [hi.1]
  have hsq : (‖gridPoint h α‖ / 2) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [div_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_div]
    exact (Finset.sum_congr rfl fun _ _ ↦ (div_pow _ _ _).symm).trans_le
      (Finset.sum_le_sum fun i _ ↦ hcoord i)
  nlinarith [norm_nonneg (gridPoint h α), norm_nonneg y]
/-- For `0 < h` and `α ≠ 0`, every `y ∈ gridCube h α` satisfies `h / 2 ≤ ‖y‖`. -/
theorem half_le_norm_of_mem_gridCube {h : ℝ} (hh : 0 < h) {α : Fin d → ℤ} (hα : α ≠ 0)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ gridCube h α) : h / 2 ≤ ‖y‖ :=
  (div_le_div_of_nonneg_right (le_norm_gridPoint_of_ne_zero hh.le hα) zero_le_two).trans
    (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy)
/-- For `1 ≤ d`, `0 ≤ h`, and `y ∈ gridCube h α`, `‖gridPoint h α‖ / (2 * √d) ≤ ‖y‖`. -/
theorem div_two_mul_sqrt_le_norm_of_mem_gridCube (hd : 1 ≤ d) {h : ℝ} (hh : 0 ≤ h)
    {α : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ gridCube h α) :
    ‖gridPoint h α‖ / (2 * Real.sqrt d) ≤ ‖y‖ := by
  have hsqrt : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_two (by linarith)).trans
    (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh hy)
/-- Upper norm comparison `‖y‖ ≤ (1 + √d / 2) * ‖gridPoint h α‖` on `gridCube h α` for `α ≠ 0`. -/
theorem norm_le_mul_norm_gridPoint_of_mem_gridCube {h : ℝ} (hh : 0 ≤ h) {α : Fin d → ℤ}
    (hα : α ≠ 0) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ gridCube h α) :
    ‖y‖ ≤ (1 + Real.sqrt d / 2) * ‖gridPoint h α‖ := by
  rw [show y = gridPoint h α + (y - gridPoint h α) by abel_nf]
  exact ((norm_add_le _ _).trans (add_le_add_right (norm_sub_gridPoint_le_of_mem_gridCube hy)
    _)).trans ((add_le_add_right (mul_le_mul_of_nonneg_left (le_norm_gridPoint_of_ne_zero hh hα)
      (by positivity)) _).trans_eq (by ring))
/-- Finiteness of `{α : Fin d → ℤ | gridPoint h α ∈ Metric.ball 0 r}` for `0 < h`. -/
theorem finite_gridPoint_mem_ball {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ({α : Fin d → ℤ | gridPoint h α ∈ Metric.ball 0 r}).Finite := by
  refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-⌈|r| / h⌉) ⌈|r| / h⌉).finite_toSet.subset
    fun α hα ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have hlt : ‖gridPoint h α‖ < r := by simpa using hα
  have hi : |h * (α i : ℝ)| ≤ |r| := (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le _ i).trans (hlt.le.trans (le_abs_self r)))
  rw [abs_mul, abs_of_pos hh] at hi
  have habs := abs_le.mp (((le_div_iff₀' hh).mpr hi).trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
/-- Finite lattice ball `{α ∈ ℤ^d | gridPoint h α ∈ ball 0 r}` when `0 < h` (`∅` otherwise). -/
def gridBallFinset (h r : ℝ) : Finset (Fin d → ℤ) :=
  if hh : 0 < h then (finite_gridPoint_mem_ball hh r).toFinset else ∅
theorem gridBallFinset_def (h r : ℝ) : gridBallFinset (d := d) h r =
    if hh : 0 < h then (finite_gridPoint_mem_ball hh r).toFinset else ∅ := by rfl
@[simp, grind =] theorem mem_gridBallFinset_iff {h : ℝ} (hh : 0 < h) {r : ℝ} {α : Fin d → ℤ} :
    α ∈ gridBallFinset h r ↔ gridPoint h α ∈ Metric.ball 0 r := by simp [gridBallFinset_def, hh]
/-- Volume-packing bound `(#{y_α ∈ B_r}) * h^d ≤ |B_{r + (√d / 2) h}|` for `0 < h`. -/
theorem card_gridBallFinset_mul_le_volume_ball {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ((gridBallFinset (d := d) h r).card : ℝ) * h ^ d ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Metric.ball 0 (r + (Real.sqrt d / 2) * h)) := by
  set S := gridBallFinset (d := d) h r
  have hsub : (⋃ α ∈ S, gridCube h α) ⊆ Metric.ball 0 (r + (Real.sqrt d / 2) * h) := by
    intro y hy; rcases mem_iUnion₂.mp hy with ⟨α, hαS, hyα⟩
    have hα : ‖gridPoint h α‖ < r := by simpa using (mem_gridBallFinset_iff hh).mp hαS
    rw [mem_ball_zero_iff, show y = gridPoint h α + (y - gridPoint h α) by abel_nf]
    exact (norm_add_le _ _).trans_lt
      (add_lt_add_of_lt_of_le hα (norm_sub_gridPoint_le_of_mem_gridCube hyα))
  have hle := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hsub
  rw [measure_biUnion_finset ((pairwise_disjoint_gridCube hh).set_pairwise _)
    (fun α _ ↦ measurableSet_gridCube h α)] at hle
  simp_rw [volume_gridCube hh.le] at hle
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
  rw [measureReal_def,
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh.le d))]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne hle
end SpatialGrid

/-! ### Section 2: Tail Weights, Scheme Weights, and Discrete Fractional `p`-Laplace Operators -/
section WeightsAndOperators
variable {d : ℕ}
private theorem volume_coord_eq_const_zero (i : Fin d) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | y i = c} = 0 := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun j ↦ if j = i then ({c} : Set ℝ) else Set.univ
  have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton c; exact MeasurableSet.univ]
  have hpre : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' S = {y | y i = c} := by
    ext y; simp only [S, mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h ↦ by simpa using h i, fun h j ↦ by split_ifs with hj <;> simp [hj, h]⟩
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
private theorem neg_preimage_gridCube_ae_eq (h : ℝ) (α : Fin d → ℤ) :
    ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' gridCube h (-α)) =ᵐ[volume] gridCube h α := by
  rw [ae_eq_set]; constructor
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h * (α i : ℝ) + h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero i _)
    rcases hy with ⟨hA, hB⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hB; obtain ⟨i, hi⟩ := hB; have hiA := hA i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith) (hi (by linarith))⟩
  · refine measure_mono_null (t := ⋃ i : Fin d, {y | y i = h * (α i : ℝ) - h / 2}) (fun y hy ↦ ?_)
      (measure_iUnion_null fun i ↦ volume_coord_eq_const_zero i _)
    rcases hy with ⟨hB, hA⟩; simp only [mem_preimage, mem_gridCube_iff, Pi.neg_apply,
      Int.cast_neg, mul_neg, PiLp.neg_apply] at hA hB
    push Not at hA; obtain ⟨i, hi⟩ := hA; have hiB := hB i
    exact mem_iUnion.mpr ⟨i, le_antisymm (by linarith [hi (by linarith)]) hiB.1⟩
private theorem integrableOn_norm_rpow_annulus {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (β : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ β)
      (Metric.ball 0 R₂ \ Metric.closedBall 0 R₁) volume := by
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.ball 0 R₂ \ Metric.closedBall 0 R₁) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  rcases le_or_gt R₂ R₁ with hle | _
  · rw [show Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁ = ∅ by
      ext y; simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
        mem_empty_iff_false, iff_false, not_and]; intro hy; linarith]; exact integrableOn_empty
  · refine Measure.integrableOn_of_bounded hfin.ne
      ((measurable_norm.pow_const β).aestronglyMeasurable) (M := max (R₁ ^ β) (R₂ ^ β)) ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.diff
      isClosed_closedBall.measurableSet)] with y hy
    have hy1 : R₁ < ‖y‖ := by simpa using hy.2
    have hy2 : ‖y‖ < R₂ := by simpa using hy.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hR₁.trans hy1).le β)]
    rcases le_total 0 β with hβ | hβ <;> [exact (Real.rpow_le_rpow (hR₁.trans hy1).le hy2.le
      hβ).trans (le_max_right _ _); exact (Real.rpow_le_rpow_of_nonpos hR₁ hy1.le hβ).trans
      (le_max_left _ _)]
/-- Integrability of `y ↦ (‖y‖ ^ q)⁻¹` on any non-origin cube `gridCube h α`. -/
theorem integrableOn_inv_norm_rpow_gridCube {h : ℝ} (hh : 0 < h) {α : Fin d → ℤ} (hα : α ≠ 0)
    (q : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ q)⁻¹) (gridCube h α) volume := by
  have hsub : gridCube h α ⊆ Metric.ball 0 ((1 + Real.sqrt d / 2) * ‖gridPoint h α‖ + 1) \
      Metric.closedBall 0 (h / 3) := fun y hy ↦ ⟨mem_ball_zero_iff.mpr
    ((norm_le_mul_norm_gridPoint_of_mem_gridCube hh.le hα hy).trans_lt (by linarith)),
    by rw [mem_closedBall_zero_iff, not_le]; linarith [half_le_norm_of_mem_gridCube hh hα hy]⟩
  exact ((integrableOn_norm_rpow_annulus (by positivity) (-q)).mono_set hsub).congr_fun
    (fun y _ ↦ Real.rpow_neg (norm_nonneg y) q) (measurableSet_gridCube h α)

/-- Cell-integrated fractional tail weight `W_{α,1} = ∫_{Q_α^h} (‖y‖ ^ (d + s * p))⁻¹ dy`. -/
def tailWeightInt (s p h : ℝ) (α : Fin d → ℤ) : ℝ :=
  ∫ y in gridCube h α, (‖y‖ ^ ((d : ℝ) + s * p))⁻¹
theorem tailWeightInt_def (s p h : ℝ) (α : Fin d → ℤ) :
    tailWeightInt s p h α = ∫ y in gridCube h α, (‖y‖ ^ ((d : ℝ) + s * p))⁻¹ := by rfl
@[simp, grind =] theorem tailWeightInt_neg (s p h : ℝ) (α : Fin d → ℤ) :
    tailWeightInt s p h (-α) = tailWeightInt s p h α := by
  rw [tailWeightInt_def, tailWeightInt_def]
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding]
  simp_rw [norm_neg]; exact setIntegral_congr_set (neg_preimage_gridCube_ae_eq h α)
/-- `tailWeightInt` is always nonnegative. -/
theorem tailWeightInt_nonneg (s p h : ℝ) (α : Fin d → ℤ) : 0 ≤ tailWeightInt s p h α :=
  setIntegral_nonneg (measurableSet_gridCube h α) fun y _ ↦
    inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)

/-- Midpoint fractional tail weight `W_{α,2} = h ^ d / ‖gridPoint h α‖ ^ (d + s * p)`. -/
def tailWeightMid (s p h : ℝ) (α : Fin d → ℤ) : ℝ :=
  h ^ d / ‖gridPoint h α‖ ^ ((d : ℝ) + s * p)
theorem tailWeightMid_def (s p h : ℝ) (α : Fin d → ℤ) :
    tailWeightMid s p h α = h ^ d / ‖gridPoint h α‖ ^ ((d : ℝ) + s * p) := by rfl
@[simp, grind =] theorem tailWeightMid_neg (s p h : ℝ) (α : Fin d → ℤ) :
    tailWeightMid s p h (-α) = tailWeightMid s p h α := by simp [tailWeightMid_def]
/-- `tailWeightMid` is nonnegative whenever `0 ≤ h`. -/
theorem tailWeightMid_nonneg {h : ℝ} (hh : 0 ≤ h) (s p : ℝ) (α : Fin d → ℤ) :
    0 ≤ tailWeightMid s p h α :=
  div_nonneg (pow_nonneg hh d) (Real.rpow_nonneg (norm_nonneg _) _)
/-- Pointwise comparison `tailWeightMid ≤ (1 + √d / 2) ^ (d + s * p) * tailWeightInt`. -/
theorem tailWeightMid_le_mul_tailWeightInt {s p h : ℝ} (hh : 0 < h)
    (hsp : 0 ≤ (d : ℝ) + s * p) {α : Fin d → ℤ} (hα : α ≠ 0) :
    tailWeightMid s p h α ≤
      (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p) * tailWeightInt s p h α := by
  let q := (d : ℝ) + s * p; let κ := 1 + Real.sqrt d / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hnorm_pos : 0 < ‖gridPoint h α‖ := hh.trans_le (le_norm_gridPoint_of_ne_zero hh.le hα)
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d))) (gridCube h α) ≠ ⊤ := by
    rw [volume_gridCube hh.le]; exact ENNReal.ofReal_ne_top
  rw [tailWeightMid_def, show h ^ d / ‖gridPoint h α‖ ^ q =
      ∫ _ in gridCube h α, (‖gridPoint h α‖ ^ q)⁻¹ by
    rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh.le α, div_eq_mul_inv],
    tailWeightInt_def, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_const hfin)
    ((integrableOn_inv_norm_rpow_gridCube hh hα q).const_mul _) (measurableSet_gridCube h α)
    fun y hy ↦ ?_
  have hy_pos : 0 < ‖y‖ := (half_pos hh).trans_le (half_le_norm_of_mem_gridCube hh hα hy)
  have hle := Real.rpow_le_rpow hy_pos.le
    (norm_le_mul_norm_gridPoint_of_mem_gridCube hh.le hα hy) hsp
  rw [Real.mul_rpow hκ_pos.le hnorm_pos.le] at hle
  rw [show (‖gridPoint h α‖ ^ q)⁻¹ = κ ^ q * (κ ^ q * ‖gridPoint h α‖ ^ q)⁻¹ by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hκ_pos q).ne', one_mul]]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.rpow_pos_of_pos hy_pos q) hle) (Real.rpow_nonneg hκ_pos.le q)

/-- First scheme weight family `ω_α` using `tailWeightInt` (`W_{α,1}`) in the exterior. -/
def schemeWeightInt (s p h r : ℝ) (α : Fin d → ℤ) : ℝ :=
  if α = 0 then 0 else if ‖gridPoint h α‖ < |r| then
    ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p)) else tailWeightInt s p h α
theorem schemeWeightInt_def (s p h r : ℝ) (α : Fin d → ℤ) : schemeWeightInt s p h r α =
    if α = 0 then 0 else if ‖gridPoint h α‖ < |r| then
      ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p))
    else tailWeightInt s p h α := by rfl
@[simp, grind =] theorem schemeWeightInt_zero (s p h r : ℝ) :
    schemeWeightInt s p h r (0 : Fin d → ℤ) = 0 := by simp [schemeWeightInt_def]
@[simp, grind =] theorem schemeWeightInt_neg (s p h r : ℝ) (α : Fin d → ℤ) :
    schemeWeightInt s p h r (-α) = schemeWeightInt s p h r α := by simp [schemeWeightInt_def]

/-- Second scheme weight family `ω_α` using `tailWeightMid` (`W_{α,2}`) in the exterior. -/
def schemeWeightMid (s p h r : ℝ) (α : Fin d → ℤ) : ℝ :=
  if α = 0 then 0 else if ‖gridPoint h α‖ < |r| then
    ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p)) else tailWeightMid s p h α
theorem schemeWeightMid_def (s p h r : ℝ) (α : Fin d → ℤ) : schemeWeightMid s p h r α =
    if α = 0 then 0 else if ‖gridPoint h α‖ < |r| then
      ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p))
    else tailWeightMid s p h α := by rfl
@[simp, grind =] theorem schemeWeightMid_zero (s p h r : ℝ) :
    schemeWeightMid s p h r (0 : Fin d → ℤ) = 0 := by simp [schemeWeightMid_def]
@[simp, grind =] theorem schemeWeightMid_neg (s p h r : ℝ) (α : Fin d → ℤ) :
    schemeWeightMid s p h r (-α) = schemeWeightMid s p h r α := by simp [schemeWeightMid_def]

/-- Nonnegativity of `schemeWeightInt` for `s < 1`, `0 < p`, `0 ≤ h`, and `0 < r`. -/
theorem schemeWeightInt_nonneg {s p h r : ℝ} (hs₁ : s < 1) (hp : 0 < p) (hh : 0 ≤ h)
    (hr : 0 < r) (α : Fin d → ℤ) : 0 ≤ schemeWeightInt s p h r α := by
  rw [schemeWeightInt_def]; split_ifs <;> [exact le_rfl;
    exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg hp.le (sub_pos.mpr hs₁).le))
      (div_nonneg (pow_nonneg hh d) (Real.rpow_nonneg hr.le _));
    exact tailWeightInt_nonneg s p h α]
/-- Nonnegativity of `schemeWeightMid` for `s < 1`, `0 < p`, `0 ≤ h`, and `0 < r`. -/
theorem schemeWeightMid_nonneg {s p h r : ℝ} (hs₁ : s < 1) (hp : 0 < p) (hh : 0 ≤ h)
    (hr : 0 < r) (α : Fin d → ℤ) : 0 ≤ schemeWeightMid s p h r α := by
  rw [schemeWeightMid_def]; split_ifs <;> [exact le_rfl;
    exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg hp.le (sub_pos.mpr hs₁).le))
      (div_nonneg (pow_nonneg hh d) (Real.rpow_nonneg hr.le _));
    exact tailWeightMid_nonneg hh s p α]
/-- Pointwise comparison `schemeWeightMid ≤ (1 + √d / 2) ^ (d + s * p) * schemeWeightInt`. -/
theorem schemeWeightMid_le_mul_schemeWeightInt {s p h r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 0 < p) (hh : 0 < h) (hr : 0 < r) (α : Fin d → ℤ) :
    schemeWeightMid s p h r α ≤
      (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p) * schemeWeightInt s p h r α := by
  have hsp : 0 ≤ (d : ℝ) + s * p := by positivity
  have hκ : 1 ≤ (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hsp
  rw [schemeWeightMid_def, schemeWeightInt_def]; split_ifs with h0 <;> [simp;
    exact le_mul_of_one_le_left (mul_nonneg (div_nonneg (by positivity)
      (mul_nonneg hp.le (sub_pos.mpr hs₁).le))
      (div_nonneg (pow_nonneg hh.le d) (Real.rpow_nonneg hr.le _))) hκ;
    exact tailWeightMid_le_mul_tailWeightInt hh hsp h0]
/-- Admissibility predicate `\textup{(A_ω)}`: `ω` agrees on `α ≠ 0` with `schemeWeightInt` or
`schemeWeightMid`. -/
def IsSchemeWeightFamily (s p h r : ℝ) (ω : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ α ≠ 0, ω α = schemeWeightInt s p h r α) ∨ (∀ α ≠ 0, ω α = schemeWeightMid s p h r α)
theorem isSchemeWeightFamily_def (s p h r : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    IsSchemeWeightFamily s p h r ω = ((∀ α ≠ 0, ω α = schemeWeightInt s p h r α) ∨
      (∀ α ≠ 0, ω α = schemeWeightMid s p h r α)) := by rfl
@[simp, grind =] theorem isSchemeWeightFamily_iff {s p h r : ℝ} {ω : (Fin d → ℤ) → ℝ} :
    IsSchemeWeightFamily s p h r ω ↔ (∀ α ≠ 0, ω α = schemeWeightInt s p h r α) ∨
      (∀ α ≠ 0, ω α = schemeWeightMid s p h r α) := by rfl
/-- `schemeWeightInt` satisfies `IsSchemeWeightFamily`. -/
theorem isSchemeWeightFamily_int (s p h r : ℝ) :
    IsSchemeWeightFamily (d := d) s p h r (schemeWeightInt s p h r) := Or.inl fun _ _ ↦ rfl
/-- `schemeWeightMid` satisfies `IsSchemeWeightFamily`. -/
theorem isSchemeWeightFamily_mid (s p h r : ℝ) :
    IsSchemeWeightFamily (d := d) s p h r (schemeWeightMid s p h r) := Or.inr fun _ _ ↦ rfl
/-- Symmetry and nonnegativity of scheme weights. -/
theorem IsSchemeWeightFamily.symm_and_nonneg {s p h r : ℝ} {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) (hs₁ : s < 1) (hp : 0 < p) (hh : 0 ≤ h) (hr : 0 < r)
    {α : Fin d → ℤ} (hα : α ≠ 0) : ω (-α) = ω α ∧ 0 ≤ ω α := by
  have hneg : -α ≠ 0 := neg_ne_zero.mpr hα
  rcases hω with hint | hmid
  · rw [hint (-α) hneg, hint α hα, schemeWeightInt_neg]
    exact ⟨rfl, schemeWeightInt_nonneg hs₁ hp hh hr α⟩
  · rw [hmid (-α) hneg, hmid α hα, schemeWeightMid_neg]
    exact ⟨rfl, schemeWeightMid_nonneg hs₁ hp hh hr α⟩
/-- Nonnegativity `0 ≤ ω α` for `α ≠ 0` under `IsSchemeWeightFamily`. -/
theorem IsSchemeWeightFamily.nonneg {s p h r : ℝ} {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) (hs₁ : s < 1) (hp : 0 < p) (hh : 0 ≤ h) (hr : 0 < r)
    {α : Fin d → ℤ} (hα : α ≠ 0) : 0 ≤ ω α := (hω.symm_and_nonneg hs₁ hp hh hr hα).2
/-- Pointwise upper bound `ω α ≤ (1 + √d / 2) ^ (d + s * p) * schemeWeightInt s p h r α`. -/
theorem IsSchemeWeightFamily.le_mul_schemeWeightInt {s p h r : ℝ} {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    (hh : 0 < h) (hr : 0 < r) {α : Fin d → ℤ} (hα : α ≠ 0) :
    ω α ≤ (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p) * schemeWeightInt s p h r α := by
  rcases hω with hint | hmid
  · rw [hint α hα]; exact le_mul_of_one_le_left (schemeWeightInt_nonneg hs₁ hp hh.le hr α)
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity))
  · rw [hmid α hα]; exact schemeWeightMid_le_mul_schemeWeightInt hs₀ hs₁ hp hh hr α
/-- Discrete nonlocal operator `\mathcal{L}_h φ(x) = ∑' α ≠ 0, J_p(φ(x + y_α^h) - φ(x)) ω_α`. -/
def discreteNonlocalOp (ω : (Fin d → ℤ) → ℝ) (p h : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' α : {α : Fin d → ℤ // α ≠ 0}, pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * ω α.1
theorem discreteNonlocalOp_def (ω : (Fin d → ℤ) → ℝ) (p h : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteNonlocalOp ω p h φ x = ∑' α : {α : Fin d → ℤ // α ≠ 0},
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * ω α.1 := by rfl
@[simp] theorem discreteNonlocalOp_const (ω : (Fin d → ℤ) → ℝ) (p h c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : discreteNonlocalOp ω p h (fun _ ↦ c) x = 0 := by
  simp [discreteNonlocalOp_def]
@[simp, grind =] theorem discreteNonlocalOp_neg (ω : (Fin d → ℤ) → ℝ) (p h : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteNonlocalOp ω p h (-φ) x = -discreteNonlocalOp ω p h φ x := by
  have hterm (α : {α : Fin d → ℤ // α ≠ 0}) :
      pLaplaceVec p ((-φ) (x + gridPoint h α.1) - (-φ) x) * ω α.1 =
        -(pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * ω α.1) := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (φ _) (φ x), pLaplaceVec_neg, neg_mul]
  rw [discreteNonlocalOp_def, discreteNonlocalOp_def]; simp_rw [hterm, tsum_neg]
/-- Negated discrete fractional `p`-Laplacian `-(-\Delta)_{p,1}^{s,h} φ(x)` (`W_{α,1}`). -/
def negDiscreteFracPLapInt (s p h r : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p)) *
      (∑' α : {α // gridPoint h α ∈ Metric.ball 0 r},
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) +
    ∑' α : {α // gridPoint h α ∉ Metric.ball 0 r},
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1
theorem negDiscreteFracPLapInt_def (s p h r : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    negDiscreteFracPLapInt s p h r φ x =
      ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p)) *
          (∑' α : {α // gridPoint h α ∈ Metric.ball 0 r},
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) +
        ∑' α : {α // gridPoint h α ∉ Metric.ball 0 r},
          pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightInt s p h α.1 := by rfl
/-- Negated discrete fractional `p`-Laplacian `-(-\Delta)_{p,2}^{s,h} φ(x)` (`W_{α,2}`). -/
def negDiscreteFracPLapMid (s p h r : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p)) *
      (∑' α : {α // gridPoint h α ∈ Metric.ball 0 r},
        pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) +
    ∑' α : {α // gridPoint h α ∉ Metric.ball 0 r},
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightMid s p h α.1
theorem negDiscreteFracPLapMid_def (s p h r : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    negDiscreteFracPLapMid s p h r φ x =
      ((p + (d : ℝ)) / (p * (1 - s))) * (h ^ d / r ^ ((d : ℝ) + s * p)) *
          (∑' α : {α // gridPoint h α ∈ Metric.ball 0 r},
            pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) +
        ∑' α : {α // gridPoint h α ∉ Metric.ball 0 r},
          pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * tailWeightMid s p h α.1 := by rfl
/-- Positive discrete fractional `p`-Laplacian `(-\Delta)_{p,1}^{s,h} φ(x)`. -/
def discreteFracPLapInt (s p h r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -negDiscreteFracPLapInt s p h r φ x
theorem discreteFracPLapInt_def (s p h r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteFracPLapInt s p h r φ x = -negDiscreteFracPLapInt s p h r φ x := by rfl
/-- Positive discrete fractional `p`-Laplacian `(-\Delta)_{p,2}^{s,h} φ(x)`. -/
def discreteFracPLapMid (s p h r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -negDiscreteFracPLapMid s p h r φ x
theorem discreteFracPLapMid_def (s p h r : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteFracPLapMid s p h r φ x = -negDiscreteFracPLapMid s p h r φ x := by rfl
private theorem discreteNonlocalOp_eq_split_of_summable {p h r : ℝ} (hr : 0 < r) (c : ℝ)
    (W ω : (Fin d → ℤ) → ℝ) (hω_in : ∀ α ≠ 0, ‖gridPoint h α‖ < r → ω α = c)
    (hω_out : ∀ α ≠ 0, ¬ ‖gridPoint h α‖ < r → ω α = W α)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hsum : Summable fun α : {α // α ≠ 0} ↦
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * ω α.1) :
    discreteNonlocalOp ω p h φ x =
      c * (∑' α : {α // gridPoint h α ∈ Metric.ball 0 r},
          pLaplaceVec p (φ (x + gridPoint h α.1) - φ x)) +
        ∑' α : {α // gridPoint h α ∉ Metric.ball 0 r},
          pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * W α.1 := by
  classical
  let A : Set {α : Fin d → ℤ // α ≠ 0} := {α | gridPoint h α.1 ∈ Metric.ball 0 r}
  rw [discreteNonlocalOp_def, ← hsum.tsum_subtype_add_tsum_subtype_compl (s := A)]; congr 1
  · have heq (z : A) : pLaplaceVec p (φ (x + gridPoint h z.1.1) - φ x) * ω z.1.1 =
        c * pLaplaceVec p (φ (x + gridPoint h z.1.1) - φ x) := by
      rw [hω_in z.1.1 z.1.2 (mem_ball_zero_iff.mp z.2), mul_comm]
    simp_rw [heq, tsum_mul_left]; congr 1
    let emb : A → {α : Fin d → ℤ // gridPoint h α ∈ Metric.ball 0 r} := fun z ↦ ⟨z.1.1, z.2⟩
    have hinj : Function.Injective emb := by rintro ⟨⟨u, _⟩, _⟩ ⟨⟨v, _⟩, _⟩ huv; cases huv; rfl
    refine hinj.tsum_eq
      (f := fun b ↦ pLaplaceVec p (φ (x + gridPoint h b.1) - φ x)) fun b hb ↦ ?_
    rw [Function.mem_support] at hb
    exact if h0 : b.1 = 0 then False.elim (hb (by simp [h0])) else ⟨⟨⟨b.1, h0⟩, b.2⟩, rfl⟩
  · let e : (Aᶜ : Set {α : Fin d → ℤ // α ≠ 0}) ≃ {α // gridPoint h α ∉ Metric.ball 0 r} :=
      ⟨fun z ↦ ⟨z.1.1, z.2⟩, fun z ↦ ⟨⟨z.1, fun h0 ↦ z.2 (by simp [h0, hr])⟩, z.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e.tsum_eq]; exact tsum_congr fun z ↦ by
      rw [hω_out z.1.1 z.1.2 (by simpa [A, mem_ball_zero_iff] using z.2)]; rfl
end WeightsAndOperators

/-! ### Section 3: Weight Growth Scale `S_ν(r)`, Counterexample, and Moment Bounds -/
section WeightMoments
/-- Moment growth scale `S_ν(r)` governing near-origin sums `∑_{0 < |y_α| < 1} |y_α|^ν ω_α`. -/
def weightMomentScale (s p ν r : ℝ) : ℝ :=
  if ν < s * p then r ^ (-s * p + ν) else if ν = s * p then |Real.log r| else 1
theorem weightMomentScale_def (s p ν r : ℝ) : weightMomentScale s p ν r =
    if ν < s * p then r ^ (-s * p + ν) else if ν = s * p then |Real.log r| else 1 := by rfl
/-- Subcritical case `ν < s * p`: `weightMomentScale s p ν r = r ^ (-s * p + ν)`. -/
theorem weightMomentScale_of_lt {s p ν : ℝ} (h : ν < s * p) (r : ℝ) :
    weightMomentScale s p ν r = r ^ (-s * p + ν) := by simp [weightMomentScale_def, h]
/-- Critical case `ν = s * p`: `weightMomentScale s p ν r = |Real.log r|`. -/
theorem weightMomentScale_of_eq {s p ν : ℝ} (h : ν = s * p) (r : ℝ) :
    weightMomentScale s p ν r = |Real.log r| := by simp [weightMomentScale_def, h]
/-- Supercritical case `s * p < ν`: `weightMomentScale s p ν r = 1`. -/
theorem weightMomentScale_of_gt {s p ν : ℝ} (h : s * p < ν) (r : ℝ) :
    weightMomentScale s p ν r = 1 := by simp [weightMomentScale_def, not_lt_of_gt h, h.ne']
/-- `weightMomentScale` is nonnegative whenever `0 ≤ r`. -/
theorem weightMomentScale_nonneg {r : ℝ} (hr : 0 ≤ r) (s p ν : ℝ) :
    0 ≤ weightMomentScale s p ν r := by
  rw [weightMomentScale_def]
  split_ifs <;> [exact Real.rpow_nonneg hr _; exact abs_nonneg _; exact zero_le_one]
/-- On `r ∈ (0, e⁻¹]`, `1 ≤ weightMomentScale s p ν r` for all `s, p, ν : ℝ`. -/
theorem one_le_weightMomentScale {r : ℝ} (hr : r ∈ Set.Ioc 0 (Real.exp (-1))) (s p ν : ℝ) :
    1 ≤ weightMomentScale s p ν r := by
  rcases hr with ⟨hr0, hre⟩; rw [weightMomentScale_def]; split_ifs with hlt
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0
      (hre.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by linarith)
  · exact (by linarith [show Real.log r ≤ -1 by simpa using Real.log_le_log hr0 hre] :
      1 ≤ -Real.log r).trans (neg_le_abs _)
  · exact le_rfl
private theorem finite_subtype_of_norm_gridPoint_lt {d : ℕ} {h : ℝ} (hh : 0 < h) (R : ℝ)
    {P : (Fin d → ℤ) → Prop} (hP : ∀ α, P α → ‖gridPoint h α‖ < R) :
    Finite {α : Fin d → ℤ // P α} :=
  ((finite_gridPoint_mem_ball hh R).subset fun α hα ↦ mem_ball_zero_iff.mpr (hP α hα)).to_subtype
/-- **Counterexample (`r → 1⁻`, `d = 1`, `p = 3`, `s = 1 / 3`, `ν = 1 = s * p`).** -/
theorem not_lem_propwe_verbatim_near_one :
    ¬ ∃ C ≥ (1 : ℝ), ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      h ≤ (Real.sqrt (1 : ℕ) / 2) * r →
        (∑' α : {α : Fin 1 → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1},
          ‖gridPoint h α.1‖ ^ (1 : ℝ) * schemeWeightMid (1 / 3) 3 h r α.1) ≤
          C * weightMomentScale (1 / 3) 3 1 r := by
  rintro ⟨C, hC, hbound⟩; let r : ℝ := Real.exp (-1 / (16 * C))
  have hneg : -1 / (16 * C) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hr_gt_half : (1 / 2 : ℝ) < r := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 16)
      (by linarith : (16 : ℝ) ≤ 16 * C)
    have hge : (-1 / 16 : ℝ) ≤ -1 / (16 * C) := by rw [neg_div, neg_div]; linarith
    have hexp : (15 / 16 : ℝ) < Real.exp (-1 / 16) := by
      linarith [Real.add_one_lt_exp (x := -1 / 16) (by norm_num)]
    exact (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (hexp.trans_le (Real.exp_le_exp.mpr hge))
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr hneg; have hr0 : 0 < r := by linarith
  let h : ℝ := r / 4; have hh_mem : h ∈ Set.Ioo 0 1 := ⟨by positivity, by dsimp [h]; linarith⟩
  have hspec := hbound h hh_mem r ⟨hr0, hr_lt_one⟩
    (by rw [Nat.cast_one, Real.sqrt_one]; dsimp [h]; linarith)
  let α₀ : Fin 1 → ℤ := fun _ ↦ 1
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [α₀] at this
  have hnorm_α₀ : ‖gridPoint h α₀‖ = h := by rw [norm_gridPoint, abs_of_pos hh_mem.1]; simp [α₀]
  let x₀ : {α : Fin 1 → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} :=
    ⟨α₀, hα₀_ne, hnorm_α₀.trans_lt hh_mem.2⟩
  have hfin : Finite {α : Fin 1 → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} :=
    finite_subtype_of_norm_gridPoint_lt hh_mem.1 1 fun _ hα ↦ hα.2
  have hsum_fin : Summable fun α : {α : Fin 1 → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} ↦
      ‖gridPoint h α.1‖ ^ (1 : ℝ) * schemeWeightMid (1 / 3) 3 h r α.1 := Summable.of_finite
  have hsingle := hsum_fin.le_tsum x₀ fun α _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (schemeWeightMid_nonneg (by norm_num) (by norm_num) hh_mem.1.le hr0 α.1)
  have hlhs : ‖gridPoint h x₀.1‖ ^ (1 : ℝ) * schemeWeightMid (1 / 3) 3 h r x₀.1 = 1 / 8 := by
    have hlt_r : ‖gridPoint h α₀‖ < |r| := by rw [hnorm_α₀, abs_of_pos hr0]; dsimp [h]; linarith
    change ‖gridPoint h α₀‖ ^ (1 : ℝ) * schemeWeightMid (1 / 3) 3 h r α₀ = 1 / 8
    rw [hnorm_α₀, Real.rpow_one, schemeWeightMid_def]
    simp only [hα₀_ne, ↓reduceIte, hlt_r, Nat.cast_one, pow_one,
      show (1 : ℝ) + (1 / 3) * 3 = 2 by ring, Real.rpow_two]
    dsimp [h]; field_simp [hr0.ne']; ring
  have hrhs : C * weightMomentScale (1 / 3) 3 1 r = 1 / 16 := by
    rw [weightMomentScale_of_eq (by norm_num)]
    simp only [r, Real.log_exp, abs_of_neg hneg]; field_simp [(by positivity : C ≠ 0)]
  linarith [hlhs ▸ hsingle.trans hspec, hrhs]

section FixedDimMoments
variable {d : ℕ}

private theorem integrableOn_inv_norm_rpow_compl_closedBall (hd : 1 ≤ d) {q R : ℝ}
    (hq : 0 < q) (hR : 0 < R) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ ((d : ℝ) + q))⁻¹)
      (Metric.closedBall 0 R)ᶜ volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (-((d : ℝ) + q)))
      (Metric.closedBall 0 R)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin]
    linarith
  exact h1.congr_fun (fun y _ ↦ Real.rpow_neg (norm_nonneg y) _)
    isClosed_closedBall.measurableSet.compl

private theorem integral_inv_norm_rpow_compl_closedBall (hd : 1 ≤ d) {q R : ℝ}
    (hq : 0 < q) (hR : 0 < R) :
    ∫ y in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        (‖y‖ ^ ((d : ℝ) + q))⁻¹ =
      ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / q) *
        R ^ (-q) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let f : ℝ → ℝ := (Set.Ioi R).indicator fun t ↦ t ^ (-((d : ℝ) + q))
  have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ ((d : ℝ) + q))⁻¹) = fun y ↦ f ‖y‖ := by
    ext y; by_cases hy : R < ‖y‖
    · have hm : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by simpa using hy
      have hyI : ‖y‖ ∈ Set.Ioi R := hy
      rw [indicator_of_mem hm]; dsimp [f]
      rw [indicator_of_mem hyI, ← Real.rpow_neg (norm_nonneg y)]
    · have hm : y ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by simpa using hy
      have hyI : ‖y‖ ∉ Set.Ioi R := hy
      rw [indicator_of_notMem hm]; dsimp [f]; rw [indicator_of_notMem hyI]
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl, hind,
    MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  have hrad_eq : Set.EqOn (fun t : ℝ ↦ t ^ (d - 1) • f t)
      ((Set.Ioi R).indicator fun t ↦ t ^ (-1 - q)) (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
    simp only [f, Set.indicator_apply, smul_eq_mul]; split_ifs with hI
    · rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add ht]
      congr 1; ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, max_eq_right hR.le,
    integral_Ioi_rpow_of_lt (by linarith : -1 - q < -1) hR]
  simp only [nsmul_eq_mul, smul_eq_mul, show -1 - q + 1 = -q by ring]; field_simp [hq.ne']
private theorem integral_norm_rpow_annulus (hd : 1 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (β : ℝ) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁, ‖y‖ ^ β =
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        ∫ t in R₁..R₂, t ^ ((d : ℝ) - 1 + β) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let f : ℝ → ℝ := (Set.Ioo R₁ R₂).indicator fun t ↦ t ^ β
  have hind : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁).indicator
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ β) = fun y ↦ f ‖y‖ := by
    ext y; by_cases hy : ‖y‖ ∈ Set.Ioo R₁ R₂
    · have hm : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁ :=
        ⟨mem_ball_zero_iff.mpr hy.2, by simpa using hy.1⟩
      rw [indicator_of_mem hm]; dsimp [f]; rw [indicator_of_mem hy]
    · have hm : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₂ \ Metric.closedBall 0 R₁ :=
        fun ⟨h2, h1⟩ ↦ hy ⟨by simpa using h1, mem_ball_zero_iff.mp h2⟩
      rw [indicator_of_notMem hm]; dsimp [f]; rw [indicator_of_notMem hy]
  rw [← integral_indicator (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet),
    hind, MeasureTheory.integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  have hrad_eq : Set.EqOn (fun t : ℝ ↦ t ^ (d - 1) • f t)
      ((Set.Ioo R₁ R₂).indicator fun t ↦ t ^ ((d : ℝ) - 1 + β)) (Set.Ioi 0) :=
    fun t (ht : 0 < t) ↦ by
      simp only [f, Set.indicator_apply, smul_eq_mul]; split_ifs with hmem
      · rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add ht]
      · simp
  have hsub_Ioi : Set.Ioo R₁ R₂ ⊆ Set.Ioi 0 := fun _ ht ↦ hR₁.trans ht.1
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hsub_Ioi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR₁₂]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]
private theorem summable_and_tsum_gridCube_le {ι : Type*} (emb : ι → Fin d → ℤ)
    (hinj : Function.Injective emb) {h : ℝ} (hh : 0 < h)
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg_int : IntegrableOn g U volume)
    (hsub : ∀ z, gridCube h (emb z) ⊆ U) :
    Summable (fun z : ι ↦ ∫ y in gridCube h (emb z), g y) ∧
      (∑' z : ι, ∫ y in gridCube h (emb z), g y) ≤ ∫ y in U, g y := by
  let F : ι → ℝ := fun z ↦ ∫ y in gridCube h (emb z), g y
  have hF_nn : 0 ≤ F := fun z ↦ setIntegral_nonneg (measurableSet_gridCube h _) fun y _ ↦ hg_nn y
  have hfin_le : ∀ u : Finset ι, (∑ z ∈ u, F z) ≤ ∫ y in U, g y := fun u ↦ by
    have hdisj : Set.Pairwise (↑u) (Disjoint on fun z : ι ↦ gridCube h (emb z)) :=
      fun _ _ _ _ hab ↦ pairwise_disjoint_gridCube hh (hinj.ne hab)
    dsimp [F]; rw [← integral_biUnion_finset u (fun z _ ↦ measurableSet_gridCube h _) hdisj
      (fun z _ ↦ hg_int.mono_set (hsub z))]
    exact setIntegral_mono_set hg_int (ae_of_all _ hg_nn)
      (ae_of_all _ (Set.iUnion₂_subset fun z _ ↦ hsub z))
  exact ⟨summable_of_sum_le (f := F) hF_nn hfin_le, Real.tsum_le_of_sum_le (f := F) hF_nn hfin_le⟩
/-- Summability of `tailWeightInt s p h` over `{α // α ≠ 0}` for `1 ≤ d`, `0 < s * p`, `0 < h`. -/
theorem summable_tailWeightInt (hd : 1 ≤ d) {s p h : ℝ} (hsp : 0 < s * p) (hh : 0 < h) :
    Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦ tailWeightInt s p h α.1 :=
  (summable_and_tsum_gridCube_le Subtype.val Subtype.coe_injective hh
    (fun y ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
    (integrableOn_inv_norm_rpow_compl_closedBall hd hsp (by positivity : 0 < h / 3))
    fun α y hy ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith [half_le_norm_of_mem_gridCube hh α.2 hy]).1
/-- Summability of `schemeWeightInt s p h r` over `{α // α ≠ 0}` for `1 ≤ d`, `0 < s`, `0 < p`,
`0 < h`. -/
theorem summable_schemeWeightInt (hd : 1 ≤ d) {s p h : ℝ} (hs₀ : 0 < s) (hp : 0 < p)
    (hh : 0 < h) (r : ℝ) :
    Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦ schemeWeightInt s p h r α.1 := by
  let S : Finset {α : Fin d → ℤ // α ≠ 0} :=
    (gridBallFinset (d := d) h |r|).preimage Subtype.val Subtype.coe_injective.injOn
  have hdiff : Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦
      schemeWeightInt s p h r α.1 - tailWeightInt s p h α.1 :=
    summable_of_ne_finset_zero (s := S) fun α hαS ↦ by
      have hnot : ¬ ‖gridPoint h α.1‖ < |r| := fun hlt ↦ hαS (Finset.mem_preimage.mpr
        ((mem_gridBallFinset_iff hh).mpr (mem_ball_zero_iff.mpr hlt)))
      simp [schemeWeightInt_def, α.2, hnot]
  exact ((summable_tailWeightInt (d := d) hd (mul_pos hs₀ hp) hh).add hdiff).congr fun _ ↦ by ring
/-- **Summability guard for admissible scheme weights (`IsSchemeWeightFamily`).** -/
theorem IsSchemeWeightFamily.summable (hd : 1 ≤ d) {s p h r : ℝ} {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    (hh : 0 < h) (hr : 0 < r) :
    Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦ ω α.1 :=
  Summable.of_nonneg_of_le (fun α ↦ hω.nonneg hs₁ hp hh.le hr α.2)
    (fun α ↦ hω.le_mul_schemeWeightInt hs₀ hs₁ hp hh hr α.2)
    ((summable_schemeWeightInt (d := d) hd hs₀ hp hh r).mul_left
      ((1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p)))

private theorem summable_op_of_bddAbove (hd : 1 ≤ d) {s p h r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : BddAbove ((fun y ↦ |φ y|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦
      pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * ω α.1 := by
  obtain ⟨M, hM⟩ := hφ; have hp0 : 0 < p := zero_lt_one.trans hp
  refine Summable.of_norm_bounded
    ((hω.summable hd hs₀ hs₁ hp0 hh hr).mul_left ((2 * M) ^ (p - 1))) fun α ↦ ?_
  have hw := hω.nonneg hs₁ hp0 hh.le hr α.2
  rw [norm_mul, norm_pLaplaceVec hp, Real.norm_eq_abs, Real.norm_of_nonneg hw]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) hw
  exact (abs_sub _ _).trans
    ((add_le_add (hM ⟨_, mem_univ _, rfl⟩) (hM ⟨_, mem_univ _, rfl⟩)).trans_eq (by ring))
/-- Equivalence of `discreteNonlocalOp (schemeWeightInt s p h r)` and `negDiscreteFracPLapInt`
for bounded `φ` (`1 ≤ d`, `0 < s < 1`, `1 < p`, `0 < h`, `0 < r`). -/
theorem discreteNonlocalOp_schemeWeightInt_eq (hd : 1 ≤ d) {s p h r : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : BddAbove ((fun y ↦ |φ y|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    discreteNonlocalOp (schemeWeightInt s p h r) p h φ x = negDiscreteFracPLapInt s p h r φ x :=
  discreteNonlocalOp_eq_split_of_summable hr _ _ _
    (fun α hα hlt ↦ by simp [schemeWeightInt_def, hα, abs_of_pos hr, hlt])
    (fun α hα hge ↦ by simp [schemeWeightInt_def, hα, abs_of_pos hr, hge])
    (summable_op_of_bddAbove hd hs₀ hs₁ hp hh hr (isSchemeWeightFamily_int s p h r) hφ x)
/-- Equivalence of `discreteNonlocalOp (schemeWeightMid s p h r)` and `negDiscreteFracPLapMid`
for bounded `φ` (`1 ≤ d`, `0 < s < 1`, `1 < p`, `0 < h`, `0 < r`). -/
theorem discreteNonlocalOp_schemeWeightMid_eq (hd : 1 ≤ d) {s p h r : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : BddAbove ((fun y ↦ |φ y|) '' Set.univ)) (x : EuclideanSpace ℝ (Fin d)) :
    discreteNonlocalOp (schemeWeightMid s p h r) p h φ x = negDiscreteFracPLapMid s p h r φ x :=
  discreteNonlocalOp_eq_split_of_summable hr _ _ _
    (fun α hα hlt ↦ by simp [schemeWeightMid_def, hα, abs_of_pos hr, hlt])
    (fun α hα hge ↦ by simp [schemeWeightMid_def, hα, abs_of_pos hr, hge])
    (summable_op_of_bddAbove hd hs₀ hs₁ hp hh hr (isSchemeWeightFamily_mid s p h r) hφ x)

private theorem card_gridBallFinset_mul_le_rpow {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hhr : h ≤ (Real.sqrt d / 2) * r) :
    ((gridBallFinset (d := d) h r).card : ℝ) * h ^ d ≤
      (1 + (d : ℝ) / 4) ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * r ^ d := by
  have hR_le : r + (Real.sqrt d / 2) * h ≤ (1 + (d : ℝ) / 4) * r := by
    have hmul := mul_le_mul_of_nonneg_left hhr (by positivity : 0 ≤ Real.sqrt d / 2)
    have hsq : (Real.sqrt d / 2) * ((Real.sqrt d / 2) * r) = ((d : ℝ) / 4) * r := by
      rw [← mul_assoc, div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    linarith
  have hR_pos : 0 < (1 + (d : ℝ) / 4) * r := by positivity
  refine ((card_gridBallFinset_mul_le_volume_ball hh r).trans
    (measureReal_mono (Metric.ball_subset_ball hR_le) measure_ball_lt_top.ne)).trans_eq ?_
  have hb := (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_real_ball_of_pos 0 hR_pos
  rw [finrank_euclideanSpace_fin, mul_pow] at hb; linear_combination hb

private theorem tsum_inner_ball_moment_le {ι : Type*} (emb : ι → Fin d → ℤ)
    (hinj : Function.Injective emb) (hne : ∀ z, emb z ≠ 0)
    {s p ν h r : ℝ} (hs₁ : s < 1) (hp : 0 < p) (hν : 0 ≤ ν) (hh : 0 < h) (hr : 0 < r)
    (hhr : h ≤ (Real.sqrt d / 2) * r) (hmem : ∀ z, ‖gridPoint h (emb z)‖ < r) :
    (∑' z : ι, ‖gridPoint h (emb z)‖ ^ ν * schemeWeightInt s p h r (emb z)) ≤
      ((p + (d : ℝ)) / (p * (1 - s))) * ((1 + (d : ℝ) / 4) ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) *
        r ^ (-s * p + ν) := by
  have hfin : Finite ι := by
    have : Finite {α : Fin d → ℤ // ‖gridPoint h α‖ < r} :=
      finite_subtype_of_norm_gridPoint_lt hh r fun _ hα ↦ hα
    exact Finite.of_injective (fun z : ι ↦ (⟨emb z, hmem z⟩ : {α // ‖gridPoint h α‖ < r}))
      fun _ _ heq ↦ hinj (congrArg Subtype.val heq)
  let c₀ := ((p + (d : ℝ)) / (p * (1 - s)))
  have hc₀ : 0 ≤ c₀ := div_nonneg (by positivity) (mul_nonneg hp.le (sub_pos.mpr hs₁).le)
  have hcard : (∑' _ : ι, (1 : ℝ)) ≤ (gridBallFinset (d := d) h r).card := by
    refine Real.tsum_le_of_sum_le (f := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) fun u ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    exact Finset.card_le_card_of_injOn emb
      (fun z _ ↦ (mem_gridBallFinset_iff hh).mpr (mem_ball_zero_iff.mpr (hmem z)))
      fun _ _ _ _ heq ↦ hinj heq
  have hterm (z : ι) : ‖gridPoint h (emb z)‖ ^ ν * schemeWeightInt s p h r (emb z) ≤
      (r ^ ν * (c₀ * (h ^ d / r ^ ((d : ℝ) + s * p)))) * 1 := by
    have hlt_abs : ‖gridPoint h (emb z)‖ < |r| := (abs_of_pos hr).symm ▸ hmem z
    have hne_z := hne z; rw [schemeWeightInt_def]; simp only [hne_z, ↓reduceIte, hlt_abs, mul_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hmem z).le hν)
      (mul_nonneg hc₀ (div_nonneg (pow_nonneg hh.le d) (Real.rpow_nonneg hr.le _)))
  have hpow : r ^ d * (r ^ ν / r ^ ((d : ℝ) + s * p)) = r ^ (-s * p + ν) := by
    rw [← Real.rpow_natCast r d, mul_div_assoc', ← Real.rpow_add hr, ← Real.rpow_sub hr]
    congr 1; ring
  calc (∑' z : ι, ‖gridPoint h (emb z)‖ ^ ν * schemeWeightInt s p h r (emb z))
      ≤ (r ^ ν * (c₀ * (h ^ d / r ^ ((d : ℝ) + s * p)))) * ∑' _ : ι, (1 : ℝ) := by
        rw [← tsum_mul_left]; exact Summable.of_finite.tsum_le_tsum hterm Summable.of_finite
    _ ≤ c₀ * (((gridBallFinset (d := d) h r).card : ℝ) * h ^ d) *
          (r ^ ν / r ^ ((d : ℝ) + s * p)) :=
        (mul_le_mul_of_nonneg_left hcard (mul_nonneg (Real.rpow_nonneg hr.le _)
          (mul_nonneg hc₀ (div_nonneg (pow_nonneg hh.le d) (Real.rpow_nonneg hr.le _))))).trans_eq
          (by ring)
    _ ≤ c₀ * ((1 + (d : ℝ) / 4) ^ d *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) *
          r ^ (-s * p + ν) :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (card_gridBallFinset_mul_le_rpow hh hr hhr) hc₀)
          (div_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))).trans_eq
          (by linear_combination c₀ * ((1 + (d : ℝ) / 4) ^ d *
            (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) * hpow)

private theorem tsum_exterior_tailWeightInt_le {ι : Type*} (emb : ι → Fin d → ℤ)
    (hinj : Function.Injective emb) (hd : 1 ≤ d) {s p h R : ℝ} (hsp : 0 < s * p)
    (hh : 0 < h) (hR : 0 < R) (hP : ∀ z, R ≤ ‖gridPoint h (emb z)‖) :
    (∑' z : ι, tailWeightInt s p h (emb z)) ≤
      (((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) / (s * p)) *
        3 ^ (s * p)) * R ^ (-(s * p)) := by
  refine ((summable_and_tsum_gridCube_le emb hinj hh
    (fun y ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
    (integrableOn_inv_norm_rpow_compl_closedBall hd hsp (by positivity : 0 < R / 3))
    fun z y hy ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith [hP z, norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy]).2).trans_eq
    ((integral_inv_norm_rpow_compl_closedBall hd hsp (by positivity)).trans ?_)
  rw [Real.rpow_neg (by positivity), Real.div_rpow hR.le (by norm_num), inv_div,
    Real.rpow_neg hR.le]; ring
/-- **First two bounds of Lemma 5.1(b) (valid globally on `h, r ∈ (0, 1)`).** -/
theorem exists_tsum_schemeWeight_bounds (hd : 1 ≤ d) {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 0 < p) :
    ∃ C ≥ (1 : ℝ), ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      h ≤ (Real.sqrt d / 2) * r → ∀ ω : (Fin d → ℤ) → ℝ, IsSchemeWeightFamily s p h r ω →
        (∑' α : {α : Fin d → ℤ // α ≠ 0}, ω α.1) ≤ C / r ^ (s * p) ∧
          (∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖}, ω α.1) ≤ C := by
  let V₁ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  let κ : ℝ := (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p)
  let C_in : ℝ := ((p + (d : ℝ)) / (p * (1 - s))) * ((1 + (d : ℝ) / 4) ^ d * V₁)
  let C_out : ℝ := ((d : ℝ) * V₁ / (s * p)) * 3 ^ (s * p)
  let C : ℝ := max 1 (κ * (C_in + C_out))
  have hsp : 0 < s * p := mul_pos hs₀ hp
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  have hC_in_nn : 0 ≤ C_in := mul_nonneg
    (div_nonneg (by positivity) (mul_nonneg hp.le (sub_pos.mpr hs₁).le))
    (mul_nonneg (by positivity) measureReal_nonneg)
  refine ⟨C, le_max_left _ _, fun h ⟨hh0, _⟩ r ⟨hr0, _⟩ hhr ω hω ↦ ?_⟩
  have hsum_int := summable_schemeWeightInt (d := d) hd hs₀ hp hh0 r
  have hsum_ω := hω.summable hd hs₀ hs₁ hp hh0 hr0
  constructor
  · classical
    let A : Set {α : Fin d → ℤ // α ≠ 0} := {α | ‖gridPoint h α.1‖ < r}
    have hin_le : (∑' z : A, schemeWeightInt s p h r z.1.1) ≤ C_in / r ^ (s * p) := by
      simpa [C_in, V₁, Real.rpow_neg hr0.le, div_eq_mul_inv] using
        tsum_inner_ball_moment_le (fun z : A ↦ z.1.1)
          (fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)) (fun z ↦ z.1.2) hs₁ hp le_rfl hh0 hr0 hhr
          fun z ↦ z.2
    have hout_le : (∑' z : (Aᶜ : Set {α : Fin d → ℤ // α ≠ 0}),
        schemeWeightInt s p h r z.1.1) ≤ C_out / r ^ (s * p) := by
      have heq_out (z : (Aᶜ : Set {α : Fin d → ℤ // α ≠ 0})) :
          schemeWeightInt s p h r z.1.1 = tailWeightInt s p h z.1.1 := by
        have hge : ¬ ‖gridPoint h z.1.1‖ < |r| := by rw [abs_of_pos hr0]; exact z.2
        simp [schemeWeightInt_def, z.1.2, hge]
      simp_rw [heq_out]
      exact (tsum_exterior_tailWeightInt_le (fun z : (Aᶜ : Set {α : Fin d → ℤ // α ≠ 0}) ↦ z.1.1)
        (fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)) hd hsp hh0 hr0
        fun z ↦ not_lt.mp (show ¬ ‖gridPoint h z.1.1‖ < r from z.2)).trans_eq
        (by dsimp [C_out, V₁]; rw [Real.rpow_neg hr0.le]; ring)
    have hint_tot : (∑' α : {α : Fin d → ℤ // α ≠ 0}, schemeWeightInt s p h r α.1) ≤
        (C_in + C_out) / r ^ (s * p) := by
      rw [← hsum_int.tsum_subtype_add_tsum_subtype_compl (s := A), add_div]
      exact add_le_add hin_le hout_le
    calc (∑' α : {α : Fin d → ℤ // α ≠ 0}, ω α.1)
        ≤ κ * ∑' α : {α : Fin d → ℤ // α ≠ 0}, schemeWeightInt s p h r α.1 := by
          rw [← tsum_mul_left]
          exact hsum_ω.tsum_le_tsum (fun α ↦ hω.le_mul_schemeWeightInt hs₀ hs₁ hp hh0 hr0 α.2)
            (hsum_int.mul_left κ)
      _ ≤ (κ * (C_in + C_out)) / r ^ (s * p) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hint_tot hκ.le
      _ ≤ C / r ^ (s * p) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _)
  · let P₁ : (Fin d → ℤ) → Prop := fun α ↦ α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖
    let embP₁ : {α : Fin d → ℤ // P₁ α} → {α : Fin d → ℤ // α ≠ 0} := fun z ↦ ⟨z.1, z.2.1⟩
    have hinjP₁ : Function.Injective embP₁ := by rintro ⟨u, _⟩ ⟨v, _⟩ h; cases h; rfl
    have heq_P₁ (z : {α // P₁ α}) : schemeWeightInt s p h r z.1 = tailWeightInt s p h z.1 := by
      have hge : ¬ ‖gridPoint h z.1‖ < |r| := by rw [abs_of_pos hr0]; linarith [z.2.2]
      simp [schemeWeightInt_def, z.2.1, hge]
    have hP₁_int : (∑' z : {α // P₁ α}, schemeWeightInt s p h r z.1) ≤ C_out := by
      simp_rw [heq_P₁]
      exact (tsum_exterior_tailWeightInt_le Subtype.val Subtype.coe_injective hd hsp hh0
        zero_lt_one fun z ↦ z.2.2).trans_eq (by dsimp [C_out, V₁]; simp)
    calc (∑' z : {α // P₁ α}, ω z.1)
        ≤ κ * ∑' z : {α // P₁ α}, schemeWeightInt s p h r z.1 := by
          rw [← tsum_mul_left]
          exact (hsum_ω.comp_injective hinjP₁).tsum_le_tsum
            (fun z ↦ hω.le_mul_schemeWeightInt hs₀ hs₁ hp hh0 hr0 z.2.1)
            ((hsum_int.comp_injective hinjP₁).mul_left κ)
      _ ≤ C := (mul_le_mul_of_nonneg_left (by linarith) hκ.le).trans (le_max_right _ _)
/-- **Global moment bound on `r ∈ (0, 1)` (with `1 + |Real.log r|` at `ν = s * p`).** -/
theorem exists_tsum_moment_le_global (hd : 1 ≤ d) {s p ν : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 0 < p) (hν : 0 < ν) :
    ∃ C ≥ (1 : ℝ), ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      h ≤ (Real.sqrt d / 2) * r → ∀ ω : (Fin d → ℤ) → ℝ, IsSchemeWeightFamily s p h r ω →
        (∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1},
          ‖gridPoint h α.1‖ ^ ν * ω α.1) ≤
          C * (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) := by
  let V₁ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  let R_d : ℝ := 1 + Real.sqrt d / 2; let κ : ℝ := R_d ^ ((d : ℝ) + s * p)
  let C_in : ℝ := ((p + (d : ℝ)) / (p * (1 - s))) * ((1 + (d : ℝ) / 4) ^ d * V₁)
  let A_pref : ℝ := 2 ^ ν * (d : ℝ) * V₁
  let K_ann : ℝ := if ν < s * p then 3 ^ (s * p - ν) / (s * p - ν)
    else if ν = s * p then max 1 (Real.log (3 * R_d)) else R_d ^ (ν - s * p) / (ν - s * p)
  let C : ℝ := max 1 (κ * (C_in + A_pref * K_ann))
  have hR_d : 1 ≤ R_d := le_add_of_nonneg_right (by positivity)
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  have hC_in_nn : 0 ≤ C_in := mul_nonneg
    (div_nonneg (by positivity) (mul_nonneg hp.le (sub_pos.mpr hs₁).le))
    (mul_nonneg (by positivity) measureReal_nonneg)
  have hA_nn : 0 ≤ A_pref := mul_nonneg (by positivity) measureReal_nonneg
  refine ⟨C, le_max_left _ _, fun h ⟨hh0, hh1⟩ r ⟨hr0, hr1⟩ hhr ω hω ↦ ?_⟩
  let J := {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}
  have hfin_J : Finite J := finite_subtype_of_norm_gridPoint_lt hh0 1 fun _ hα ↦ hα.2
  have hsum_int : Summable fun α : J ↦ ‖gridPoint h α.1‖ ^ ν * schemeWeightInt s p h r α.1 :=
    Summable.of_finite
  have hsum_ω : Summable fun α : J ↦ ‖gridPoint h α.1‖ ^ ν * ω α.1 := Summable.of_finite
  classical
  let A : Set J := {α | ‖gridPoint h α.1‖ < r}
  have hin_le : (∑' z : A, ‖gridPoint h z.1.1‖ ^ ν * schemeWeightInt s p h r z.1.1) ≤
      C_in * (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) := by
    refine (tsum_inner_ball_moment_le (fun z : A ↦ z.1.1)
      (fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)) (fun z ↦ z.1.2.1) hs₁ hp hν.le hh0 hr0 hhr
      fun z ↦ z.2).trans (mul_le_mul_of_nonneg_left ?_ hC_in_nn)
    rcases lt_trichotomy ν (s * p) with hlt | heq | hgt
    · simp [hlt.ne, weightMomentScale_of_lt hlt]
    · simp only [heq, ↓reduceIte, show -s * p + s * p = 0 by ring, Real.rpow_zero]
      linarith [abs_nonneg (Real.log r)]
    · simp only [hgt.ne', ↓reduceIte, weightMomentScale_of_gt hgt]
      exact Real.rpow_le_one hr0.le hr1.le (by linarith)
  have hann_le : (∑' z : (Aᶜ : Set J), ‖gridPoint h z.1.1‖ ^ ν * schemeWeightInt s p h r z.1.1) ≤
      (A_pref * K_ann) * (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) := by
    let β := -(d : ℝ) - s * p + ν
    let U_ann := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R_d \ Metric.closedBall 0 (r / 3)
    have hU_sub (z : (Aᶜ : Set J)) : gridCube h z.1.1 ⊆ U_ann := by
      intro y hy; rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
      refine ⟨?_, by linarith [not_lt.mp (show ¬ ‖gridPoint h z.1.1‖ < r from z.2),
        norm_gridPoint_div_two_le_norm_of_mem_gridCube hh0.le hy]⟩
      rw [show y = gridPoint h z.1.1 + (y - gridPoint h z.1.1) by abel_nf]
      exact ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le z.1.2.2
        (norm_sub_gridPoint_le_of_mem_gridCube hy))).trans_le
        ((add_le_add_right (mul_le_mul_of_nonneg_left hh1.le (by positivity)) _).trans_eq
          (by dsimp [R_d]; ring))
    have hterm_ann (z : (Aᶜ : Set J)) :
        ‖gridPoint h z.1.1‖ ^ ν * schemeWeightInt s p h r z.1.1 ≤
          2 ^ ν * ∫ y in gridCube h z.1.1, ‖y‖ ^ β := by
      have hge_abs : ¬ ‖gridPoint h z.1.1‖ < |r| := (abs_of_pos hr0).symm ▸ z.2
      have hz_ne := z.1.2.1; rw [schemeWeightInt_def]; simp only [hz_ne, ↓reduceIte, hge_abs]
      rw [tailWeightInt_def, ← integral_const_mul, ← integral_const_mul]
      have hint_β := ((integrableOn_norm_rpow_annulus (by positivity) β).mono_set (hU_sub z))
      refine setIntegral_mono_on ((integrableOn_inv_norm_rpow_gridCube hh0 hz_ne _).const_mul _)
        (hint_β.const_mul _) (measurableSet_gridCube h z.1.1) fun y hy ↦ ?_
      have hy_pos : 0 < ‖y‖ := (half_pos hh0).trans_le (half_le_norm_of_mem_gridCube hh0 hz_ne hy)
      have hrpow : ‖gridPoint h z.1.1‖ ^ ν ≤ 2 ^ ν * ‖y‖ ^ ν := by
        rw [← Real.mul_rpow zero_le_two hy_pos.le]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (by linarith [norm_gridPoint_div_two_le_norm_of_mem_gridCube hh0.le hy]) hν.le
      rw [← Real.rpow_neg hy_pos.le]
      exact (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hy_pos.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hy_pos]; dsimp [β]; congr 2; ring)
    have hcube := (summable_and_tsum_gridCube_le (fun z : (Aᶜ : Set J) ↦ z.1.1)
      (fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)) hh0 (U := U_ann)
      (fun y ↦ Real.rpow_nonneg (norm_nonneg y) β)
      (integrableOn_norm_rpow_annulus (by positivity) β) hU_sub).2
    have h1D : ∫ t in (r / 3)..R_d, t ^ (-1 - s * p + ν) ≤
        K_ann * (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) := by
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (r / 3) R_d := by
        rw [Set.uIcc_of_le (by linarith), Set.mem_Icc]; intro h0; linarith [h0.1]
      dsimp [K_ann]; rcases lt_trichotomy ν (s * p) with hlt | heq | hgt
      · have hq_pos : 0 < s * p - ν := sub_pos.mpr hlt
        simp only [hlt, hlt.ne, ↓reduceIte, weightMomentScale_of_lt hlt]
        rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩),
          show -1 - s * p + ν + 1 = -(s * p - ν) by ring,
          show (R_d ^ (-(s * p - ν)) - (r / 3) ^ (-(s * p - ν))) / (-(s * p - ν)) =
            ((r / 3) ^ (-(s * p - ν)) - R_d ^ (-(s * p - ν))) / (s * p - ν) by
            field_simp [hq_pos.ne']; ring]
        refine (div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) hq_pos.le).trans_eq ?_
        rw [Real.rpow_neg (by positivity), Real.div_rpow hr0.le (by norm_num), inv_div,
          show -s * p + ν = -(s * p - ν) by ring, Real.rpow_neg hr0.le]; ring
      · simp only [heq, lt_irrefl, ↓reduceIte]
        have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (-1 - s * p + s * p)) (fun t ↦ t⁻¹)
            (Set.uIcc (r / 3) R_d) := fun t _ ↦ by
          dsimp only; rw [show -1 - s * p + s * p = -1 by ring, Real.rpow_neg_one]
        rw [intervalIntegral.integral_congr hcongr,
          integral_inv_of_pos (by positivity) (by positivity),
          show R_d / (r / 3) = (3 * R_d) / r by ring, Real.log_div (by positivity) hr0.ne']
        have habs : -Real.log r = |Real.log r| := (abs_of_neg (Real.log_neg hr0 hr1)).symm
        nlinarith [le_max_right 1 (Real.log (3 * R_d)), le_max_left 1 (Real.log (3 * R_d)),
          abs_nonneg (Real.log r)]
      · have hnotlt : ¬ ν < s * p := not_lt_of_gt hgt
        simp only [hnotlt, hgt.ne', ↓reduceIte, weightMomentScale_of_gt hgt, mul_one]
        rw [integral_rpow (Or.inl (by linarith)), show -1 - s * p + ν + 1 = ν - s * p by ring]
        exact div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) (sub_pos.mpr hgt).le
    calc (∑' z : (Aᶜ : Set J), ‖gridPoint h z.1.1‖ ^ ν * schemeWeightInt s p h r z.1.1)
        ≤ 2 ^ ν * ∑' z : (Aᶜ : Set J), ∫ y in gridCube h z.1.1, ‖y‖ ^ β := by
          rw [← tsum_mul_left]; exact Summable.of_finite.tsum_le_tsum hterm_ann Summable.of_finite
      _ ≤ A_pref * ∫ t in (r / 3)..R_d, t ^ (-1 - s * p + ν) :=
          (mul_le_mul_of_nonneg_left hcube (by positivity)).trans_eq (by
            rw [integral_norm_rpow_annulus hd (by positivity) (by linarith)]
            dsimp [A_pref, β]
            rw [show (d : ℝ) - 1 + (-(d : ℝ) - s * p + ν) = -1 - s * p + ν by ring]; ring)
      _ ≤ (A_pref * K_ann) *
            (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) :=
          (mul_le_mul_of_nonneg_left h1D hA_nn).trans_eq (by ring)
  have hcomb_int : (∑' α : J, ‖gridPoint h α.1‖ ^ ν * schemeWeightInt s p h r α.1) ≤
      (C_in + A_pref * K_ann) *
        (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) := by
    rw [← hsum_int.tsum_subtype_add_tsum_subtype_compl (s := A), add_mul]
    exact add_le_add hin_le hann_le
  have hscale_nn : 0 ≤ (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) := by
    split_ifs <;> [positivity; exact weightMomentScale_nonneg hr0.le s p ν]
  calc (∑' α : J, ‖gridPoint h α.1‖ ^ ν * ω α.1)
      ≤ κ * ∑' α : J, ‖gridPoint h α.1‖ ^ ν * schemeWeightInt s p h r α.1 := by
        rw [← tsum_mul_left]; refine hsum_ω.tsum_le_tsum (fun α ↦ ?_) (hsum_int.mul_left κ)
        exact (mul_le_mul_of_nonneg_left (hω.le_mul_schemeWeightInt hs₀ hs₁ hp hh0 hr0 α.2.1)
          (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
    _ ≤ C * (if ν = s * p then 1 + |Real.log r| else weightMomentScale s p ν r) :=
        ((mul_le_mul_of_nonneg_left hcomb_int hκ.le).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale_nn)
/-- **Sharp repaired third inequality of Lemma 5.1(b) on `r ∈ (0, r₀]`.** -/
theorem exists_tsum_moment_le_weightMomentScale (hd : 1 ≤ d) {s p ν r₀ : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 0 < p) (hν : 0 < ν) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      h ≤ (Real.sqrt d / 2) * r → ∀ ω : (Fin d → ℤ) → ℝ, IsSchemeWeightFamily s p h r ω →
        (∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1},
          ‖gridPoint h α.1‖ ^ ν * ω α.1) ≤ C * weightMomentScale s p ν r := by
  obtain ⟨C₀, hC₀, hglob⟩ := exists_tsum_moment_le_global (d := d) hd hs₀ hs₁ hp hν
  have hlog_r₀_neg : Real.log r₀ < 0 := Real.log_neg hr₀.1 hr₀.2
  have habs_r₀_pos : 0 < |Real.log r₀| := abs_pos.mpr hlog_r₀_neg.ne
  refine ⟨C₀ * (1 + 1 / |Real.log r₀|), by
      nlinarith [div_nonneg zero_le_one habs_r₀_pos.le], fun h hh r hr hhr ω hω ↦ ?_⟩
  have h1 := hglob h hh r ⟨hr.1, hr.2.trans_lt hr₀.2⟩ hhr ω hω
  by_cases heq : ν = s * p
  · subst heq; simp only [↓reduceIte] at h1; rw [weightMomentScale_of_eq rfl]
    have hlog_le : Real.log r ≤ Real.log r₀ := Real.log_le_log hr.1 hr.2
    have habs_ge : |Real.log r₀| ≤ |Real.log r| := by
      rw [abs_of_neg hlog_r₀_neg, abs_of_neg (hlog_le.trans_lt hlog_r₀_neg)]; linarith
    have hdiv : 1 ≤ |Real.log r| / |Real.log r₀| := (one_le_div habs_r₀_pos).mpr habs_ge
    rw [show C₀ * (1 + 1 / |Real.log r₀|) * |Real.log r| =
      C₀ * (|Real.log r| / |Real.log r₀| + |Real.log r|) by ring]
    nlinarith
  · simp only [heq, ↓reduceIte] at h1; let S := weightMomentScale s p ν r
    have hextra : 0 ≤ C₀ * (1 / |Real.log r₀|) * S :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (weightMomentScale_nonneg hr.1.le s p ν)
    linarith [show C₀ * (1 + 1 / |Real.log r₀|) * S = C₀ * S + C₀ * (1 / |Real.log r₀|) * S by ring]
end FixedDimMoments
/-- Existence of a uniform constant `C ≥ 1` simultaneously controlling the total weight sum,
exterior unit tail sum, and near-origin moments `ν ∈ {a(p - 2), a(p - 1), p}` on `r ∈ (0, e⁻¹]`. -/
theorem exists_weightSumConst {d : ℕ} {s p a : ℝ} (hd : 1 ≤ d) (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)),
      h ≤ (Real.sqrt d / 2) * r → ∀ ω : (Fin d → ℤ) → ℝ, IsSchemeWeightFamily s p h r ω →
        (∑' α : {α // α ≠ 0}, ω α.1) ≤ C / r ^ (s * p) ∧
        (∑' α : {α // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖}, ω α.1) ≤ C ∧
        (∑' α : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ (a * (p - 2)) * ω α.1) ≤
          C * weightMomentScale s p (a * (p - 2)) r ∧
        (∑' α : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ (a * (p - 1)) * ω α.1) ≤
          C * weightMomentScale s p (a * (p - 1)) r ∧
        (∑' α : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ p * ω α.1) ≤ C := by
  have hp0 : 0 < p := by linarith
  have hexp : Real.exp (-1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_tsum_schemeWeight_bounds (d := d) hd hs₀ hs₁ hp0
  obtain ⟨C₂, _, hb₂⟩ := exists_tsum_moment_le_weightMomentScale (d := d) (ν := a * (p - 2))
    hd hs₀ hs₁ hp0 (mul_pos ha.1 (sub_pos.mpr hp)) hexp
  obtain ⟨C₃, _, hb₃⟩ := exists_tsum_moment_le_weightMomentScale (d := d) (ν := a * (p - 1))
    hd hs₀ hs₁ hp0 (mul_pos ha.1 (by linarith)) hexp
  obtain ⟨C₄, _, hb₄⟩ := exists_tsum_moment_le_weightMomentScale (d := d) (ν := p)
    hd hs₀ hs₁ hp0 hp0 hexp
  let C := max (max C₁ C₂) (max C₃ C₄)
  have hle₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hle₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hle₃ : C₃ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hle₄ : C₄ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC₁.trans hle₁, fun h hh r hr hhr ω hω ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb₁ h hh r ⟨hr.1, hr.2.trans_lt hexp.2⟩ hhr ω hω
  have h5 := hb₄ h hh r hr hhr ω hω
  rw [weightMomentScale_of_gt (by nlinarith : s * p < p), mul_one] at h5
  exact ⟨h1.trans (div_le_div_of_nonneg_right hle₁ (Real.rpow_nonneg hr.1.le _)), h2.trans hle₁,
    (hb₂ h hh r hr hhr ω hω).trans
      (mul_le_mul_of_nonneg_right hle₂ (weightMomentScale_nonneg hr.1.le s p (a * (p - 2)))),
    (hb₃ h hh r hr hhr ω hω).trans
      (mul_le_mul_of_nonneg_right hle₃ (weightMomentScale_nonneg hr.1.le s p (a * (p - 1)))),
    h5.trans hle₄⟩
/-- Named constant `C_{s,p,d} ≥ 1` simultaneously controlling the total weight sum, exterior unit
tail sum, and near-origin moments `ν ∈ {a(p - 2), a(p - 1), p}` on `r ∈ (0, e⁻¹]`. -/
def weightSumConst (s p : ℝ) (d : ℕ) (a : ℝ) : ℝ :=
  if h : 1 ≤ d ∧ 0 < s ∧ s < 1 ∧ 2 < p ∧ a ∈ Set.Ioc (0 : ℝ) 1 then
    Classical.choose (exists_weightSumConst h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else 1
theorem weightSumConst_def (s p : ℝ) (d : ℕ) (a : ℝ) : weightSumConst s p d a =
    if h : 1 ≤ d ∧ 0 < s ∧ s < 1 ∧ 2 < p ∧ a ∈ Set.Ioc (0 : ℝ) 1 then
      Classical.choose (exists_weightSumConst h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else 1 := by
  rfl
/-- Unconditional lower bound `1 ≤ weightSumConst s p d a`. -/
theorem one_le_weightSumConst (s p : ℝ) (d : ℕ) (a : ℝ) : 1 ≤ weightSumConst s p d a := by
  rw [weightSumConst_def]; split_ifs with h
  · exact (Classical.choose_spec
      (exists_weightSumConst h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).1
  · exact le_rfl
/-- Unconditional strict positivity `0 < weightSumConst s p d a`. -/
theorem weightSumConst_pos (s p : ℝ) (d : ℕ) (a : ℝ) : 0 < weightSumConst s p d a :=
  zero_lt_one.trans_le (one_le_weightSumConst s p d a)
/-- **Combined specification of `weightSumConst` (Lemma 5.1(b) on `(0, e⁻¹]`).** -/
theorem weightSumConst_spec {d : ℕ} {s p a h r : ℝ} {ω : (Fin d → ℤ) → ℝ}
    (hd : 1 ≤ d) (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)))
    (hhr : h ≤ (Real.sqrt d / 2) * r) (hω : IsSchemeWeightFamily s p h r ω) :
    (∑' α : {α // α ≠ 0}, ω α.1) ≤ weightSumConst s p d a / r ^ (s * p) ∧
    (∑' α : {α // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖}, ω α.1) ≤ weightSumConst s p d a ∧
    (∑' α : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ (a * (p - 2)) * ω α.1) ≤
      weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r ∧
    (∑' α : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ (a * (p - 1)) * ω α.1) ≤
      weightSumConst s p d a * weightMomentScale s p (a * (p - 1)) r ∧
    (∑' α : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < 1}, ‖gridPoint h α.1‖ ^ p * ω α.1) ≤
      weightSumConst s p d a := by
  have hcond : 1 ≤ d ∧ 0 < s ∧ s < 1 ∧ 2 < p ∧ a ∈ Set.Ioc (0 : ℝ) 1 := ⟨hd, hs₀, hs₁, hp, ha⟩
  rw [weightSumConst_def]; simp only [hcond]
  exact (Classical.choose_spec (exists_weightSumConst hd hs₀ hs₁ hp ha)).2 h hh r hr hhr ω hω
end WeightMoments

/-! ### Section 4: Bounded Hölder Data, Time Grid, Explicit Scheme, and `ℓ^∞` Well-Posedness -/
section DataAndScheme
/-- Supremum norm `⨆ x, |g x|` of a real-valued function on `X` (guarded under `BddAbove`). -/
def supNorm {X : Type*} (g : X → ℝ) : ℝ := ⨆ x, |g x|
theorem supNorm_def {X : Type*} (g : X → ℝ) : supNorm g = ⨆ x, |g x| := by rfl
/-- `supNorm` is always nonnegative. -/
theorem supNorm_nonneg {X : Type*} (g : X → ℝ) : 0 ≤ supNorm g :=
  Real.iSup_nonneg fun x ↦ abs_nonneg (g x)
/-- Pointwise bound `|g x| ≤ supNorm g` whenever `|g ·|` is bounded above on `Set.univ`. -/
theorem abs_le_supNorm {X : Type*} {g : X → ℝ}
    (hg : BddAbove ((fun x ↦ |g x|) '' Set.univ)) (x : X) : |g x| ≤ supNorm g :=
  le_ciSup (by simpa [Set.image_univ] using hg) x
/-- Real-valued global `a`-Hölder seminorm `(eHolderNorm (Real.toNNReal a) g).toReal`. -/
def holderSeminorm {X : Type*} [PseudoMetricSpace X] (a : ℝ) (g : X → ℝ) : ℝ :=
  (eHolderNorm (Real.toNNReal a) g).toReal
theorem holderSeminorm_def {X : Type*} [PseudoMetricSpace X] (a : ℝ) (g : X → ℝ) :
    holderSeminorm a g = (eHolderNorm (Real.toNNReal a) g).toReal := by rfl
/-- `holderSeminorm` is always nonnegative. -/
theorem holderSeminorm_nonneg {X : Type*} [PseudoMetricSpace X] (a : ℝ) (g : X → ℝ) :
    0 ≤ holderSeminorm a g := ENNReal.toReal_nonneg
/-- Sharp `HolderWith` witness with constant `(holderSeminorm a g).toNNReal`. -/
theorem holderWith_holderSeminorm {X : Type*} [MetricSpace X] {a : ℝ} {g : X → ℝ}
    (hg : ∃ C : ℝ≥0, HolderWith C (Real.toNNReal a) g) :
    HolderWith (holderSeminorm a g).toNNReal (Real.toNNReal a) g := by
  obtain ⟨C, hC⟩ := hg
  have hlt : eHolderNorm (Real.toNNReal a) g < ⊤ := hC.eHolderNorm_le.trans_lt ENNReal.coe_lt_top
  intro x y; rw [ENNReal.ofNNReal_toNNReal, holderSeminorm_def, ENNReal.ofReal_toReal hlt.ne]
  exact edist_le_eHolderNorm_mul (Real.toNNReal a) g x y
/-- Pointwise Hölder bound `|g x - g y| ≤ holderSeminorm a g * dist x y ^ a` for `0 ≤ a`. -/
theorem abs_sub_le_holderSeminorm_mul {X : Type*} [MetricSpace X] {a : ℝ} (ha : 0 ≤ a)
    {g : X → ℝ} (hg : ∃ C : ℝ≥0, HolderWith C (Real.toNNReal a) g) (x y : X) :
    |g x - g y| ≤ holderSeminorm a g * dist x y ^ a := by
  simpa [Real.dist_eq, Real.coe_toNNReal a ha,
    Real.coe_toNNReal _ (holderSeminorm_nonneg a g)] using
    ((holderWith_holderSeminorm hg).holderOnWith Set.univ).dist_le (mem_univ x) (mem_univ y)
variable {d : ℕ}
/-- Data regularity hypothesis `\textup{(A_{u_0,f})}`: bounded and globally `a`-Hölder. -/
def IsBoundedHolderData (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  BddAbove ((fun x ↦ |g x|) '' Set.univ) ∧ ∃ C : ℝ≥0, HolderWith C (Real.toNNReal a) g
theorem isBoundedHolderData_def (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedHolderData a g = (BddAbove ((fun x ↦ |g x|) '' Set.univ) ∧
      ∃ C : ℝ≥0, HolderWith C (Real.toNNReal a) g) := by rfl
@[grind =] theorem isBoundedHolderData_iff {a : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBoundedHolderData a g ↔ BddAbove ((fun x ↦ |g x|) '' Set.univ) ∧
      ∃ C : ℝ≥0, HolderWith C (Real.toNNReal a) g := by rfl
/-- Constant functions satisfy `IsBoundedHolderData a` for every `a : ℝ`. -/
theorem isBoundedHolderData_const (a c : ℝ) : IsBoundedHolderData (d := d) a (fun _ ↦ c) :=
  ⟨⟨|c|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩, 0, HolderWith.const⟩
/-- Subtraction preserves `IsBoundedHolderData`. -/
theorem IsBoundedHolderData.sub {a : ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : IsBoundedHolderData a g₁) (hg₂ : IsBoundedHolderData a g₂) :
    IsBoundedHolderData a (g₁ - g₂) := by
  obtain ⟨⟨M₁, hM₁⟩, C₁, hC₁⟩ := hg₁; obtain ⟨⟨M₂, hM₂⟩, C₂, hC₂⟩ := hg₂
  refine ⟨⟨M₁ + M₂, ?_⟩, C₁ + C₂, holderOnWith_univ.mp
    ((hC₁.holderOnWith Set.univ).sub (hC₂.holderOnWith Set.univ))⟩
  rintro _ ⟨x, _, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hM₁ ⟨x, mem_univ x, rfl⟩) (hM₂ ⟨x, mem_univ x, rfl⟩))
/-- Combined data constant `L_g = max (holderSeminorm a g) (supNorm g)`. -/
def dataConst (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  max (holderSeminorm a g) (supNorm g)
theorem dataConst_def (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    dataConst a g = max (holderSeminorm a g) (supNorm g) := by rfl
/-- `dataConst` is always nonnegative. -/
theorem dataConst_nonneg (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ dataConst a g :=
  (holderSeminorm_nonneg a g).trans (le_max_left _ _)
/-- Pointwise amplitude bound `|g x| ≤ dataConst a g` under `IsBoundedHolderData a g`. -/
theorem IsBoundedHolderData.abs_le_dataConst {a : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsBoundedHolderData a g) (x : EuclideanSpace ℝ (Fin d)) : |g x| ≤ dataConst a g :=
  (abs_le_supNorm hg.1 x).trans (le_max_right _ _)
/-- `g` satisfies `HolderWith (dataConst a g).toNNReal (Real.toNNReal a) g`. -/
theorem IsBoundedHolderData.holderWith_dataConst {a : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsBoundedHolderData a g) : HolderWith (dataConst a g).toNNReal (Real.toNNReal a) g :=
  (holderWith_holderSeminorm hg.2).mono (Real.toNNReal_mono (le_max_left _ _))
/-- Hölder modulus `\Lambda_g(δ) = L_g δ^a = dataConst a g * δ ^ a`. -/
def holderModulus (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) : ℝ := dataConst a g * δ ^ a
theorem holderModulus_def (a : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    holderModulus a g δ = dataConst a g * δ ^ a := by rfl
/-- Pointwise Hölder difference bound `|g x - g y| ≤ holderModulus a g ‖x - y‖` for `0 ≤ a`. -/
theorem IsBoundedHolderData.abs_sub_le_holderModulus {a : ℝ} (ha : 0 ≤ a)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsBoundedHolderData a g)
    (x y : EuclideanSpace ℝ (Fin d)) : |g x - g y| ≤ holderModulus a g ‖x - y‖ := by
  rw [holderModulus_def, ← dist_eq_norm]
  exact (abs_sub_le_holderSeminorm_mul ha hg.2 x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg a))
/-- Uniform discrete time-grid point `t_j = τ * j`. -/
def timeGridPoint (τ : ℝ) (j : ℕ) : ℝ := τ * (j : ℝ)
theorem timeGridPoint_def (τ : ℝ) (j : ℕ) : timeGridPoint τ j = τ * (j : ℝ) := by rfl
@[simp, grind =] theorem timeGridPoint_zero (τ : ℝ) : timeGridPoint τ 0 = 0 := by
  simp [timeGridPoint_def]
@[simp, grind =] theorem timeGridPoint_succ (τ : ℝ) (j : ℕ) :
    timeGridPoint τ (j + 1) = timeGridPoint τ j + τ := by
  rw [timeGridPoint_def, timeGridPoint_def, Nat.cast_add, Nat.cast_one]; ring
/-- Discrete `ℓ^∞(ℤ^d)` boundedness predicate on lattice sequences `ψ : (Fin d → ℤ) → ℝ`. -/
def IsBoundedGridSeq (ψ : (Fin d → ℤ) → ℝ) : Prop := BddAbove ((fun α ↦ |ψ α|) '' Set.univ)
theorem isBoundedGridSeq_def (ψ : (Fin d → ℤ) → ℝ) :
    IsBoundedGridSeq ψ = BddAbove ((fun α ↦ |ψ α|) '' Set.univ) := by rfl
@[simp, grind =] theorem isBoundedGridSeq_iff {ψ : (Fin d → ℤ) → ℝ} :
    IsBoundedGridSeq ψ ↔ BddAbove ((fun α ↦ |ψ α|) '' Set.univ) := by rfl
/-- Discrete `ℓ^∞(ℤ^d)` supremum norm `⨆ α, |ψ α|`. -/
def gridSupNorm (ψ : (Fin d → ℤ) → ℝ) : ℝ := ⨆ α, |ψ α|
theorem gridSupNorm_def (ψ : (Fin d → ℤ) → ℝ) : gridSupNorm ψ = ⨆ α, |ψ α| := by rfl
/-- `gridSupNorm` is always nonnegative. -/
theorem gridSupNorm_nonneg (ψ : (Fin d → ℤ) → ℝ) : 0 ≤ gridSupNorm ψ := supNorm_nonneg ψ
/-- Pointwise bound `|ψ α| ≤ gridSupNorm ψ` under `IsBoundedGridSeq ψ`. -/
theorem IsBoundedGridSeq.abs_le {ψ : (Fin d → ℤ) → ℝ} (hψ : IsBoundedGridSeq ψ)
    (α : Fin d → ℤ) : |ψ α| ≤ gridSupNorm ψ := abs_le_supNorm hψ α
/-- Sampling any bounded function `g : ℝ^d → ℝ` on `gridPoint h` yields `IsBoundedGridSeq`. -/
theorem isBoundedGridSeq_comp_gridPoint {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : BddAbove ((fun x ↦ |g x|) '' Set.univ)) (h : ℝ) :
    IsBoundedGridSeq (fun α : Fin d → ℤ ↦ g (gridPoint h α)) := by
  obtain ⟨M, hM⟩ := hg
  exact ⟨M, by rintro _ ⟨α, _, rfl⟩; exact hM ⟨gridPoint h α, mem_univ _, rfl⟩⟩
/-- Grid-sequence version `discreteGridOp ω p ψ α = ∑' β ≠ 0, J_p(ψ(α + β) - ψ(α)) ω_β`. -/
def discreteGridOp (ω : (Fin d → ℤ) → ℝ) (p : ℝ) (ψ : (Fin d → ℤ) → ℝ) (α : Fin d → ℤ) : ℝ :=
  ∑' β : {β : Fin d → ℤ // β ≠ 0}, pLaplaceVec p (ψ (α + β.1) - ψ α) * ω β.1
theorem discreteGridOp_def (ω : (Fin d → ℤ) → ℝ) (p : ℝ) (ψ : (Fin d → ℤ) → ℝ)
    (α : Fin d → ℤ) : discreteGridOp ω p ψ α =
      ∑' β : {β : Fin d → ℤ // β ≠ 0}, pLaplaceVec p (ψ (α + β.1) - ψ α) * ω β.1 := by rfl
@[simp] theorem discreteGridOp_const (ω : (Fin d → ℤ) → ℝ) (p c : ℝ) (α : Fin d → ℤ) :
    discreteGridOp ω p (fun _ ↦ c) α = 0 := by simp [discreteGridOp_def]
/-- Evaluating `discreteNonlocalOp ω p h φ` at `gridPoint h α` agrees with `discreteGridOp`. -/
theorem discreteNonlocalOp_gridPoint_eq_discreteGridOp (ω : (Fin d → ℤ) → ℝ) (p h : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℤ) :
    discreteNonlocalOp ω p h φ (gridPoint h α) =
      discreteGridOp ω p (fun γ ↦ φ (gridPoint h γ)) α := by
  rw [discreteNonlocalOp_def, discreteGridOp_def]; exact tsum_congr fun _ ↦ by rw [← gridPoint_add]
private theorem norm_discreteGridOp_term_le {ω : (Fin d → ℤ) → ℝ} {p : ℝ} (hp : 1 < p)
    {ψ : (Fin d → ℤ) → ℝ} (hψ : IsBoundedGridSeq ψ)
    (hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1) (α : Fin d → ℤ)
    (β : {β : Fin d → ℤ // β ≠ 0}) :
    ‖pLaplaceVec p (ψ (α + β.1) - ψ α) * ω β.1‖ ≤ (2 * gridSupNorm ψ) ^ (p - 1) * ω β.1 := by
  rw [norm_mul, norm_pLaplaceVec hp, Real.norm_eq_abs, Real.norm_of_nonneg (hω_nn β)]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) (hω_nn β)
  exact (abs_sub _ _).trans ((add_le_add (hψ.abs_le _) (hψ.abs_le _)).trans_eq (by ring))
/-- Summability of the series defining `discreteGridOp ω p ψ α`. -/
theorem summable_discreteGridOp_term {ω : (Fin d → ℤ) → ℝ} {p : ℝ} (hp : 1 < p)
    {ψ : (Fin d → ℤ) → ℝ} (hψ : IsBoundedGridSeq ψ)
    (hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1)
    (hω_sum : Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦ ω β.1) (α : Fin d → ℤ) :
    Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦ pLaplaceVec p (ψ (α + β.1) - ψ α) * ω β.1 :=
  Summable.of_norm_bounded (hω_sum.mul_left _) (norm_discreteGridOp_term_le hp hψ hω_nn α)
/-- **`ℓ^∞` operator bound Eq. (5.1)** for `discreteGridOp ω p ψ`. -/
theorem abs_discreteGridOp_le {ω : (Fin d → ℤ) → ℝ} {p : ℝ} (hp : 1 < p)
    {ψ : (Fin d → ℤ) → ℝ} (hψ : IsBoundedGridSeq ψ)
    (hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1)
    (hω_sum : Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦ ω β.1) (α : Fin d → ℤ) :
    |discreteGridOp ω p ψ α| ≤
      (2 * gridSupNorm ψ) ^ (p - 1) * ∑' β : {β : Fin d → ℤ // β ≠ 0}, ω β.1 := by
  rw [discreteGridOp_def, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (summable_discreteGridOp_term hp hψ hω_nn hω_sum α).norm).trans
    ((summable_discreteGridOp_term hp hψ hω_nn hω_sum α).norm.tsum_le_tsum
      (norm_discreteGridOp_term_le hp hψ hω_nn α) (hω_sum.mul_left _))
/-- `discreteGridOp ω p` maps `ℓ^∞(ℤ^d)` into `ℓ^∞(ℤ^d)` when `1 < p` and `ω ≥ 0` is summable. -/
theorem isBoundedGridSeq_discreteGridOp {ω : (Fin d → ℤ) → ℝ} {p : ℝ} (hp : 1 < p)
    {ψ : (Fin d → ℤ) → ℝ} (hψ : IsBoundedGridSeq ψ)
    (hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1)
    (hω_sum : Summable fun β : {β : Fin d → ℤ // β ≠ 0} ↦ ω β.1) :
    IsBoundedGridSeq (discreteGridOp ω p ψ) :=
  ⟨(2 * gridSupNorm ψ) ^ (p - 1) * ∑' β : {β : Fin d → ℤ // β ≠ 0}, ω β.1,
    by rintro _ ⟨α, _, rfl⟩; exact abs_discreteGridOp_le hp hψ hω_nn hω_sum α⟩
/-- Solution predicate for the explicit parabolic finite-difference scheme Eq. (2.17). -/
def IsGridSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (U : Fin (N + 1) → (Fin d → ℤ) → ℝ) : Prop :=
  (∀ α : Fin d → ℤ, U 0 α = u₀ (gridPoint h α)) ∧
    ∀ (j : Fin N) (α : Fin d → ℤ),
      U j.succ α = U j.castSucc α + τ * (discreteGridOp ω p (U j.castSucc) α + f (gridPoint h α))
theorem isGridSchemeSol_def (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (U : Fin (N + 1) → (Fin d → ℤ) → ℝ) :
    IsGridSchemeSol ω p h τ N u₀ f U = ((∀ α : Fin d → ℤ, U 0 α = u₀ (gridPoint h α)) ∧
      ∀ (j : Fin N) (α : Fin d → ℤ), U j.succ α = U j.castSucc α +
        τ * (discreteGridOp ω p (U j.castSucc) α + f (gridPoint h α))) := by rfl
@[grind =] theorem isGridSchemeSol_iff {ω : (Fin d → ℤ) → ℝ} {p h τ : ℝ} {N : ℕ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Fin (N + 1) → (Fin d → ℤ) → ℝ} :
    IsGridSchemeSol ω p h τ N u₀ f U ↔ (∀ α : Fin d → ℤ, U 0 α = u₀ (gridPoint h α)) ∧
      ∀ (j : Fin N) (α : Fin d → ℤ), U j.succ α = U j.castSucc α +
        τ * (discreteGridOp ω p (U j.castSucc) α + f (gridPoint h α)) := by rfl
/-- Canonical recursive solution `U : Fin (N + 1) → (Fin d → ℤ) → ℝ` of Eq. (2.17). -/
def gridSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) : Fin (N + 1) → (Fin d → ℤ) → ℝ :=
  Fin.induction (fun α ↦ u₀ (gridPoint h α))
    (fun _ prev α ↦ prev α + τ * (discreteGridOp ω p prev α + f (gridPoint h α)))
theorem gridSchemeSol_def (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) : gridSchemeSol ω p h τ N u₀ f =
      Fin.induction (fun α ↦ u₀ (gridPoint h α))
        (fun _ prev α ↦ prev α + τ * (discreteGridOp ω p prev α + f (gridPoint h α))) := by rfl
@[simp, grind =] theorem gridSchemeSol_zero (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℤ) :
    gridSchemeSol ω p h τ N u₀ f 0 α = u₀ (gridPoint h α) := by simp [gridSchemeSol_def]
@[simp, grind =] theorem gridSchemeSol_succ (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) (α : Fin d → ℤ) :
    gridSchemeSol ω p h τ N u₀ f j.succ α = gridSchemeSol ω p h τ N u₀ f j.castSucc α +
      τ * (discreteGridOp ω p (gridSchemeSol ω p h τ N u₀ f j.castSucc) α +
        f (gridPoint h α)) := by simp [gridSchemeSol_def]
/-- `gridSchemeSol` satisfies `IsGridSchemeSol`. -/
theorem isGridSchemeSol_gridSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGridSchemeSol ω p h τ N u₀ f (gridSchemeSol ω p h τ N u₀ f) :=
  ⟨gridSchemeSol_zero ω p h τ N u₀ f, gridSchemeSol_succ ω p h τ N u₀ f⟩
/-- Uniqueness of solutions to the explicit scheme Eq. (2.17). -/
theorem IsGridSchemeSol.eq_gridSchemeSol {ω : (Fin d → ℤ) → ℝ} {p h τ : ℝ} {N : ℕ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Fin (N + 1) → (Fin d → ℤ) → ℝ}
    (hU : IsGridSchemeSol ω p h τ N u₀ f U) : U = gridSchemeSol ω p h τ N u₀ f := by
  funext j; induction j using Fin.induction with
  | zero => ext α; exact hU.1 α
  | succ j ih => ext α; rw [hU.2 j α, ih, gridSchemeSol_succ]
/-- Every time level `gridSchemeSol ω p h τ N u₀ f j` belongs to `ℓ^∞(ℤ^d)`. -/
theorem isBoundedGridSeq_gridSchemeSol (hd : 1 ≤ d) {s p h τ r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 1 < p) (hh : 0 < h) (hr : 0 < r) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) (N : ℕ) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : BddAbove ((fun x ↦ |u₀ x|) '' Set.univ))
    (hf : BddAbove ((fun x ↦ |f x|) '' Set.univ)) (j : Fin (N + 1)) :
    IsBoundedGridSeq (gridSchemeSol ω p h τ N u₀ f j) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg hs₁ hp0 hh.le hr β.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hh hr
  have hf_seq := isBoundedGridSeq_comp_gridPoint hf h
  refine Fin.induction (motive := fun k ↦ IsBoundedGridSeq (gridSchemeSol ω p h τ N u₀ f k))
    (isBoundedGridSeq_comp_gridPoint hu₀ h) (fun k ih ↦ ?_) j
  have hdisc := isBoundedGridSeq_discreteGridOp hp ih hω_nn hω_sum
  obtain ⟨M₁, hM₁⟩ := ih; obtain ⟨M₂, hM₂⟩ := hdisc; obtain ⟨M₃, hM₃⟩ := hf_seq
  refine ⟨M₁ + |τ| * (M₂ + M₃), ?_⟩
  rintro _ ⟨α, _, rfl⟩; dsimp only; rw [gridSchemeSol_succ]
  refine (abs_add_le _ _).trans (add_le_add (hM₁ ⟨α, mem_univ α, rfl⟩) ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (hM₂ ⟨α, mem_univ α, rfl⟩) (hM₃ ⟨α, mem_univ α, rfl⟩)))
    (abs_nonneg τ)
/-- **`ℓ^∞` Existence and Uniqueness for the Explicit Parabolic Scheme (Eq. (2.17)).** -/
theorem existsUnique_bounded_gridSchemeSol (hd : 1 ≤ d) {s p h r a : ℝ} (τ : ℝ) (N : ℕ)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) (hh : 0 < h) (hr : 0 < r)
    {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f) :
    ∃! U : Fin (N + 1) → (Fin d → ℤ) → ℝ,
      (∀ j, IsBoundedGridSeq (U j)) ∧ IsGridSchemeSol ω p h τ N u₀ f U :=
  ⟨gridSchemeSol ω p h τ N u₀ f,
    ⟨isBoundedGridSeq_gridSchemeSol hd hs₀ hs₁ hp hh hr hω N hu₀.1 hf.1,
      isGridSchemeSol_gridSchemeSol ω p h τ N u₀ f⟩,
    fun _ hU ↦ hU.2.eq_gridSchemeSol⟩
end DataAndScheme

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses on `[Nontrivial]` Carriers -/
section Witnesses
/-- Positive `[Nontrivial]` witness: `x ↦ sin (x 0)` is `IsBoundedHolderData a` (`a ≤ 1`). -/
theorem isBoundedHolderData_sin_coord {a : ℝ} (ha₁ : a ≤ 1) :
    IsBoundedHolderData (d := 1) a (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) := by
  refine ⟨⟨1, by rintro _ ⟨x, _, rfl⟩; exact Real.abs_sin_le_one (x 0)⟩, ?_⟩
  have hlip : LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) Set.univ :=
    (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)).lipschitzOnWith
  have hbd : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), ‖Real.sin (x 0)‖ ≤ (1 : ℝ≥0) :=
    fun x _ ↦ by rw [Real.norm_eq_abs, NNReal.coe_one]; exact Real.abs_sin_le_one (x 0)
  exact ⟨1 + 2 * 1, holderOnWith_univ.mp
    (hlip.holderOnWith_of_norm_le hbd (Real.toNNReal_le_one.mpr ha₁))⟩
/-- Negative `[Nontrivial]` witness (unbounded): `x ↦ x 0` fails `IsBoundedHolderData a`. -/
theorem not_isBoundedHolderData_coord (a : ℝ) :
    ¬ IsBoundedHolderData (d := 1) a (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  rintro ⟨⟨M, hM⟩, -⟩; let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ max M 0 + 1)
  have hle := hM ⟨x, mem_univ x, rfl⟩; have hx : x 0 = max M 0 + 1 := rfl
  linarith [le_max_left M 0, le_abs_self (x 0), hx]
/-- Negative `[Nontrivial]` witness: step function fails `IsBoundedHolderData a` (`0 < a`). -/
theorem not_isBoundedHolderData_step {a : ℝ} (ha : 0 < a) :
    ¬ IsBoundedHolderData (d := 1) a
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ if 0 ≤ x 0 then (1 : ℝ) else 0) := by
  rintro ⟨-, C, hC⟩
  have hcont := (hC.uniformContinuous (Real.toNNReal_pos.mpr ha)).continuous
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨WithLp.toLp 2 fun _ ↦ -1, by norm_num⟩ ⟨0, by norm_num⟩ (c := (1 / 2 : ℝ))
  dsimp only at hx; split_ifs at hx <;> norm_num at hx
/-- Negative `[Nontrivial]` witness for `IsSchemeWeightFamily`: constant `-1` on `Fin 1 → ℤ`. -/
theorem not_isSchemeWeightFamily_neg_one :
    ¬ IsSchemeWeightFamily (d := 1) (1 / 2) 3 (1 / 2) (1 / 2) (fun _ ↦ -1) := by
  intro hω; let α₀ : Fin 1 → ℤ := fun _ ↦ 1
  have hne : α₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [α₀] at this
  have hnn := hω.nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) hne
  norm_num at hnn
/-- Positive `[Nontrivial]` witness: Kronecker delta at `0` on `Fin 1 → ℤ`. -/
theorem isBoundedGridSeq_ite_zero :
    IsBoundedGridSeq (d := 1) (fun α : Fin 1 → ℤ ↦ if α = 0 then (1 : ℝ) else 0) :=
  ⟨1, by rintro _ ⟨α, _, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
/-- Negative `[Nontrivial]` witness for `IsBoundedGridSeq`: linear growth `α ↦ α 0`. -/
theorem not_isBoundedGridSeq_coord :
    ¬ IsBoundedGridSeq (d := 1) (fun α : Fin 1 → ℤ ↦ (α 0 : ℝ)) := by
  rintro ⟨M, hM⟩; let α : Fin 1 → ℤ := fun _ ↦ ⌈max M 0⌉ + 1
  have hle := hM ⟨α, mem_univ α, rfl⟩
  have hk : max M 0 + 1 ≤ (α 0 : ℝ) := by dsimp [α]; push_cast; linarith [Int.le_ceil (max M 0)]
  linarith [le_max_left M 0, le_abs_self (α 0 : ℝ)]
/-- Negative `[Nontrivial]` witness for `IsGridSchemeSol`: constant `1` fails zero-data scheme. -/
theorem not_isGridSchemeSol_const_one :
    ¬ IsGridSchemeSol (d := 1) (schemeWeightMid (1 / 2) 3 (1 / 2) (1 / 2)) 3 (1 / 2) (1 / 2) 1
      0 0 (fun _ _ ↦ 1) := by
  rintro ⟨h0, -⟩; have h := h0 0; norm_num at h
end Witnesses
end Papers.arxiv_2303_02502
end
