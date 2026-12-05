module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Lyuben Lichev, Dieter
   Mitsche, Alexandra Wesolek, "Sharp threshold for embedding balanced spanning trees in random
   geometric graphs", arXiv:2303.14229, https://arxiv.org/abs/2303.14229, DOI:
   https://doi.org/10.1002/jgt.23106. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14229.Basic
public import Papers.arxiv_2303_14229.Auxiliary
public import Papers.arxiv_2303_14229.Tessellation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concentration Bounds, Corner Cubes, and Almost Sure Regularity

Probabilistic concentration lemmas and almost sure geometric regularity for the coupled random
geometric graph sequence under `uniformCubeSeqMeasure d`, formalizing the corner-cube hitting
bound (for `thm:tree` item (i)), almost sure injectivity and grid-boundary avoidance, and the
Chernoff union bound `Claim claim:tree1` (for `thm:tree` item (ii)) in *Sharp threshold for
embedding balanced spanning trees in random geometric graphs* (`arXiv:2303.14229`).

## Main declarations

- `measurableSet_preimage_box`, `uniformCubeMeasure_real_preimage_box`, `cornerZeroCube`,
  `cornerOneCube`, `uniformCubeMeasure_real_preimage_cornerZeroCube`,
  `uniformCubeMeasure_real_preimage_cornerOneCube`, `dist_ge_of_mem_cornerCubes`: exact cube
  probabilities and corner-cube distance lower bound.
- `ae_injective_uniformCubeSeqMeasure`, `ae_notMem_gridBoundary_uniformCubeSeqMeasure`,
  `ae_rggPointSet_card_and_subset`: almost sure distinctness and grid-boundary avoidance.
- `cornerHittingEvent`, `measurableSet_cornerHittingEvent`, `tendsto_cornerHittingEvent`:
  asymptotic corner-cube hitting event for the lower threshold.
- `hasLaw_cubeCount`, `measureReal_cubeCount_tail_le`, `exp_neg_cbrt_div_three_le`,
  `summable_inv_add_sq`, `tsum_inv_add_sq_le`, `claimTree1Event`,
  `measurableSet_claimTree1Event`, `tendsto_claimTree1Event`: binomial law, Chernoff cube-count
  tail, telescoping series bound, and `Claim claim:tree1`.

## Source correspondence

- `main.tex`: lines 1038–1052 (corner-cube hitting lower bound for
  `thm:tree` item (i)) and lines 1059–1083 (`Claim claim:tree1`, almost sure boundary avoidance,
  and almost sure point distinctness for `thm:tree` item (ii)).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2303_14229

/-! ### 1. Box Probabilities and Corner Cubes under `uniformCubeMeasure d` -/

section BoxProbabilities

private theorem uniformCubeMeasure_real_preimage_pi_Icc {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    (uniformCubeMeasure d).real
        (toEucl ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)}) =
      ∏ i : Fin d, (b i - a i) := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hpre :
      toEucl ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} =
        Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, toEucl_apply, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  rw [hpre, measureReal_def, uniformCubeMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsub : Set.Icc (a i) (b i) ⊆ Set.Icc (0 : ℝ) 1 := fun _ hy ↦
    ⟨(ha i).trans hy.1, hy.2.trans (hb i)⟩
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))]

/-- The preimage of a grid cube `q.box` under `toEucl` is Borel measurable. -/
theorem measurableSet_preimage_box {d s k : ℕ} (q : GridCube d s k) :
    MeasurableSet (toEucl ⁻¹' q.box) :=
  q.measurableSet_box.preimage (measurable_toEucl d)

/-- Exact probability `(uniformCubeMeasure d).real (toEucl ⁻¹' q.box) = s^{-kd}` for `0 < s`. -/
theorem uniformCubeMeasure_real_preimage_box {d s k : ℕ} (hs : 0 < s) (q : GridCube d s k) :
    (uniformCubeMeasure d).real (toEucl ⁻¹' q.box) = (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) := by
  have hpow_pos : (0 : ℝ) < (s : ℝ) ^ k := pow_pos (by exact_mod_cast hs) k
  have hvol := uniformCubeMeasure_real_preimage_pi_Icc
    (fun i : Fin d ↦ (q.coord i : ℝ) / (s : ℝ) ^ k)
    (fun i : Fin d ↦ ((q.coord i : ℝ) + 1) / (s : ℝ) ^ k)
    (fun i ↦ div_nonneg (Nat.cast_nonneg _) hpow_pos.le)
    (fun i ↦ div_le_div_of_nonneg_right (by linarith) hpow_pos.le)
    (fun i ↦ (div_le_one hpow_pos).mpr (by exact_mod_cast (q.coord i).isLt))
  have hbox : toEucl ⁻¹' q.box =
      toEucl ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
        x i ∈ Set.Icc ((q.coord i : ℝ) / (s : ℝ) ^ k) (((q.coord i : ℝ) + 1) / (s : ℝ) ^ k)} := by
    ext x; simp [GridCube.box_def]
  rw [hbox, hvol]
  have hterm : ∀ i : Fin d,
      ((q.coord i : ℝ) + 1) / (s : ℝ) ^ k - (q.coord i : ℝ) / (s : ℝ) ^ k = 1 / (s : ℝ) ^ k :=
    fun _ ↦ by ring
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_fin, one_div,
    inv_pow, ← pow_mul, zpow_neg, zpow_natCast]

/-- Corner cube `c_0 = [0, 1/h]^d` containing the origin `(0, ..., 0)`. -/
def cornerZeroCube (d h : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) (1 / (h : ℝ))}

/-- Definitional unfolding of `cornerZeroCube`. -/
theorem cornerZeroCube_def (d h : ℕ) :
    cornerZeroCube d h = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) (1 / (h : ℝ))} := by rfl

/-- Membership characterization for `cornerZeroCube`. -/
@[simp]
theorem mem_cornerZeroCube_iff {d h : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cornerZeroCube d h ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) (1 / (h : ℝ)) := by
  rw [cornerZeroCube_def]; rfl

/-- `cornerZeroCube d h` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_cornerZeroCube (d h : ℕ) : IsClosed (cornerZeroCube d h) := by
  rw [show cornerZeroCube d h = ⋂ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (0 : ℝ) (1 / (h : ℝ)) by ext x; simp]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- `cornerZeroCube d h` is Borel measurable. -/
theorem measurableSet_cornerZeroCube (d h : ℕ) : MeasurableSet (cornerZeroCube d h) :=
  (isClosed_cornerZeroCube d h).measurableSet

/-- The preimage of `cornerZeroCube d h` under `toEucl` is Borel measurable. -/
theorem measurableSet_preimage_cornerZeroCube (d h : ℕ) :
    MeasurableSet (toEucl ⁻¹' cornerZeroCube d h) :=
  (measurableSet_cornerZeroCube d h).preimage (measurable_toEucl d)

/-- Corner cube `c_1 = [1 - 1/h, 1]^d` containing the opposite corner `(1, ..., 1)`. -/
def cornerOneCube (d h : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (1 - 1 / (h : ℝ)) 1}

/-- Definitional unfolding of `cornerOneCube`. -/
theorem cornerOneCube_def (d h : ℕ) :
    cornerOneCube d h = {x | ∀ i : Fin d, x i ∈ Set.Icc (1 - 1 / (h : ℝ)) 1} := by rfl

/-- Membership characterization for `cornerOneCube`. -/
@[simp]
theorem mem_cornerOneCube_iff {d h : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cornerOneCube d h ↔ ∀ i : Fin d, x i ∈ Set.Icc (1 - 1 / (h : ℝ)) 1 := by
  rw [cornerOneCube_def]; rfl

/-- `cornerOneCube d h` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_cornerOneCube (d h : ℕ) : IsClosed (cornerOneCube d h) := by
  rw [show cornerOneCube d h = ⋂ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (1 - 1 / (h : ℝ)) 1 by ext x; simp]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- `cornerOneCube d h` is Borel measurable. -/
theorem measurableSet_cornerOneCube (d h : ℕ) : MeasurableSet (cornerOneCube d h) :=
  (isClosed_cornerOneCube d h).measurableSet

/-- The preimage of `cornerOneCube d h` under `toEucl` is Borel measurable. -/
theorem measurableSet_preimage_cornerOneCube (d h : ℕ) :
    MeasurableSet (toEucl ⁻¹' cornerOneCube d h) :=
  (measurableSet_cornerOneCube d h).preimage (measurable_toEucl d)

/-- Exact probability of `cornerZeroCube d h` under `uniformCubeMeasure d` for `1 ≤ h`. -/
theorem uniformCubeMeasure_real_preimage_cornerZeroCube {d h : ℕ} (hh : 1 ≤ h) :
    (uniformCubeMeasure d).real (toEucl ⁻¹' cornerZeroCube d h) = (1 / (h : ℝ)) ^ d := by
  have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hle1 : 1 / (h : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hh_real
  have hvol := uniformCubeMeasure_real_preimage_pi_Icc (d := d)
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1 / (h : ℝ))
    (fun _ ↦ le_rfl) (fun _ ↦ by positivity) (fun _ ↦ hle1)
  simpa [cornerZeroCube_def] using hvol

/-- Exact probability of `cornerOneCube d h` under `uniformCubeMeasure d` for `1 ≤ h`. -/
theorem uniformCubeMeasure_real_preimage_cornerOneCube {d h : ℕ} (hh : 1 ≤ h) :
    (uniformCubeMeasure d).real (toEucl ⁻¹' cornerOneCube d h) = (1 / (h : ℝ)) ^ d := by
  have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hle1 : 1 / (h : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hh_real
  have hvol := uniformCubeMeasure_real_preimage_pi_Icc (d := d)
    (fun _ ↦ 1 - 1 / (h : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ sub_nonneg.mpr hle1) (fun _ ↦ sub_le_self 1 (by positivity)) (fun _ ↦ le_rfl)
  simpa [cornerOneCube_def, Finset.prod_const] using hvol

/-- Euclidean separation between `cornerZeroCube d h` and `cornerOneCube d h` for `2 ≤ h`. -/
theorem dist_ge_of_mem_cornerCubes {d h : ℕ} (hh : 2 ≤ h)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ cornerZeroCube d h)
    (hv : v ∈ cornerOneCube d h) :
    Real.sqrt (d : ℝ) * (1 - 2 / (h : ℝ)) ≤ dist u v := by
  rw [mem_cornerZeroCube_iff] at hu
  rw [mem_cornerOneCube_iff] at hv
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hc : 0 ≤ 1 - 2 / (h : ℝ) := by linarith [(div_le_one (by linarith)).mpr hh_real]
  have hsq : (Real.sqrt (d : ℝ) * (1 - 2 / (h : ℝ))) ^ 2 ≤ dist u v ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      show (d : ℝ) * (1 - 2 / (h : ℝ)) ^ 2 = ∑ _i : Fin d, (1 - 2 / (h : ℝ)) ^ 2 by
        simp [Finset.sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff : 1 - 2 / (h : ℝ) ≤ v.ofLp i - u.ofLp i :=
      by linarith [(hu i).2, (hv i).1, show 2 / (h : ℝ) = 2 * (1 / (h : ℝ)) by ring]
    have habs : 1 - 2 / (h : ℝ) ≤ |u.ofLp i - v.ofLp i| :=
      hdiff.trans (le_trans (le_abs_self _) (by rw [abs_sub_comm]))
    rw [Real.dist_eq]
    exact sq_le_sq' (by linarith) habs
  exact le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg hsq

end BoxProbabilities

/-! ### 2. Almost Sure Injectivity and Grid-Boundary Avoidance -/

section AlmostSureRegularity

/-- Every coordinate hyperplane `{x : Fin d → ℝ | x i = c}` has measure zero under
`uniformCubeMeasure d`. -/
theorem uniformCubeMeasure_coord_eq_zero (d : ℕ) (i : Fin d) (c : ℝ) :
    uniformCubeMeasure d {x : Fin d → ℝ | x i = c} = 0 := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hmp : MeasurePreserving (fun x : Fin d → ℝ ↦ x i)
      (uniformCubeMeasure d) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [uniformCubeMeasure_def]
    exact measurePreserving_eval (fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) i
  have hpre : (fun x : Fin d → ℝ ↦ x i) ⁻¹' {c} = {x : Fin d → ℝ | x i = c} := rfl
  rw [← hpre, hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet,
    Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left (by simp)

/-- Almost surely under `uniformCubeSeqMeasure d` (`0 < d`), the sequence `ω : ℕ → Fin d → ℝ`
is injective. -/
theorem ae_injective_uniformCubeSeqMeasure {d : ℕ} (hd : 0 < d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, Function.Injective ω := by
  have hpair : ∀ i j : ℕ, i ≠ j → ∀ᵐ ω ∂uniformCubeSeqMeasure d, ω i ≠ ω j := by
    intro i j hij
    let φ : Fin 2 → ℕ := ![i, j]
    have hφ : Function.Injective φ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [φ]
    have hcomp := (measurePreserving_finTwoArrow (uniformCubeMeasure d)).comp
      (measurePreserving_comp_uniformCubeSeqMeasure (ι := Fin 2) d hφ)
    have hdiag : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2} :=
      isClosed_diagonal.measurableSet
    have hpre :
        (MeasurableEquiv.finTwoArrow ∘ fun (ω : ℕ → Fin d → ℝ) (k : Fin 2) ↦ ω (φ k)) ⁻¹'
          {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2} =
        {ω : ℕ → Fin d → ℝ | ω i = ω j} := by ext ω; simp [φ]
    have hzero : uniformCubeSeqMeasure d {ω : ℕ → Fin d → ℝ | ω i = ω j} = 0 := by
      rw [← hpre, hcomp.measure_preimage hdiag.nullMeasurableSet, Measure.prod_apply hdiag]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)).2
        (ae_of_all _ fun x ↦ ?_)
      have hslice : Prod.mk x ⁻¹' {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      dsimp only; rw [hslice]
      exact measure_mono_null (by rintro y rfl; rfl)
        (uniformCubeMeasure_coord_eq_zero d ⟨0, hd⟩ (x ⟨0, hd⟩))
    rw [ae_iff]; simpa using hzero
  have hall : ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ i j : ℕ, i ≠ j → ω i ≠ ω j := by
    simp_rw [ae_all_iff]; exact hpair
  filter_upwards [hall] with ω hω i j hij
  by_contra hne; exact hω i j hne hij

/-- Almost surely under `uniformCubeSeqMeasure d`, no point `toEucl (ω j)` lies on any grid
boundary `gridBoundary d s k` for `2 ≤ s`. -/
theorem ae_notMem_gridBoundary_uniformCubeSeqMeasure (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      ∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k := by
  have hcoord : ∀ j s k : ℕ, ∀ i : Fin d, ∀ m : ℕ,
      ∀ᵐ ω ∂uniformCubeSeqMeasure d, (ω j) i ≠ (m : ℝ) / (s : ℝ) ^ k := by
    intro j s k i m
    rw [ae_iff]
    change uniformCubeSeqMeasure d {ω : ℕ → Fin d → ℝ | ¬ (ω j) i ≠ (m : ℝ) / (s : ℝ) ^ k} = 0
    simp only [not_not]
    have hmp := measurePreserving_eval_uniformCubeSeqMeasure d j
    have hm : MeasurableSet {x : Fin d → ℝ | x i = (m : ℝ) / (s : ℝ) ^ k} :=
      (measurableSet_singleton _).preimage (measurable_pi_apply i)
    have hpre : (fun ω : ℕ → Fin d → ℝ ↦ ω j) ⁻¹'
        {x : Fin d → ℝ | x i = (m : ℝ) / (s : ℝ) ^ k} =
        {ω : ℕ → Fin d → ℝ | (ω j) i = (m : ℝ) / (s : ℝ) ^ k} := rfl
    rw [← hpre, hmp.measure_preimage hm.nullMeasurableSet]
    exact uniformCubeMeasure_coord_eq_zero d i _
  have hall : ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      ∀ j s k : ℕ, ∀ i : Fin d, ∀ m : ℕ, (ω j) i ≠ (m : ℝ) / (s : ℝ) ^ k := by
    simp_rw [ae_all_iff]; exact hcoord
  filter_upwards [hall] with ω hω j s k _ hmem
  rw [gridBoundary_def] at hmem
  rcases hmem with ⟨i, m, hm⟩
  rw [toEucl_apply] at hm
  exact hω j s k i m hm

/-- When `ω` is injective, the point set `rggPointSet n ω` has cardinality `n`. -/
theorem card_rggPointSet_eq_of_injective {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hω : Function.Injective ω) (n : ℕ) : (rggPointSet n ω).card = n := by
  rw [rggPointSet_def,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hω (toEucl_injective d h)), Finset.card_range]

/-- When all points of `ω` lie in `[0, 1]^d` and avoid `gridBoundary d s k`, `rggPointSet n ω`
lies in `unitCubeEucl d \ tessellationBoundary d s k`. -/
theorem rggPointSet_subset_diff_tessellationBoundary {d : ℕ} {ω : ℕ → Fin d → ℝ}
    (hcube : ∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d)
    (hbnd : ∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k)
    (n s k : ℕ) (hs : 2 ≤ s) :
    (rggPointSet n ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      unitCubeEucl d \ tessellationBoundary d s k := by
  intro x hx
  simp only [Finset.mem_coe, rggPointSet_def, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨j, _, rfl⟩
  exact ⟨hcube j, fun htess ↦
    hbnd j s k hs (tessellationBoundary_subset_gridBoundary d s k htess)⟩

/-- Almost surely under `uniformCubeSeqMeasure d` (`0 < d`), every `rggPointSet n ω` has `n`
distinct points and lies in `unitCubeEucl d \ tessellationBoundary d s k` for all `2 ≤ s`. -/
theorem ae_rggPointSet_card_and_subset {d : ℕ} (hd : 0 < d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ n s k : ℕ, 2 ≤ s →
      (rggPointSet n ω).card = n ∧
      (rggPointSet n ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        unitCubeEucl d \ tessellationBoundary d s k := by
  filter_upwards [ae_forall_mem_Icc_uniformCubeSeqMeasure d,
    ae_injective_uniformCubeSeqMeasure hd,
    ae_notMem_gridBoundary_uniformCubeSeqMeasure d] with ω hcube hinj hbnd n s k hs
  exact ⟨card_rggPointSet_eq_of_injective hinj n,
    rggPointSet_subset_diff_tessellationBoundary
      (fun j ↦ (toEucl_mem_unitCubeEucl_iff (ω j)).mpr (hcube j)) hbnd n s k hs⟩

end AlmostSureRegularity

/-! ### 3. Corner-Cube Lower-Bound Concentration (`thm:tree` item (i)) -/

section CornerConcentration

/-- Event that the first `2^(h+1) - 1` points of `ω` hit both `cornerZeroCube d h` and
`cornerOneCube d h`. -/
def cornerHittingEvent (d h : ℕ) : Set (ℕ → Fin d → ℝ) :=
  {ω | (∃ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∈ cornerZeroCube d h) ∧
    (∃ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∈ cornerOneCube d h)}

/-- Definitional unfolding of `cornerHittingEvent`. -/
theorem cornerHittingEvent_def (d h : ℕ) :
    cornerHittingEvent d h =
      {ω | (∃ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∈ cornerZeroCube d h) ∧
        (∃ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∈ cornerOneCube d h)} := by rfl

/-- Membership characterization for `cornerHittingEvent`. -/
@[simp]
theorem mem_cornerHittingEvent_iff {d h : ℕ} (ω : ℕ → Fin d → ℝ) :
    ω ∈ cornerHittingEvent d h ↔
      (∃ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∈ cornerZeroCube d h) ∧
      (∃ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∈ cornerOneCube d h) := by
  rw [cornerHittingEvent_def]; rfl

/-- `cornerHittingEvent d h` is Borel measurable. -/
theorem measurableSet_cornerHittingEvent (d h : ℕ) :
    MeasurableSet (cornerHittingEvent d h) := by
  have heq : cornerHittingEvent d h =
      (⋃ j ∈ Finset.range (2 ^ (h + 1) - 1),
        (fun ω : ℕ → Fin d → ℝ ↦ toEucl (ω j)) ⁻¹' cornerZeroCube d h) ∩
      (⋃ j ∈ Finset.range (2 ^ (h + 1) - 1),
        (fun ω : ℕ → Fin d → ℝ ↦ toEucl (ω j)) ⁻¹' cornerOneCube d h) := by
    ext ω; simp [Finset.mem_range]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_ <;> refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
  · exact (measurableSet_cornerZeroCube d h).preimage
      ((measurable_toEucl d).comp (measurable_pi_apply j))
  · exact (measurableSet_cornerOneCube d h).preimage
      ((measurable_toEucl d).comp (measurable_pi_apply j))

private theorem measureReal_forall_not_mem_seq {d N : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    (uniformCubeSeqMeasure d).real {ω : ℕ → Fin d → ℝ | ∀ j < N, toEucl (ω j) ∉ S} =
      (1 - (uniformCubeMeasure d).real (toEucl ⁻¹' S)) ^ N := by
  have hmp := measurePreserving_comp_uniformCubeSeqMeasure (ι := Fin N) d Fin.val_injective
  have hpre :
      (fun (ω : ℕ → Fin d → ℝ) (k : Fin N) ↦ ω k.1) ⁻¹'
        {Ψ : Fin N → Fin d → ℝ | ∀ k : Fin N, Ψ k ∉ toEucl ⁻¹' S} =
      {ω : ℕ → Fin d → ℝ | ∀ j < N, toEucl (ω j) ∉ S} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h k ↦ h k.1 k.2⟩
  have hS_pre : MeasurableSet (toEucl ⁻¹' S) := hS.preimage (measurable_toEucl d)
  have hm : MeasurableSet {Ψ : Fin N → Fin d → ℝ | ∀ k : Fin N, Ψ k ∉ toEucl ⁻¹' S} := by
    rw [show {Ψ : Fin N → Fin d → ℝ | ∀ k : Fin N, Ψ k ∉ toEucl ⁻¹' S} =
        ⋂ k : Fin N, (fun Ψ : Fin N → Fin d → ℝ ↦ Ψ k) ⁻¹' (toEucl ⁻¹' S)ᶜ by ext Ψ; simp]
    exact MeasurableSet.iInter fun k ↦ hS_pre.compl.preimage (measurable_pi_apply k)
  rw [← hpre, hmp.measureReal_preimage hm.nullMeasurableSet, ← uniformSampleMeasure_def,
    measureReal_forall_not_mem_uniformSample (uniformCubeMeasure d) hS_pre, Fintype.card_fin]

private theorem two_pow_div_pow_ge_linear {d h : ℕ} (hh : 1 ≤ h) :
    ((Real.log 2) ^ (d + 1) / ((d + 1).factorial : ℝ)) * (h : ℝ) ≤
      (2 : ℝ) ^ h / (h : ℝ) ^ d := by
  have hpos_h : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hpow_pos : (0 : ℝ) < (h : ℝ) ^ d := pow_pos hpos_h d
  have hlog_nonneg : 0 ≤ (h : ℝ) * Real.log 2 :=
    mul_nonneg hpos_h.le (Real.log_nonneg one_le_two)
  have hexp : Real.exp ((h : ℝ) * Real.log 2) = (2 : ℝ) ^ h := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hfac := Real.pow_div_factorial_le_exp _ hlog_nonneg (d + 1)
  rw [hexp] at hfac
  rw [le_div_iff₀ hpow_pos]
  calc
    ((Real.log 2) ^ (d + 1) / ((d + 1).factorial : ℝ)) * (h : ℝ) * (h : ℝ) ^ d
        = ((h : ℝ) * Real.log 2) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
          rw [mul_pow, pow_succ']; ring
    _ ≤ (2 : ℝ) ^ h := hfac

/-- The corner-cube hitting event occurs asymptotically almost surely as `h → ∞`. -/
theorem tendsto_cornerHittingEvent (d : ℕ) :
    Tendsto (fun h ↦ (uniformCubeSeqMeasure d).real (cornerHittingEvent d h))
      atTop (nhds 1) := by
  have hbound : ∀ᶠ h : ℕ in atTop,
      0 ≤ 1 - (uniformCubeSeqMeasure d).real (cornerHittingEvent d h) ∧
      1 - (uniformCubeSeqMeasure d).real (cornerHittingEvent d h) ≤
        2 * Real.exp (-((2 : ℝ) ^ h / (h : ℝ) ^ d)) := by
    filter_upwards [eventually_ge_atTop 1] with h hh
    have hm := measurableSet_cornerHittingEvent d h
    have hcomp_eq :
        1 - (uniformCubeSeqMeasure d).real (cornerHittingEvent d h) =
          (uniformCubeSeqMeasure d).real (cornerHittingEvent d h)ᶜ := by
      rw [measureReal_compl hm]; simp [measureReal_def]
    refine ⟨hcomp_eq ▸ measureReal_nonneg, ?_⟩
    rw [hcomp_eq]
    have hsplit :
        (cornerHittingEvent d h)ᶜ =
          {ω : ℕ → Fin d → ℝ | ∀ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∉ cornerZeroCube d h} ∪
          {ω : ℕ → Fin d → ℝ | ∀ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∉ cornerOneCube d h} := by
      ext ω
      simp only [Set.mem_compl_iff, mem_cornerHittingEvent_iff, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hn ↦ by by_contra h'; push Not at h'; exact hn h',
        fun hu ⟨h0, h1⟩ ↦ hu.elim (fun ha ↦ by rcases h0 with ⟨j, hj, hm⟩; exact ha j hj hm)
          (fun hb ↦ by rcases h1 with ⟨j, hj, hm⟩; exact hb j hj hm)⟩
    have hunion :
        (uniformCubeSeqMeasure d).real (cornerHittingEvent d h)ᶜ ≤
          2 * (1 - (1 / (h : ℝ)) ^ d) ^ (2 ^ (h + 1) - 1) := by
      have hle := measureReal_union_le (μ := uniformCubeSeqMeasure d)
        {ω : ℕ → Fin d → ℝ | ∀ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∉ cornerZeroCube d h}
        {ω : ℕ → Fin d → ℝ | ∀ j < 2 ^ (h + 1) - 1, toEucl (ω j) ∉ cornerOneCube d h}
      rw [← hsplit, measureReal_forall_not_mem_seq (measurableSet_cornerZeroCube d h),
        measureReal_forall_not_mem_seq (measurableSet_cornerOneCube d h),
        uniformCubeMeasure_real_preimage_cornerZeroCube hh,
        uniformCubeMeasure_real_preimage_cornerOneCube hh] at hle
      linarith
    have hp_nonneg : 0 ≤ 1 - (1 / (h : ℝ)) ^ d := by
      have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith [pow_le_one₀ (n := d) (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
        ((div_le_one (by linarith)).mpr hh_real)]
    have hpow_le : (1 - (1 / (h : ℝ)) ^ d) ^ (2 ^ (h + 1) - 1) ≤
        (Real.exp (-(1 / (h : ℝ)) ^ d)) ^ (2 ^ (h + 1) - 1) :=
      pow_le_pow_left₀ hp_nonneg (by linarith [Real.add_one_le_exp (-(1 / (h : ℝ)) ^ d)]) _
    have hexp2 : (Real.exp (-(1 / (h : ℝ)) ^ d)) ^ (2 ^ (h + 1) - 1) ≤
        Real.exp (-((2 : ℝ) ^ h / (h : ℝ) ^ d)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hleN : (2 : ℕ) ^ h ≤ 2 ^ (h + 1) - 1 := by
        have h2 : 1 ≤ 2 ^ h := Nat.one_le_two_pow; rw [pow_succ]; omega
      have hleN_real : (2 : ℝ) ^ h ≤ ((2 ^ (h + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hleN
      have hmul := mul_le_mul_of_nonneg_right hleN_real (by positivity : 0 ≤ (1 / (h : ℝ)) ^ d)
      rw [one_div, inv_pow, ← div_eq_mul_inv] at hmul
      rwa [one_div, inv_pow, mul_neg, neg_le_neg_iff, ← div_eq_mul_inv]
    exact hunion.trans (by linarith [hpow_le.trans hexp2])
  have hc_pos : 0 < (Real.log 2) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  have ht_ratio : Tendsto (fun h : ℕ ↦ (2 : ℝ) ^ h / (h : ℝ) ^ d) atTop atTop :=
    tendsto_atTop_mono' atTop
      (eventually_ge_atTop 1 |>.mono fun h hh ↦ two_pow_div_pow_ge_linear hh)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos)
  have ht_exp : Tendsto (fun h : ℕ ↦ 2 * Real.exp (-((2 : ℝ) ^ h / (h : ℝ) ^ d)))
      atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_ratio))
  have ht_compl : Tendsto
      (fun h : ℕ ↦ 1 - (uniformCubeSeqMeasure d).real (cornerHittingEvent d h))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_exp
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht_compl

end CornerConcentration

/-! ### 4. Point-Count Concentration (`Claim claim:tree1`, `thm:tree` item (ii)) -/

section ClaimTree1Concentration

/-- Exact binomial law `Bin(n, s^{-kd})` for the number of points in `rggPointSet n ω` falling in
a grid cube `q : GridCube d s k` (`0 < s`). -/
theorem hasLaw_cubeCount {d s k : ℕ} (hs : 0 < s) (q : GridCube d s k)
    [DecidablePred (· ∈ q.box)] (n : ℕ) :
    HasLaw (fun ω : ℕ → Fin d → ℝ ↦ #{j : Fin n | toEucl (ω j.1) ∈ q.box})
      Bin(n, ⟨(s : ℝ) ^ (-((k * d : ℕ) : ℤ)),
        zpow_nonneg (Nat.cast_nonneg s) _,
        zpow_le_one_of_nonpos₀ (by exact_mod_cast hs) (by omega)⟩)
      (uniformCubeSeqMeasure d) := by
  have hmp := measurePreserving_comp_uniformCubeSeqMeasure (ι := Fin n) d Fin.val_injective
  let _ : DecidablePred (· ∈ toEucl ⁻¹' q.box) := fun x ↦ ‹DecidablePred (· ∈ q.box)› (toEucl x)
  have hlaw := hasLaw_card_filter_mem_uniformSample (ι := Fin n) (uniformCubeMeasure d)
    (measurableSet_preimage_box q)
  have hp_eq :
      (⟨(uniformCubeMeasure d).real (toEucl ⁻¹' q.box),
          measureReal_nonneg, measureReal_le_one⟩ : unitInterval) =
        ⟨(s : ℝ) ^ (-((k * d : ℕ) : ℤ)),
          zpow_nonneg (Nat.cast_nonneg s) _,
          zpow_le_one_of_nonpos₀ (by exact_mod_cast hs) (by omega)⟩ :=
    Subtype.ext (uniformCubeMeasure_real_preimage_box hs q)
  rw [uniformSampleMeasure_def, Fintype.card_fin, hp_eq] at hlaw
  exact hlaw.fun_comp hmp.hasLaw

/-- Two-sided Chernoff tail bound `≤ 2 exp (-n^{1/3} / 3)` for the point count of a single cube
`q : GridCube d s k` when `s^{kd} < n^{1/3}`. -/
theorem measureReal_cubeCount_tail_le {d s k n : ℕ} (hs : 0 < s) (q : GridCube d s k)
    [DecidablePred (· ∈ q.box)] (hn_cond : (s : ℝ) ^ (k * d) < (n : ℝ) ^ ((1 : ℝ) / 3)) :
    (uniformCubeSeqMeasure d).real
        {ω : ℕ → Fin d → ℝ | (n : ℝ) ^ ((2 : ℝ) / 3) <
          |(#{j : Fin n | toEucl (ω j.1) ∈ q.box} : ℝ) -
            (s : ℝ) ^ (-((k * d : ℕ) : ℤ)) * (n : ℝ)|} ≤
      2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3)) / 3) := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hskd_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ (k * d) := one_le_pow₀ hs_real
  have hskd_pos : (0 : ℝ) < (s : ℝ) ^ (k * d) := lt_of_lt_of_le zero_lt_one hskd_ge1
  have hn_gt1 : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := lt_of_le_of_lt hskd_ge1 hn_cond
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0; norm_num at hn_gt1
  let p : ℝ := (s : ℝ) ^ (-((k * d : ℕ) : ℤ))
  have hp_val : p = ((s : ℝ) ^ (k * d))⁻¹ := by dsimp only [p]; rw [zpow_neg, zpow_natCast]
  have hpn_pos : 0 < p * (n : ℝ) := by rw [hp_val]; positivity
  let δ : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3) / (p * (n : ℝ))
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hn_split : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hδ_eq : δ = (s : ℝ) ^ (k * d) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp only [δ]; rw [hp_val]
    calc
      (n : ℝ) ^ ((2 : ℝ) / 3) / (((s : ℝ) ^ (k * d))⁻¹ * (n : ℝ))
          = (n : ℝ) ^ ((2 : ℝ) / 3) /
              (((s : ℝ) ^ (k * d))⁻¹ * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3))) := by
            rw [hn_split]
      _ = (s : ℝ) ^ (k * d) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
            field_simp [hskd_pos.ne', (Real.rpow_pos_of_pos hn_pos ((2 : ℝ) / 3)).ne',
              hn13_pos.ne']
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ1 : δ < 1 := by rw [hδ_eq, div_lt_one hn13_pos]; exact hn_cond
  have hδ_mul : δ * (p * (n : ℝ)) = (n : ℝ) ^ ((2 : ℝ) / 3) := div_mul_cancel₀ _ hpn_pos.ne'
  have hchern := chernoff_abs_gt_le (hasLaw_cubeCount hs q n) hδ0 hδ1
  change (uniformCubeSeqMeasure d).real
      {ω : ℕ → Fin d → ℝ | δ * (p * (n : ℝ)) <
        |(#{j : Fin n | toEucl (ω j.1) ∈ q.box} : ℝ) - p * (n : ℝ)|} ≤
    2 * Real.exp (-δ ^ 2 * (p * (n : ℝ)) / 3) at hchern
  rw [hδ_mul] at hchern
  have hexp_le :
      Real.exp (-δ ^ 2 * (p * (n : ℝ)) / 3) ≤ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3)) / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq_eq : δ ^ 2 * (p * (n : ℝ)) = (s : ℝ) ^ (k * d) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h23 : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_sub hn_pos]; norm_num
      rw [hδ_eq, hp_val]
      calc
        ((s : ℝ) ^ (k * d) / (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (((s : ℝ) ^ (k * d))⁻¹ * (n : ℝ))
            = ((s : ℝ) ^ (k * d) / (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (((s : ℝ) ^ (k * d))⁻¹ *
                ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3))) := by rw [hn_split]
        _ = (s : ℝ) ^ (k * d) * ((n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
              field_simp [hskd_pos.ne', hn13_pos.ne']
        _ = (s : ℝ) ^ (k * d) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [h23]
    rw [neg_mul, hsq_eq]
    linarith [le_mul_of_one_le_left hn13_pos.le hskd_ge1]
  exact hchern.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)

/-- Polynomial tail bound `exp (-n^{1/3} / 3) ≤ 524880 / n^2` for `1 ≤ n`. -/
theorem exp_neg_cbrt_div_three_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 3)) / 3) ≤ 524880 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac := Real.pow_div_factorial_le_exp _
    (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / 3) 6
  have hpow6 : (((n : ℝ) ^ ((1 : ℝ) / 3) / 3) ^ 6) / ((Nat.factorial 6 : ℕ) : ℝ) =
      (n : ℝ) ^ 2 / 524880 := by
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 6, ← Real.rpow_mul hn_pos.le]
    norm_num [Nat.factorial]; ring
  rw [hpow6] at hfac
  have hneg : -((n : ℝ) ^ ((1 : ℝ) / 3)) / 3 = -((n : ℝ) ^ ((1 : ℝ) / 3) / 3) := by ring
  rw [hneg, Real.exp_neg]
  exact (inv_anti₀ (by positivity : 0 < (n : ℝ) ^ 2 / 524880) hfac).trans_eq (inv_div _ _)

private theorem sum_range_inv_add_sq_le {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∑ m ∈ Finset.range K, 1 / ((N + m : ℕ) : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) := by
  let f : ℕ → ℝ := fun m ↦ 1 / (((N + m : ℕ) : ℝ) - 1)
  have hstep : ∀ m : ℕ, 1 / ((N + m : ℕ) : ℝ) ^ 2 ≤ f m - f (m + 1) := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N + m)
    have hpos1 : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by linarith
    have hpos2 : (0 : ℝ) < ((N + m : ℕ) : ℝ) - 1 := by linarith
    have hsucc : (((N + (m + 1) : ℕ) : ℝ) - 1) = ((N + m : ℕ) : ℝ) := by push_cast; ring
    have hdiff : f m - f (m + 1) =
        1 / (((N + m : ℕ) : ℝ) * (((N + m : ℕ) : ℝ) - 1)) := by
      dsimp only [f]; rw [hsucc, div_sub_div _ _ hpos2.ne' hpos1.ne']; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2) (by nlinarith)
  have hK : 0 ≤ f K := div_nonneg zero_le_one
    (by linarith [show (2 : ℝ) ≤ ((N + K : ℕ) : ℝ) from by exact_mod_cast (by omega : 2 ≤ N + K)])
  have hsum := (Finset.sum_le_sum fun m _ ↦ hstep m).trans_eq (Finset.sum_range_sub' f K)
  linarith [show f 0 = 1 / ((N : ℝ) - 1) by simp [f]]

/-- Summability of `m ↦ 1 / (N + m)^2` for `2 ≤ N`. -/
theorem summable_inv_add_sq {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun m : ℕ ↦ 1 / ((N + m : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_add_sq_le hN)

/-- Telescoping tail bound `∑' m : ℕ, 1 / (N + m)^2 ≤ 1 / (N - 1)` for `2 ≤ N`. -/
theorem tsum_inv_add_sq_le {N : ℕ} (hN : 2 ≤ N) :
    ∑' m : ℕ, 1 / ((N + m : ℕ) : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_add_sq_le hN)

/-- Simultaneous cube-count concentration and regularity event: all points lie in `[0, 1]^d`, the
sequence is injective, no point lies on any grid boundary `gridBoundary d s k` (`2 ≤ s`), and
every cube `q : GridCube d s (kParam h s ε)` (`2 ≤ s ≤ M h`) contains `s^{-k_s d} n ± n^{2/3}`
points of `rggPointSet n ω` for all `n ≥ 2^h`. -/
def claimTree1Event (d : ℕ) (M : ℕ → ℕ) (ε : ℝ) (h : ℕ) : Set (ℕ → Fin d → ℝ) :=
  {ω | (∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d) ∧
    Function.Injective ω ∧
    (∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k) ∧
    ∀ s : ℕ, 2 ≤ s → s ≤ M h → ∀ q : GridCube d s (kParam h s ε), ∀ n : ℕ, 2 ^ h ≤ n →
      |((q.toFinset (rggPointSet n ω)).card : ℝ) -
        (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)}

/-- Definitional unfolding of `claimTree1Event`. -/
theorem claimTree1Event_def (d : ℕ) (M : ℕ → ℕ) (ε : ℝ) (h : ℕ) :
    claimTree1Event d M ε h =
      {ω | (∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d) ∧
        Function.Injective ω ∧
        (∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k) ∧
        ∀ s : ℕ, 2 ≤ s → s ≤ M h → ∀ q : GridCube d s (kParam h s ε), ∀ n : ℕ, 2 ^ h ≤ n →
          |((q.toFinset (rggPointSet n ω)).card : ℝ) -
            (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)} := by
  rfl

/-- Membership characterization for `claimTree1Event`. -/
@[simp]
theorem mem_claimTree1Event_iff {d : ℕ} {M : ℕ → ℕ} {ε : ℝ} {h : ℕ}
    (ω : ℕ → Fin d → ℝ) :
    ω ∈ claimTree1Event d M ε h ↔
      (∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d) ∧
      Function.Injective ω ∧
      (∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k) ∧
      ∀ s : ℕ, 2 ≤ s → s ≤ M h → ∀ q : GridCube d s (kParam h s ε), ∀ n : ℕ, 2 ^ h ≤ n →
        |((q.toFinset (rggPointSet n ω)).card : ℝ) -
          (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [claimTree1Event_def]; rfl

private noncomputable def cubeCount {d s k : ℕ} (q : GridCube d s k) (n : ℕ)
    (ω : ℕ → Fin d → ℝ) : ℕ :=
  (@Finset.filter (Fin n) (fun j ↦ toEucl (ω j.1) ∈ q.box) (Classical.decPred _) Finset.univ).card

private theorem cubeCount_eq_filter {d s k : ℕ} (q : GridCube d s k)
    [DecidablePred (· ∈ q.box)] (n : ℕ) (ω : ℕ → Fin d → ℝ) :
    cubeCount q n ω = #{j : Fin n | toEucl (ω j.1) ∈ q.box} := by
  change (@Finset.filter (Fin n) (fun j ↦ toEucl (ω j.1) ∈ q.box)
    (Classical.decPred _) Finset.univ).card = _
  congr 1; ext j; simp

private theorem card_toFinset_rggPointSet_of_injective {d s k : ℕ} (q : GridCube d s k)
    {ω : ℕ → Fin d → ℝ} (hω : Function.Injective ω) (n : ℕ) :
    (q.toFinset (rggPointSet n ω)).card = cubeCount q n ω := by
  classical
  have hinj : Function.Injective (fun j : Fin n ↦ toEucl (ω j.1)) :=
    (toEucl_injective d).comp (hω.comp Fin.val_injective)
  have hrgg :
      rggPointSet n ω = (Finset.univ : Finset (Fin n)).image (fun j ↦ toEucl (ω j.1)) := by
    rw [rggPointSet_def]; ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩, fun ⟨j, hjx⟩ ↦ ⟨j.1, j.2, hjx⟩⟩
  have hfilt : q.toFinset (rggPointSet n ω) =
      (@Finset.filter (Fin n) (fun j ↦ toEucl (ω j.1) ∈ q.box) (Classical.decPred _)
        Finset.univ).image (fun j : Fin n ↦ toEucl (ω j.1)) := by
    ext x
    simp only [GridCube.mem_toFinset_iff, hrgg, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact ⟨fun ⟨⟨j, hj⟩, hx⟩ ↦ ⟨j, hj ▸ hx, hj⟩, fun ⟨j, hx, hj⟩ ↦ ⟨⟨j, hj⟩, hj ▸ hx⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ hinj]; rfl

private theorem claimTree1Event_eq_inter (d : ℕ) (M : ℕ → ℕ) (ε : ℝ) (h : ℕ) :
    claimTree1Event d M ε h =
      {ω | ∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d} ∩
      {ω | Function.Injective ω} ∩
      {ω | ∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k} ∩
      {ω | ∀ s : ℕ, 2 ≤ s → s ≤ M h → ∀ q : GridCube d s (kParam h s ε), ∀ n : ℕ, 2 ^ h ≤ n →
        |(cubeCount q n ω : ℝ) -
          (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)} := by
  ext ω
  simp only [mem_claimTree1Event_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hinj ↦ and_congr_right fun _ ↦ ?_
  refine forall₅_congr fun s _ _ q n ↦ forall_congr' fun _ ↦ ?_
  rw [card_toFinset_rggPointSet_of_injective q hinj n]

private theorem measurableSet_unitCubeEucl (d : ℕ) : MeasurableSet (unitCubeEucl d) := by
  rw [show unitCubeEucl d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1 by ext x; simp]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private theorem measurableSet_gridBoundary (d s k : ℕ) : MeasurableSet (gridBoundary d s k) := by
  rw [show gridBoundary d s k = ⋃ i : Fin d, ⋃ m : ℕ,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' {(m : ℝ) / (s : ℝ) ^ k} by
    ext x; simp [gridBoundary_def]]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun m ↦
    (measurableSet_singleton _).preimage
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private theorem measurable_cubeCount (d s k n : ℕ) (q : GridCube d s k) :
    Measurable (fun ω : ℕ → Fin d → ℝ ↦ cubeCount q n ω) := by
  classical
  have hsum : (fun ω : ℕ → Fin d → ℝ ↦ cubeCount q n ω) =
      fun ω ↦ ∑ j : Fin n, if toEucl (ω j.1) ∈ q.box then (1 : ℕ) else 0 := by
    funext ω; rw [cubeCount_eq_filter, Finset.card_filter]
  rw [hsum]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite ((measurableSet_preimage_box q).preimage (measurable_pi_apply j.1))
      measurable_const measurable_const

/-- `claimTree1Event d M ε h` is Borel measurable. -/
theorem measurableSet_claimTree1Event (d : ℕ) (M : ℕ → ℕ) (ε : ℝ) (h : ℕ) :
    MeasurableSet (claimTree1Event d M ε h) := by
  rw [claimTree1Event_eq_inter]
  refine ((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_
  · rw [show {ω : ℕ → Fin d → ℝ | ∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d} =
        ⋂ j : ℕ, (fun ω ↦ toEucl (ω j)) ⁻¹' unitCubeEucl d by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_unitCubeEucl d).preimage ((measurable_toEucl d).comp (measurable_pi_apply j))
  · rw [show {ω : ℕ → Fin d → ℝ | Function.Injective ω} =
        ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≠ j), {ω : ℕ → Fin d → ℝ | ω i ≠ ω j} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hinj i j hij heq ↦ hij (hinj heq),
        fun h' i j heq ↦ by_contra fun hij ↦ h' i j hij heq⟩]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      isClosed_diagonal.isOpen_compl.measurableSet.preimage
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · rw [show {ω : ℕ → Fin d → ℝ | ∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k} =
        ⋂ j : ℕ, ⋂ s : ℕ, ⋂ k : ℕ, ⋂ (_ : 2 ≤ s),
          ((fun ω ↦ toEucl (ω j)) ⁻¹' gridBoundary d s k)ᶜ by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun s ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_gridBoundary d s k).compl.preimage
        ((measurable_toEucl d).comp (measurable_pi_apply j))
  · rw [show {ω : ℕ → Fin d → ℝ |
        ∀ s : ℕ, 2 ≤ s → s ≤ M h → ∀ q : GridCube d s (kParam h s ε), ∀ n : ℕ, 2 ^ h ≤ n →
          |(cubeCount q n ω : ℝ) -
            (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)} =
        ⋂ s : ℕ, ⋂ (_ : 2 ≤ s), ⋂ (_ : s ≤ M h),
          ⋂ q : GridCube d s (kParam h s ε), ⋂ n : ℕ, ⋂ (_ : 2 ^ h ≤ n),
            {ω : ℕ → Fin d → ℝ | |(cubeCount q n ω : ℝ) -
              (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤
              (n : ℝ) ^ ((2 : ℝ) / 3)} by ext ω; simp]
    exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun q ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_abs.measurable.comp
        ((measurable_from_top.comp (measurable_cubeCount d s (kParam h s ε) n q)).sub
          measurable_const)) measurable_const

private theorem measureReal_biUnion_le {α ι : Type*} {m : MeasurableSpace α}
    (μ : Measure α) (S : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, μ.real (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private theorem measureReal_iUnion_fintype_le {α ι : Type*} [Fintype ι]
    {m : MeasurableSpace α} (μ : Measure α) (f : ι → Set α) :
    μ.real (⋃ i : ι, f i) ≤ ∑ i : ι, μ.real (f i) := by
  rw [show (⋃ i : ι, f i) = ⋃ i ∈ Finset.univ, f i by simp]
  exact measureReal_biUnion_le μ Finset.univ f

private theorem measureReal_iUnion_nat_le_tsum {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] (f : ℕ → Set α) {g : ℕ → ℝ}
    (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, μ.real (f n) ≤ g n) (hsum : Summable g) :
    μ.real (⋃ n : ℕ, f n) ≤ ∑' n : ℕ, g n := by
  have hle : μ (⋃ n : ℕ, f n) ≤ ENNReal.ofReal (∑' n : ℕ, g n) :=
    (measure_iUnion_le f).trans ((tsum_le_tsum fun n ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (f n))]
      exact ENNReal.ofReal_le_ofReal (hg n)).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg hg0 hsum).symm)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hg0))

private theorem two_pow_rpow_one_third_ge {d h : ℕ} (hh : 1 ≤ h) :
    ((Real.log 2 / 3) ^ (3 * d + 1) / ((3 * d + 1).factorial : ℝ)) * (h : ℝ) ^ (3 * d + 1) ≤
      ((2 ^ h : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  have hpos_h : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hx_nonneg : 0 ≤ (Real.log 2 / 3) * (h : ℝ) :=
    mul_nonneg (div_nonneg (Real.log_nonneg one_le_two) (by norm_num)) hpos_h.le
  have hexp : Real.exp ((Real.log 2 / 3) * (h : ℝ)) = ((2 ^ h : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    have h2pow : ((2 ^ h : ℕ) : ℝ) = Real.exp ((h : ℝ) * Real.log 2) := by
      push_cast; rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
    rw [h2pow, ← Real.exp_mul]; congr 1; ring
  have hfac := Real.pow_div_factorial_le_exp _ hx_nonneg (3 * d + 1)
  rwa [hexp, mul_pow, mul_div_right_comm] at hfac

private theorem pow_div_two_pow_sub_one_le {d h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) ^ (3 * d + 1) / ((2 : ℝ) ^ h - 1) ≤
      (2 * ((3 * d + 2).factorial : ℝ) / (Real.log 2) ^ (3 * d + 2)) * (1 / (h : ℝ)) := by
  have hpos_h : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.exp ((h : ℝ) * Real.log 2) = (2 : ℝ) ^ h := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hfac := Real.pow_div_factorial_le_exp _ (mul_nonneg hpos_h.le hlog_pos.le) (3 * d + 2)
  rw [hexp] at hfac
  have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast (Nat.le_self_pow (by omega) 2)
  have hden_pos : 0 < (2 : ℝ) ^ h - 1 := by linarith
  have hlow : (Real.log 2) ^ (3 * d + 2) / ((3 * d + 2).factorial : ℝ) *
      (h : ℝ) ^ (3 * d + 2) ≤ (2 : ℝ) ^ h := by
    rwa [show (Real.log 2) ^ (3 * d + 2) / ((3 * d + 2).factorial : ℝ) * (h : ℝ) ^ (3 * d + 2) =
      ((h : ℝ) * Real.log 2) ^ (3 * d + 2) / ((3 * d + 2).factorial : ℝ) by rw [mul_pow]; ring]
  have hlow2 : ((Real.log 2) ^ (3 * d + 2) / (2 * ((3 * d + 2).factorial : ℝ))) *
      (h : ℝ) ^ (3 * d + 2) ≤ (2 : ℝ) ^ h - 1 := by
    linarith [div_le_div_of_nonneg_right hlow zero_le_two, show ((Real.log 2) ^ (3 * d + 2) /
      (2 * ((3 * d + 2).factorial : ℝ))) * (h : ℝ) ^ (3 * d + 2) =
      ((Real.log 2) ^ (3 * d + 2) / ((3 * d + 2).factorial : ℝ) * (h : ℝ) ^ (3 * d + 2)) / 2
      by ring]
  rw [div_le_iff₀ hden_pos]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow2 (by positivity))
  rw [show (h : ℝ) ^ (3 * d + 2) = (h : ℝ) ^ (3 * d + 1) * (h : ℝ) by rw [pow_succ]]
  field_simp [hpos_h.ne', hlog_pos.ne']

private theorem pow_kParam_mul_le_const_mul {d h s : ℕ} {ε : ℝ} (hh : 1 ≤ h)
    (hs2 : 2 ≤ s) (hsh : s ≤ h) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (s : ℝ) ^ (kParam h s ε * d) ≤ (16 / ε) ^ d * (h : ℝ) ^ (3 * d) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hs_real : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsh
  have h216 : (2 : ℝ) / (1 + ε) ≤ 16 / ε := by rw [div_le_div_iff₀ (by linarith) hε0]; nlinarith
  have h1 : 2 * (s : ℝ) ^ 2 * (h : ℝ) / (1 + ε) ≤ (16 / ε) * (h : ℝ) ^ 3 := by
    have hmul := mul_le_mul h216 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_real 2) hh_pos.le) (by positivity) (by positivity)
    linarith [show 2 * (s : ℝ) ^ 2 * (h : ℝ) / (1 + ε) =
        ((2 : ℝ) / (1 + ε)) * ((s : ℝ) ^ 2 * (h : ℝ)) by ring,
      show (16 / ε) * ((h : ℝ) ^ 2 * (h : ℝ)) = (16 / ε) * (h : ℝ) ^ 3 by ring]
  have h2 : 16 * (s : ℝ) * (h : ℝ) / ε ≤ (16 / ε) * (h : ℝ) ^ 3 := by
    have hsh2 : (s : ℝ) ≤ (h : ℝ) ^ 2 :=
      hs_real.trans (le_self_pow₀ (by exact_mod_cast hh) (by omega))
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsh2 hh_pos.le) (by positivity : 0 ≤ 16 / ε)
    linarith [show 16 * (s : ℝ) * (h : ℝ) / ε = (16 / ε) * ((s : ℝ) * (h : ℝ)) by ring,
      show (16 / ε) * ((h : ℝ) ^ 2 * (h : ℝ)) = (16 / ε) * (h : ℝ) ^ 3 by ring]
  have hbase : (s : ℝ) ^ kParam h s ε ≤ (16 / ε) * (h : ℝ) ^ 3 :=
    (pow_kParam_le hh hs2 hε0 hε1).trans (max_le h1 h2)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hbase d).trans_eq (by rw [mul_pow, ← pow_mul])

private theorem measureReal_badCube_iUnion_m_le {d h s : ℕ} {ε : ℝ} (hh : 1 ≤ h)
    (hs2 : 2 ≤ s) (hH : (16 / ε) ^ d <
      ((Real.log 2 / 3) ^ (3 * d + 1) / ((3 * d + 1).factorial : ℝ)) * (h : ℝ))
    (hpow_le : (s : ℝ) ^ (kParam h s ε * d) ≤ (16 / ε) ^ d * (h : ℝ) ^ (3 * d))
    (q : GridCube d s (kParam h s ε)) :
    (uniformCubeSeqMeasure d).real
      (⋃ m : ℕ, {ω : ℕ → Fin d → ℝ | ((2 ^ h + m : ℕ) : ℝ) ^ ((2 : ℝ) / 3) <
        |(cubeCount q (2 ^ h + m) ω : ℝ) -
          (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * ((2 ^ h + m : ℕ) : ℝ)|}) ≤
      1049760 / ((2 : ℝ) ^ h - 1) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hs0 : 0 < s := by omega
  have h2ge2 : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
  have hterm : ∀ m : ℕ,
      (uniformCubeSeqMeasure d).real
        {ω : ℕ → Fin d → ℝ | ((2 ^ h + m : ℕ) : ℝ) ^ ((2 : ℝ) / 3) <
          |(cubeCount q (2 ^ h + m) ω : ℝ) -
            (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * ((2 ^ h + m : ℕ) : ℝ)|} ≤
        1049760 * (1 / ((2 ^ h + m : ℕ) : ℝ) ^ 2) := fun m ↦ by
    have hcond_m : (s : ℝ) ^ (kParam h s ε * d) < ((2 ^ h + m : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      have hm_le : ((2 ^ h : ℕ) : ℝ) ≤ ((2 ^ h + m : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right (2 ^ h) m
      have hrpow_le := Real.rpow_le_rpow (by positivity) hm_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hlt_h : (16 / ε) ^ d * (h : ℝ) ^ (3 * d) <
          ((Real.log 2 / 3) ^ (3 * d + 1) / ((3 * d + 1).factorial : ℝ)) *
            (h : ℝ) ^ (3 * d + 1) := by
        have hmul := mul_lt_mul_of_pos_right hH (pow_pos hh_pos (3 * d))
        rwa [mul_assoc, ← pow_succ'] at hmul
      exact hpow_le.trans_lt (hlt_h.trans_le ((two_pow_rpow_one_third_ge hh).trans hrpow_le))
    have htail := @measureReal_cubeCount_tail_le d s (kParam h s ε) (2 ^ h + m)
      hs0 q (Classical.decPred _) hcond_m
    simp only [← cubeCount_eq_filter] at htail
    have hexp := exp_neg_cbrt_div_three_le (by omega : 1 ≤ 2 ^ h + m)
    exact htail.trans ((mul_le_mul_of_nonneg_left hexp zero_le_two).trans_eq (by ring))
  have htsum := measureReal_iUnion_nat_le_tsum (uniformCubeSeqMeasure d) _
    (fun _ ↦ by positivity) hterm ((summable_inv_add_sq h2ge2).mul_left 1049760)
  rw [tsum_mul_left] at htsum
  have htele := tsum_inv_add_sq_le h2ge2
  rw [show ((2 ^ h : ℕ) : ℝ) - 1 = (2 : ℝ) ^ h - 1 by push_cast; rfl] at htele
  exact htsum.trans ((mul_le_mul_of_nonneg_left htele (by positivity)).trans_eq (by ring))

/-- Simultaneous cube-count concentration and almost sure regularity: under
`uniformCubeSeqMeasure d` (`0 < d`), for `0 < ε < 1` and `M(h) = o(h / log h)`, the event
`claimTree1Event d M ε h` holds with probability tending to `1` as `h → ∞`. -/
theorem tendsto_claimTree1Event {d : ℕ} (hd : 0 < d) {M : ℕ → ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : IsLittleOHDivLog M) :
    Tendsto (fun h ↦ (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h))
      atTop (nhds 1) := by
  have hc_pos : 0 < (Real.log 2 / 3) ^ (3 * d + 1) / ((3 * d + 1).factorial : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  have hM_div : ∀ᶠ h : ℕ in atTop, (M h : ℝ) / (h : ℝ) ≤ 1 :=
    (tendsto_div_of_isLittleOHDivLog hM).eventually (eventually_le_nhds zero_lt_one)
  have hH_thresh : ∀ᶠ h : ℕ in atTop,
      (16 / ε) ^ d <
        ((Real.log 2 / 3) ^ (3 * d + 1) / ((3 * d + 1).factorial : ℝ)) * (h : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos).eventually_gt_atTop _
  let E1 : Set (ℕ → Fin d → ℝ) := {ω | ∀ j : ℕ, toEucl (ω j) ∈ unitCubeEucl d}
  let E2 : Set (ℕ → Fin d → ℝ) := {ω | Function.Injective ω}
  let E3 : Set (ℕ → Fin d → ℝ) := {ω | ∀ j s k : ℕ, 2 ≤ s → toEucl (ω j) ∉ gridBoundary d s k}
  have h0123 : (uniformCubeSeqMeasure d).real (E1 ∩ E2 ∩ E3)ᶜ = 0 := by
    have hzero : uniformCubeSeqMeasure d (E1 ∩ E2 ∩ E3)ᶜ = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [ae_forall_mem_Icc_uniformCubeSeqMeasure d,
        ae_injective_uniformCubeSeqMeasure hd,
        ae_notMem_gridBoundary_uniformCubeSeqMeasure d] with ω h1 h2 h3
      exact ⟨⟨fun j ↦ (toEucl_mem_unitCubeEucl_iff (ω j)).mpr (h1 j), h2⟩, h3⟩
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  let C : ℝ := 1049760 * (16 / ε) ^ d *
    (2 * ((3 * d + 2).factorial : ℝ) / (Real.log 2) ^ (3 * d + 2))
  have hbound : ∀ᶠ h : ℕ in atTop,
      0 ≤ 1 - (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h) ∧
      1 - (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h) ≤ C * (1 / (h : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hM_div, hH_thresh] with h hh hM1 hH
    have hm := measurableSet_claimTree1Event d M ε h
    have hcomp_eq :
        1 - (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h) =
          (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h)ᶜ := by
      rw [measureReal_compl hm]; simp [measureReal_def]
    refine ⟨hcomp_eq ▸ measureReal_nonneg, ?_⟩
    rw [hcomp_eq]
    let E4 : Set (ℕ → Fin d → ℝ) :=
      {ω | ∀ s : ℕ, 2 ≤ s → s ≤ M h → ∀ q : GridCube d s (kParam h s ε), ∀ n : ℕ, 2 ^ h ≤ n →
        |(cubeCount q n ω : ℝ) -
          (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * (n : ℝ)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3)}
    have hE4_le :
        (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h)ᶜ ≤
          (uniformCubeSeqMeasure d).real E4ᶜ := by
      rw [claimTree1Event_eq_inter, Set.compl_inter]
      linarith [measureReal_union_le (μ := uniformCubeSeqMeasure d) (E1 ∩ E2 ∩ E3)ᶜ E4ᶜ]
    have hE4_eq : E4ᶜ =
        ⋃ s ∈ Finset.Icc 2 (M h), ⋃ q : GridCube d s (kParam h s ε), ⋃ m : ℕ,
          {ω : ℕ → Fin d → ℝ | ((2 ^ h + m : ℕ) : ℝ) ^ ((2 : ℝ) / 3) <
            |(cubeCount q (2 ^ h + m) ω : ℝ) -
              (s : ℝ) ^ (-((kParam h s ε * d : ℕ) : ℤ)) * ((2 ^ h + m : ℕ) : ℝ)|} := by
      ext ω
      simp only [E4, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion,
        Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨s, hs2, hsM, q, n, hn, hgt⟩ ↦
          ⟨s, ⟨hs2, hsM⟩, q, n - 2 ^ h, by rwa [Nat.add_sub_of_le hn]⟩,
        fun ⟨s, ⟨hs2, hsM⟩, q, m, hgt⟩ ↦ ⟨s, hs2, hsM, q, 2 ^ h + m, Nat.le_add_right _ _, hgt⟩⟩
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hMh_le : M h ≤ h := by exact_mod_cast (div_le_one hh_pos).mp hM1
    have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast (Nat.le_self_pow (by omega) 2)
    have hden_nonneg : 0 ≤ 1049760 / ((2 : ℝ) ^ h - 1) :=
      div_nonneg (by norm_num) (by linarith [h2ge2])
    have hunion_s :
        (uniformCubeSeqMeasure d).real E4ᶜ ≤
          ∑ s ∈ Finset.Icc 2 (M h),
            ((16 / ε) ^ d * (h : ℝ) ^ (3 * d)) * (1049760 / ((2 : ℝ) ^ h - 1)) := by
      rw [hE4_eq]
      refine (measureReal_biUnion_le (uniformCubeSeqMeasure d) (Finset.Icc 2 (M h)) _).trans
        (Finset.sum_le_sum fun s hs ↦ ?_)
      have hsI := Finset.mem_Icc.mp hs
      have hpow_le := pow_kParam_mul_le_const_mul (d := d) hh hsI.1 (hsI.2.trans hMh_le) hε0 hε1
      refine (measureReal_iUnion_fintype_le (uniformCubeSeqMeasure d) _).trans ?_
      have hsum_q := Finset.sum_le_sum (s := (Finset.univ : Finset (GridCube d s (kParam h s ε))))
        fun q _ ↦ measureReal_badCube_iUnion_m_le hh hsI.1 hH hpow_le q
      simp only [Finset.sum_const, Finset.card_univ, card_gridCube, nsmul_eq_mul,
        Nat.cast_pow] at hsum_q
      exact hsum_q.trans (mul_le_mul_of_nonneg_right
        (by simpa [Nat.cast_pow] using hpow_le) hden_nonneg)
    have hcard : ((Finset.Icc 2 (M h)).card : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (by simp only [Nat.card_Icc]; omega : (Finset.Icc 2 (M h)).card ≤ h)
    have hsum_bd : (uniformCubeSeqMeasure d).real E4ᶜ ≤
        (1049760 * (16 / ε) ^ d) * ((h : ℝ) ^ (3 * d + 1) / ((2 : ℝ) ^ h - 1)) :=
      (hunion_s.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hden_nonneg)).trans_eq
          (by rw [pow_succ]; ring))
    have hC := mul_le_mul_of_nonneg_left (pow_div_two_pow_sub_one_le (d := d) hh)
      (by positivity : 0 ≤ 1049760 * (16 / ε) ^ d)
    exact hE4_le.trans (hsum_bd.trans (hC.trans_eq (by dsimp only [C]; ring)))
  have ht_inv : Tendsto (fun h : ℕ ↦ C * (1 / (h : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun h : ℕ ↦ (1 : ℝ) / (h : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h0
  have ht_compl : Tendsto
      (fun h : ℕ ↦ 1 - (uniformCubeSeqMeasure d).real (claimTree1Event d M ε h))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_inv
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht_compl

end ClaimTree1Concentration

end Papers.arxiv_2303_14229
