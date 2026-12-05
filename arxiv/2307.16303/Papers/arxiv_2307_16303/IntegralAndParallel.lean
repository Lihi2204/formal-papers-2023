module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2307_16303.InteractionList
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Numerical Kernels, Fredholm Integral Solver, Parallel HODLR3D, and HODLR$n$D

Formalizes the benchmark kernels and metrics (Section 5.1, Appendix A), the 3D Fredholm integral
operator and piecewise-constant collocation GMRES solver with uniform-in-depth Frobenius norm
bounds and perturbation sensitivity (Section 5.2), parallel HODLR3D processor-allocation counts,
three-stage low-rank matvec and MPI gather equivalence, and redundant initialization work
(Section 6, Appendix B), as well as the $n$-dimensional HODLR$n$D $2^n$-tree partition,
interaction-list bound, and intersection-dimension erratum analysis (Section 7).

## Main declarations

- **Kernels and metrics**: `oneOverR`, `oneOverRFour`, `helmholtzRealCos`, `compressionRatio`,
  `relL2Error`, `compressionRatio_tendsto_zero`.
- **Fredholm integral equation and collocation GMRES**: `fredholmOp3D`, `fredholmCollocMatrix`,
  `subcube_center_mem_ball`, `toSet_subset_ball_subcube_center`, `integrableOn_inv_dist_cube`,
  `volume_real_cube3D`, `volume_real_ball_one_le`, `frobenius_norm_fredholmCollocMatrix_le`,
  `isUnit_one_add_fredholmCollocMatrix_and_gmres`, `fredholmCollocMatrix_concrete_witness`.
- **Parallel HODLR3D and initialization**: `parUnitsPerProc`, `parProcsPerUnit`,
  `parallel_low_rank_three_stage_eq`, `mpiGatherRows`, `row_partition_mpi_gather_eq`,
  `forall_level_independent_iff_le_eight`, `card_shared_levels_eq`, `parInitWorkCount`,
  `parInitWorkCount_eq_sum_iff`.
- **Higher-dimensional HODLR$n$D**: `CubeND`, `TreeCoord`, `parentCoordND`, `ancCoordND`,
  `coordAbsDiffND`, `coordLinfDistND`, `coordL1DistND`, `interactionListND`,
  `hodlrnd_block_partition`, `card_interactionListND_le`, `CubeND.subcube_inter_diam_eq`,
  `section7_dimension_indexing_erratum`.

## Source correspondence

- `mainArticle.tex` (`arXiv:2307.16303v1`):
  - Section 5.1 and Appendix A (`\label{table:ResultsNotations}`): kernels and benchmark metrics.
  - Section 5.2 (`\eqref{eq:IE}`, `\eqref{eq:ILDiscrete}`): Fredholm operator and collocation
    GMRES solver.
  - Section 6 (`\label{sec:parH3D}`) and Appendix B (`\label{sec:par_init}`): parallel matvec and
    initialization work distribution.
  - Section 7 (`\label{sec:Conclusions}`, line 1034): $n$-dimensional extension HODLR$n$D.

## Formalization notes

- **Section 7 (Conclusions, line 1034 of `arXiv:2307.16303v1`)**: The prose indexes
  hypercube face intersections by "$1$-cube (vertex), $2$-cube (edge), $3$-cube (face), ...,
  $(n-1)$-cube" and states that "$n'$-cube sharing interactions ($1 \le n' \le n - 1$) scale with
  $\mathcal{O}(N^{n'/n}\log^n(N))$". Geometric intersection of two level-$l$ subcubes in
  $\mathbb{R}^n$ differing in $n - m$ coordinates by $1$ and agreeing in $m$ coordinates is an
  $m$-dimensional cube of diameter $(B.\mathrm{side}/2^l)\sqrt{m}$ with $0 \le m \le n - 1$ for
  distinct intersecting subcubes (so vertex = $0$-cube, edge = $1$-cube, face = $2$-cube at
  $n = 3$, whereas $3$-cube corresponds to self-intersection $i = j$). Under $0$-based dimension
  indexing, the rank scaling $\mathcal{O}(N^{n'/n}\log^n N)$ holds for $1 \le n' \le n - 1$
  (edge through facet), whereas vertex sharing ($n' = 0$) is compressed in HODLR$n$D with
  polylogarithmic rank. Formalized in `CubeND.subcube_inter_diam_eq` and
  `section7_dimension_indexing_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

/-! ### Section 5.1 & Appendix A: Kernels and Benchmark Metrics -/

section KernelsAndMetrics

/-- The 3D Laplacian kernel $1/r$ (guarded by Mathlib's totalized $0^{-1} = 0$ at $r = 0$). -/
noncomputable def oneOverR (r : ℝ) : ℝ := r⁻¹

/-- Definitional expansion of `oneOverR`. -/
theorem oneOverR_def (r : ℝ) : oneOverR r = r⁻¹ := rfl

/-- The kernel $1/r^4$ used in numerical benchmarks. -/
noncomputable def oneOverRFour (r : ℝ) : ℝ := (r ^ 4)⁻¹

/-- Definitional expansion of `oneOverRFour`. -/
theorem oneOverRFour_def (r : ℝ) : oneOverRFour r = (r ^ 4)⁻¹ := rfl

/-- Real part of the 3D Helmholtz kernel at unit wavenumber, $\cos(r)/r$. -/
noncomputable def helmholtzRealCos (r : ℝ) : ℝ := Real.cos r / r

/-- Definitional expansion of `helmholtzRealCos`. -/
theorem helmholtzRealCos_def (r : ℝ) : helmholtzRealCos r = Real.cos r / r := rfl

/-- Bound on `|helmholtzRealCos r|` by `oneOverR r` for `0 < r`. -/
theorem abs_helmholtzRealCos_le {r : ℝ} (hr : 0 < r) : |helmholtzRealCos r| ≤ oneOverR r := by
  rw [helmholtzRealCos_def, oneOverR_def, abs_div, abs_of_pos hr, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one r) hr.le

/-- Compression ratio `storage / N ^ 2`, guarded to return `0` when `N = 0`. -/
noncomputable def compressionRatio (storage N : ℝ) : ℝ :=
  if N = 0 then 0 else storage / N ^ 2

/-- Definitional expansion of `compressionRatio`. -/
theorem compressionRatio_def (storage N : ℝ) :
    compressionRatio storage N = if N = 0 then 0 else storage / N ^ 2 := rfl

/-- At `N = 0`, `compressionRatio` evaluates to `0`. -/
@[simp, grind =]
theorem compressionRatio_zero_right (storage : ℝ) : compressionRatio storage 0 = 0 := by
  simp [compressionRatio_def]

/-- For `N ≠ 0`, `compressionRatio storage N = storage / N ^ 2`. -/
theorem compressionRatio_of_ne_zero (storage : ℝ) {N : ℝ} (hN : N ≠ 0) :
    compressionRatio storage N = storage / N ^ 2 := by
  rw [compressionRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hN h))]

/-- Nonnegativity of `compressionRatio` when `0 ≤ storage`. -/
theorem compressionRatio_nonneg {storage : ℝ} (hs : 0 ≤ storage) (N : ℝ) :
    0 ≤ compressionRatio storage N := by
  rw [compressionRatio_def]; split_ifs <;> positivity

/-- Relative $\ell_2$ forward error `‖approx - exact‖ / ‖exact‖`, guarded at `exact = 0`. -/
noncomputable def relL2Error {m : Type*} [Fintype m]
    (approx exact : EuclideanSpace ℝ m) : ℝ :=
  if exact = 0 then 0 else ‖approx - exact‖ / ‖exact‖

/-- Definitional expansion of `relL2Error`. -/
theorem relL2Error_def {m : Type*} [Fintype m] (approx exact : EuclideanSpace ℝ m) :
    relL2Error approx exact = if exact = 0 then 0 else ‖approx - exact‖ / ‖exact‖ := rfl

/-- At `exact = 0`, `relL2Error` evaluates to `0`. -/
@[simp, grind =]
theorem relL2Error_zero_right {m : Type*} [Fintype m] (approx : EuclideanSpace ℝ m) :
    relL2Error approx 0 = 0 := by simp [relL2Error_def]

/-- For `exact ≠ 0`, `relL2Error approx exact = ‖approx - exact‖ / ‖exact‖`. -/
theorem relL2Error_of_ne_zero {m : Type*} [Fintype m]
    (approx : EuclideanSpace ℝ m) {exact : EuclideanSpace ℝ m} (hex : exact ≠ 0) :
    relL2Error approx exact = ‖approx - exact‖ / ‖exact‖ := by
  rw [relL2Error_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hex h))]

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg {m : Type*} [Fintype m] (approx exact : EuclideanSpace ℝ m) :
    0 ≤ relL2Error approx exact := by
  rw [relL2Error_def]; split_ifs <;> positivity

/-- For nonzero `exact`, `relL2Error approx exact = 0` iff `approx = exact`. -/
theorem relL2Error_eq_zero_iff {m : Type*} [Fintype m]
    {approx exact : EuclideanSpace ℝ m} (hex : exact ≠ 0) :
    relL2Error approx exact = 0 ↔ approx = exact := by
  rw [relL2Error_of_ne_zero approx hex, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (norm_ne_zero_iff.mpr hex), Or.inl⟩

/-- For any constant `C : ℝ` and exponent `k : ℕ` (covering `N log^4 N` and `N log^6 N`),
the compression ratio of `C * N * (log N) ^ k` vanishes as `N → ∞`. -/
theorem compressionRatio_tendsto_zero (C : ℝ) (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ compressionRatio (C * (N : ℝ) * (Real.log (N : ℝ)) ^ k) (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) Filter.atTop (nhds 0) := by
    have hlim := (isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one).tendsto_div_nhds_zero
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
    rw [Real.rpow_natCast, Real.rpow_one]
  have hnat :
      Filter.Tendsto (fun N : ℕ ↦ C * ((Real.log (N : ℝ)) ^ k / (N : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul (hlog.comp tendsto_natCast_atTop_atTop)
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [compressionRatio_of_ne_zero _ hNr]
  field_simp [hNr]

end KernelsAndMetrics

/-! ### Section 5.2: 3D Fredholm Integral Equation & Collocation GMRES Solver -/

section FredholmIntegralSolver

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator InnerProductSpace

/-- The 3D Fredholm integral operator of the second kind with Laplacian kernel `1 / dist x y`:
`(fredholmOp3D B σ) x = σ x + ∫ y in B.toSet, (dist x y)⁻¹ * σ y`. -/
noncomputable def fredholmOp3D (B : Cube3D) (σ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ x + ∫ y in B.toSet, (dist x y)⁻¹ * σ y

/-- Definitional expansion of `fredholmOp3D`. -/
theorem fredholmOp3D_def (B : Cube3D) (σ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fredholmOp3D B σ x = σ x + ∫ y in B.toSet, (dist x y)⁻¹ * σ y := rfl

/-- Piecewise-constant collocation integral matrix for `fredholmOp3D` at octree depth `L`:
entry `(c₁, c₂)` integrates `(dist (B.subcube L c₁).center y)⁻¹` over `(B.subcube L c₂).toSet`. -/
noncomputable def fredholmCollocMatrix (B : Cube3D) (L : ℕ) :
    Matrix (OctreeCoord L) (OctreeCoord L) ℝ :=
  Matrix.of fun c₁ c₂ ↦ ∫ y in (B.subcube L c₂).toSet, (dist (B.subcube L c₁).center y)⁻¹

/-- Definitional expansion of `fredholmCollocMatrix`. -/
theorem fredholmCollocMatrix_def (B : Cube3D) (L : ℕ) :
    fredholmCollocMatrix B L =
      Matrix.of fun c₁ c₂ ↦
        ∫ y in (B.subcube L c₂).toSet, (dist (B.subcube L c₁).center y)⁻¹ := rfl

/-- Entry evaluation for `fredholmCollocMatrix`. -/
@[simp, grind =]
theorem fredholmCollocMatrix_apply (B : Cube3D) (L : ℕ) (c₁ c₂ : OctreeCoord L) :
    fredholmCollocMatrix B L c₁ c₂ =
      ∫ y in (B.subcube L c₂).toSet, (dist (B.subcube L c₁).center y)⁻¹ := rfl

/-- Every point of `B.toSet` lies in the open ball of radius `B.side * √3` centered at any
subcube center `(B.subcube L c₁).center`. -/
theorem toSet_subset_ball_subcube_center (B : Cube3D) (L : ℕ) (c₁ : OctreeCoord L) :
    B.toSet ⊆ Metric.ball (B.subcube L c₁).center (B.side * Real.sqrt 3) := by
  intro y hy
  rw [Metric.mem_ball, dist_comm, EuclideanSpace.dist_eq]
  have hs : 0 < B.side := B.side_pos
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := pow_pos zero_lt_two L
  have hcoord : ∀ d : Fin 3, dist ((B.subcube L c₁).center d) (y d) ^ 2 < B.side ^ 2 := by
    intro d
    rw [Real.dist_eq, Cube3D.center_apply, Cube3D.subcube_origin_apply, Cube3D.subcube_side,
      sq_abs]
    have hyd := (B.mem_toSet_iff y).mp hy d
    have hc_ge : (0 : ℝ) ≤ (c₁ d : ℝ) := Nat.cast_nonneg _
    have hc_le : (c₁ d : ℝ) + 1 ≤ (2 ^ L : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (c₁ d).isLt
    have hstep_pos : 0 < B.side / 2 ^ (L + 1) := div_pos hs (pow_pos zero_lt_two (L + 1))
    have hhalf : B.side / 2 ^ L / 2 = B.side / 2 ^ (L + 1) := by rw [pow_succ]; ring
    have hmul : (2 ^ L : ℝ) * (B.side / 2 ^ L) = B.side := by field_simp
    have hc_low : B.origin d + B.side / 2 ^ (L + 1) ≤
        B.origin d + (c₁ d : ℝ) * (B.side / 2 ^ L) + B.side / 2 ^ L / 2 := by
      have : 0 ≤ (c₁ d : ℝ) * (B.side / 2 ^ L) := mul_nonneg hc_ge (div_pos hs h2L_pos).le
      linarith
    have hc_high : B.origin d + (c₁ d : ℝ) * (B.side / 2 ^ L) + B.side / 2 ^ L / 2 ≤
        B.origin d + B.side - B.side / 2 ^ (L + 1) := by
      have hsub : ((c₁ d : ℝ) + 1) * (B.side / 2 ^ L) ≤ B.side :=
        (mul_le_mul_of_nonneg_right hc_le (div_pos hs h2L_pos).le).trans_eq hmul
      linarith
    exact sq_lt_sq' (by linarith) (by linarith)
  have hsum : ∑ d : Fin 3, dist ((B.subcube L c₁).center d) (y d) ^ 2 < 3 * B.side ^ 2 := by
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    rw [Fin.sum_univ_three]; linarith
  calc
    Real.sqrt (∑ d : Fin 3, dist ((B.subcube L c₁).center d) (y d) ^ 2)
      < Real.sqrt (3 * B.side ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
    _ = B.side * Real.sqrt 3 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le, mul_comm]

/-- Symmetrically, for any `y ∈ B.toSet`, the subcube center `(B.subcube L c₁).center` lies in
`Metric.ball y (B.side * Real.sqrt 3)`. -/
theorem subcube_center_mem_ball (B : Cube3D) (L : ℕ) (c₁ : OctreeCoord L)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ B.toSet) :
    (B.subcube L c₁).center ∈ Metric.ball y (B.side * Real.sqrt 3) := by
  rw [Metric.mem_ball_comm]; exact toSet_subset_ball_subcube_center B L c₁ hy

private lemma cube3D_toSet_eq_preimage_Icc (C : Cube3D) :
    C.toSet = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      Set.Icc (fun d ↦ C.origin d) (fun d ↦ C.origin d + C.side) := by
  ext x
  simp only [Cube3D.mem_toSet_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun d ↦ (h d).1, fun d ↦ (h d).2⟩, fun h d ↦ ⟨h.1 d, h.2 d⟩⟩

private lemma measurableSet_cube3D_toSet (C : Cube3D) : MeasurableSet C.toSet := by
  rw [cube3D_toSet_eq_preimage_Icc]
  exact measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 _).measurable

/-- Lebesgue integrability of the 3D Laplacian kernel `y ↦ (dist x y)⁻¹` over any cube `B`. -/
theorem integrableOn_inv_dist_cube (x : EuclideanSpace ℝ (Fin 3)) (B : Cube3D) :
    IntegrableOn (fun y ↦ (dist x y)⁻¹) B.toSet := by
  obtain ⟨R, hBR⟩ := B.isBounded_toSet.subset_ball x
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hint := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x (R := R)
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ ^ (-1 : ℝ)) = fun y ↦ (dist x y)⁻¹ := by
    funext y; rw [Real.rpow_neg_one, dist_eq_norm]
  rw [heq] at hint
  exact hint.mono_set hBR

/-- Exact Lebesgue volume of a 3D cube `B : Cube3D`: `volume.real B.toSet = B.side ^ 3`. -/
theorem volume_real_cube3D (B : Cube3D) : volume.real B.toSet = B.side ^ 3 := by
  let a : Fin 3 → ℝ := fun d ↦ B.origin d
  let b : Fin 3 → ℝ := fun d ↦ B.origin d + B.side
  have hab : a ≤ b := fun d ↦ le_add_of_nonneg_right B.side_pos.le
  have hpres := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  rw [measureReal_def, cube3D_toSet_eq_preimage_Icc, hpres, Real.volume_Icc_pi_toReal hab]
  simp [a, b]

/-- Volume upper bound `volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≤ 8`
obtained from enclosing the unit ball inside `[-1, 1]^3`. -/
theorem volume_real_ball_one_le :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≤ 8 := by
  let a : Fin 3 → ℝ := fun _ ↦ -1
  let b : Fin 3 → ℝ := fun _ ↦ 1
  let box : Set (EuclideanSpace ℝ (Fin 3)) := (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc a b
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ box := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [box, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩ <;>
      have habs : |x.ofLp d| ≤ 1 := (PiLp.norm_apply_le x d).trans hx.le
    · linarith [(abs_le.mp habs).1]
    · linarith [(abs_le.mp habs).2]
  have hpres := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  have hvol_box : volume box = ENNReal.ofReal 8 := by
    rw [show box = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc a b from rfl, hpres,
      Real.volume_Icc_pi]
    have hprod : ∏ _d : Fin 3, ENNReal.ofReal ((1 : ℝ) - (-1 : ℝ)) = ENNReal.ofReal 8 := by
      norm_num [← ENNReal.ofReal_pow]
    simpa [a, b] using hprod
  calc
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ≤ volume.real box := measureReal_mono hsub (by rw [hvol_box]; exact ENNReal.ofReal_ne_top)
    _ = 8 := by rw [measureReal_def, hvol_box, ENNReal.toReal_ofReal (by norm_num)]

private lemma aedisjoint_subcubes (B : Cube3D) (L : ℕ) :
    Pairwise
      (Function.onFun (AEDisjoint volume) fun c : OctreeCoord L ↦ (B.subcube L c).toSet) := by
  intro c₁ c₂ hne
  have hex : ∃ d₀ : Fin 3, c₁ d₀ ≠ c₂ d₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨d₀, hd₀⟩
  let sL : ℝ := B.side / 2 ^ L
  have hsL : 0 < sL := div_pos B.side_pos (pow_pos zero_lt_two L)
  by_cases hinter : ((B.subcube L c₁).toSet ∩ (B.subcube L c₂).toSet).Nonempty
  · obtain ⟨x₀, hx1, hx2⟩ := hinter
    let t : ℝ := x₀ d₀
    let a : Fin 3 → ℝ := fun d ↦ if d = d₀ then t else B.origin d
    let b : Fin 3 → ℝ := fun d ↦ if d = d₀ then t else B.origin d + B.side
    have hsub_box : (B.subcube L c₁).toSet ∩ (B.subcube L c₂).toSet ⊆
        (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc a b := by
      intro x ⟨hx_c1, hx_c2⟩
      have hxB := B.subcube_subset_cube L c₁ hx_c1
      have hc_eq : x d₀ = t := by
        have h1 := hx_c1 d₀; have h2 := hx_c2 d₀; have h01 := hx1 d₀; have h02 := hx2 d₀
        simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side] at h1 h2 h01 h02
        rcases lt_or_gt_of_ne (fun h ↦ hd₀ (Fin.ext h) : (c₁ d₀).val ≠ (c₂ d₀).val) with
          hlt | hgt
        · have hsucc : ((c₁ d₀).val : ℝ) + 1 ≤ ((c₂ d₀).val : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          have h_le : (((c₁ d₀).val : ℝ) + 1) * sL ≤ ((c₂ d₀).val : ℝ) * sL :=
            mul_le_mul_of_nonneg_right hsucc hsL.le
          change x d₀ = x₀ d₀; linarith
        · have hsucc : ((c₂ d₀).val : ℝ) + 1 ≤ ((c₁ d₀).val : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          have h_le : (((c₂ d₀).val : ℝ) + 1) * sL ≤ ((c₁ d₀).val : ℝ) * sL :=
            mul_le_mul_of_nonneg_right hsucc hsL.le
          change x d₀ = x₀ d₀; linarith
      simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def]
      refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
      · by_cases hd : d = d₀ <;> simp [a, hd, hc_eq, (hxB d).1]
      · by_cases hd : d = d₀ <;> simp [b, hd, hc_eq, (hxB d).2]
    have hpres := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
    have hvol0 : volume ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc a b) = 0 := by
      rw [hpres, Real.volume_Icc_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [a, b])
    exact measure_mono_null hsub_box hvol0
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    change volume ((B.subcube L c₁).toSet ∩ (B.subcube L c₂).toSet) = 0
    rw [hinter, measure_empty]

private lemma inv_dist_sq_eq_rpow (x : EuclideanSpace ℝ (Fin 3)) :
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖ ^ (-2 : ℝ)) = fun y ↦ ((dist x y)⁻¹) ^ 2 := by
  funext y
  rw [dist_eq_norm]
  by_cases h0 : ‖x - y‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]

private lemma integrableOn_inv_dist_sq_ball (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    IntegrableOn (fun y ↦ ((dist x y)⁻¹) ^ 2) (Metric.ball x R) := by
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-2 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [← inv_dist_sq_eq_rpow x]
  exact TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin x (R := R)

/-- Uniform-in-depth `L` Frobenius norm upper bound for `fredholmCollocMatrix B L`:
`‖fredholmCollocMatrix B L‖_F ≤ √(3 √3 · vol(B(0, 1))) · B.side^2 ≤ √(24 √3) · B.side^2`. -/
theorem frobenius_norm_fredholmCollocMatrix_le (B : Cube3D) (L : ℕ) :
    Real.sqrt (∑ c₁ : OctreeCoord L, ∑ c₂ : OctreeCoord L,
        (fredholmCollocMatrix B L c₁ c₂) ^ 2) ≤
      Real.sqrt (3 * Real.sqrt 3 *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) * B.side ^ 2 ∧
    Real.sqrt (∑ c₁ : OctreeCoord L, ∑ c₂ : OctreeCoord L,
        (fredholmCollocMatrix B L c₁ c₂) ^ 2) ≤
      Real.sqrt (24 * Real.sqrt 3) * B.side ^ 2 := by
  have hB_pos : 0 < B.side := B.side_pos
  have hR_nn : 0 ≤ B.side * Real.sqrt 3 := by positivity
  have hrow : ∀ c₁ : OctreeCoord L,
      ∑ c₂ : OctreeCoord L, (fredholmCollocMatrix B L c₁ c₂) ^ 2 ≤
        (B.side ^ 3 / 8 ^ L) * (3 * Real.sqrt 3 *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * B.side) := by
    intro c₁
    let x₁ := (B.subcube L c₁).center
    let R := B.side * Real.sqrt 3
    have hint_ball : IntegrableOn (fun y ↦ ((dist x₁ y)⁻¹) ^ 2) (Metric.ball x₁ R) :=
      integrableOn_inv_dist_sq_ball x₁ R
    have hint_B : IntegrableOn (fun y ↦ ((dist x₁ y)⁻¹) ^ 2) B.toSet :=
      hint_ball.mono_set (toSet_subset_ball_subcube_center B L c₁)
    have hcs : ∀ c₂ : OctreeCoord L, (fredholmCollocMatrix B L c₁ c₂) ^ 2 ≤
        (B.side ^ 3 / 8 ^ L) * ∫ y in (B.subcube L c₂).toSet, ((dist x₁ y)⁻¹) ^ 2 := by
      intro c₂
      let S₂ := (B.subcube L c₂).toSet
      let μ₂ := volume.restrict S₂
      have hvol_eq : volume.real S₂ = B.side ^ 3 / 8 ^ L := by
        rw [volume_real_cube3D (B.subcube L c₂), Cube3D.subcube_side, div_pow, pow_right_comm,
          show (2 : ℝ) ^ 3 = 8 by norm_num]
      have : IsFiniteMeasure μ₂ := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        exact (B.subcube L c₂).isBounded_toSet.measure_lt_top
      have hmeas_f : AEStronglyMeasurable (fun y ↦ (dist x₁ y)⁻¹) μ₂ :=
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
          (dist x₁ y)⁻¹).aestronglyMeasurable
      have hf_lp : MemLp (fun y ↦ (dist x₁ y)⁻¹) (ENNReal.ofReal 2) μ₂ := by
        rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
          ← integrable_norm_rpow_iff hmeas_f (by norm_num) ENNReal.ofNat_ne_top]
        have hint_sq := hint_B.mono_set (B.subcube_subset_cube L c₂)
        refine hint_sq.congr_fun (fun y _ ↦ ?_) (measurableSet_cube3D_toSet _)
        rw [Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ENNReal.toReal_ofNat, Real.rpow_two]
      have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (ae_of_all μ₂ fun _ ↦ inv_nonneg.mpr dist_nonneg)
        (ae_of_all μ₂ fun _ ↦ zero_le_one) hf_lp (memLp_const (1 : ℝ))
      have hLHS_eq : ∫ y, (dist x₁ y)⁻¹ * (1 : ℝ) ∂μ₂ = fredholmCollocMatrix B L c₁ c₂ := by
        simp [fredholmCollocMatrix_apply, μ₂, S₂, x₁]
      have hRHS_f : (∫ y, ((dist x₁ y)⁻¹) ^ (2 : ℝ) ∂μ₂) =
          ∫ y in S₂, ((dist x₁ y)⁻¹) ^ 2 := by simp_rw [Real.rpow_two]; rfl
      have hRHS_g : (∫ _ : EuclideanSpace ℝ (Fin 3), (1 : ℝ) ^ (2 : ℝ) ∂μ₂) = volume.real S₂ := by
        simp_rw [Real.one_rpow]; simp [μ₂, smul_eq_mul]
      rw [hLHS_eq, hRHS_f, hRHS_g] at hholder
      have hLHS_nn : 0 ≤ fredholmCollocMatrix B L c₁ c₂ := by
        rw [fredholmCollocMatrix_apply]
        exact setIntegral_nonneg (measurableSet_cube3D_toSet _)
          (fun _ _ ↦ inv_nonneg.mpr dist_nonneg)
      have hsq := pow_le_pow_left₀ hLHS_nn hholder 2
      have hA_nn : 0 ≤ ∫ y in S₂, ((dist x₁ y)⁻¹) ^ 2 :=
        setIntegral_nonneg (measurableSet_cube3D_toSet _) (fun _ _ ↦ sq_nonneg _)
      have hpow_eq : ((∫ y in S₂, ((dist x₁ y)⁻¹) ^ 2) ^ (1 / 2 : ℝ) *
          (volume.real S₂) ^ (1 / 2 : ℝ)) ^ 2 =
          volume.real S₂ * ∫ y in S₂, ((dist x₁ y)⁻¹) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA_nn, ← Real.rpow_natCast,
          ← Real.rpow_mul measureReal_nonneg]
        norm_num [mul_comm]
      rwa [hpow_eq, hvol_eq] at hsq
    have hsum_int :
        ∑ c₂ : OctreeCoord L, ∫ y in (B.subcube L c₂).toSet, ((dist x₁ y)⁻¹) ^ 2 =
          ∫ y in B.toSet, ((dist x₁ y)⁻¹) ^ 2 := by
      have hiUnion := B.iUnion_subcube_eq L
      have hts := integral_iUnion_ae
        (fun c₂ ↦ (measurableSet_cube3D_toSet (B.subcube L c₂)).nullMeasurableSet)
        (aedisjoint_subcubes B L) (hiUnion ▸ hint_B)
      rw [hiUnion, tsum_fintype] at hts
      exact hts.symm
    have hB_le_ball : ∫ y in B.toSet, ((dist x₁ y)⁻¹) ^ 2 ≤
        ∫ y in Metric.ball x₁ R, ((dist x₁ y)⁻¹) ^ 2 :=
      setIntegral_mono_set hint_ball (ae_of_all _ (fun _ ↦ sq_nonneg _))
        (ae_of_all _ fun _ hy ↦ toSet_subset_ball_subcube_center B L c₁ hy)
    have hball_val : ∫ y in Metric.ball x₁ R, ((dist x₁ y)⁻¹) ^ 2 =
        3 * Real.sqrt 3 *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * B.side := by
      have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-2 : ℝ) := by
        rw [finrank_euclideanSpace_fin]; norm_num
      have hrad := TauCeti.integral_norm_sub_rpow_ball (mu := volume) hfin hR_nn x₁
      rw [inv_dist_sq_eq_rpow x₁, finrank_euclideanSpace_fin] at hrad
      rw [hrad]; norm_num; ring
    calc
      ∑ c₂ : OctreeCoord L, (fredholmCollocMatrix B L c₁ c₂) ^ 2
        ≤ ∑ c₂ : OctreeCoord L, (B.side ^ 3 / 8 ^ L) *
            ∫ y in (B.subcube L c₂).toSet, ((dist x₁ y)⁻¹) ^ 2 :=
          Finset.sum_le_sum (fun c₂ _ ↦ hcs c₂)
      _ = (B.side ^ 3 / 8 ^ L) * ∫ y in B.toSet, ((dist x₁ y)⁻¹) ^ 2 := by
          rw [← Finset.mul_sum, hsum_int]
      _ ≤ (B.side ^ 3 / 8 ^ L) * ∫ y in Metric.ball x₁ R, ((dist x₁ y)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hB_le_ball (by positivity)
      _ = (B.side ^ 3 / 8 ^ L) * (3 * Real.sqrt 3 *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * B.side) := by
          rw [hball_val]
  have htot :
      ∑ c₁ : OctreeCoord L, ∑ c₂ : OctreeCoord L, (fredholmCollocMatrix B L c₁ c₂) ^ 2 ≤
        3 * Real.sqrt 3 *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * B.side ^ 4 := by
    have hsum := Finset.sum_le_sum (fun c₁ (_ : c₁ ∈ Finset.univ) ↦ hrow c₁)
    rw [Finset.sum_const, Finset.card_univ, card_octreeCoord, nsmul_eq_mul] at hsum
    have h8L : ((8 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    refine hsum.trans_eq ?_; push_cast; field_simp [h8L]
  have hfirst :
      Real.sqrt (∑ c₁ : OctreeCoord L, ∑ c₂ : OctreeCoord L,
          (fredholmCollocMatrix B L c₁ c₂) ^ 2) ≤
        Real.sqrt (3 * Real.sqrt 3 *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) * B.side ^ 2 := by
    calc
      Real.sqrt (∑ c₁ : OctreeCoord L, ∑ c₂ : OctreeCoord L,
          (fredholmCollocMatrix B L c₁ c₂) ^ 2)
        ≤ Real.sqrt (3 * Real.sqrt 3 *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * B.side ^ 4) :=
          Real.sqrt_le_sqrt htot
      _ = Real.sqrt (3 * Real.sqrt 3 *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) * B.side ^ 2 := by
          rw [Real.sqrt_mul (by positivity), show B.side ^ 4 = (B.side ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _)]
  refine ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (sq_nonneg _))⟩
  calc
    3 * Real.sqrt 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ≤ 3 * Real.sqrt 3 * 8 := mul_le_mul_of_nonneg_left volume_real_ball_one_le (by positivity)
    _ = 24 * Real.sqrt 3 := by ring

/-- When `B.side ≤ 1 / 10`, the collocation system `A = 1 + fredholmCollocMatrix B L` is
nonsingular, `(9 / 10)`-accretive, satisfies Elman's GMRES contraction and finite termination in
at most `8 ^ L` iterations, and admits forward perturbation sensitivity bounds. -/
theorem isUnit_one_add_fredholmCollocMatrix_and_gmres (B : Cube3D) (hB : B.side ≤ 1 / 10)
    (L : ℕ) :
    let K : Matrix (OctreeCoord L) (OctreeCoord L) ℝ := fredholmCollocMatrix B L
    let A : Matrix (OctreeCoord L) (OctreeCoord L) ℝ := 1 + K
    IsUnit A ∧
      (∀ v : EuclideanSpace ℝ (OctreeCoord L),
        (9 / 10 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) ∧
      (∀ b x₀ : EuclideanSpace ℝ (OctreeCoord L), ∀ k : ℕ,
        ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
          Real.sqrt (1 - (9 / 10 : ℝ) ^ 2 / ‖A‖ ^ 2) ^ k * ‖b - A.toEuclideanLin x₀‖) ∧
      (∀ b x₀ : EuclideanSpace ℝ (OctreeCoord L), ∀ k : ℕ, 8 ^ L ≤ k →
        b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0) ∧
      (∀ (ΔA : Matrix (OctreeCoord L) (OctreeCoord L) ℝ)
        (x b Δb : EuclideanSpace ℝ (OctreeCoord L)),
        A.toEuclideanLin x = b → b ≠ 0 → A.l2CondNumber * ‖ΔA‖ < ‖A‖ →
        IsUnit (A + ΔA) ∧ 0 < 1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖) ∧
          ∃! Δx : EuclideanSpace ℝ (OctreeCoord L),
            (A + ΔA).toEuclideanLin (x + Δx) = b + Δb ∧
              ‖Δx‖ / ‖x‖ ≤ (A.l2CondNumber / (1 - A.l2CondNumber * (‖ΔA‖ / ‖A‖))) *
                (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖)) := by
  dsimp only
  set K : Matrix (OctreeCoord L) (OctreeCoord L) ℝ := fredholmCollocMatrix B L
  set A : Matrix (OctreeCoord L) (OctreeCoord L) ℝ := 1 + K
  have hK_op_le_frob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul K).1
  simp_rw [Real.norm_eq_abs, sq_abs] at hK_op_le_frob
  have hsqrt_le : Real.sqrt (24 * Real.sqrt 3) < 10 := by
    have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    calc
      Real.sqrt (24 * Real.sqrt 3) < Real.sqrt (10 ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 10 := Real.sqrt_sq (by norm_num)
  have hK_norm_le : ‖K‖ ≤ 1 / 10 := by
    have hside_sq : B.side ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [B.side_pos]
    calc
      ‖K‖ ≤ Real.sqrt (∑ c₁ : OctreeCoord L, ∑ c₂ : OctreeCoord L, (K c₁ c₂) ^ 2) :=
          hK_op_le_frob
      _ ≤ Real.sqrt (24 * Real.sqrt 3) * B.side ^ 2 :=
          (frobenius_norm_fredholmCollocMatrix_le B L).2
      _ ≤ 10 * (1 / 10 : ℝ) ^ 2 := mul_le_mul hsqrt_le.le hside_sq (sq_nonneg _) (by norm_num)
      _ = 1 / 10 := by norm_num
  have : Nonempty (OctreeCoord L) := ⟨fun _ ↦ 0⟩
  have h1_inv_norm : ‖(1 : Matrix (OctreeCoord L) (OctreeCoord L) ℝ)⁻¹‖ = 1 := by
    rw [inv_one, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  have hA_unit : IsUnit A :=
    Matrix.isUnit_add_of_l2_opNorm_inv_mul_lt_one isUnit_one
      (by rw [h1_inv_norm, one_mul]; linarith)
  have hacc : ∀ v : EuclideanSpace ℝ (OctreeCoord L),
      (9 / 10 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
    intro v
    have h1v : (1 : Matrix (OctreeCoord L) (OctreeCoord L) ℝ).toEuclideanLin v = v :=
      WithLp.ofLp_injective 2 (by simp)
    have hAv : A.toEuclideanLin v = v + K.toEuclideanLin v := by
      change (1 + K).toEuclideanLin v = v + K.toEuclideanLin v
      rw [map_add, LinearMap.add_apply, h1v]
    have hKv_norm : ‖K.toEuclideanLin v‖ ≤ ‖K‖ * ‖v‖ := by
      simpa [Matrix.toLpLin_apply] using K.l2_opNorm_mulVec v
    have hinner_Kv : |⟪v, K.toEuclideanLin v⟫_ℝ| ≤ (1 / 10 : ℝ) * ‖v‖ ^ 2 := by
      calc
        |⟪v, K.toEuclideanLin v⟫_ℝ| = ‖⟪v, K.toEuclideanLin v⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v‖ * ‖K.toEuclideanLin v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖K‖ * ‖v‖) := mul_le_mul_of_nonneg_left hKv_norm (norm_nonneg _)
        _ = ‖K‖ * ‖v‖ ^ 2 := by ring
        _ ≤ (1 / 10 : ℝ) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hK_norm_le (sq_nonneg _)
    rw [hAv, inner_add_right, real_inner_self_eq_norm_sq]
    linarith [(abs_le.mp hinner_Kv).1]
  refine ⟨hA_unit, hacc, fun b x₀ k ↦ ?_, fun b x₀ k hk ↦ ?_, fun ΔA x b Δb hAx hb hcond ↦ ?_⟩
  · exact (Matrix.le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge
      hA_unit (by norm_num : (0 : ℝ) < 9 / 10) (fun v ↦ hacc v) b x₀ k).2
  · exact Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA_unit b x₀
      (by rwa [card_octreeCoord L])
  · exact Matrix.existsUnique_add_perturbation_and_div_norm_le_l2CondNumber
      hA_unit hAx hb hcond Δb

/-- Every entry of `fredholmCollocMatrix B L` is strictly positive. -/
theorem fredholmCollocMatrix_pos (B : Cube3D) (L : ℕ) (c₁ c₂ : OctreeCoord L) :
    0 < fredholmCollocMatrix B L c₁ c₂ := by
  rw [fredholmCollocMatrix_apply]
  have hB_pos : 0 < B.side := B.side_pos
  have hR_pos : 0 < B.side * Real.sqrt 3 := by positivity
  let c : ℝ := (B.side * Real.sqrt 3)⁻¹
  have hvol_pos : 0 < volume.real (B.subcube L c₂).toSet := by
    rw [volume_real_cube3D (B.subcube L c₂), Cube3D.subcube_side]
    exact pow_pos (div_pos hB_pos (pow_pos zero_lt_two L)) 3
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) (B.subcube L c₂).toSet :=
    integrableOn_const (B.subcube L c₂).isBounded_toSet.measure_lt_top.ne
  have hinv_int : IntegrableOn (fun y ↦ (dist (B.subcube L c₁).center y)⁻¹)
      (B.subcube L c₂).toSet :=
    (integrableOn_inv_dist_cube (B.subcube L c₁).center B).mono_set (B.subcube_subset_cube L c₂)
  have hae : ∀ᵐ y ∂volume.restrict (B.subcube L c₂).toSet,
      c ≤ (dist (B.subcube L c₁).center y)⁻¹ := by
    rw [ae_restrict_iff' (measurableSet_cube3D_toSet (B.subcube L c₂))]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (B.subcube L c₁).center)] with
      y hyne hyS
    have hdist_lt : dist (B.subcube L c₁).center y < B.side * Real.sqrt 3 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp
        (toSet_subset_ball_subcube_center B L c₁ (B.subcube_subset_cube L c₂ hyS))
    exact inv_anti₀ (dist_pos.mpr (Ne.symm hyne)) hdist_lt.le
  have hmono := setIntegral_mono_ae_restrict hconst_int hinv_int hae
  have hconst_val : ∫ _ in (B.subcube L c₂).toSet, c = c * volume.real (B.subcube L c₂).toSet := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith [mul_pos (inv_pos.mpr hR_pos) hvol_pos]

/-- Concrete depth `L = 1` witness for the 3D Fredholm collocation solver on a cube of side
`1 / 10`: every matrix entry is strictly positive, `A = 1 + fredholmCollocMatrix B 1` is
invertible, and GMRES reaches the exact solution in `8` iterations. -/
theorem fredholmCollocMatrix_concrete_witness :
    let B : Cube3D := ⟨0, 1 / 10, by norm_num⟩
    let A : Matrix (OctreeCoord 1) (OctreeCoord 1) ℝ := 1 + fredholmCollocMatrix B 1
    IsUnit A ∧ (∀ c₁ c₂ : OctreeCoord 1, 0 < fredholmCollocMatrix B 1 c₁ c₂) ∧
      (∀ b : EuclideanSpace ℝ (OctreeCoord 1), A.gmresIterate b 0 8 = A⁻¹.toEuclideanLin b) := by
  dsimp only
  let B : Cube3D := ⟨0, 1 / 10, by norm_num⟩
  let A : Matrix (OctreeCoord 1) (OctreeCoord 1) ℝ := 1 + fredholmCollocMatrix B 1
  obtain ⟨hA_unit, -, -, hterm, -⟩ := isUnit_one_add_fredholmCollocMatrix_and_gmres B le_rfl 1
  refine ⟨hA_unit, fun c₁ c₂ ↦ fredholmCollocMatrix_pos B 1 c₁ c₂, fun b ↦ ?_⟩
  have hAx : A.toEuclideanLin (A.gmresIterate b 0 8) = b :=
    (sub_eq_zero.mp (hterm b 0 8 (by decide))).symm
  have hinv_left : A⁻¹.toEuclideanLin (A.toEuclideanLin (A.gmresIterate b 0 8)) =
      A.gmresIterate b 0 8 := by
    apply WithLp.ofLp_injective 2
    change A⁻¹ *ᵥ (A *ᵥ (A.gmresIterate b 0 8).ofLp) = (A.gmresIterate b 0 8).ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA_unit),
      Matrix.one_mulVec]
  rw [← hinv_left, hAx]

end FredholmIntegralSolver

/-! ### Section 6 & Appendix B: Parallel HODLR3D -/

section ParallelHODLR3D

open scoped Matrix

/-- Number of computational units assigned per processor at tree level `l` when `n_p = 2 ^ k`:
`⌈8 ^ l / 2 ^ k⌉`. -/
def parUnitsPerProc (l k : ℕ) : ℕ := (8 ^ l + 2 ^ k - 1) / 2 ^ k

/-- Definitional expansion of `parUnitsPerProc`. -/
theorem parUnitsPerProc_def (l k : ℕ) : parUnitsPerProc l k = (8 ^ l + 2 ^ k - 1) / 2 ^ k := rfl

/-- Number of processors sharing each computational unit at tree level `l` when `n_p = 2 ^ k`:
`⌈2 ^ k / 8 ^ l⌉`. -/
def parProcsPerUnit (l k : ℕ) : ℕ := (2 ^ k + 8 ^ l - 1) / 8 ^ l

/-- Definitional expansion of `parProcsPerUnit`. -/
theorem parProcsPerUnit_def (l k : ℕ) : parProcsPerUnit l k = (2 ^ k + 8 ^ l - 1) / 8 ^ l := rfl

private lemma ceil_div_mul_pow (a b q : ℕ) (ha : 0 < a) (h : b = a * q) :
    (b + a - 1) / a = q := by
  rw [h, Nat.add_sub_assoc ha, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), add_zero]

/-- When `2 ^ k ≤ 8 ^ l`, `parUnitsPerProc l k = 2 ^ (3 * l - k)` and
`2 ^ k * parUnitsPerProc l k = 8 ^ l`. -/
theorem parUnitsPerProc_eq_of_le (l k : ℕ) (h : 2 ^ k ≤ 8 ^ l) :
    parUnitsPerProc l k = 2 ^ (3 * l - k) ∧ 2 ^ k * parUnitsPerProc l k = 8 ^ l := by
  have h8 : 8 ^ l = 2 ^ (3 * l) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  have hk_le : k ≤ 3 * l := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h8 ▸ h)
  have hfac : 8 ^ l = 2 ^ k * 2 ^ (3 * l - k) := by rw [h8, ← pow_add, Nat.add_sub_cancel' hk_le]
  have hval : parUnitsPerProc l k = 2 ^ (3 * l - k) :=
    ceil_div_mul_pow (2 ^ k) (8 ^ l) (2 ^ (3 * l - k)) (pow_pos zero_lt_two k) hfac
  exact ⟨hval, by rw [hval, ← hfac]⟩

/-- When `8 ^ l < 2 ^ k`, `parProcsPerUnit l k = 2 ^ (k - 3 * l)` and
`8 ^ l * parProcsPerUnit l k = 2 ^ k`. -/
theorem parProcsPerUnit_eq_of_lt (l k : ℕ) (h : 8 ^ l < 2 ^ k) :
    parProcsPerUnit l k = 2 ^ (k - 3 * l) ∧ 8 ^ l * parProcsPerUnit l k = 2 ^ k := by
  have h8 : 8 ^ l = 2 ^ (3 * l) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  have h3l_lt : 3 * l < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h8 ▸ h)
  have hfac : 2 ^ k = 8 ^ l * 2 ^ (k - 3 * l) := by
    rw [h8, ← pow_add, Nat.add_sub_cancel' h3l_lt.le]
  have hval : parProcsPerUnit l k = 2 ^ (k - 3 * l) :=
    ceil_div_mul_pow (8 ^ l) (2 ^ k) (2 ^ (k - 3 * l)) (pow_pos (by decide) l) hfac
  exact ⟨hval, by rw [hval, ← hfac]⟩

/-- Three-stage parallel low-rank matrix-vector product equivalence: computing
`z₁ = V *ᵥ z`, `z₂ = R⁻¹ *ᵥ (L⁻¹ *ᵥ z₁)`, and `U *ᵥ z₂` equals `(U * (L * R)⁻¹ * V) *ᵥ z`,
and when `IsUnit L` and `IsUnit R`, `IsUnit (L * R)` and `(L * R) *ᵥ z₂ = z₁`. -/
theorem parallel_low_rank_three_stage_eq {M r N : ℕ}
    (U : Matrix (Fin M) (Fin r) ℝ) (L R : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin N) ℝ) (hL : IsUnit L) (hR : IsUnit R) (z : Fin N → ℝ) :
    IsUnit (L * R) ∧
      (L * R) *ᵥ (R⁻¹ *ᵥ (L⁻¹ *ᵥ (V *ᵥ z))) = V *ᵥ z ∧
      U *ᵥ (R⁻¹ *ᵥ (L⁻¹ *ᵥ (V *ᵥ z))) = (U * (L * R)⁻¹ * V) *ᵥ z := by
  refine ⟨hL.mul hR, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc L R R⁻¹,
      Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR), Matrix.mul_one,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL),
      Matrix.one_mulVec]
  · simp only [Matrix.mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- MPI row-gather operator assembling local slices owned by ranks `p : Fin P` back into a
global vector on `Fin M`. -/
def mpiGatherRows {M P : ℕ} (owner : Fin M → Fin P)
    (slices : ∀ p : Fin P, {i : Fin M // owner i = p} → ℝ) : Fin M → ℝ :=
  fun i ↦ slices (owner i) ⟨i, rfl⟩

/-- Definitional expansion of `mpiGatherRows`. -/
theorem mpiGatherRows_def {M P : ℕ} (owner : Fin M → Fin P)
    (slices : ∀ p : Fin P, {i : Fin M // owner i = p} → ℝ) (i : Fin M) :
    mpiGatherRows owner slices i = slices (owner i) ⟨i, rfl⟩ := rfl

/-- Partitioning rows of `K : Matrix (Fin M) (Fin N) ℝ` across `P` ranks via `owner`, multiplying
each rank's local row slice by `z`, and gathering reproduces `K *ᵥ z` identically. -/
theorem row_partition_mpi_gather_eq {M N P : ℕ} (K : Matrix (Fin M) (Fin N) ℝ)
    (z : Fin N → ℝ) (owner : Fin M → Fin P) :
    mpiGatherRows owner
      (fun p ↦ K.submatrix (fun i : {i : Fin M // owner i = p} ↦ i.1) id *ᵥ z) = K *ᵥ z := by
  ext i; rfl

/-- For tree depth `1 ≤ L`, all levels `1 ≤ l ≤ L` have data-independent units (`2 ^ k ≤ 8 ^ l`)
if and only if `n_p = 2 ^ k ≤ 8`. -/
theorem forall_level_independent_iff_le_eight {L k : ℕ} (hL : 1 ≤ L) :
    (∀ l ∈ Finset.Icc 1 L, 2 ^ k ≤ 8 ^ l) ↔ 2 ^ k ≤ 8 := by
  constructor
  · intro hall; simpa using hall 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)
  · intro hle l hl
    have h8 : 8 ≤ 8 ^ l := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 8) (Finset.mem_Icc.mp hl).1
    exact hle.trans h8

/-- Exact number of levels `l ∈ {1, ..., L}` on which computational units are shared across
groups of processors (`8 ^ l < 2 ^ k`): `min L ((k - 1) / 3)`. -/
theorem card_shared_levels_eq (L k : ℕ) :
    ((Finset.Icc 1 L).filter (fun l ↦ 8 ^ l < 2 ^ k)).card = min L ((k - 1) / 3) := by
  have hset : (Finset.Icc 1 L).filter (fun l ↦ 8 ^ l < 2 ^ k) =
      Finset.Icc 1 (min L ((k - 1) / 3)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    have h8 : 8 ^ l = 2 ^ (3 * l) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    constructor
    · rintro ⟨⟨hl1, hlL⟩, hlt⟩
      have h3l : 3 * l < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h8 ▸ hlt)
      exact ⟨hl1, hlL, (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)⟩
    · rintro ⟨hl1, hlL, hdiv⟩
      have hmul : l * 3 ≤ k - 1 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hdiv
      have h3l : 3 * l < k := by omega
      exact ⟨⟨hl1, hlL⟩, h8 ▸ (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h3l⟩
  rw [hset, Nat.card_Icc]; omega

/-- Total number of node low-rank compressions performed across levels `1 ≤ l ≤ L` in parallel
HODLR3D initialization when redundant work occurs on shared nodes (`max (8 ^ l) (2 ^ k)`). -/
def parInitWorkCount (L k : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 L, max (8 ^ l) (2 ^ k)

/-- Definitional expansion of `parInitWorkCount`. -/
theorem parInitWorkCount_def (L k : ℕ) :
    parInitWorkCount L k = ∑ l ∈ Finset.Icc 1 L, max (8 ^ l) (2 ^ k) := rfl

/-- Levelwise work count `max (8 ^ l) (2 ^ k)` agrees with processor-times-unit products. -/
theorem parInitWorkCount_level_eq (l k : ℕ) :
    max (8 ^ l) (2 ^ k) =
      if 2 ^ k ≤ 8 ^ l then 2 ^ k * parUnitsPerProc l k else 8 ^ l * parProcsPerUnit l k := by
  split_ifs with h
  · rw [max_eq_left h, (parUnitsPerProc_eq_of_le l k h).2]
  · have hlt : 8 ^ l < 2 ^ k := Nat.lt_of_not_ge h
    rw [max_eq_right hlt.le, (parProcsPerUnit_eq_of_lt l k hlt).2]

/-- For `1 ≤ L`, parallel initialization involves zero redundant shared-node compressions iff
`n_p = 2 ^ k ≤ 8`. -/
theorem parInitWorkCount_eq_sum_iff {L k : ℕ} (hL : 1 ≤ L) :
    parInitWorkCount L k = ∑ l ∈ Finset.Icc 1 L, 8 ^ l ↔ 2 ^ k ≤ 8 := by
  rw [parInitWorkCount_def]
  constructor
  · intro heq; by_contra hgt; push Not at hgt
    have hlt1 : 8 ^ 1 < max (8 ^ 1) (2 ^ k) := by
      have : 8 ^ 1 < 2 ^ k := by simpa using hgt
      rw [max_eq_right this.le]; exact this
    have hsum_lt := Finset.sum_lt_sum (fun l _ ↦ le_max_left (8 ^ l) (2 ^ k))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, hlt1⟩
    omega
  · intro hle
    exact Finset.sum_congr rfl
      (fun l hl ↦ max_eq_left ((forall_level_independent_iff_le_eight hL).mpr hle l hl))

end ParallelHODLR3D

/-! ### Section 7: Higher-Dimensional HODLRnD and Dimension Indexing Erratum -/

section HODLRnD

/-- An axis-aligned closed $n$-dimensional hypercube in $\mathbb{R}^n$. -/
@[ext]
structure CubeND (n : ℕ) where
  /-- Coordinatewise minimum corner of the hypercube. -/
  origin : EuclideanSpace ℝ (Fin n)
  /-- Side length of the hypercube. -/
  side : ℝ
  /-- Positivity of the side length. -/
  side_pos : 0 < side

/-- The closed subset of $\mathbb{R}^n$ represented by a `CubeND n`. -/
def CubeND.toSet {n : ℕ} (B : CubeND n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ d, B.origin d ≤ x d ∧ x d ≤ B.origin d + B.side}

/-- Definitional expansion of `CubeND.toSet`. -/
theorem CubeND.toSet_def {n : ℕ} (B : CubeND n) :
    B.toSet = {x | ∀ d, B.origin d ≤ x d ∧ x d ≤ B.origin d + B.side} := rfl

/-- Membership characterization for `CubeND.toSet`. -/
@[simp, grind =]
theorem CubeND.mem_toSet_iff {n : ℕ} (B : CubeND n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B.toSet ↔ ∀ d, B.origin d ≤ x d ∧ x d ≤ B.origin d + B.side := Iff.rfl

/-- Every `CubeND.toSet` is bounded. -/
theorem CubeND.isBounded_toSet {n : ℕ} (B : CubeND n) : Bornology.IsBounded B.toSet := by
  refine Metric.isBounded_iff.mpr ⟨B.side * Real.sqrt n, fun x hx y hy ↦ ?_⟩
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ d : Fin n, dist (x d) (y d) ^ 2 ≤ B.side ^ 2 := fun d ↦ by
    rw [Real.dist_eq, sq_abs]; exact sq_le_sq' (by linarith [(hx d).1, (hy d).2])
      (by linarith [(hx d).2, (hy d).1])
  have hsum : ∑ d : Fin n, dist (x d) (y d) ^ 2 ≤ (n : ℝ) * B.side ^ 2 :=
    (Finset.sum_le_sum (fun d _ ↦ hcoord d)).trans_eq (by simp)
  calc
    Real.sqrt (∑ d : Fin n, dist (x d) (y d) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * B.side ^ 2) := Real.sqrt_le_sqrt hsum
    _ = B.side * Real.sqrt n := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq B.side_pos.le, mul_comm]

/-- Multi-index identifying one of the `(2 ^ n) ^ l` subcubes at level `l` of a `2 ^ n`-tree. -/
abbrev TreeCoord (n l : ℕ) : Type := Fin n → Fin (2 ^ l)

/-- Any two level-`0` `TreeCoord n 0` coordinates are equal. -/
theorem treeCoord_zero_eq {n : ℕ} (a b : TreeCoord n 0) : a = b := by
  ext d; have := (a d).isLt; have := (b d).isLt; omega

/-- Unique inhabitant instance for level-`0` `TreeCoord n 0`. -/
instance instSubsingletonTreeCoordZero {n : ℕ} : Subsingleton (TreeCoord n 0) :=
  ⟨treeCoord_zero_eq⟩

/-- Subcube of `B : CubeND n` at level `l` indexed by `i : TreeCoord n l`. -/
noncomputable def CubeND.subcube {n : ℕ} (B : CubeND n) (l : ℕ) (i : TreeCoord n l) : CubeND n where
  origin := WithLp.toLp 2 (fun d ↦ B.origin d + (i d : ℝ) * (B.side / 2 ^ l))
  side := B.side / 2 ^ l
  side_pos := div_pos B.side_pos (pow_pos zero_lt_two l)

/-- Coordinate value of the origin of `B.subcube l i`. -/
@[simp, grind =]
theorem CubeND.subcube_origin_apply {n : ℕ} (B : CubeND n) (l : ℕ) (i : TreeCoord n l)
    (d : Fin n) :
    (B.subcube l i).origin d = B.origin d + (i d : ℝ) * (B.side / 2 ^ l) := rfl

/-- Side length of `B.subcube l i`. -/
@[simp, grind =]
theorem CubeND.subcube_side {n : ℕ} (B : CubeND n) (l : ℕ) (i : TreeCoord n l) :
    (B.subcube l i).side = B.side / 2 ^ l := rfl

/-- Parent coordinate at level `l` of a level `l + 1` coordinate in a `2 ^ n`-tree. -/
def parentCoordND {n l : ℕ} (i : TreeCoord n (l + 1)) : TreeCoord n l :=
  fun d ↦ ⟨(i d).val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (i d).isLt (pow_succ' 2 l))⟩

/-- Evaluation of `parentCoordND`. -/
@[simp, grind =]
theorem parentCoordND_apply {n l : ℕ} (i : TreeCoord n (l + 1)) (d : Fin n) :
    (parentCoordND i d).val = (i d).val / 2 := rfl

/-- Child coordinate of `i : TreeCoord n l` specified by binary offsets `b : Fin n → Fin 2`. -/
def childCoordND {n l : ℕ} (i : TreeCoord n l) (b : Fin n → Fin 2) : TreeCoord n (l + 1) :=
  fun d ↦ ⟨2 * (i d).val + (b d).val, by
    have hi := (i d).isLt; have hb := (b d).isLt; rw [pow_succ']; omega⟩

/-- The `Finset` of all `2 ^ n` children at level `l + 1` of `i : TreeCoord n l`. -/
def childCoordsND {n l : ℕ} (i : TreeCoord n l) : Finset (TreeCoord n (l + 1)) :=
  Finset.univ.filter (fun j ↦ parentCoordND j = i)

/-- Membership characterization of `childCoordsND`. -/
@[simp, grind =]
theorem mem_childCoordsND {n l : ℕ} {i : TreeCoord n l} {j : TreeCoord n (l + 1)} :
    j ∈ childCoordsND i ↔ parentCoordND j = i := by simp [childCoordsND]

/-- Every node `i : TreeCoord n l` has `2 ^ n` children. -/
@[simp]
theorem card_childCoordsND {n l : ℕ} (i : TreeCoord n l) : (childCoordsND i).card = 2 ^ n := by
  have hinj : Function.Injective (childCoordND i) := fun b₁ b₂ h ↦ by
    ext d; have hd := congrArg (fun f ↦ (f d).val) h
    simp only [childCoordND] at hd; omega
  have himg : childCoordsND i = Finset.univ.image (childCoordND i) := by
    ext j; simp only [mem_childCoordsND, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hj
      refine ⟨fun d ↦ ⟨(j d).val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
      ext d; have hdj := congrArg (fun f ↦ (f d).val) hj
      simp only [parentCoordND_apply] at hdj
      simp only [childCoordND, ← hdj]; exact Nat.div_add_mod (j d).val 2
    · rintro ⟨b, rfl⟩; ext d
      have hb := (b d).isLt; simp only [parentCoordND_apply, childCoordND]; omega
  rw [himg, Finset.card_image_of_injective _ hinj]; simp

/-- Ancestor of `i : TreeCoord n l` at level `k ≤ l`. -/
def ancCoordND {n l : ℕ} (k : ℕ) (hk : k ≤ l) (i : TreeCoord n l) : TreeCoord n k :=
  fun d ↦ ⟨(i d).val / 2 ^ (l - k), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (i d).isLt (by
    rw [← pow_add, Nat.sub_add_cancel hk]))⟩

/-- Evaluation of `ancCoordND`. -/
@[simp, grind =]
theorem ancCoordND_apply {n l : ℕ} (k : ℕ) (hk : k ≤ l) (i : TreeCoord n l) (d : Fin n) :
    (ancCoordND k hk i d).val = (i d).val / 2 ^ (l - k) := rfl

/-- `ancCoordND` at the same level is the identity. -/
@[simp]
theorem ancCoordND_self {n l : ℕ} (hk : l ≤ l) (i : TreeCoord n l) : ancCoordND l hk i = i := by
  ext d; simp

/-- `parentCoordND` of an ancestor at level `k + 1` equals the ancestor at level `k`. -/
@[simp]
theorem parentCoordND_ancCoordND {n l k : ℕ} (hk : k + 1 ≤ l) (i : TreeCoord n l) :
    parentCoordND (ancCoordND (k + 1) hk i) = ancCoordND k (Nat.le_of_succ_le hk) i := by
  ext d; simp only [parentCoordND_apply, ancCoordND_apply, Nat.div_div_eq_div_mul]
  rw [← pow_succ, show l - (k + 1) + 1 = l - k by omega]

/-- Coordinatewise index distance `|i_d - j_d|` in `TreeCoord n l`. -/
def coordAbsDiffND {n l : ℕ} (i j : TreeCoord n l) (d : Fin n) : ℕ :=
  Int.natAbs ((i d : ℤ) - (j d : ℤ))

/-- Definitional expansion of `coordAbsDiffND`. -/
theorem coordAbsDiffND_def {n l : ℕ} (i j : TreeCoord n l) (d : Fin n) :
    coordAbsDiffND i j d = Int.natAbs ((i d : ℤ) - (j d : ℤ)) := rfl

theorem coordAbsDiffND_eq_zero_iff {n l : ℕ} (i j : TreeCoord n l) (d : Fin n) :
    coordAbsDiffND i j d = 0 ↔ i d = j d := by
  simp only [coordAbsDiffND_def, Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]

/-- $\ell_\infty$ grid distance $\max_{d} |i_d - j_d|$ in `TreeCoord n l`. -/
def coordLinfDistND {n l : ℕ} (i j : TreeCoord n l) : ℕ :=
  Finset.univ.sup (coordAbsDiffND i j)

/-- $\ell_1$ grid distance $\sum_d |i_d - j_d|$ in `TreeCoord n l`. -/
def coordL1DistND {n l : ℕ} (i j : TreeCoord n l) : ℕ :=
  ∑ d : Fin n, coordAbsDiffND i j d

theorem coordLinfDistND_le_iff {n l : ℕ} (i j : TreeCoord n l) (m : ℕ) :
    coordLinfDistND i j ≤ m ↔ ∀ d : Fin n, coordAbsDiffND i j d ≤ m := by
  simp [coordLinfDistND, Finset.sup_le_iff]

@[simp]
theorem coordLinfDistND_eq_zero_iff {n l : ℕ} (i j : TreeCoord n l) :
    coordLinfDistND i j = 0 ↔ i = j := by
  rw [← Nat.le_zero, coordLinfDistND_le_iff]
  simp only [Nat.le_zero, coordAbsDiffND_eq_zero_iff, funext_iff]

@[simp]
theorem coordL1DistND_eq_zero_iff {n l : ℕ} (i j : TreeCoord n l) :
    coordL1DistND i j = 0 ↔ i = j := by
  simp only [coordL1DistND, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    coordAbsDiffND_eq_zero_iff, funext_iff]

private lemma coordL1DistND_le_of_linf_le_one {n l : ℕ} {i j : TreeCoord n l}
    (h : coordLinfDistND i j ≤ 1) : coordL1DistND i j ≤ n :=
  (Finset.sum_le_sum (fun d _ ↦ (coordLinfDistND_le_iff i j 1).mp h d)).trans_eq (by simp)

private lemma keepND_parent {n l : ℕ} {i j : TreeCoord n (l + 1)}
    (h : coordLinfDistND i j ≤ 1 ∧ coordL1DistND i j < n) :
    coordLinfDistND (parentCoordND i) (parentCoordND j) ≤ 1 ∧
      coordL1DistND (parentCoordND i) (parentCoordND j) < n := by
  have hle := (coordLinfDistND_le_iff i j 1).mp h.1
  have hp_le : ∀ d : Fin n, coordAbsDiffND (parentCoordND i) (parentCoordND j) d ≤
      coordAbsDiffND i j d := fun d ↦ by
    have hd := hle d; simp only [coordAbsDiffND_def, parentCoordND_apply] at hd ⊢; omega
  exact ⟨(coordLinfDistND_le_iff _ _ 1).mpr (fun d ↦ (hp_le d).trans (hle d)),
    lt_of_le_of_lt (Finset.sum_le_sum (fun d _ ↦ hp_le d)) h.2⟩

/-- Kept (non-compressed) neighbor pairs at level `l` in HODLR$n$D: self and higher-dimensional
($\ge 1$-dimensional) intersecting neighbors (`coordLinfDistND ≤ 1 ∧ coordL1DistND < n`). -/
def keptNeighborsND {n l : ℕ} (i : TreeCoord n l) : Finset (TreeCoord n l) :=
  Finset.univ.filter (fun j ↦ coordLinfDistND i j ≤ 1 ∧ coordL1DistND i j < n)

@[simp, grind =]
theorem mem_keptNeighborsND {n l : ℕ} {i j : TreeCoord n l} :
    j ∈ keptNeighborsND i ↔ coordLinfDistND i j ≤ 1 ∧ coordL1DistND i j < n := by
  simp [keptNeighborsND]

/-- HODLR$n$D interaction list at level `l + 1`: children of kept neighbors of `parentCoordND i`
that are either well-separated (`2 ≤ coordLinfDistND`) or vertex-sharing
(`coordLinfDistND = 1 ∧ coordL1DistND = n`). -/
def interactionListND {n l : ℕ} (i : TreeCoord n (l + 1)) : Finset (TreeCoord n (l + 1)) :=
  ((keptNeighborsND (parentCoordND i)).biUnion childCoordsND).filter
    (fun j ↦ 2 ≤ coordLinfDistND i j ∨ (coordLinfDistND i j = 1 ∧ coordL1DistND i j = n))

/-- Membership characterization for `interactionListND`. -/
@[simp, grind =]
theorem mem_interactionListND_iff {n l : ℕ} {i j : TreeCoord n (l + 1)} :
    j ∈ interactionListND i ↔
      (coordLinfDistND (parentCoordND i) (parentCoordND j) ≤ 1 ∧
        coordL1DistND (parentCoordND i) (parentCoordND j) < n) ∧
      (2 ≤ coordLinfDistND i j ∨ (coordLinfDistND i j = 1 ∧ coordL1DistND i j = n)) := by
  simp only [interactionListND, Finset.mem_filter, Finset.mem_biUnion, mem_keptNeighborsND,
    mem_childCoordsND]
  exact ⟨fun ⟨⟨_, hD, rfl⟩, hadm⟩ ↦ ⟨hD, hadm⟩, fun ⟨hp, hadm⟩ ↦ ⟨⟨_, hp, rfl⟩, hadm⟩⟩

private lemma not_keepND_iff_adm {n l : ℕ} (hn : 1 ≤ n) (i j : TreeCoord n l) :
    ¬ (coordLinfDistND i j ≤ 1 ∧ coordL1DistND i j < n) ↔
      2 ≤ coordLinfDistND i j ∨ (coordLinfDistND i j = 1 ∧ coordL1DistND i j = n) := by
  constructor
  · intro h
    by_cases hlinf : coordLinfDistND i j ≤ 1
    · right
      have hl1_eq : coordL1DistND i j = n := by
        have := coordL1DistND_le_of_linf_le_one hlinf; by_contra; omega
      have hlinf_ne : coordLinfDistND i j ≠ 0 := fun h0 ↦ by
        have heq := (coordLinfDistND_eq_zero_iff i j).mp h0
        rw [(coordL1DistND_eq_zero_iff i j).mpr heq] at hl1_eq; omega
      omega
    · left; omega
  · rintro (h2 | ⟨_, hn'⟩) ⟨h1, hlt⟩ <;> omega

private lemma existsUnique_level_switch_nd {L : ℕ} {P : ℕ → Prop}
    (h0 : P 0) (hdown : ∀ k, k + 1 ≤ L → P (k + 1) → P k) :
    Xor (P L) (∃! l : Fin L, P l.val ∧ ¬ P (l.val + 1)) := by
  have hmono : ∀ a b, a ≤ b → b ≤ L → P b → P a := by
    intro a b hab hbL hPb
    induction b with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact hPb
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hPb
      · exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hbL) (hdown b hbL hPb)
  by_cases hPL : P L
  · exact Or.inl ⟨hPL, fun ⟨l, ⟨_, hn⟩, _⟩ ↦ hn (hmono (l.val + 1) L l.isLt le_rfl hPL)⟩
  · refine Or.inr ⟨?_, hPL⟩
    classical
    have hex : ∃ m ≤ L, ¬ P m := ⟨L, le_rfl, hPL⟩
    let m := Nat.find hex
    have hm : m ≤ L ∧ ¬ P m := Nat.find_spec hex
    have hm_pos : 0 < m := by by_contra hle; rw [show m = 0 by omega] at hm; exact hm.2 h0
    let l : Fin L := ⟨m - 1, by omega⟩
    have hl_val : l.val + 1 = m := Nat.sub_add_cancel hm_pos
    have hPl : P l.val := by
      by_contra hnot; exact Nat.find_min hex (show l.val < m by omega) ⟨by omega, hnot⟩
    refine ⟨l, ⟨hPl, hl_val ▸ hm.2⟩, fun ⟨l', _⟩ ⟨hPl', hnPl'⟩ ↦ ?_⟩
    ext; rcases lt_trichotomy l' l.val with hlt | heq | hgt
    · exact absurd (hmono (l' + 1) l.val hlt (by omega) hPl) hnPl'
    · exact heq
    · exact absurd (hmono (l.val + 1) l' (by omega) (by omega) hPl') (hl_val ▸ hm.2)

/-- Hierarchical Block Partition Theorem for HODLR$n$D (`1 ≤ n`): every leaf pair `(i, j)` at
depth `L` belongs to **exactly one** of kept leaf pairs (`coordLinfDistND i j ≤ 1 ∧
coordL1DistND i j < n`) or a unique level `l : Fin L` where the ancestors lie in
`interactionListND`. -/
theorem hodlrnd_block_partition {n L : ℕ} (hn : 1 ≤ n) (i j : TreeCoord n L) :
    Xor
      (coordLinfDistND i j ≤ 1 ∧ coordL1DistND i j < n)
      (∃! l : Fin L,
        ancCoordND (l.val + 1) l.isLt j ∈
          interactionListND (ancCoordND (l.val + 1) l.isLt i)) := by
  let keep : ∀ {l : ℕ}, TreeCoord n l → TreeCoord n l → Prop :=
    fun a b ↦ coordLinfDistND a b ≤ 1 ∧ coordL1DistND a b < n
  let P : ℕ → Prop := fun k ↦ if hk : k ≤ L then keep (ancCoordND k hk i) (ancCoordND k hk j)
    else True
  have hP0 : P 0 := by
    simp only [P, Nat.zero_le, ↓reduceDIte, keep]
    rw [(Subsingleton.elim _ _ : ancCoordND 0 (Nat.zero_le L) i = ancCoordND 0 (Nat.zero_le L) j),
      (coordLinfDistND_eq_zero_iff _ _).mpr rfl, (coordL1DistND_eq_zero_iff _ _).mpr rfl]
    exact ⟨zero_le_one, hn⟩
  have hPdown : ∀ k, k + 1 ≤ L → P (k + 1) → P k := by
    intro k hk hPk1
    simp only [P, hk, ↓reduceDIte, Nat.le_of_succ_le hk] at hPk1 ⊢
    simpa only [parentCoordND_ancCoordND hk] using keepND_parent hPk1
  have hsw := existsUnique_level_switch_nd hP0 hPdown
  have hPL : P L ↔ keep i j := by simp only [P, le_rfl, ↓reduceDIte, ancCoordND_self]
  have hstep : ∀ l : Fin L,
      (P l.val ∧ ¬ P (l.val + 1)) ↔
        ancCoordND (l.val + 1) l.isLt j ∈
          interactionListND (ancCoordND (l.val + 1) l.isLt i) := by
    intro l; have h1 : l.val ≤ L := l.isLt.le; have h2 : l.val + 1 ≤ L := Nat.succ_le_of_lt l.isLt
    simp only [P, h1, h2, ↓reduceDIte, keep]
    rw [mem_interactionListND_iff, parentCoordND_ancCoordND h2, parentCoordND_ancCoordND h2,
      ← not_keepND_iff_adm hn]
  rcases hsw with ⟨hL, hnot⟩ | ⟨hex, hnL⟩
  · exact Or.inl ⟨hPL.mp hL, fun ⟨l, hl, huniq⟩ ↦
      hnot ⟨l, (hstep l).mpr hl, fun y hy ↦ huniq y ((hstep y).mp hy)⟩⟩
  · obtain ⟨l, hl, huniq⟩ := hex
    exact Or.inr ⟨⟨l, (hstep l).mp hl, fun l' hl' ↦ huniq l' ((hstep l').mpr hl')⟩,
      fun h ↦ hnL (hPL.mpr h)⟩

private def near1D {m : ℕ} (a : Fin (2 ^ m)) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter (fun b ↦ Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 1)

private def neNear1D {m : ℕ} (a : Fin (2 ^ m)) : Finset (Fin (2 ^ m)) :=
  (near1D a).erase a

private lemma mem_neNear1D {m : ℕ} {a b : Fin (2 ^ m)} :
    b ∈ neNear1D a ↔ Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by
  simp only [neNear1D, near1D, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq]
  exact ⟨fun ⟨hne, hle⟩ ↦ by have : a.val ≠ b.val := fun h ↦ hne (Fin.ext h).symm; omega,
    fun heq ↦ ⟨fun h ↦ by subst h; simp at heq, by omega⟩⟩

private lemma card_keptNeighborsND {n m : ℕ} (hn : 1 ≤ n) (x : TreeCoord n m) :
    (keptNeighborsND x).card =
      (∏ d : Fin n, (1 + (neNear1D (x d)).card)) - (∏ d : Fin n, (neNear1D (x d)).card) := by
  let S_all : Finset (TreeCoord n m) := Fintype.piFinset (fun d ↦ near1D (x d))
  let S_ne : Finset (TreeCoord n m) := Fintype.piFinset (fun d ↦ neNear1D (x d))
  have hsub : S_ne ⊆ S_all := Fintype.piFinset_subset _ _ (fun d ↦ Finset.erase_subset _ _)
  have hkept : keptNeighborsND x = S_all \ S_ne := by
    ext y
    simp only [mem_keptNeighborsND, coordLinfDistND_le_iff, Finset.mem_sdiff, S_all, S_ne,
      Fintype.mem_piFinset, near1D, Finset.mem_filter, Finset.mem_univ, true_and, mem_neNear1D]
    constructor
    · rintro ⟨hlinf, hl1⟩
      refine ⟨hlinf, fun hall ↦ ?_⟩
      have hsum : coordL1DistND x y = n :=
        (Finset.sum_congr rfl (fun d _ ↦ hall d)).trans (by simp)
      omega
    · rintro ⟨hlinf, hnot⟩
      push Not at hnot; obtain ⟨d₀, hd₀⟩ := hnot
      have hle0 : coordAbsDiffND x y d₀ = 0 := by
        have := hlinf d₀; change coordAbsDiffND x y d₀ ≤ 1 at this
        change coordAbsDiffND x y d₀ ≠ 1 at hd₀; omega
      refine ⟨hlinf, ?_⟩
      rw [coordL1DistND, ← Finset.add_sum_erase _ _ (Finset.mem_univ d₀), hle0, zero_add]
      calc
        ∑ d ∈ Finset.univ.erase d₀, coordAbsDiffND x y d
          ≤ ∑ _d ∈ Finset.univ.erase d₀, 1 := Finset.sum_le_sum (fun d _ ↦ hlinf d)
        _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ d₀)]
        _ < n := Nat.sub_lt hn zero_lt_one
  have hcard_near : ∀ d : Fin n, (near1D (x d)).card = 1 + (neNear1D (x d)).card := fun d ↦ by
    have hmem : x d ∈ near1D (x d) := by simp [near1D]
    have h := Finset.card_erase_add_one hmem
    change (neNear1D (x d)).card + 1 = (near1D (x d)).card at h; omega
  rw [hkept, Finset.card_sdiff_of_subset hsub]
  simp only [S_all, S_ne, Fintype.piFinset, Finset.card_map, Finset.card_pi, hcard_near]

private lemma card_neNear1D_le_two {m : ℕ} (a : Fin (2 ^ m)) : (neNear1D a).card ≤ 2 := by
  have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hsub : neNear1D a ⊆
      ({⟨a.val - 1, by omega⟩, ⟨min (a.val + 1) (2 ^ m - 1), by omega⟩} :
        Finset (Fin (2 ^ m))) := by
    intro b hb; rw [mem_neNear1D] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hb_lt := b.isLt; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma card_neNear1D_parent_le_child {l : ℕ} (a : Fin (2 ^ (l + 1))) :
    (neNear1D (⟨a.val / 2, Nat.div_lt_of_lt_mul
      (Nat.lt_of_lt_of_eq a.isLt (pow_succ' 2 l))⟩ : Fin (2 ^ l))).card ≤
      (neNear1D a).card := by
  let p : Fin (2 ^ l) :=
    ⟨a.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (pow_succ' 2 l))⟩
  let f : Fin (2 ^ l) → Fin (2 ^ (l + 1)) := fun q ↦
    if q.val < p.val then ⟨a.val - 1, by omega⟩
    else ⟨min (a.val + 1) (2 ^ (l + 1) - 1), by
      have hp1 : 1 ≤ 2 ^ (l + 1) := Nat.one_le_pow (l + 1) 2 (by decide)
      omega⟩
  have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
  have ha_lt := a.isLt; have hp_eq : p.val = a.val / 2 := rfl
  refine Finset.card_le_card_of_injOn f (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
  · change q ∈ neNear1D p at hq
    rw [mem_neNear1D] at hq; have hq_lt := q.isLt
    by_cases hlt : q.val < p.val
    · have ha2 : 2 ≤ a.val := by omega
      simp only [f, hlt, ↓reduceIte, Finset.mem_coe, mem_neNear1D]; omega
    · have ha1 : a.val + 1 < 2 ^ (l + 1) := by omega
      simp only [f, hlt, ↓reduceIte, Finset.mem_coe, mem_neNear1D]; omega
  · change q₁ ∈ neNear1D p at hq₁; change q₂ ∈ neNear1D p at hq₂
    rw [mem_neNear1D] at hq₁ hq₂
    have hq₁_lt := q₁.isLt; have hq₂_lt := q₂.isLt
    have hval := congrArg Fin.val heq
    by_cases h1 : q₁.val < p.val <;> by_cases h2 : q₂.val < p.val <;>
      simp only [f, h1, h2, ↓reduceIte, Fin.val_mk] at hval <;> ext <;> omega

private lemma prod_one_add_sub_prod_mono {ι : Type*} (s : Finset ι) {r r' : ι → ℕ}
    (hle : ∀ d ∈ s, r d ≤ r' d) :
    (∏ d ∈ s, (1 + r d)) - (∏ d ∈ s, r d) ≤ (∏ d ∈ s, (1 + r' d)) - (∏ d ∈ s, r' d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert d₀ s hd₀ ih =>
    have hle_s : ∀ d ∈ s, r d ≤ r' d := fun d hd ↦ hle d (Finset.mem_insert_of_mem hd)
    have hQP : ∏ d ∈ s, r d ≤ ∏ d ∈ s, (1 + r d) :=
      Finset.prod_le_prod (fun d _ ↦ Nat.le_add_left _ 1)
    have hQP' : ∏ d ∈ s, r' d ≤ ∏ d ∈ s, (1 + r' d) :=
      Finset.prod_le_prod (fun d _ ↦ Nat.le_add_left _ 1)
    have hPP' : ∏ d ∈ s, (1 + r d) ≤ ∏ d ∈ s, (1 + r' d) :=
      Finset.prod_le_prod (fun d hd ↦ Nat.add_le_add_left (hle_s d hd) 1)
    rw [Finset.prod_insert hd₀, Finset.prod_insert hd₀,
      Finset.prod_insert hd₀, Finset.prod_insert hd₀, add_mul, one_mul, add_mul, one_mul,
      Nat.add_sub_assoc (Nat.mul_le_mul_left _ hQP), ← Nat.mul_sub_left_distrib,
      Nat.add_sub_assoc (Nat.mul_le_mul_left _ hQP'), ← Nat.mul_sub_left_distrib]
    exact Nat.add_le_add hPP'
      (Nat.mul_le_mul (hle d₀ (Finset.mem_insert_self d₀ s)) (ih hle_s))

/-- Size bound for `interactionListND` in $n$ dimensions (`1 ≤ n`):
`(interactionListND i).card ≤ (3 ^ n - 2 ^ n) * (2 ^ n - 1)`.
For `n = 3`, `(3 ^ 3 - 2 ^ 3) * (2 ^ 3 - 1) = 19 * 7 = 133`. -/
theorem card_interactionListND_le {n l : ℕ} (hn : 1 ≤ n) (i : TreeCoord n (l + 1)) :
    (interactionListND i).card ≤ (3 ^ n - 2 ^ n) * (2 ^ n - 1) := by
  let P := parentCoordND i
  let K_i := keptNeighborsND i
  let K_P := keptNeighborsND P
  let C_P := K_P.biUnion childCoordsND
  have hK_sub : K_i ⊆ C_P := fun j hj ↦ by
    rw [mem_keptNeighborsND] at hj
    simp only [C_P, Finset.mem_biUnion, mem_childCoordsND]
    exact ⟨parentCoordND j, mem_keptNeighborsND.mpr (keepND_parent hj), rfl⟩
  have hI_eq : interactionListND i = C_P \ K_i := by
    ext j
    simp only [interactionListND, C_P, K_i, K_P, P, Finset.mem_filter, Finset.mem_sdiff,
      mem_keptNeighborsND, not_keepND_iff_adm hn]
  have hC_P_card : C_P.card = K_P.card * 2 ^ n := by
    have hdisj : Set.PairwiseDisjoint (K_P : Set (TreeCoord n l)) childCoordsND := by
      intro Q₁ _ Q₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro j hj1 hj2; rw [mem_childCoordsND] at hj1 hj2; exact hne (hj1.symm.trans hj2)
    rw [Finset.card_biUnion hdisj]; simp
  have hKP_le_Ki : K_P.card ≤ K_i.card := by
    rw [card_keptNeighborsND hn P, card_keptNeighborsND hn i]
    exact prod_one_add_sub_prod_mono Finset.univ (fun d _ ↦ card_neNear1D_parent_le_child (i d))
  have hKP_le_32 : K_P.card ≤ 3 ^ n - 2 ^ n := by
    rw [card_keptNeighborsND hn P]
    simpa [Finset.prod_const, Finset.card_fin] using prod_one_add_sub_prod_mono
      (Finset.univ : Finset (Fin n)) (r := fun d ↦ (neNear1D (P d)).card) (r' := fun _ ↦ 2)
      (fun d _ ↦ card_neNear1D_le_two (P d))
  calc
    (interactionListND i).card = K_P.card * 2 ^ n - K_i.card := by
      rw [hI_eq, Finset.card_sdiff_of_subset hK_sub, hC_P_card]
    _ ≤ K_P.card * 2 ^ n - K_P.card := Nat.sub_le_sub_left hKP_le_Ki _
    _ = K_P.card * (2 ^ n - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    _ ≤ (3 ^ n - 2 ^ n) * (2 ^ n - 1) := Nat.mul_le_mul_right _ hKP_le_32

private lemma mem_subcubeND_inter_coord_eq_of_diff_one {n : ℕ} (B : CubeND n) {l : ℕ}
    {i j : TreeCoord n l} {d : Fin n} (hd : coordAbsDiffND i j d = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hxi : x ∈ (B.subcube l i).toSet)
    (hxj : x ∈ (B.subcube l j).toSet) :
    x d = B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l) := by
  have h1 := hxi d; have h2 := hxj d
  simp only [CubeND.subcube_origin_apply, CubeND.subcube_side] at h1 h2
  simp only [coordAbsDiffND_def] at hd
  rcases lt_trichotomy (i d).val (j d).val with hij | heq | hji
  · rw [max_eq_right (by exact_mod_cast hij.le)]
    have hsucc : ((i d : ℕ) : ℝ) + 1 = ((j d : ℕ) : ℝ) := by
      exact_mod_cast (show (i d).val + 1 = (j d).val by omega)
    rw [← hsucc, add_mul, one_mul] at h2 ⊢; linarith [h1.2, h2.1]
  · omega
  · rw [max_eq_left (by exact_mod_cast hji.le)]
    have hsucc : ((j d : ℕ) : ℝ) + 1 = ((i d : ℕ) : ℝ) := by
      exact_mod_cast (show (j d).val + 1 = (i d).val by omega)
    rw [← hsucc, add_mul, one_mul] at h1 ⊢; linarith [h1.1, h2.2]

private lemma coord_mem_subcubeND_of_eq_max_diff_one {n : ℕ} (B : CubeND n) {l : ℕ}
    {i j : TreeCoord n l} {d : Fin n} (hd : coordAbsDiffND i j d = 1)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x d = B.origin d + (max (i d).val (j d).val : ℝ) * (B.side / 2 ^ l)) :
    (B.subcube l i).origin d ≤ x d ∧ x d ≤ (B.subcube l i).origin d + (B.subcube l i).side ∧
    (B.subcube l j).origin d ≤ x d ∧ x d ≤ (B.subcube l j).origin d + (B.subcube l j).side := by
  have hs : 0 ≤ B.side / 2 ^ l := (div_pos B.side_pos (pow_pos zero_lt_two l)).le
  simp only [CubeND.subcube_origin_apply, CubeND.subcube_side]
  simp only [coordAbsDiffND_def] at hd
  have hi1 : ((i d).val : ℝ) ≤ (max (i d).val (j d).val : ℝ) := by
    exact_mod_cast le_max_left (i d).val (j d).val
  have hi2 : (max (i d).val (j d).val : ℝ) ≤ ((i d).val : ℝ) + 1 := by
    exact_mod_cast (show max (i d).val (j d).val ≤ (i d).val + 1 by omega)
  have hj1 : ((j d).val : ℝ) ≤ (max (i d).val (j d).val : ℝ) := by
    exact_mod_cast le_max_right (i d).val (j d).val
  have hj2 : (max (i d).val (j d).val : ℝ) ≤ ((j d).val : ℝ) + 1 := by
    exact_mod_cast (show max (i d).val (j d).val ≤ (j d).val + 1 by omega)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Exact Euclidean diameter of the intersection of two intersecting level-`l` subcubes in
$\mathbb{R}^n$: if `coordLinfDistND i j ≤ 1` and `m` is the number of coordinates where `i d = j d`,
then `Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = (B.side / 2 ^ l) * √m`,
with `0 ≤ m ≤ n` and `m = n ↔ i = j`. -/
theorem CubeND.subcube_inter_diam_eq {n : ℕ} (B : CubeND n) {l : ℕ}
    (i j : TreeCoord n l) (h : coordLinfDistND i j ≤ 1) :
    let m : ℕ := (Finset.univ.filter fun d : Fin n ↦ i d = j d).card
    Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) =
        (B.side / 2 ^ l) * Real.sqrt m ∧
      m ≤ n ∧ (m = n ↔ i = j) := by
  dsimp only
  let S : Finset (Fin n) := Finset.univ.filter fun d : Fin n ↦ i d = j d
  let m : ℕ := S.card
  let s : ℝ := B.side / 2 ^ l
  have hs : 0 < s := div_pos B.side_pos (pow_pos zero_lt_two l)
  have hsi : (B.subcube l i).side = s := CubeND.subcube_side B l i
  have hdiff1 : ∀ d : Fin n, i d ≠ j d → coordAbsDiffND i j d = 1 := fun d hd ↦ by
    have h1 := (coordLinfDistND_le_iff i j 1).mp h d
    have h0 : coordAbsDiffND i j d ≠ 0 := by rwa [ne_eq, coordAbsDiffND_eq_zero_iff]
    omega
  have hdiam : Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) = s * Real.sqrt m := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hs.le (Real.sqrt_nonneg m))
      rintro x ⟨hxi, hxj⟩ y ⟨hyi, hyj⟩
      rw [EuclideanSpace.dist_eq]
      have hterm : ∀ d : Fin n, dist (x d) (y d) ^ 2 ≤ if d ∈ S then s ^ 2 else 0 := fun d ↦ by
        by_cases hd : d ∈ S
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hd hn), Real.dist_eq, sq_abs]
          exact sq_le_sq' (by linarith [(hxi d).1, (hyi d).2, hsi])
            (by linarith [(hxi d).2, (hyi d).1, hsi])
        · rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hd)]
          have hd1 := hdiff1 d (fun heq ↦ hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, heq⟩))
          rw [mem_subcubeND_inter_coord_eq_of_diff_one B hd1 hxi hxj,
            mem_subcubeND_inter_coord_eq_of_diff_one B hd1 hyi hyj, dist_self]; norm_num
      have hsum : ∑ d : Fin n, dist (x d) (y d) ^ 2 ≤ (m : ℝ) * s ^ 2 := by
        calc
          ∑ d : Fin n, dist (x d) (y d) ^ 2
            ≤ ∑ d : Fin n, if d ∈ S then s ^ 2 else 0 := Finset.sum_le_sum (fun d _ ↦ hterm d)
          _ = (m : ℝ) * s ^ 2 := by simp [Finset.sum_ite_mem, m]
      calc
        Real.sqrt (∑ d : Fin n, dist (x d) (y d) ^ 2) ≤ Real.sqrt ((m : ℝ) * s ^ 2) :=
          Real.sqrt_le_sqrt hsum
        _ = s * Real.sqrt m := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hs.le, mul_comm]
    · let c : Fin n → ℝ := fun d ↦ B.origin d + (max (i d).val (j d).val : ℝ) * s
      let p₁ : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun d ↦ if i d = j d then B.origin d + (i d : ℝ) * s else c d)
      let p₂ : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun d ↦ if i d = j d then B.origin d + ((i d : ℝ) + 1) * s else c d)
      have hp₁ : p₁ ∈ (B.subcube l i).toSet ∩ (B.subcube l j).toSet := by
        refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
        · by_cases hd : i d = j d
          · simp [p₁, hd, s, hs.le]
          · have hb := coord_mem_subcubeND_of_eq_max_diff_one B (hdiff1 d hd)
              (by simp [p₁, hd] : p₁ d = c d)
            exact ⟨hb.1, hb.2.1⟩
        · by_cases hd : i d = j d
          · simp [p₁, hd, s, hs.le]
          · have hb := coord_mem_subcubeND_of_eq_max_diff_one B (hdiff1 d hd)
              (by simp [p₁, hd] : p₁ d = c d)
            exact ⟨hb.2.2.1, hb.2.2.2⟩
      have hp₂ : p₂ ∈ (B.subcube l i).toSet ∩ (B.subcube l j).toSet := by
        refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
        · by_cases hd : i d = j d
          · simp only [p₂, hd, ↓reduceIte, CubeND.subcube_origin_apply, CubeND.subcube_side]
            refine ⟨by nlinarith, by nlinarith⟩
          · have hb := coord_mem_subcubeND_of_eq_max_diff_one B (hdiff1 d hd)
              (by simp [p₂, hd] : p₂ d = c d)
            exact ⟨hb.1, hb.2.1⟩
        · by_cases hd : i d = j d
          · simp only [p₂, hd, ↓reduceIte, CubeND.subcube_origin_apply, CubeND.subcube_side]
            rw [← hd]; refine ⟨by nlinarith, by nlinarith⟩
          · have hb := coord_mem_subcubeND_of_eq_max_diff_one B (hdiff1 d hd)
              (by simp [p₂, hd] : p₂ d = c d)
            exact ⟨hb.2.2.1, hb.2.2.2⟩
      have hdist : dist p₁ p₂ = s * Real.sqrt m := by
        rw [EuclideanSpace.dist_eq]
        have hterm : ∀ d : Fin n, dist (p₁ d) (p₂ d) ^ 2 = if d ∈ S then s ^ 2 else 0 := fun d ↦ by
          by_cases hd : i d = j d
          · have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
            have hp1d : p₁ d = B.origin d + (i d : ℝ) * s := by simp [p₁, hd]
            have hp2d : p₂ d = B.origin d + ((i d : ℝ) + 1) * s := by simp [p₂, hd]
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hdS hn), hp1d, hp2d, Real.dist_eq,
              show B.origin d + (i d : ℝ) * s - (B.origin d + ((i d : ℝ) + 1) * s) = -s by ring,
              abs_neg, abs_of_pos hs]
          · have hdS : d ∉ S := fun hm ↦ hd (Finset.mem_filter.mp hm).2
            rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hdS)]
            simp [p₁, p₂, hd]
        have hsum : ∑ d : Fin n, dist (p₁ d) (p₂ d) ^ 2 = (m : ℝ) * s ^ 2 := by
          calc
            ∑ d : Fin n, dist (p₁ d) (p₂ d) ^ 2
              = ∑ d : Fin n, if d ∈ S then s ^ 2 else 0 := Finset.sum_congr rfl (fun d _ ↦ hterm d)
            _ = (m : ℝ) * s ^ 2 := by simp [Finset.sum_ite_mem, m]
        rw [hsum, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hs.le, mul_comm]
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem
        ((B.subcube l i).isBounded_toSet.subset (fun _ hx ↦ hx.1)) hp₁ hp₂
  have hm_le : m ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  have hm_eq : m = n ↔ i = j := by
    have hcard : S.card = (Finset.univ : Finset (Fin n)).card ↔ S = Finset.univ :=
      ⟨fun hceq ↦ Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hceq.ge,
       fun heq ↦ by rw [heq]⟩
    have hfin : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    rw [show (m = n) ↔ (S.card = (Finset.univ : Finset (Fin n)).card) by rw [hfin],
      hcard, Finset.eq_univ_iff_forall]
    simp [S, funext_iff]
  exact ⟨hdiam, hm_le, hm_eq⟩

/-- Dimension-indexing analysis for intersecting 3D subcubes: for distinct intersecting 3D
subcubes `i ≠ j` (`coordLinfDistND i j ≤ 1`), the intersection dimension
`m := (Finset.univ.filter fun d : Fin 3 ↦ i d = j d).card` satisfies `m ∈ {0, 1, 2}`
(vertex = `0`-cube of diameter `0`, edge = `1`-cube of diameter `B.side / 2 ^ l`, face =
`2`-cube of diameter `(B.side / 2 ^ l) * √2`, while `m = 3` characterizes self `i = j`),
refuting the shifted `"1-cube (vertex), 2-cube (edge), 3-cube (face), ..., (n-1)-cube"` and
`"1 ≤ n' ≤ n - 1"` indexing at `n = 3`. -/
theorem section7_dimension_indexing_erratum (B : CubeND 3) :
    (∀ (l : ℕ) (i j : TreeCoord 3 l), coordLinfDistND i j ≤ 1 → i ≠ j →
      let m : ℕ := (Finset.univ.filter fun d : Fin 3 ↦ i d = j d).card
      m ∈ ({0, 1, 2} : Finset ℕ) ∧
        (m = 0 ↔ coordL1DistND i j = 3) ∧
        (m = 1 ↔ coordL1DistND i j = 2) ∧
        (m = 2 ↔ coordL1DistND i j = 1) ∧
        Metric.diam ((B.subcube l i).toSet ∩ (B.subcube l j).toSet) =
          (B.side / 2 ^ l) * Real.sqrt m) ∧
    (∃ (i j_v j_e j_f : TreeCoord 3 1),
      i ≠ j_v ∧ i ≠ j_e ∧ i ≠ j_f ∧
      coordLinfDistND i j_v ≤ 1 ∧ coordLinfDistND i j_e ≤ 1 ∧ coordLinfDistND i j_f ≤ 1 ∧
      Metric.diam ((B.subcube 1 i).toSet ∩ (B.subcube 1 j_v).toSet) = 0 ∧
      Metric.diam ((B.subcube 1 i).toSet ∩ (B.subcube 1 j_e).toSet) = B.side / 2 ∧
      Metric.diam ((B.subcube 1 i).toSet ∩ (B.subcube 1 j_f).toSet) =
        (B.side / 2) * Real.sqrt 2) := by
  constructor
  · intro l i j hlinf hne
    dsimp only
    obtain ⟨hdiam, hm_le, hm_eq⟩ := B.subcube_inter_diam_eq i j hlinf
    have hm_ne3 : (Finset.univ.filter fun d : Fin 3 ↦ i d = j d).card ≠ 3 :=
      fun h3 ↦ hne (hm_eq.mp h3)
    have hdiff_iff : ∀ d : Fin 3, coordAbsDiffND i j d = if i d = j d then 0 else 1 := fun d ↦ by
      have hle := (coordLinfDistND_le_iff i j 1).mp hlinf d
      by_cases hd : i d = j d
      · simp [hd, (coordAbsDiffND_eq_zero_iff i j d).mpr hd]
      · simp only [hd, ↓reduceIte]
        have h0 : coordAbsDiffND i j d ≠ 0 := by rwa [ne_eq, coordAbsDiffND_eq_zero_iff]
        omega
    have hl1_eq : coordL1DistND i j =
        3 - (Finset.univ.filter fun d : Fin 3 ↦ i d = j d).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3))) (p := fun d : Fin 3 ↦ i d = j d)
      rw [Finset.card_fin] at hpart
      have hsum := Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) ↦ hdiff_iff d)
      change coordL1DistND i j = ∑ d : Fin 3, (if i d = j d then 0 else 1) at hsum
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        smul_eq_mul, mul_one]
      omega
    refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hdiam⟩
  · let i : TreeCoord 3 1 := fun _ ↦ 0
    let j_v : TreeCoord 3 1 := fun _ ↦ 1
    let j_e : TreeCoord 3 1 := fun d ↦ if d = 0 then 0 else 1
    let j_f : TreeCoord 3 1 := fun d ↦ if d = 0 then 1 else 0
    have hv_ne : i ≠ j_v := fun h ↦ by simpa [i, j_v] using congr_fun h 0
    have he_ne : i ≠ j_e := fun h ↦ by simpa [i, j_e] using congr_fun h 1
    have hf_ne : i ≠ j_f := fun h ↦ by simpa [i, j_f] using congr_fun h 0
    have hv_linf : coordLinfDistND i j_v ≤ 1 := (coordLinfDistND_le_iff _ _ 1).mpr fun d ↦ by
      simp [i, j_v, coordAbsDiffND_def]
    have he_linf : coordLinfDistND i j_e ≤ 1 := (coordLinfDistND_le_iff _ _ 1).mpr fun d ↦ by
      fin_cases d <;> simp [i, j_e, coordAbsDiffND_def]
    have hf_linf : coordLinfDistND i j_f ≤ 1 := (coordLinfDistND_le_iff _ _ 1).mpr fun d ↦ by
      fin_cases d <;> simp [i, j_f, coordAbsDiffND_def]
    have hdv := (B.subcube_inter_diam_eq i j_v hv_linf).1
    have hde := (B.subcube_inter_diam_eq i j_e he_linf).1
    have hdf := (B.subcube_inter_diam_eq i j_f hf_linf).1
    have hmv : (Finset.univ.filter fun d : Fin 3 ↦ i d = j_v d) = ∅ := by
      ext d; simp [i, j_v]
    have hme : (Finset.univ.filter fun d : Fin 3 ↦ i d = j_e d) = {0} := by
      ext d; fin_cases d <;> simp [i, j_e]
    have hmf : (Finset.univ.filter fun d : Fin 3 ↦ i d = j_f d) = {1, 2} := by
      ext d; fin_cases d <;> simp [i, j_f]
    rw [hmv, Finset.card_empty] at hdv
    rw [hme, Finset.card_singleton] at hde
    rw [hmf, Finset.card_pair (by decide)] at hdf
    norm_num at hdv hde hdf
    exact ⟨i, j_v, j_e, j_f, hv_ne, he_ne, hf_ne, hv_linf, he_linf, hf_linf, hdv, hde, hdf⟩

end HODLRnD

end Papers.arxiv_2307_16303
