module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Qiang Li, Ju Liu,
   "An efficient algorithm for multiuser sum-rate maximization of large-scale active RIS-aided
   MIMO system", arXiv:2312.07941 (v1), https://arxiv.org/abs/2312.07941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_07941/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2312_07941.SystemModel

/-!
# Fact 2 and Appendix A: Semi-Closed-Form Projection onto `C_BR ∩ C_RIS`

This module formalizes the diagonal active-RIS power matrix `Λ`, the Euclidean distance to a
constraint set, Fact 2 (`\label{fact:proj}`, lines 252–262), and its complete Karush–Kuhn–Tucker
(KKT) derivation in Appendix A ("Proof of Fact 2", Equations (12)–(15), lines 390–428) of
Qian Zhang, Mingjie Shao, Qiang Li, and Ju Liu, *"An efficient algorithm for multiuser sum-rate
maximization of large-scale active RIS-aided MIMO system"* (`arXiv:2312.07941v1`).

## Main declarations

* `Papers.arxiv_2312_07941.risLambdaMatrix`, `Papers.arxiv_2312_07941.risLambdaDiag`:
  The diagonal matrix `Λ = ∑_{k=1}^K Diag(G w_k) Diag(G w_k)^H + σ_v² I_N` (line 213) and its
  diagonal entries `λ_i = ∑_{k=1}^K |(G w_k)_i|² + σ_v²`, together with the equivalence
  `mem_brConstraintSet_iff_quadForm_risLambdaMatrix` of `C_BR` with `ϕ^H Λ ϕ ≤ P_A` (Equation (6)).
* `Papers.arxiv_2312_07941.setDist`, `Papers.arxiv_2312_07941.setDist_eq_infDist`,
  `Papers.arxiv_2312_07941.setDist_le_of_mem`: Euclidean distance
  `dist(x, X) = inf_{y ∈ X} ‖x - y‖₂` (line 228), its identity with `Metric.infDist` on
  `EuclideanSpace ℂ (Fin d)`, and the distance majorization bound `dist(x, X) ≤ ‖x - y‖₂` for
  `y ∈ X` (lines 235, 288–289).
* `Papers.arxiv_2312_07941.phaseUnit`, `Papers.arxiv_2312_07941.phaseUnit_eq_exp_I_arg`:
  Unit complex phase factor `e^{j ∠ ϕ_i}` and its identity with `Complex.exp (I * arg z)`.
* `Papers.arxiv_2312_07941.projLagrangian`,
  `Papers.arxiv_2312_07941.isMinOn_projLagrangian_iff`,
  `Papers.arxiv_2312_07941.kkt_stationarity_iff`,
  `Papers.arxiv_2312_07941.kkt_complementary_slackness_eq`: Appendix A Lagrangian `L_{γ, β}(y)`
  (Equation (13)), its global-optimality equivalence with KKT stationarity (Equation (14)), and
  the complementary-slackness amplitude formula (Equation (15)).
* `Papers.arxiv_2312_07941.projRisBrWithGamma`,
  `Papers.arxiv_2312_07941.exists_projGamma_of_gt`,
  `Papers.arxiv_2312_07941.existsUnique_projGamma_of_gt`,
  `Papers.arxiv_2312_07941.projRisBr`,
  `Papers.arxiv_2312_07941.projRisBr_star`: Semi-closed-form projection
  `\hat{ϕ} = Π_{C_BR ∩ C_RIS}(ϕ)` of Fact 2 with unique multiplier `γ > 0`.
* `Papers.arxiv_2312_07941.fact_proj_mem`,
  `Papers.arxiv_2312_07941.fact_proj_l2NormSq_sub_le`,
  `Papers.arxiv_2312_07941.fact_proj_isMinOn`,
  `Papers.arxiv_2312_07941.fact_proj_unique`,
  `Papers.arxiv_2312_07941.setDist_risBrSliceSet_eq`,
  `Papers.arxiv_2312_07941.fact_proj_isMinOn_inter`: Complete proof of Fact 2 establishing
  feasibility, global metric projection optimality, strict uniqueness, and distance attainment.
-/

@[expose] public section

namespace Papers.arxiv_2312_07941

open Matrix Complex
open scoped BigOperators Matrix

/-! ## The diagonal active-RIS power matrix `Λ` (Equation (6), line 213) -/

/-- The `i`-th diagonal entry `λ_i = ∑_{k=1}^K |(G w_k)_i|² + σ_v²` of the active-RIS power
matrix `Λ` (lines 213, 261, 400). -/
noncomputable def risLambdaDiag {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) (i : Fin N) : ℝ :=
  (∑ k : Fin K, ‖(G *ᵥ w k) i‖ ^ 2) + σv ^ 2

theorem risLambdaDiag_def {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) (i : Fin N) :
    risLambdaDiag G σv w i = (∑ k : Fin K, ‖(G *ᵥ w k) i‖ ^ 2) + σv ^ 2 := rfl

@[simp]
theorem risLambdaDiag_nonneg {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) (i : Fin N) :
    0 ≤ risLambdaDiag G σv w i := by
  unfold risLambdaDiag
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem risLambdaDiag_pos {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) (i : Fin N) (hσv : σv ≠ 0) :
    0 < risLambdaDiag G σv w i := by
  unfold risLambdaDiag
  have h1 : 0 ≤ ∑ k : Fin K, ‖(G *ᵥ w k) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 < σv ^ 2 := sq_pos_of_ne_zero hσv
  linarith

/-- The active-RIS reflected power matrix
`Λ = ∑_{k=1}^K Diag(G w_k) Diag(G w_k)^H + σ_v² I_N` (Section 3.2, line 213). -/
noncomputable def risLambdaMatrix {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ k : Fin K, Matrix.diagonal (G *ᵥ w k) * (Matrix.diagonal (G *ᵥ w k))ᴴ) +
    ((σv ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

theorem risLambdaMatrix_def {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) :
    risLambdaMatrix G σv w =
      (∑ k : Fin K, Matrix.diagonal (G *ᵥ w k) * (Matrix.diagonal (G *ᵥ w k))ᴴ) +
        ((σv ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

/-- `Λ` is the diagonal matrix with diagonal entries `λ_i = risLambdaDiag G σv w i`
(Appendix A, line 400). -/
theorem risLambdaMatrix_eq_diagonal {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) :
    risLambdaMatrix G σv w =
      Matrix.diagonal (fun i : Fin N => (risLambdaDiag G σv w i : ℂ)) := by
  ext i j
  rw [risLambdaMatrix_def]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, risLambdaDiag_def,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]

/-- The quadratic form `ϕ^H Λ ϕ` equals `∑_{i=1}^N λ_i ‖ϕ_i‖²`. -/
@[simp, grind =]
theorem quadForm_risLambdaMatrix_re {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) :
    (star ϕ ⬝ᵥ (risLambdaMatrix G σv w *ᵥ ϕ)).re =
      ∑ i : Fin N, risLambdaDiag G σv w i * ‖ϕ i‖ ^ 2 := by
  rw [risLambdaMatrix_eq_diagonal, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, ← mul_assoc, mul_comm (star (ϕ i)),
    mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Algebraic identity equating the active-RIS reflected power
`∑_{k=1}^K ‖Φ G w_k‖₂² + ‖ϕ‖₂² σ_v²` with the quadratic form `ϕ^H Λ ϕ` (Equation (6)). -/
theorem brConstraint_lhs_eq_quadForm_risLambdaMatrix {M N K : ℕ}
    (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) :
    (∑ k : Fin K, l2NormSq (Matrix.diagonal ϕ *ᵥ (G *ᵥ w k))) + l2NormSq ϕ * σv ^ 2 =
      (star ϕ ⬝ᵥ (risLambdaMatrix G σv w *ᵥ ϕ)).re := by
  rw [quadForm_risLambdaMatrix_re]
  simp only [l2NormSq_eq_sum, Matrix.mulVec_diagonal, norm_mul, mul_pow,
    risLambdaDiag_def, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring

/-- Equivalence of the active-RIS power budget `C_BR` (Equation (2d)) with `ϕ^H Λ ϕ ≤ P_A`
(Equation (6), line 207). -/
theorem mem_brConstraintSet_iff_quadForm_risLambdaMatrix {M N K : ℕ}
    {G : Matrix (Fin N) (Fin M) ℂ} {σv PA : ℝ} {w : Fin K → Fin M → ℂ} {ϕ : Fin N → ℂ} :
    (w, ϕ) ∈ brConstraintSet G σv PA ↔
      (star ϕ ⬝ᵥ (risLambdaMatrix G σv w *ᵥ ϕ)).re ≤ PA := by
  rw [mem_brConstraintSet_iff, brConstraint_lhs_eq_quadForm_risLambdaMatrix]

/-- For a fixed precoder `w`, the slice of `C_BR ∩ C_RIS` in `ϕ ∈ ℂ^N` is characterized by
`|y_i| ≤ η_i` for all `i` and `∑_{i=1}^N λ_i |y_i|² ≤ P_A` (Appendix A, Equation (12)). -/
def risBrSliceSet {N : ℕ} (lam η : Fin N → ℝ) (PA : ℝ) : Set (Fin N → ℂ) :=
  {y | (∀ i : Fin N, ‖y i‖ ≤ η i) ∧ ∑ i : Fin N, lam i * ‖y i‖ ^ 2 ≤ PA}

@[simp, grind =]
theorem mem_risBrSliceSet_iff {N : ℕ} {lam η : Fin N → ℝ} {PA : ℝ} {y : Fin N → ℂ} :
    y ∈ risBrSliceSet lam η PA ↔
      (∀ i : Fin N, ‖y i‖ ≤ η i) ∧ ∑ i : Fin N, lam i * ‖y i‖ ^ 2 ≤ PA := Iff.rfl

theorem mem_risConstraintSet_and_brConstraintSet_iff {M N K : ℕ}
    {G : Matrix (Fin N) (Fin M) ℂ} {σv PA : ℝ} {η : Fin N → ℝ}
    {w : Fin K → Fin M → ℂ} {y : Fin N → ℂ} :
    (y ∈ risConstraintSet η ∧ (w, y) ∈ brConstraintSet G σv PA) ↔
      y ∈ risBrSliceSet (risLambdaDiag G σv w) η PA := by
  rw [mem_risConstraintSet_iff, mem_brConstraintSet_iff_quadForm_risLambdaMatrix,
    quadForm_risLambdaMatrix_re, mem_risBrSliceSet_iff]

/-! ## Euclidean distance to a constraint set and distance majorization (lines 228–236) -/

/-- The Euclidean distance `dist(x, X) = inf_{y ∈ X} ‖x - y‖₂` from a vector `x ∈ ℂ^d` to a set
`X ⊆ ℂ^d` (Section 3.2, line 228). -/
noncomputable def setDist {d : ℕ} (x : Fin d → ℂ) (X : Set (Fin d → ℂ)) : ℝ :=
  sInf ((fun y => l2Norm (x - y)) '' X)

theorem setDist_def {d : ℕ} (x : Fin d → ℂ) (X : Set (Fin d → ℂ)) :
    setDist x X = sInf ((fun y => l2Norm (x - y)) '' X) := rfl

theorem bddBelow_image_l2Norm_sub {d : ℕ} (x : Fin d → ℂ) (X : Set (Fin d → ℂ)) :
    BddBelow ((fun y => l2Norm (x - y)) '' X) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact l2Norm_nonneg (x - y)

@[simp]
theorem setDist_nonneg {d : ℕ} (x : Fin d → ℂ) (X : Set (Fin d → ℂ)) :
    0 ≤ setDist x X := by
  rw [setDist_def]
  exact Real.sInf_nonneg (by rintro _ ⟨y, _, rfl⟩; exact l2Norm_nonneg (x - y))

/-- Distance majorization inequality: for any point `y ∈ X`,
`dist(x, X) ≤ ‖x - y‖₂` and `dist(x, X)² ≤ ‖x - y‖₂²` (lines 235, 288–289). -/
theorem setDist_le_of_mem {d : ℕ} (x : Fin d → ℂ) {X : Set (Fin d → ℂ)}
    {y : Fin d → ℂ} (hy : y ∈ X) :
    setDist x X ≤ l2Norm (x - y) :=
  csInf_le (bddBelow_image_l2Norm_sub x X) ⟨y, hy, rfl⟩

theorem setDist_sq_le_l2NormSq_sub_of_mem {d : ℕ} (x : Fin d → ℂ) {X : Set (Fin d → ℂ)}
    {y : Fin d → ℂ} (hy : y ∈ X) :
    (setDist x X) ^ 2 ≤ l2NormSq (x - y) := by
  rw [← l2Norm_sq]
  exact sq_le_sq₀ (setDist_nonneg x X) (l2Norm_nonneg (x - y)) |>.mpr
    (setDist_le_of_mem x hy)

/-- `setDist x X` coincides with Mathlib's canonical `Metric.infDist` on
`EuclideanSpace ℂ (Fin d)`. -/
theorem setDist_eq_infDist {d : ℕ} (x : Fin d → ℂ) (X : Set (Fin d → ℂ)) :
    setDist x X =
      Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
        ((fun y : Fin d → ℂ => (WithLp.toLp 2 y : EuclideanSpace ℂ (Fin d))) '' X) := by
  have hdist : ∀ y : Fin d → ℂ,
      dist (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
        (WithLp.toLp 2 y : EuclideanSpace ℂ (Fin d)) = l2Norm (x - y) := fun y => by
    rw [dist_eq_norm, ← WithLp.toLp_sub, l2Norm_def]
  by_cases hX : X.Nonempty
  · apply le_antisymm
    · rw [Metric.le_infDist (hX.image _)]
      rintro _ ⟨y0, hy0, rfl⟩
      rw [hdist y0]
      exact setDist_le_of_mem x hy0
    · rw [setDist_def]
      refine le_csInf (hX.image _) ?_
      rintro _ ⟨y0, hy0, rfl⟩
      dsimp only
      rw [← hdist y0]
      exact Metric.infDist_le_dist_of_mem ⟨y0, hy0, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hX]
    simp [setDist_def]

/-! ## Polar phase factor `e^{j ∠ ϕ_i}` -/

/-- The unit complex phase factor `e^{j ∠ z}` of a complex number `z ∈ ℂ`:
equal to `z / |z|` when `z ≠ 0` and `1` when `z = 0`. -/
noncomputable def phaseUnit (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem phaseUnit_def (z : ℂ) :
    phaseUnit z = if z = 0 then 1 else z / (‖z‖ : ℂ) := rfl

@[simp, grind =]
theorem norm_phaseUnit (z : ℂ) : ‖phaseUnit z‖ = 1 := by
  unfold phaseUnit
  split_ifs with hz
  · simp
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hnorm]

@[simp, grind =]
theorem ofReal_norm_mul_phaseUnit (z : ℂ) : (‖z‖ : ℂ) * phaseUnit z = z := by
  unfold phaseUnit
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact mul_div_cancel₀ z hnorm

/-- `phaseUnit z` coincides with the exponential phase `e^{i arg(z)}` for every `z ∈ ℂ`
(Fact 2, lines 257–258; Appendix A, Equation (15)). -/
theorem phaseUnit_eq_exp_I_arg (z : ℂ) :
    phaseUnit z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  unfold phaseUnit
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_eq_iff hnorm]
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    rw [mul_comm (Complex.I) (Complex.arg z : ℂ), mul_comm _ (‖z‖ : ℂ)]
    exact hpolar.symm

theorem phaseUnit_star (z : ℂ) : phaseUnit (star z) = star (phaseUnit z) := by
  by_cases hz : z = 0
  · simp [phaseUnit, hz]
  · simp [phaseUnit, hz, star_div₀]

theorem norm_ofReal_mul_phaseUnit {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * phaseUnit z‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, norm_phaseUnit, mul_one]

theorem star_phaseUnit_mul_phaseUnit (z : ℂ) :
    star (phaseUnit z) * phaseUnit z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_phaseUnit]
  simp

theorem re_star_mul_phaseUnit_le_norm (y z : ℂ) :
    (star y * phaseUnit z).re ≤ ‖y‖ := by
  calc
    (star y * phaseUnit z).re ≤ ‖star y * phaseUnit z‖ := Complex.re_le_norm _
    _ = ‖y‖ := by rw [norm_mul, norm_star, norm_phaseUnit, mul_one]

/-! ## Appendix A: Lagrangian and KKT Conditions for Fact 2 (Equations (13)–(15)) -/

/-- The Lagrangian function `L_{γ, β}(y)` of the projection problem (12) in Appendix A
(Equation (13), line 403):
`L_{γ, β}(y) = ‖y - ϕ‖₂² + γ ∑_{i=1}^N λ_i |y_i|² + ∑_{i=1}^N β_i |y_i|²`. -/
noncomputable def projLagrangian {N : ℕ} (ϕ : Fin N → ℂ) (lam : Fin N → ℝ)
    (γ : ℝ) (β : Fin N → ℝ) (y : Fin N → ℂ) : ℝ :=
  l2NormSq (y - ϕ) + γ * (∑ i : Fin N, lam i * ‖y i‖ ^ 2) +
    ∑ i : Fin N, β i * ‖y i‖ ^ 2

theorem projLagrangian_def {N : ℕ} (ϕ : Fin N → ℂ) (lam : Fin N → ℝ)
    (γ : ℝ) (β : Fin N → ℝ) (y : Fin N → ℂ) :
    projLagrangian ϕ lam γ β y =
      l2NormSq (y - ϕ) + γ * (∑ i : Fin N, lam i * ‖y i‖ ^ 2) +
        ∑ i : Fin N, β i * ‖y i‖ ^ 2 := rfl

/-- Appendix A KKT stationarity equivalence (lines 409, 415–417, Equation (14)):
`y_i - ϕ_i + γ λ_i y_i + β_i y_i = 0` holds if and only if
`y_i = (1 / (1 + γ λ_i + β_i)) ϕ_i` whenever `1 + γ λ_i + β_i ≠ 0`. -/
theorem kkt_stationarity_iff {ϕ_i y_i : ℂ} {γ lam_i β_i : ℝ}
    (hden : 1 + γ * lam_i + β_i ≠ 0) :
    y_i - ϕ_i + ((γ * lam_i : ℝ) : ℂ) * y_i + (β_i : ℂ) * y_i = 0 ↔
      y_i = (((1 + γ * lam_i + β_i)⁻¹ : ℝ) : ℂ) * ϕ_i := by
  have hdenC : ((1 + γ * lam_i + β_i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hrew : y_i - ϕ_i + ((γ * lam_i : ℝ) : ℂ) * y_i + (β_i : ℂ) * y_i =
      ((1 + γ * lam_i + β_i : ℝ) : ℂ) * y_i - ϕ_i := by
    push_cast
    ring
  rw [hrew, sub_eq_zero, Complex.ofReal_inv]
  constructor
  · intro h
    rw [← h, inv_mul_cancel_left₀ hdenC]
  · rintro rfl
    exact mul_inv_cancel_left₀ hdenC ϕ_i

/-- Exact completion of the square for the Appendix A Lagrangian `projLagrangian` (Equation (13)),
showing that `y` globally minimizes `L_{γ, β}` over `ℂ^N` if and only if `y` satisfies the KKT
stationarity equation `y_i - ϕ_i + γ λ_i y_i + β_i y_i = 0` for all `i` (line 409). -/
theorem isMinOn_projLagrangian_iff {N : ℕ} (ϕ : Fin N → ℂ) (lam : Fin N → ℝ)
    {γ : ℝ} (β : Fin N → ℝ) (hγ : 0 ≤ γ) (hlam : ∀ i, 0 ≤ lam i) (hβ : ∀ i, 0 ≤ β i)
    (y : Fin N → ℂ) :
    IsMinOn (projLagrangian ϕ lam γ β) Set.univ y ↔
      ∀ i : Fin N,
        y i - ϕ i + ((γ * lam i : ℝ) : ℂ) * y i + (β i : ℂ) * y i = 0 := by
  have hden_pos : ∀ i : Fin N, 0 < 1 + γ * lam i + β i := fun i => by
    have := mul_nonneg hγ (hlam i)
    linarith [hβ i]
  let y0 : Fin N → ℂ := fun i => (((1 + γ * lam i + β i)⁻¹ : ℝ) : ℂ) * ϕ i
  have hsq : ∀ z : Fin N → ℂ,
      projLagrangian ϕ lam γ β z - projLagrangian ϕ lam γ β y0 =
        ∑ i : Fin N, (1 + γ * lam i + β i) * ‖z i - y0 i‖ ^ 2 := by
    intro z
    rw [projLagrangian_def, projLagrangian_def, l2NormSq_eq_sum, l2NormSq_eq_sum]
    simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    set a : ℝ := 1 + γ * lam i + β i
    have ha_pos : 0 < a := hden_pos i
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hy0_eq : y0 i = ((a⁻¹ : ℝ) : ℂ) * ϕ i := rfl
    have hy0_norm : ‖y0 i‖ ^ 2 = ‖ϕ i‖ ^ 2 / a ^ 2 := by
      rw [hy0_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha_pos), mul_pow, inv_pow, inv_mul_eq_div]
    have hre_y0_ϕ : (star (y0 i) * ϕ i).re = ‖ϕ i‖ ^ 2 / a := by
      rw [hy0_eq, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
    have hre_z_y0 : (star (z i) * y0 i).re = (star (z i) * ϕ i).re / a := by
      rw [hy0_eq, ← mul_assoc, mul_comm (star (z i)) ((a⁻¹ : ℝ) : ℂ), mul_assoc,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
    have hp1 := norm_sub_sq_complex (z i) (ϕ i)
    have hp2 := norm_sub_sq_complex (y0 i) (ϕ i)
    have hp3 := norm_sub_sq_complex (z i) (y0 i)
    rw [hp1, hp2, hp3, hy0_norm, hre_y0_ϕ, hre_z_y0]
    have ha_def : γ * lam i + β i = a - 1 := by dsimp [a]; ring
    field_simp [ha_ne]
    linear_combination (‖z i‖ ^ 2 - ‖y0 i‖ ^ 2) * a ^ 2 * ha_def
  constructor
  · intro hmin i
    have hle : projLagrangian ϕ lam γ β y ≤ projLagrangian ϕ lam γ β y0 :=
      hmin (Set.mem_univ y0)
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ (1 + γ * lam j + β j) * ‖y j - y0 j‖ ^ 2 :=
      fun j _ => mul_nonneg (hden_pos j).le (sq_nonneg _)
    have hsum_le : ∑ j : Fin N, (1 + γ * lam j + β j) * ‖y j - y0 j‖ ^ 2 ≤ 0 := by
      linarith [hsq y]
    have hsum_eq : ∑ j : Fin N, (1 + γ * lam j + β j) * ‖y j - y0 j‖ ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq i (Finset.mem_univ i)
    have hnorm0 : ‖y i - y0 i‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hi with h1 | h2
      · exfalso; exact (hden_pos i).ne' h1
      · exact h2
    have hy_eq : y i = y0 i := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    exact (kkt_stationarity_iff (hden_pos i).ne').mpr hy_eq
  · intro hstat z _
    have hy_eq : y = y0 := funext fun i => (kkt_stationarity_iff (hden_pos i).ne').mp (hstat i)
    change projLagrangian ϕ lam γ β y ≤ projLagrangian ϕ lam γ β z
    rw [hy_eq]
    have hnonneg : 0 ≤ ∑ i : Fin N, (1 + γ * lam i + β i) * ‖z i - y0 i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hden_pos i).le (sq_nonneg _)
    linarith [hsq z]

/-- Appendix A complementary-slackness derivation of Equation (15) (lines 421–425):
any `y_i` satisfying the KKT stationarity condition (14) `y_i = (1 + γ λ_i + β_i)⁻¹ ϕ_i`
together with primal feasibility `‖y_i‖ ≤ η_i`, dual feasibility `β_i ≥ 0`, and complementary
slackness `β_i (‖y_i‖² - η_i²) = 0` (with `1 + γ λ_i > 0` and `η_i ≥ 0`) is given by
`y_i = min(‖ϕ_i‖ / (1 + γ λ_i), η_i) e^{j ∠ ϕ_i}`. -/
theorem kkt_complementary_slackness_eq {ϕ_i y_i : ℂ} {γ lam_i β_i η_i : ℝ}
    (hpos : 0 < 1 + γ * lam_i) (hβ : 0 ≤ β_i) (hη : 0 ≤ η_i)
    (hstat : y_i = (((1 + γ * lam_i + β_i)⁻¹ : ℝ) : ℂ) * ϕ_i)
    (hfeas : ‖y_i‖ ≤ η_i)
    (hcs : β_i * (‖y_i‖ ^ 2 - η_i ^ 2) = 0) :
    y_i = ((min (‖ϕ_i‖ / (1 + γ * lam_i)) η_i : ℝ) : ℂ) * phaseUnit ϕ_i := by
  have hden_pos : 0 < 1 + γ * lam_i + β_i := by linarith
  have hy_polar : y_i = ((‖ϕ_i‖ / (1 + γ * lam_i + β_i) : ℝ) : ℂ) * phaseUnit ϕ_i := by
    conv_lhs => rw [hstat, ← ofReal_norm_mul_phaseUnit ϕ_i]
    push_cast
    ring
  have hy_norm : ‖y_i‖ = ‖ϕ_i‖ / (1 + γ * lam_i + β_i) := by
    rw [hy_polar, norm_ofReal_mul_phaseUnit (div_nonneg (norm_nonneg _) hden_pos.le)]
  have hle_div : ‖y_i‖ ≤ ‖ϕ_i‖ / (1 + γ * lam_i) := by
    rw [hy_norm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos (by linarith)
  have hmin_eq : ‖ϕ_i‖ / (1 + γ * lam_i + β_i) = min (‖ϕ_i‖ / (1 + γ * lam_i)) η_i := by
    rcases mul_eq_zero.mp hcs with hβ0 | hsq
    · subst hβ0
      rw [add_zero] at hy_norm ⊢
      exact (min_eq_left (hy_norm ▸ hfeas)).symm
    · have hnorm_eq : ‖y_i‖ = η_i :=
        (sq_eq_sq₀ (norm_nonneg y_i) hη).mp (sub_eq_zero.mp hsq)
      rw [← hy_norm, hnorm_eq]
      exact (min_eq_right (hnorm_eq ▸ hle_div)).symm
  rw [hy_polar, hmin_eq]

/-! ## Fact 2: Semi-closed-form projection `\hat{ϕ} = Π_{C_BR ∩ C_RIS}(ϕ)` -/

/-- The parametrized projection candidate with multiplier `γ ≥ 0` (Equation (15), line 424):
`\hat{ϕ}_i(γ) = min(|ϕ_i| / (1 + γ λ_i), η_i) e^{j ∠ ϕ_i}`. -/
noncomputable def projRisBrWithGamma {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (γ : ℝ) : Fin N → ℂ :=
  fun i => ((min (‖ϕ i‖ / (1 + γ * lam i)) (η i) : ℝ) : ℂ) * phaseUnit (ϕ i)

@[simp, grind =]
theorem projRisBrWithGamma_apply {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (γ : ℝ) (i : Fin N) :
    projRisBrWithGamma ϕ lam η γ i =
      ((min (‖ϕ i‖ / (1 + γ * lam i)) (η i) : ℝ) : ℂ) * phaseUnit (ϕ i) := rfl

/-- At `γ = 0`, `projRisBrWithGamma` reduces to the first branch of Fact 2 (line 257):
`\hat{ϕ}_i(0) = min(|ϕ_i|, η_i) e^{j ∠ ϕ_i}`. -/
@[grind =]
theorem projRisBrWithGamma_zero {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (i : Fin N) :
    projRisBrWithGamma ϕ lam η 0 i =
      ((min ‖ϕ i‖ (η i) : ℝ) : ℂ) * phaseUnit (ϕ i) := by
  simp [projRisBrWithGamma]

theorem norm_projRisBrWithGamma {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (γ : ℝ) (i : Fin N) (hpos : 0 < 1 + γ * lam i) (hη : 0 ≤ η i) :
    ‖projRisBrWithGamma ϕ lam η γ i‖ = min (‖ϕ i‖ / (1 + γ * lam i)) (η i) := by
  rw [projRisBrWithGamma_apply]
  exact norm_ofReal_mul_phaseUnit (le_min (div_nonneg (norm_nonneg _) hpos.le) hη) (ϕ i)

/-- The weighted power sum `∑_{i=1}^N λ_i |\hat{ϕ}_i(γ)|²` as a function of `γ`. -/
noncomputable def projPowerSum {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (γ : ℝ) : ℝ :=
  ∑ i : Fin N, lam i * (min (‖ϕ i‖ / (1 + γ * lam i)) (η i)) ^ 2

theorem projPowerSum_def {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (γ : ℝ) :
    projPowerSum ϕ lam η γ =
      ∑ i : Fin N, lam i * (min (‖ϕ i‖ / (1 + γ * lam i)) (η i)) ^ 2 := rfl

@[simp, grind =]
theorem projPowerSum_zero {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) :
    projPowerSum ϕ lam η 0 = ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 := by
  simp [projPowerSum]

theorem sum_mul_norm_projRisBrWithGamma_sq {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (γ : ℝ) (hpos : ∀ i, 0 < 1 + γ * lam i) (hη : ∀ i, 0 ≤ η i) :
    (∑ i : Fin N, lam i * ‖projRisBrWithGamma ϕ lam η γ i‖ ^ 2) =
      projPowerSum ϕ lam η γ := by
  rw [projPowerSum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_projRisBrWithGamma ϕ lam η γ i (hpos i) (hη i)]

/-- Key core variational inequality for `projRisBrWithGamma`:
for any `γ ≥ 0`, `λ_i ≥ 0`, `η_i ≥ 0`, and any feasible vector `y ∈ risBrSliceSet lam η PA`,
if `γ (projPowerSum ϕ lam η γ - PA) = 0`, then
`‖y - ϕ‖₂² - ‖\hat{ϕ}(γ) - ϕ‖₂² ≥ ‖y - \hat{ϕ}(γ)‖₂²`. -/
theorem l2NormSq_sub_projRisBrWithGamma_le {N : ℕ} (ϕ : Fin N → ℂ)
    (lam η : Fin N → ℝ) (PA γ : ℝ)
    (hγ : 0 ≤ γ) (hlam : ∀ i, 0 ≤ lam i) (hη : ∀ i, 0 ≤ η i)
    (hcs_γ : γ * (projPowerSum ϕ lam η γ - PA) = 0)
    {y : Fin N → ℂ} (hy : y ∈ risBrSliceSet lam η PA) :
    l2NormSq (projRisBrWithGamma ϕ lam η γ - ϕ) +
        l2NormSq (y - projRisBrWithGamma ϕ lam η γ) ≤
      l2NormSq (y - ϕ) := by
  set ϕ_hat := projRisBrWithGamma ϕ lam η γ
  have hpos : ∀ i, 0 < 1 + γ * lam i := fun i => by
    have := mul_nonneg hγ (hlam i)
    linarith
  have hdecomp : y - ϕ = (y - ϕ_hat) - (ϕ - ϕ_hat) := by abel
  rw [hdecomp, l2NormSq_sub (y - ϕ_hat) (ϕ - ϕ_hat), l2NormSq_sub_comm ϕ_hat ϕ]
  suffices hinner : 0 ≤ -2 * (star (y - ϕ_hat) ⬝ᵥ (ϕ - ϕ_hat)).re by linarith
  have hpointwise : ∀ i : Fin N,
      γ * lam i * (‖ϕ_hat i‖ ^ 2 - ‖y i‖ ^ 2) ≤
        -2 * (star (y i - ϕ_hat i) * (ϕ i - ϕ_hat i)).re := by
    intro i
    set r_i : ℝ := min (‖ϕ i‖ / (1 + γ * lam i)) (η i)
    set u_i : ℂ := phaseUnit (ϕ i)
    have hϕ_hat_i : ϕ_hat i = (r_i : ℂ) * u_i := rfl
    have hϕ_i : ϕ i = (‖ϕ i‖ : ℂ) * u_i := (ofReal_norm_mul_phaseUnit (ϕ i)).symm
    set c_i : ℝ := ‖ϕ i‖ - (1 + γ * lam i) * r_i
    have hc_nonneg : 0 ≤ c_i := by
      have hr_le : r_i ≤ ‖ϕ i‖ / (1 + γ * lam i) := min_le_left _ _
      have hmul := (le_div_iff₀' (hpos i)).mp hr_le
      linarith
    have hdiff_i : ϕ i - ϕ_hat i =
        ((γ * lam i : ℝ) : ℂ) * ϕ_hat i + (c_i : ℂ) * u_i := by
      rw [hϕ_hat_i]
      conv_lhs => rw [hϕ_i]
      dsimp only [c_i]
      push_cast
      ring
    have hre_split : (star (y i - ϕ_hat i) * (ϕ i - ϕ_hat i)).re =
        (γ * lam i) * (star (y i - ϕ_hat i) * ϕ_hat i).re +
          c_i * (star (y i - ϕ_hat i) * u_i).re := by
      rw [hdiff_i]
      simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre1 : 2 * (star (y i - ϕ_hat i) * ϕ_hat i).re ≤ ‖y i‖ ^ 2 - ‖ϕ_hat i‖ ^ 2 := by
      have hpol2 := norm_sub_sq_complex (y i) (ϕ_hat i)
      have hre_expand : (star (y i - ϕ_hat i) * ϕ_hat i).re =
          (star (y i) * ϕ_hat i).re - ‖ϕ_hat i‖ ^ 2 := by
        rw [star_sub, sub_mul, Complex.sub_re, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hsq_nonneg : 0 ≤ ‖y i - ϕ_hat i‖ ^ 2 := sq_nonneg _
      linarith
    have hre2 : c_i * (star (y i - ϕ_hat i) * u_i).re ≤ 0 := by
      have hre_u : (star (y i - ϕ_hat i) * u_i).re = (star (y i) * u_i).re - r_i := by
        rw [star_sub, sub_mul, Complex.sub_re, hϕ_hat_i, star_mul, Complex.star_def,
          Complex.conj_ofReal, ← Complex.star_def, mul_comm (star u_i) (r_i : ℂ), mul_assoc,
          star_phaseUnit_mul_phaseUnit, mul_one, Complex.ofReal_re]
      rw [hre_u]
      by_cases hle : ‖ϕ i‖ / (1 + γ * lam i) ≤ η i
      · have hr_eq : r_i = ‖ϕ i‖ / (1 + γ * lam i) := min_eq_left hle
        have hc0 : c_i = 0 := by
          dsimp [c_i]
          rw [hr_eq, mul_div_cancel₀ _ (hpos i).ne', sub_self]
        rw [hc0, zero_mul]
      · have hgt : η i < ‖ϕ i‖ / (1 + γ * lam i) := lt_of_not_ge hle
        have hr_eq : r_i = η i := min_eq_right hgt.le
        have hy_le : (star (y i) * u_i).re ≤ r_i := by
          rw [hr_eq]
          exact (re_star_mul_phaseUnit_le_norm (y i) (ϕ i)).trans (hy.1 i)
        exact mul_nonpos_of_nonneg_of_nonpos hc_nonneg (sub_nonpos.mpr hy_le)
    have hγ_lam : 0 ≤ γ * lam i := mul_nonneg hγ (hlam i)
    nlinarith
  have hsum_le : ∑ i : Fin N, γ * lam i * (‖ϕ_hat i‖ ^ 2 - ‖y i‖ ^ 2) ≤
      -2 * (star (y - ϕ_hat) ⬝ᵥ (ϕ - ϕ_hat)).re := by
    calc
      ∑ i : Fin N, γ * lam i * (‖ϕ_hat i‖ ^ 2 - ‖y i‖ ^ 2)
        ≤ ∑ i : Fin N, (-2 * (star (y i - ϕ_hat i) * (ϕ i - ϕ_hat i)).re) :=
          Finset.sum_le_sum fun i _ => hpointwise i
      _ = -2 * (star (y - ϕ_hat) ⬝ᵥ (ϕ - ϕ_hat)).re := by
          rw [dotProduct, Complex.re_sum, Finset.mul_sum]
          rfl
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, γ * lam i * (‖ϕ_hat i‖ ^ 2 - ‖y i‖ ^ 2) := by
    have hrew : (∑ i : Fin N, γ * lam i * (‖ϕ_hat i‖ ^ 2 - ‖y i‖ ^ 2)) =
        γ * (projPowerSum ϕ lam η γ - PA) +
          γ * (PA - ∑ i : Fin N, lam i * ‖y i‖ ^ 2) := by
      rw [← sum_mul_norm_projRisBrWithGamma_sq ϕ lam η γ hpos hη]
      simp only [mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hrew, hcs_γ, zero_add]
    exact mul_nonneg hγ (sub_nonneg.mpr hy.2)
  linarith

/-- Continuity of `projPowerSum ϕ lam η` on `[0, ∞)` when `λ_i ≥ 0`. -/
theorem continuousOn_projPowerSum {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    ContinuousOn (projPowerSum ϕ lam η) (Set.Ici 0) := by
  unfold projPowerSum
  have hterm : ∀ i : Fin N,
      ContinuousOn (fun γ : ℝ => lam i * (min (‖ϕ i‖ / (1 + γ * lam i)) (η i)) ^ 2)
        (Set.Ici 0) := by
    intro i
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.pow ?_ 2
    refine ContinuousOn.inf ?_ continuousOn_const
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
    · intro γ (hγ : 0 ≤ γ)
      have : 0 ≤ γ * lam i := mul_nonneg hγ (hlam i)
      linarith
  classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih

/-- In the active-boundary case `∑_{i=1}^N λ_i min(|ϕ_i|, η_i)² > P_A > 0` with `λ_i > 0`
and `η_i ≥ 0`, there exists a multiplier `γ > 0` such that `projPowerSum ϕ lam η γ = P_A`
(Fact 2, line 261 & Appendix A, line 426). -/
theorem exists_projGamma_of_gt {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA)
    (hgt : PA < ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2) :
    ∃ γ : ℝ, 0 < γ ∧ projPowerSum ϕ lam η γ = PA := by
  set γ_max : ℝ := (l2NormSq ϕ + PA) / PA
  have hγ_max_pos : 0 < γ_max := div_pos (add_pos_of_nonneg_of_pos (l2NormSq_nonneg ϕ) hPA) hPA
  have hle_max : projPowerSum ϕ lam η γ_max ≤ PA := by
    calc
      projPowerSum ϕ lam η γ_max
        ≤ ∑ i : Fin N, ‖ϕ i‖ ^ 2 / γ_max := by
          rw [projPowerSum_def]
          refine Finset.sum_le_sum fun i _ => ?_
          have hlam_i : 0 < lam i := hlam i
          have hden : 0 < 1 + γ_max * lam i := by
            have := mul_pos hγ_max_pos hlam_i
            linarith
          have hmin_le : min (‖ϕ i‖ / (1 + γ_max * lam i)) (η i) ≤
              ‖ϕ i‖ / (1 + γ_max * lam i) := min_le_left _ _
          have hmin_nonneg : 0 ≤ min (‖ϕ i‖ / (1 + γ_max * lam i)) (η i) :=
            le_min (div_nonneg (norm_nonneg _) hden.le) (hη i)
          have hsq_le : (min (‖ϕ i‖ / (1 + γ_max * lam i)) (η i)) ^ 2 ≤
              (‖ϕ i‖ / (1 + γ_max * lam i)) ^ 2 :=
            sq_le_sq₀ hmin_nonneg (div_nonneg (norm_nonneg _) hden.le) |>.mpr hmin_le
          have hden_sq : γ_max * lam i ≤ (1 + γ_max * lam i) ^ 2 := by
            nlinarith [mul_pos hγ_max_pos hlam_i]
          calc
            lam i * (min (‖ϕ i‖ / (1 + γ_max * lam i)) (η i)) ^ 2
              ≤ lam i * (‖ϕ i‖ / (1 + γ_max * lam i)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le hlam_i.le
            _ = (lam i * ‖ϕ i‖ ^ 2) / (1 + γ_max * lam i) ^ 2 := by
                rw [div_pow, mul_div_assoc']
            _ ≤ (lam i * ‖ϕ i‖ ^ 2) / (γ_max * lam i) :=
                div_le_div_of_nonneg_left (mul_nonneg hlam_i.le (sq_nonneg _))
                  (mul_pos hγ_max_pos hlam_i) hden_sq
            _ = ‖ϕ i‖ ^ 2 / γ_max := by
                rw [mul_comm γ_max (lam i), mul_div_mul_left _ _ hlam_i.ne']
      _ = l2NormSq ϕ / γ_max := by
          rw [l2NormSq_eq_sum, Finset.sum_div]
      _ ≤ PA := by
          dsimp [γ_max]
          rw [div_div_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos (l2NormSq_nonneg ϕ) hPA)]
          nlinarith [l2NormSq_nonneg ϕ]
  have hcont : ContinuousOn (projPowerSum ϕ lam η) (Set.Icc 0 γ_max) :=
    (continuousOn_projPowerSum ϕ lam η fun i => (hlam i).le).mono
      (fun x hx => hx.1)
  have h0 : PA ≤ projPowerSum ϕ lam η 0 := by
    rw [projPowerSum_zero]
    exact hgt.le
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hγ_max_pos.le hcont ⟨hle_max, h0⟩
  have hγ_ne0 : γ ≠ 0 := by
    rintro rfl
    rw [projPowerSum_zero] at hγ_eq
    exact hgt.ne hγ_eq.symm
  exact ⟨γ, lt_of_le_of_ne hγ_mem.1 hγ_ne0.symm, hγ_eq⟩

/-- Choice of the dual multiplier `γ ≥ 0` in Fact 2:
`0` if `∑_{i=1}^N λ_i min(|ϕ_i|, η_i)² ≤ P_A`, and otherwise a positive root `γ > 0` satisfying
`∑_{i=1}^N λ_i |\hat{ϕ}_i(γ)|² = P_A`. -/
noncomputable def projGamma {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ) : ℝ := by
  classical
  exact
    if h : ∃ γ : ℝ, 0 < γ ∧ projPowerSum ϕ lam η γ = PA then
      if ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 ≤ PA then 0 else Classical.choose h
    else 0

/-- The semi-closed-form projection `\hat{ϕ} = Π_{C_BR ∩ C_RIS}(ϕ)` of Fact 2
(`\label{fact:proj}`, lines 253–261):
* if `∑_{i=1}^N λ_i min(|ϕ_i|, η_i)² ≤ P_A`, then `\hat{ϕ}_i = min(|ϕ_i|, η_i) e^{j ∠ ϕ_i}`;
* otherwise, `\hat{ϕ}_i = min(|ϕ_i| / (1 + γ λ_i), η_i) e^{j ∠ ϕ_i}` where `γ > 0` satisfies
  `\hat{ϕ}^H Λ \hat{ϕ} = P_A`. -/
noncomputable def projRisBr {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ) :
    Fin N → ℂ :=
  if ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 ≤ PA then
    fun i => ((min ‖ϕ i‖ (η i) : ℝ) : ℂ) * phaseUnit (ϕ i)
  else
    projRisBrWithGamma ϕ lam η (projGamma ϕ lam η PA)

/-- In the inactive-boundary branch `∑_{i=1}^N λ_i min(|ϕ_i|, η_i)² ≤ P_A`,
`projRisBr` is given by `\hat{ϕ}_i = min(|ϕ_i|, η_i) e^{j ∠ ϕ_i}` (Fact 2, line 257). -/
theorem projRisBr_of_le {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hle : ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 ≤ PA) (i : Fin N) :
    projRisBr ϕ lam η PA i = ((min ‖ϕ i‖ (η i) : ℝ) : ℂ) * phaseUnit (ϕ i) := by
  unfold projRisBr
  simp [hle]

/-- In the active-boundary branch `∑_{i=1}^N λ_i min(|ϕ_i|, η_i)² > P_A`,
`projRisBr` is given by `\hat{ϕ}_i = min(|ϕ_i| / (1 + γ λ_i), η_i) e^{j ∠ ϕ_i}` (Fact 2,
line 258). -/
theorem projRisBr_of_gt {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hgt : PA < ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2) (i : Fin N) :
    projRisBr ϕ lam η PA i =
      ((min (‖ϕ i‖ / (1 + projGamma ϕ lam η PA * lam i)) (η i) : ℝ) : ℂ) *
        phaseUnit (ϕ i) := by
  unfold projRisBr
  simp [not_le.mpr hgt, projRisBrWithGamma_apply]

/-- `projRisBr` always coincides with `projRisBrWithGamma ϕ lam η (projGamma ϕ lam η PA)`. -/
theorem projRisBr_eq_projRisBrWithGamma {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (PA : ℝ) :
    projRisBr ϕ lam η PA =
      projRisBrWithGamma ϕ lam η (projGamma ϕ lam η PA) := by
  classical
  unfold projRisBr projGamma
  by_cases hle : ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 ≤ PA
  · by_cases hex : ∃ γ : ℝ, 0 < γ ∧ projPowerSum ϕ lam η γ = PA
    · simp only [hle, ↓reduceIte, hex, ↓reduceDIte]
      ext i
      exact (projRisBrWithGamma_zero ϕ lam η i).symm
    · simp only [hle, ↓reduceIte, hex, ↓reduceDIte]
      ext i
      exact (projRisBrWithGamma_zero ϕ lam η i).symm
  · simp [hle]

theorem projGamma_nonneg {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ) :
    0 ≤ projGamma ϕ lam η PA := by
  classical
  unfold projGamma
  split_ifs with hex hle
  · exact le_rfl
  · exact (Classical.choose_spec hex).1.le
  · exact le_rfl

/-- In the active-boundary branch `P_A < ∑_{i=1}^N λ_i min(|ϕ_i|, η_i)²`, the canonical
multiplier `projGamma ϕ lam η PA` is strictly positive (Fact 2, line 258). -/
theorem projGamma_pos_of_gt {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA)
    (hgt : PA < ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2) :
    0 < projGamma ϕ lam η PA := by
  classical
  have hex := exists_projGamma_of_gt ϕ lam η PA hlam hη hPA hgt
  unfold projGamma
  simp only [hex, ↓reduceDIte, not_le.mpr hgt, ↓reduceIte]
  exact (Classical.choose_spec hex).1

theorem projGamma_complementary_slackness {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (PA : ℝ) (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    projGamma ϕ lam η PA *
      (projPowerSum ϕ lam η (projGamma ϕ lam η PA) - PA) = 0 := by
  classical
  unfold projGamma
  by_cases hle : ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 ≤ PA
  · by_cases hex : ∃ γ : ℝ, 0 < γ ∧ projPowerSum ϕ lam η γ = PA
    · simp [hex, hle]
    · simp [hex]
  · have hgt : PA < ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 := lt_of_not_ge hle
    have hex := exists_projGamma_of_gt ϕ lam η PA hlam hη hPA hgt
    simp only [hex, ↓reduceDIte, hle, ↓reduceIte]
    rw [(Classical.choose_spec hex).2, sub_self, mul_zero]

/-- **Fact 2 (Feasibility)**:
The semi-closed-form projection `\hat{ϕ} = projRisBr ϕ lam η PA` belongs to
`risBrSliceSet lam η PA` (i.e., `|\hat{ϕ}_i| ≤ η_i` for all `i` and
`∑_{i=1}^N λ_i |\hat{ϕ}_i|² ≤ P_A`). -/
theorem fact_proj_mem {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    projRisBr ϕ lam η PA ∈ risBrSliceSet lam η PA := by
  classical
  rw [projRisBr_eq_projRisBrWithGamma, mem_risBrSliceSet_iff]
  set γ := projGamma ϕ lam η PA
  have hγ : 0 ≤ γ := projGamma_nonneg ϕ lam η PA
  have hpos : ∀ i, 0 < 1 + γ * lam i := fun i => by
    have := mul_nonneg hγ (hlam i).le
    linarith
  refine ⟨fun i => ?_, ?_⟩
  · rw [norm_projRisBrWithGamma ϕ lam η γ i (hpos i) (hη i)]
    exact min_le_right _ _
  · rw [sum_mul_norm_projRisBrWithGamma_sq ϕ lam η γ hpos hη]
    unfold γ projGamma
    by_cases hle : ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 ≤ PA
    · by_cases hex : ∃ γ' : ℝ, 0 < γ' ∧ projPowerSum ϕ lam η γ' = PA
      · simp [hex, hle]
      · simp [hex, hle]
    · have hgt : PA < ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 := lt_of_not_ge hle
      have hex := exists_projGamma_of_gt ϕ lam η PA hlam hη hPA hgt
      simp only [hex, ↓reduceDIte, hle, ↓reduceIte]
      exact (Classical.choose_spec hex).2.le

/-- **Fact 2 (Strong variational optimality)**:
For every feasible `y ∈ risBrSliceSet lam η PA`,
`‖\hat{ϕ} - ϕ‖₂² + ‖y - \hat{ϕ}‖₂² ≤ ‖y - ϕ‖₂²`. -/
theorem fact_proj_l2NormSq_sub_le {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ)
    (PA : ℝ) (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA)
    {y : Fin N → ℂ} (hy : y ∈ risBrSliceSet lam η PA) :
    l2NormSq (projRisBr ϕ lam η PA - ϕ) +
        l2NormSq (y - projRisBr ϕ lam η PA) ≤
      l2NormSq (y - ϕ) := by
  rw [projRisBr_eq_projRisBrWithGamma]
  exact l2NormSq_sub_projRisBrWithGamma_le ϕ lam η PA (projGamma ϕ lam η PA)
    (projGamma_nonneg ϕ lam η PA) (fun i => (hlam i).le) hη
    (projGamma_complementary_slackness ϕ lam η PA hlam hη hPA) hy

/-- **Fact 2 (Metric projection optimality)**:
`\hat{ϕ} = projRisBr ϕ lam η PA` minimizes `y ↦ ‖y - ϕ‖₂²` (and `y ↦ ‖y - ϕ‖₂`) over
`C_BR ∩ C_RIS`. -/
theorem fact_proj_isMinOn {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    IsMinOn (fun y => l2NormSq (y - ϕ)) (risBrSliceSet lam η PA)
      (projRisBr ϕ lam η PA) := by
  rw [isMinOn_iff]
  intro y hy
  have h1 := fact_proj_l2NormSq_sub_le ϕ lam η PA hlam hη hPA hy
  have h2 := l2NormSq_nonneg (y - projRisBr ϕ lam η PA)
  linarith

/-- **Fact 2 (Uniqueness of the projection)**:
`\hat{ϕ} = projRisBr ϕ lam η PA` is the unique minimizer of `y ↦ ‖y - ϕ‖₂²` over
`C_BR ∩ C_RIS`. -/
theorem fact_proj_unique {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA)
    {y : Fin N → ℂ} (hy : y ∈ risBrSliceSet lam η PA) :
    l2NormSq (y - ϕ) ≤ l2NormSq (projRisBr ϕ lam η PA - ϕ) ↔
      y = projRisBr ϕ lam η PA := by
  constructor
  · intro hle
    have h1 := fact_proj_l2NormSq_sub_le ϕ lam η PA hlam hη hPA hy
    have h2 : 0 ≤ l2NormSq (y - projRisBr ϕ lam η PA) := l2NormSq_nonneg _
    have h0 : l2NormSq (y - projRisBr ϕ lam η PA) = 0 := by linarith
    exact sub_eq_zero.mp (l2NormSq_eq_zero_iff.mp h0)
  · rintro rfl
    exact le_rfl

/-- Uniqueness of the positive dual multiplier `γ > 0` in the active-boundary case of Fact 2
(line 261 & Appendix A, line 426), showing that `projGamma` is canonically determined. -/
theorem existsUnique_projGamma_of_gt {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA)
    (hgt : PA < ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2) :
    ∃! γ : ℝ, 0 < γ ∧ projPowerSum ϕ lam η γ = PA := by
  obtain ⟨γ₀, hγ₀_pos, hγ₀_eq⟩ := exists_projGamma_of_gt ϕ lam η PA hlam hη hPA hgt
  refine ⟨γ₀, ⟨hγ₀_pos, hγ₀_eq⟩, fun γ ⟨hγ_pos, hγ_eq⟩ => ?_⟩
  by_contra hne
  have hterm_anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ i : Fin N,
      lam i * (min (‖ϕ i‖ / (1 + b * lam i)) (η i)) ^ 2 ≤
        lam i * (min (‖ϕ i‖ / (1 + a * lam i)) (η i)) ^ 2 := by
    intro a b ha hab i
    have hda : 0 < 1 + a * lam i := by nlinarith [hlam i]
    have hdb : 0 < 1 + b * lam i := by nlinarith [hlam i]
    have hdiv : ‖ϕ i‖ / (1 + b * lam i) ≤ ‖ϕ i‖ / (1 + a * lam i) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hda (by nlinarith [hlam i])
    have hmin_le : min (‖ϕ i‖ / (1 + b * lam i)) (η i) ≤
        min (‖ϕ i‖ / (1 + a * lam i)) (η i) := min_le_min_right (η i) hdiv
    have hmin_nn : 0 ≤ min (‖ϕ i‖ / (1 + b * lam i)) (η i) :=
      le_min (div_nonneg (norm_nonneg _) hdb.le) (hη i)
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hmin_nn (hmin_nn.trans hmin_le)).mpr hmin_le) (hlam i).le
  have hcontra : ∀ {a b : ℝ}, 0 < a → a < b →
      projPowerSum ϕ lam η a = PA → projPowerSum ϕ lam η b = PA → False := by
    intro a b ha hab hPa hPb
    have hsum_eq : ∑ i : Fin N, (lam i * (min (‖ϕ i‖ / (1 + a * lam i)) (η i)) ^ 2 -
        lam i * (min (‖ϕ i‖ / (1 + b * lam i)) (η i)) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← projPowerSum_def, ← projPowerSum_def, hPa, hPb, sub_self]
    have hnn : ∀ i ∈ Finset.univ,
        0 ≤ lam i * (min (‖ϕ i‖ / (1 + a * lam i)) (η i)) ^ 2 -
          lam i * (min (‖ϕ i‖ / (1 + b * lam i)) (η i)) ^ 2 :=
      fun i _ => sub_nonneg.mpr (hterm_anti ha.le hab.le i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq
    have hzero_eq : projPowerSum ϕ lam η a = ∑ i : Fin N, lam i * (min ‖ϕ i‖ (η i)) ^ 2 := by
      rw [projPowerSum_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := sub_eq_zero.mp (hall i (Finset.mem_univ i))
      have hsq_eq : (min (‖ϕ i‖ / (1 + a * lam i)) (η i)) ^ 2 =
          (min (‖ϕ i‖ / (1 + b * lam i)) (η i)) ^ 2 :=
        mul_left_cancel₀ (hlam i).ne' hi
      have hda : 0 < 1 + a * lam i := by nlinarith [hlam i]
      have hdb : 0 < 1 + b * lam i := by nlinarith [hlam i]
      have hmin_eq : min (‖ϕ i‖ / (1 + a * lam i)) (η i) =
          min (‖ϕ i‖ / (1 + b * lam i)) (η i) :=
        (sq_eq_sq₀ (le_min (div_nonneg (norm_nonneg _) hda.le) (hη i))
          (le_min (div_nonneg (norm_nonneg _) hdb.le) (hη i))).mp hsq_eq
      by_cases hϕi : ‖ϕ i‖ = 0
      · simp [hϕi]
      · have hϕi_pos : 0 < ‖ϕ i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hϕi)
        have hlt : ‖ϕ i‖ / (1 + b * lam i) < ‖ϕ i‖ / (1 + a * lam i) :=
          div_lt_div_of_pos_left hϕi_pos hda (by nlinarith [hlam i])
        have hlt0 : ‖ϕ i‖ / (1 + a * lam i) < ‖ϕ i‖ := by
          rw [div_lt_iff₀ hda]
          nlinarith [mul_pos ha (hlam i)]
        have hη_le : η i ≤ ‖ϕ i‖ / (1 + b * lam i) := by
          by_contra hnot
          have h1 : ‖ϕ i‖ / (1 + b * lam i) < η i := lt_of_not_ge hnot
          rw [min_eq_left h1.le] at hmin_eq
          have h2 : ‖ϕ i‖ / (1 + b * lam i) < min (‖ϕ i‖ / (1 + a * lam i)) (η i) :=
            lt_min hlt h1
          linarith
        rw [min_eq_right (hη_le.trans hlt.le), min_eq_right (hη_le.trans (hlt.trans hlt0).le)]
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · exact hcontra hγ_pos hlt hγ_eq hγ₀_eq
  · exact hcontra hγ₀_pos hgt' hγ₀_eq hγ_eq

/-- Complex conjugation leaves `projPowerSum` invariant. -/
@[simp, grind =]
theorem projPowerSum_star {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (γ : ℝ) :
    projPowerSum (star ϕ) lam η γ = projPowerSum ϕ lam η γ := by
  simp [projPowerSum]

/-- Complex conjugation leaves `projGamma` invariant. -/
@[simp, grind =]
theorem projGamma_star {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ) :
    projGamma (star ϕ) lam η PA = projGamma ϕ lam η PA := by
  classical
  simp [projGamma]

/-- Fact 2 projection commutes with entrywise complex conjugation:
`Π_{C_BR ∩ C_RIS}(ϕ^*) = (Π_{C_BR ∩ C_RIS}(ϕ))^*`. -/
@[simp, grind =]
theorem projRisBr_star {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ) :
    projRisBr (star ϕ) lam η PA = star (projRisBr ϕ lam η PA) := by
  ext i
  rw [projRisBr_eq_projRisBrWithGamma, projRisBr_eq_projRisBrWithGamma,
    projGamma_star, Pi.star_apply, projRisBrWithGamma_apply, projRisBrWithGamma_apply,
    star_mul', Pi.star_apply, norm_star, phaseUnit_star, Complex.star_def,
    Complex.conj_ofReal, mul_comm, ← Complex.star_def]

/-- Distance attainment for Fact 2 (line 235): `dist(ϕ, C_BR ∩ C_RIS) = ‖ϕ - Π(ϕ)‖₂`. -/
theorem setDist_risBrSliceSet_eq {N : ℕ} (ϕ : Fin N → ℂ) (lam η : Fin N → ℝ) (PA : ℝ)
    (hlam : ∀ i, 0 < lam i) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    setDist ϕ (risBrSliceSet lam η PA) = l2Norm (ϕ - projRisBr ϕ lam η PA) := by
  apply le_antisymm
  · exact setDist_le_of_mem ϕ (fact_proj_mem ϕ lam η PA hlam hη hPA)
  · rw [setDist_def]
    refine le_csInf ⟨_, ⟨projRisBr ϕ lam η PA, fact_proj_mem ϕ lam η PA hlam hη hPA, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [l2Norm_eq_sqrt_l2NormSq, l2Norm_eq_sqrt_l2NormSq,
      l2NormSq_sub_comm ϕ (projRisBr ϕ lam η PA), l2NormSq_sub_comm ϕ y]
    exact Real.sqrt_le_sqrt (fact_proj_isMinOn ϕ lam η PA hlam hη hPA hy)

/-- Direct Fact 2 specialization on `C_RIS ∩ C_BR(w)` (lines 252–262) in terms of the original
system parameters `(G, σ_v, w, η, P_A)`: when `σ_v ≠ 0`, `η_i ≥ 0`, and `P_A > 0`,
`projRisBr ϕ (risLambdaDiag G σv w) η PA` is the unique Euclidean projection of `ϕ` onto
`{y | y ∈ C_RIS ∧ (w, y) ∈ C_BR}`. -/
theorem fact_proj_isMinOn_inter {M N K : ℕ} (G : Matrix (Fin N) (Fin M) ℂ) (σv PA : ℝ)
    (η : Fin N → ℝ) (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ)
    (hσv : σv ≠ 0) (hη : ∀ i, 0 ≤ η i) (hPA : 0 < PA) :
    let S : Set (Fin N → ℂ) := {y | y ∈ risConstraintSet η ∧ (w, y) ∈ brConstraintSet G σv PA}
    let ϕ_hat := projRisBr ϕ (risLambdaDiag G σv w) η PA
    ϕ_hat ∈ S ∧ IsMinOn (fun y => l2NormSq (y - ϕ)) S ϕ_hat ∧
      (∀ y ∈ S, l2NormSq (y - ϕ) ≤ l2NormSq (ϕ_hat - ϕ) → y = ϕ_hat) := by
  have hlam : ∀ i, 0 < risLambdaDiag G σv w i := fun i => risLambdaDiag_pos G σv w i hσv
  have hS : {y : Fin N → ℂ | y ∈ risConstraintSet η ∧ (w, y) ∈ brConstraintSet G σv PA} =
      risBrSliceSet (risLambdaDiag G σv w) η PA := by
    ext y
    exact mem_risConstraintSet_and_brConstraintSet_iff
  dsimp only
  rw [hS]
  refine ⟨fact_proj_mem ϕ _ η PA hlam hη hPA,
    fact_proj_isMinOn ϕ _ η PA hlam hη hPA,
    fun y hy hle => (fact_proj_unique ϕ _ η PA hlam hη hPA hy).mp hle⟩

end Papers.arxiv_2312_07941
