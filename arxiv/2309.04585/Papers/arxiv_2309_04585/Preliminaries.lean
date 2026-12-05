module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, and Karl H. Johansson,
"Asynchronous Distributed Optimization via ADMM with Efficient Communication", arXiv:2309.04585
(staged 2023-09-08), https://arxiv.org/abs/2309.04585. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Preliminaries for Quantized Asynchronous Distributed ADMM

Foundational definitions and properties for asynchronous distributed convex optimization via ADMM
with quantized communication (`arXiv:2309.04585`):

1. **Asymmetric quantizers**: scalar and Euclidean-vector asymmetric floor quantizers `asymQuant`,
   `asymQuantApprox`, `asymQuantVec`, `asymQuantVecApprox`, exact grid-point invariance, and
   quantization error bounds for `0 < Δ`.
2. **Network vector space, consensus sets, and projection**: the $L^2$ network product space
   `NetworkVec`, diagonal embedding `constNetworkVec`, $\varepsilon$-tolerance consensus set
   `consensusToleranceSet`, exact consensus set `exactConsensusSet`, closedness, convexity,
   nonemptiness, and explicit formula for `Metric.nearestPointProj (exactConsensusSet V E) u`.
3. **Distributed Lagrangian and saddle points**: indicator function `consensusIndicator`, separable
   network objective `sumLocalCost` and its convexity, extended-real Lagrangian `distLagrangian`,
   saddle-point predicate `IsDistSaddlePoint`, primal feasibility and consensus (`XStar = zStar`),
   and constrained optimality.
4. **Benchmark checks**: non-degenerate quantitative and saddle-point checks on `Fin 2` and
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2309_04585.asymQuant`, `Papers.arxiv_2309_04585.asymQuantApprox`,
  `Papers.arxiv_2309_04585.asymQuantVec`, `Papers.arxiv_2309_04585.asymQuantVecApprox`,
  `Papers.arxiv_2309_04585.asymQuantApprox_le`, `Papers.arxiv_2309_04585.lt_asymQuantApprox_add`,
  `Papers.arxiv_2309_04585.abs_sub_asymQuantApprox_lt`,
  `Papers.arxiv_2309_04585.asymQuantApprox_intCast_mul`,
  `Papers.arxiv_2309_04585.norm_sub_asymQuantVecApprox_le`,
  `Papers.arxiv_2309_04585.norm_sub_asymQuantVecApprox_lt`.
- `Papers.arxiv_2309_04585.NetworkVec`, `Papers.arxiv_2309_04585.constNetworkVec`,
  `Papers.arxiv_2309_04585.consensusToleranceSet`, `Papers.arxiv_2309_04585.exactConsensusSet`,
  `Papers.arxiv_2309_04585.exactConsensusSet_subset_consensusToleranceSet`,
  `Papers.arxiv_2309_04585.consensusToleranceSet_zero_eq`,
  `Papers.arxiv_2309_04585.nonempty_consensusToleranceSet`,
  `Papers.arxiv_2309_04585.isClosed_consensusToleranceSet`,
  `Papers.arxiv_2309_04585.convex_consensusToleranceSet`,
  `Papers.arxiv_2309_04585.nonempty_exactConsensusSet`,
  `Papers.arxiv_2309_04585.isClosed_exactConsensusSet`,
  `Papers.arxiv_2309_04585.convex_exactConsensusSet`,
  `Papers.arxiv_2309_04585.nearestPointProj_exactConsensusSet_eq`.
- `Papers.arxiv_2309_04585.consensusIndicator`, `Papers.arxiv_2309_04585.sumLocalCost`,
  `Papers.arxiv_2309_04585.convexOn_sumLocalCost`, `Papers.arxiv_2309_04585.distLagrangian`,
  `Papers.arxiv_2309_04585.IsDistSaddlePoint`, `Papers.arxiv_2309_04585.distLagrangian_eq_of_mem`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_isDistSaddlePoint`,
  `Papers.arxiv_2309_04585.eq_of_isDistSaddlePoint`,
  `Papers.arxiv_2309_04585.isMinOn_sumLocalCost_of_isDistSaddlePoint`.
- `Papers.arxiv_2309_04585.benchmark_asymQuantVecApprox_fin_two`,
  `Papers.arxiv_2309_04585.benchmark_nearestPointProj_exactConsensusSet_fin_two`,
  `Papers.arxiv_2309_04585.benchmark_isDistSaddlePoint_fin_two`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04585`):

- Section 2 (`\label{sec:preliminaries}`, `\label{asy_quant_defn}`):
  `Papers.arxiv_2309_04585.asymQuant`, `Papers.arxiv_2309_04585.asymQuantApprox`,
  `Papers.arxiv_2309_04585.asymQuantVec`, `Papers.arxiv_2309_04585.asymQuantVecApprox`, and their
  error bounds.
- Section 3 (`\label{sec:probForm}`, `\label{setC}`, `\label{indicator_function_g}`,
  `\label{objective_function_no_quant}`): `Papers.arxiv_2309_04585.NetworkVec`,
  `Papers.arxiv_2309_04585.constNetworkVec`, `Papers.arxiv_2309_04585.consensusToleranceSet`,
  `Papers.arxiv_2309_04585.exactConsensusSet`, `Papers.arxiv_2309_04585.consensusIndicator`,
  `Papers.arxiv_2309_04585.sumLocalCost`, and regularity / projection properties.
- Section 5 (`\label{Lagrangian}`, `\label{assup_convex}`, `\label{assup_saddel_point}`):
  `Papers.arxiv_2309_04585.convexOn_sumLocalCost`, `Papers.arxiv_2309_04585.distLagrangian`,
  `Papers.arxiv_2309_04585.IsDistSaddlePoint`, `Papers.arxiv_2309_04585.distLagrangian_eq_of_mem`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_isDistSaddlePoint`,
  `Papers.arxiv_2309_04585.eq_of_isDistSaddlePoint`, and
  `Papers.arxiv_2309_04585.isMinOn_sumLocalCost_of_isDistSaddlePoint`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2309_04585

/-! ### Asymmetric Quantizers -/

section AsymmetricQuantizer

/-- Scalar asymmetric floor quantizer $q_\Delta^a(\xi) = \lfloor \xi / \Delta \rfloor$ for
quantization level $\Delta \in \mathbb{Q}$. -/
noncomputable def asymQuant (Δ : ℚ) (ξ : ℝ) : ℤ := Int.floor (ξ / (Δ : ℝ))

/-- Definitional unfolding of `DistributedADMM.asymQuant`. -/
theorem asymQuant_def (Δ : ℚ) (ξ : ℝ) : asymQuant Δ ξ = Int.floor (ξ / (Δ : ℝ)) := rfl

/-- At `0`, the scalar asymmetric floor quantizer evaluates to `0`. -/
@[simp, grind =]
theorem asymQuant_zero_right (Δ : ℚ) : asymQuant Δ 0 = 0 := by
  simp [asymQuant]

/-- For nonzero quantization level `Δ`, quantizing an integer multiple `m * Δ` recovers `m`. -/
@[simp, grind =]
theorem asymQuant_intCast_mul {Δ : ℚ} (hΔ : Δ ≠ 0) (m : ℤ) :
    asymQuant Δ ((m : ℝ) * (Δ : ℝ)) = m := by
  rw [asymQuant_def, mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr hΔ), Int.floor_intCast]

/-- Monotonicity of `asymQuant` for positive quantization level `0 < Δ`. -/
theorem asymQuant_mono {Δ : ℚ} (hΔ : 0 < Δ) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    asymQuant Δ ξ₁ ≤ asymQuant Δ ξ₂ := by
  rw [asymQuant_def, asymQuant_def]
  exact Int.floor_mono (div_le_div_of_nonneg_right hξ (Rat.cast_nonneg.mpr hΔ.le))

/-- Dequantized real approximation $\Delta \lfloor \xi / \Delta \rfloor$ associated with
`asymQuant`. -/
noncomputable def asymQuantApprox (Δ : ℚ) (ξ : ℝ) : ℝ := (asymQuant Δ ξ : ℝ) * (Δ : ℝ)

/-- Definitional unfolding of `DistributedADMM.asymQuantApprox`. -/
theorem asymQuantApprox_def (Δ : ℚ) (ξ : ℝ) :
    asymQuantApprox Δ ξ = (asymQuant Δ ξ : ℝ) * (Δ : ℝ) := rfl

/-- At `0`, the dequantized approximation evaluates to `0`. -/
@[simp, grind =]
theorem asymQuantApprox_zero_right (Δ : ℚ) : asymQuantApprox Δ 0 = 0 := by
  simp [asymQuantApprox]

/-- Lower bound for asymmetric quantization when `0 < Δ`: `asymQuantApprox Δ ξ ≤ ξ`. -/
theorem asymQuantApprox_le {Δ : ℚ} (hΔ : 0 < Δ) (ξ : ℝ) : asymQuantApprox Δ ξ ≤ ξ := by
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Rat.cast_pos.mpr hΔ
  rw [asymQuantApprox_def, asymQuant_def]
  exact (le_div_iff₀ hΔR).mp (Int.floor_le (ξ / (Δ : ℝ)))

/-- Strict upper bound for asymmetric quantization when `0 < Δ`:
`ξ < asymQuantApprox Δ ξ + Δ`. -/
theorem lt_asymQuantApprox_add {Δ : ℚ} (hΔ : 0 < Δ) (ξ : ℝ) :
    ξ < asymQuantApprox Δ ξ + (Δ : ℝ) := by
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Rat.cast_pos.mpr hΔ
  rw [asymQuantApprox_def, asymQuant_def]
  have hlt : ξ / (Δ : ℝ) < (Int.floor (ξ / (Δ : ℝ)) : ℝ) + 1 :=
    Int.lt_floor_add_one (ξ / (Δ : ℝ))
  have hmul : ξ < ((Int.floor (ξ / (Δ : ℝ)) : ℝ) + 1) * (Δ : ℝ) :=
    (div_lt_iff₀ hΔR).mp hlt
  linarith

/-- Nonnegativity of the quantization residual `ξ - asymQuantApprox Δ ξ` when `0 < Δ`. -/
theorem sub_asymQuantApprox_nonneg {Δ : ℚ} (hΔ : 0 < Δ) (ξ : ℝ) :
    0 ≤ ξ - asymQuantApprox Δ ξ :=
  sub_nonneg.mpr (asymQuantApprox_le hΔ ξ)

/-- Strict upper bound on the quantization residual `ξ - asymQuantApprox Δ ξ` when `0 < Δ`. -/
theorem sub_asymQuantApprox_lt {Δ : ℚ} (hΔ : 0 < Δ) (ξ : ℝ) :
    ξ - asymQuantApprox Δ ξ < (Δ : ℝ) :=
  sub_lt_iff_lt_add'.mpr (lt_asymQuantApprox_add hΔ ξ)

/-- Scalar asymmetric quantization error bound `|ξ - asymQuantApprox Δ ξ| < Δ` for `0 < Δ`. -/
theorem abs_sub_asymQuantApprox_lt {Δ : ℚ} (hΔ : 0 < Δ) (ξ : ℝ) :
    |ξ - asymQuantApprox Δ ξ| < (Δ : ℝ) := by
  rw [abs_of_nonneg (sub_asymQuantApprox_nonneg hΔ ξ)]
  exact sub_asymQuantApprox_lt hΔ ξ

/-- Exact reconstruction of integer multiples `m * Δ` under `asymQuantApprox` when `0 < Δ`. -/
@[simp, grind =]
theorem asymQuantApprox_intCast_mul {Δ : ℚ} (hΔ : 0 < Δ) (m : ℤ) :
    asymQuantApprox Δ ((m : ℝ) * (Δ : ℝ)) = (m : ℝ) * (Δ : ℝ) := by
  rw [asymQuantApprox_def, asymQuant_intCast_mul hΔ.ne' m]

/-- Coordinatewise asymmetric floor quantizer on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def asymQuantVec {p : ℕ} (Δ : ℚ) (x : EuclideanSpace ℝ (Fin p)) : Fin p → ℤ :=
  fun i ↦ asymQuant Δ (x i)

/-- Definitional unfolding of `DistributedADMM.asymQuantVec`. -/
theorem asymQuantVec_def {p : ℕ} (Δ : ℚ) (x : EuclideanSpace ℝ (Fin p)) :
    asymQuantVec Δ x = fun i ↦ asymQuant Δ (x i) := rfl

/-- Coordinate evaluation of `DistributedADMM.asymQuantVec`. -/
@[simp, grind =]
theorem asymQuantVec_apply {p : ℕ} (Δ : ℚ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    asymQuantVec Δ x i = asymQuant Δ (x i) := rfl

/-- Quantizing the zero vector yields the zero integer vector. -/
@[simp, grind =]
theorem asymQuantVec_zero {p : ℕ} (Δ : ℚ) :
    asymQuantVec Δ (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i
  simp

/-- Coordinatewise dequantized approximation in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def asymQuantVecApprox {p : ℕ} (Δ : ℚ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ asymQuantApprox Δ (x i))

/-- Definitional unfolding of `DistributedADMM.asymQuantVecApprox`. -/
theorem asymQuantVecApprox_def {p : ℕ} (Δ : ℚ) (x : EuclideanSpace ℝ (Fin p)) :
    asymQuantVecApprox Δ x = WithLp.toLp 2 (fun i ↦ asymQuantApprox Δ (x i)) := rfl

/-- Coordinate evaluation of `DistributedADMM.asymQuantVecApprox`. -/
@[simp, grind =]
theorem asymQuantVecApprox_apply {p : ℕ} (Δ : ℚ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    asymQuantVecApprox Δ x i = asymQuantApprox Δ (x i) := rfl

/-- Dequantized approximation of the zero vector is `0`. -/
@[simp, grind =]
theorem asymQuantVecApprox_zero {p : ℕ} (Δ : ℚ) :
    asymQuantVecApprox Δ (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i
  simp

private lemma norm_sub_asymQuantVecApprox_sq_lt_of_pos {p : ℕ} (hp : 0 < p) {Δ : ℚ}
    (hΔ : 0 < Δ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖x - asymQuantVecApprox Δ x‖ ^ 2 < ((Δ : ℝ) * Real.sqrt p) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : Fin p, ((x - asymQuantVecApprox Δ x) i) ^ 2 < (Δ : ℝ) ^ 2 := fun i ↦ by
    rw [PiLp.sub_apply, asymQuantVecApprox_apply]
    have habs := abs_sub_asymQuantApprox_lt hΔ (x i)
    rw [← sq_abs (x i - asymQuantApprox Δ (x i))]
    exact sq_lt_sq' (by linarith [abs_nonneg (x i - asymQuantApprox Δ (x i))]) habs
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hsum :
      (∑ i : Fin p, ((x - asymQuantVecApprox Δ x) i) ^ 2) < ∑ _i : Fin p, (Δ : ℝ) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hcoord i
  have hrhs : (∑ _i : Fin p, (Δ : ℝ) ^ 2) = ((Δ : ℝ) * Real.sqrt p) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg p), mul_comm]
  exact hsum.trans_eq hrhs

/-- Euclidean norm bound for vector asymmetric quantization when `0 < Δ`:
`‖x - asymQuantVecApprox Δ x‖ ≤ Δ * √p`. -/
theorem norm_sub_asymQuantVecApprox_le {p : ℕ} {Δ : ℚ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖x - asymQuantVecApprox Δ x‖ ≤ (Δ : ℝ) * Real.sqrt p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Real.sqrt_zero, EuclideanSpace.norm_eq]
  · exact (norm_sub_asymQuantVecApprox_sq_lt_of_pos hp hΔ x).le |>
      fun hsq ↦ le_of_sq_le_sq hsq (mul_nonneg (Rat.cast_nonneg.mpr hΔ.le) (Real.sqrt_nonneg p))

/-- Strict Euclidean norm bound for vector asymmetric quantization when `0 < p` and `0 < Δ`:
`‖x - asymQuantVecApprox Δ x‖ < Δ * √p`. -/
theorem norm_sub_asymQuantVecApprox_lt {p : ℕ} (hp : 0 < p) {Δ : ℚ} (hΔ : 0 < Δ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖x - asymQuantVecApprox Δ x‖ < (Δ : ℝ) * Real.sqrt p := by
  have hsq := norm_sub_asymQuantVecApprox_sq_lt_of_pos hp hΔ x
  nlinarith [norm_nonneg (x - asymQuantVecApprox Δ x),
    mul_nonneg (Rat.cast_nonneg.mpr hΔ.le) (Real.sqrt_nonneg p)]

end AsymmetricQuantizer

/-! ### Network Vector Space, Consensus Sets & Projection -/

section NetworkConsensus

/-- The $L^2$ network vector space `PiLp 2 (fun _ : V ↦ E)` stacking node variables across
vertices `V`. -/
abbrev NetworkVec (V E : Type*) : Type _ := PiLp 2 (fun _ : V ↦ E)

/-- Constant (diagonal) embedding of a common vector `x : E` across all vertices `V`. -/
def constNetworkVec (V : Type*) {E : Type*} (x : E) : NetworkVec V E :=
  WithLp.toLp 2 (fun _ ↦ x)

/-- Definitional unfolding of `DistributedADMM.constNetworkVec`. -/
theorem constNetworkVec_def (V : Type*) {E : Type*} (x : E) :
    constNetworkVec V x = WithLp.toLp 2 (fun _ ↦ x) := rfl

/-- Coordinate evaluation of `DistributedADMM.constNetworkVec`. -/
@[simp, grind =]
theorem constNetworkVec_apply (V : Type*) {E : Type*} (x : E) (i : V) :
    constNetworkVec V x i = x := rfl

/-- Constant network embedding of `0` is `0`. -/
@[simp, grind =]
theorem constNetworkVec_zero (V : Type*) {E : Type*} [AddCommGroup E] :
    constNetworkVec V (0 : E) = 0 := rfl

/-- Additivity of `constNetworkVec`. -/
theorem constNetworkVec_add (V : Type*) {E : Type*} [AddCommGroup E] (x y : E) :
    constNetworkVec V (x + y) = constNetworkVec V x + constNetworkVec V y := rfl

/-- Subtractivity of `constNetworkVec`. -/
theorem constNetworkVec_sub (V : Type*) {E : Type*} [AddCommGroup E] (x y : E) :
    constNetworkVec V (x - y) = constNetworkVec V x - constNetworkVec V y := rfl

/-- Scalar-multiplication compatibility of `constNetworkVec`. -/
theorem constNetworkVec_smul (V : Type*) {E : Type*} [SMul ℝ E] (c : ℝ) (x : E) :
    constNetworkVec V (c • x) = c • constNetworkVec V x := rfl

/-- Injectivity of `constNetworkVec V` on nonempty vertex sets `V`. -/
theorem constNetworkVec_injective (V : Type*) [Nonempty V] {E : Type*} :
    Function.Injective (constNetworkVec V : E → NetworkVec V E) := by
  intro x y hxy
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have h := congrArg (fun z : NetworkVec V E ↦ z i₀) hxy
  simpa using h

/-- Norm of a constant network vector: `‖constNetworkVec V x‖ = √|V| * ‖x‖`. -/
theorem norm_constNetworkVec (V : Type*) {E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (x : E) : ‖constNetworkVec V x‖ = Real.sqrt (Fintype.card V) * ‖x‖ := by
  change ‖WithLp.toLp 2 (Function.const V x)‖ = Real.sqrt (Fintype.card V) * ‖x‖
  rw [PiLp.norm_toLp_const (by simp)]
  simp [Real.sqrt_eq_rpow]

/-- Left inner product with a constant network vector reduces to an inner product with the
coordinate sum. -/
theorem inner_constNetworkVec_left (V : Type*) {E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (u : NetworkVec V E) :
    ⟪constNetworkVec V x, u⟫_ℝ = ⟪x, ∑ i : V, u i⟫_ℝ := by
  rw [PiLp.inner_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Right inner product with a constant network vector reduces to an inner product with the
coordinate sum. -/
theorem inner_constNetworkVec_right (V : Type*) {E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : NetworkVec V E) (x : E) :
    ⟪u, constNetworkVec V x⟫_ℝ = ⟪∑ i : V, u i, x⟫_ℝ := by
  rw [real_inner_comm, inner_constNetworkVec_left, real_inner_comm]

/-- The $\varepsilon$-tolerance consensus set
$\mathcal{C} = \{z \mid \forall i, j \in V,\ \|z_i - z_j\| \le \varepsilon\}$. -/
def consensusToleranceSet (V E : Type*) [SeminormedAddCommGroup E] (ε : ℝ) :
    Set (NetworkVec V E) :=
  {z | ∀ i j : V, ‖z i - z j‖ ≤ ε}

/-- Definitional unfolding of `DistributedADMM.consensusToleranceSet`. -/
theorem consensusToleranceSet_def (V E : Type*) [SeminormedAddCommGroup E] (ε : ℝ) :
    consensusToleranceSet V E ε = {z | ∀ i j : V, ‖z i - z j‖ ≤ ε} := rfl

/-- Membership characterization of `DistributedADMM.consensusToleranceSet`. -/
@[simp, grind =]
theorem mem_consensusToleranceSet_iff {V E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    {z : NetworkVec V E} :
    z ∈ consensusToleranceSet V E ε ↔ ∀ i j : V, ‖z i - z j‖ ≤ ε := Iff.rfl

/-- The exact consensus subspace $\{z \mid \forall i, j \in V,\ z_i = z_j\}$. -/
def exactConsensusSet (V E : Type*) : Set (NetworkVec V E) :=
  {z | ∀ i j : V, z i = z j}

/-- Definitional unfolding of `DistributedADMM.exactConsensusSet`. -/
theorem exactConsensusSet_def (V E : Type*) :
    exactConsensusSet V E = {z | ∀ i j : V, z i = z j} := rfl

/-- Membership characterization of `DistributedADMM.exactConsensusSet`. -/
@[simp, grind =]
theorem mem_exactConsensusSet_iff {V E : Type*} {z : NetworkVec V E} :
    z ∈ exactConsensusSet V E ↔ ∀ i j : V, z i = z j := Iff.rfl

/-- Every constant network vector lies in `exactConsensusSet V E`. -/
theorem constNetworkVec_mem_exactConsensusSet (V : Type*) {E : Type*} (x : E) :
    constNetworkVec V x ∈ exactConsensusSet V E := fun i j ↦ by simp

/-- On nonempty vertex types, `z ∈ exactConsensusSet V E` iff `z` is a constant network vector. -/
theorem mem_exactConsensusSet_iff_exists_constNetworkVec (V : Type*) [Nonempty V] {E : Type*}
    {z : NetworkVec V E} :
    z ∈ exactConsensusSet V E ↔ ∃ x : E, z = constNetworkVec V x := by
  refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ constNetworkVec_mem_exactConsensusSet V x⟩
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ⟨z i₀, ?_⟩
  ext j
  exact hz j i₀

/-- Every constant network vector lies in `consensusToleranceSet V E ε` when `0 ≤ ε`. -/
theorem constNetworkVec_mem_consensusToleranceSet (V : Type*) {E : Type*}
    [SeminormedAddCommGroup E] (x : E) {ε : ℝ} (hε : 0 ≤ ε) :
    constNetworkVec V x ∈ consensusToleranceSet V E ε := fun i j ↦ by
  simpa using hε

/-- Radius-`ε / 2` closeness to a common center `m` implies `z ∈ consensusToleranceSet V E ε`. -/
theorem mem_consensusToleranceSet_of_forall_norm_sub_le {V E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} {z : NetworkVec V E} {m : E} (h : ∀ i : V, ‖z i - m‖ ≤ ε / 2) :
    z ∈ consensusToleranceSet V E ε := fun i j ↦ by
  calc
    ‖z i - z j‖ = ‖(z i - m) + (m - z j)‖ := by abel_nf
    _ ≤ ‖z i - m‖ + ‖m - z j‖ := norm_add_le _ _
    _ = ‖z i - m‖ + ‖z j - m‖ := by rw [norm_sub_rev m (z j)]
    _ ≤ ε / 2 + ε / 2 := add_le_add (h i) (h j)
    _ = ε := add_halves ε

/-- Exact consensus vectors lie in `consensusToleranceSet V E ε` whenever `0 ≤ ε`. -/
theorem exactConsensusSet_subset_consensusToleranceSet (V E : Type*) [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : 0 ≤ ε) :
    exactConsensusSet V E ⊆ consensusToleranceSet V E ε := fun z hz i j ↦ by
  rw [hz i j, sub_self, norm_zero]
  exact hε

/-- At tolerance `ε = 0`, `consensusToleranceSet V E 0` equals `exactConsensusSet V E`. -/
theorem consensusToleranceSet_zero_eq (V E : Type*) [NormedAddCommGroup E] :
    consensusToleranceSet V E 0 = exactConsensusSet V E := by
  ext z
  simp [sub_eq_zero]

/-- For `0 ≤ ε`, `consensusToleranceSet V E ε` is nonempty. -/
theorem nonempty_consensusToleranceSet (V E : Type*) [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : 0 ≤ ε) : (consensusToleranceSet V E ε).Nonempty :=
  ⟨constNetworkVec V 0, constNetworkVec_mem_consensusToleranceSet V 0 hε⟩

/-- For every `ε : ℝ`, `consensusToleranceSet V E ε` is closed in `NetworkVec V E`. -/
theorem isClosed_consensusToleranceSet (V E : Type*) [SeminormedAddCommGroup E] (ε : ℝ) :
    IsClosed (consensusToleranceSet V E ε) := by
  have heq : consensusToleranceSet V E ε =
      ⋂ i : V, ⋂ j : V, {z : NetworkVec V E | ‖z i - z j‖ ≤ ε} := by
    ext z
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_le ((PiLp.continuous_apply 2 (fun _ : V ↦ E) i).sub
    (PiLp.continuous_apply 2 (fun _ : V ↦ E) j)).norm continuous_const

/-- For every `ε : ℝ`, `consensusToleranceSet V E ε` is convex. -/
theorem convex_consensusToleranceSet (V E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) : Convex ℝ (consensusToleranceSet V E ε) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i j
  have hlin : (a • z₁ + b • z₂) i - (a • z₁ + b • z₂) j =
      a • (z₁ i - z₁ j) + b • (z₂ i - z₂ j) := by
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_sub, smul_sub]
    abel
  calc
    ‖(a • z₁ + b • z₂) i - (a • z₁ + b • z₂) j‖
      = ‖a • (z₁ i - z₁ j) + b • (z₂ i - z₂ j)‖ := by rw [hlin]
    _ ≤ ‖a • (z₁ i - z₁ j)‖ + ‖b • (z₂ i - z₂ j)‖ := norm_add_le _ _
    _ = a * ‖z₁ i - z₁ j‖ + b * ‖z₂ i - z₂ j‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := by
      gcongr
      · exact hz₁ i j
      · exact hz₂ i j
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- On any nonempty codomain `E`, `exactConsensusSet V E` is nonempty. -/
theorem nonempty_exactConsensusSet (V E : Type*) [Nonempty E] :
    (exactConsensusSet V E).Nonempty :=
  ⟨constNetworkVec V (Classical.arbitrary E), constNetworkVec_mem_exactConsensusSet V _⟩

/-- Over any Hausdorff space `E`, `exactConsensusSet V E` is closed in `NetworkVec V E`. -/
theorem isClosed_exactConsensusSet (V E : Type*) [TopologicalSpace E] [T2Space E] :
    IsClosed (exactConsensusSet V E) := by
  have heq : exactConsensusSet V E =
      ⋂ i : V, ⋂ j : V, {z : NetworkVec V E | z i = z j} := by
    ext z
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : V ↦ E) i)
    (PiLp.continuous_apply 2 (fun _ : V ↦ E) j)

/-- `exactConsensusSet V E` is convex in `NetworkVec V E`. -/
theorem convex_exactConsensusSet (V E : Type*) [AddCommGroup E] [Module ℝ E] :
    Convex ℝ (exactConsensusSet V E) := by
  intro z₁ hz₁ z₂ hz₂ a b _ _ _ i j
  change a • z₁ i + b • z₂ i = a • z₁ j + b • z₂ j
  rw [hz₁ i j, hz₂ i j]

/-- Nearest-point Euclidean projection onto the exact consensus subspace equals the constant
network vector of the vertex average. -/
theorem nearestPointProj_exactConsensusSet_eq {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u : NetworkVec V E) :
    Metric.nearestPointProj (exactConsensusSet V E) u =
      constNetworkVec V (((Fintype.card V : ℝ)⁻¹) • ∑ i : V, u i) := by
  set S : Set (NetworkVec V E) := exactConsensusSet V E
  set m : E := ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, u i
  set p : NetworkVec V E := constNetworkVec V m
  have hS_ne : S.Nonempty := nonempty_exactConsensusSet V E
  have hS_cl : IsClosed S := isClosed_exactConsensusSet V E
  have hS_conv : Convex ℝ S := convex_exactConsensusSet V E
  have hunp : u ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_cl hS_conv]
    trivial
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hS_conv]
  refine ⟨constNetworkVec_mem_exactConsensusSet V m, fun q hq ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (mem_exactConsensusSet_iff_exists_constNetworkVec V).mp hq
  rw [← constNetworkVec_sub, inner_constNetworkVec_right]
  have hsum_zero : ∑ i : V, (u - p) i = 0 := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      ∑ i : V, (u - p) i = ∑ i : V, (u i - m) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [p]
      _ = (∑ i : V, u i) - ∑ _i : V, m :=
        Finset.sum_sub_distrib (f := fun i ↦ u i) (g := fun _ ↦ m)
      _ = (∑ i : V, u i) - Fintype.card V • m := by rw [Finset.sum_const, Finset.card_univ]
      _ = (∑ i : V, u i) - (Fintype.card V : ℝ) • m := by rw [Nat.cast_smul_eq_nsmul]
      _ = (∑ i : V, u i) - ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹) • ∑ i : V, u i := by
        rw [smul_smul]
      _ = 0 := by rw [mul_inv_cancel₀ hcard, one_smul, sub_self]
  rw [hsum_zero, inner_zero_left]

end NetworkConsensus

/-! ### Distributed Lagrangian & Saddle Points -/

section DistributedLagrangian

/-- Extended-real characteristic indicator function $g(z)$ of the $\varepsilon$-tolerance
consensus set `consensusToleranceSet V E ε`. -/
noncomputable def consensusIndicator {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) :
    NetworkVec V E → EReal :=
  VariationalAnalysis.charIndicator (consensusToleranceSet V E ε)

/-- Definitional unfolding of `DistributedADMM.consensusIndicator`. -/
theorem consensusIndicator_def {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) :
    consensusIndicator (V := V) (E := E) ε =
      VariationalAnalysis.charIndicator (consensusToleranceSet V E ε) := rfl

/-- Pointwise evaluation formula for `DistributedADMM.consensusIndicator`. -/
theorem consensusIndicator_apply {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (z : NetworkVec V E) :
    consensusIndicator ε z = VariationalAnalysis.charIndicator (consensusToleranceSet V E ε) z :=
  rfl

/-- On points of `consensusToleranceSet V E ε`, `consensusIndicator ε` equals `0`. -/
@[simp, grind =]
theorem consensusIndicator_of_mem {V E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    {z : NetworkVec V E} (hz : z ∈ consensusToleranceSet V E ε) :
    consensusIndicator ε z = 0 :=
  VariationalAnalysis.charIndicator_of_mem hz

/-- Outside `consensusToleranceSet V E ε`, `consensusIndicator ε` equals `⊤`. -/
@[simp, grind =]
theorem consensusIndicator_of_notMem {V E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    {z : NetworkVec V E} (hz : z ∉ consensusToleranceSet V E ε) :
    consensusIndicator ε z = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hz

/-- Zero-locus characterization for `consensusIndicator`. -/
theorem consensusIndicator_eq_zero_iff {V E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    {z : NetworkVec V E} :
    consensusIndicator ε z = 0 ↔ z ∈ consensusToleranceSet V E ε :=
  VariationalAnalysis.charIndicator_eq_zero_iff

/-- Infinity-locus characterization for `consensusIndicator`. -/
theorem consensusIndicator_eq_top_iff {V E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    {z : NetworkVec V E} :
    consensusIndicator ε z = ⊤ ↔ z ∉ consensusToleranceSet V E ε :=
  VariationalAnalysis.charIndicator_eq_top_iff

/-- `consensusIndicator` is everywhere nonnegative. -/
theorem consensusIndicator_nonneg {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (z : NetworkVec V E) : 0 ≤ consensusIndicator ε z :=
  VariationalAnalysis.charIndicator_nonneg _ z

/-- `consensusIndicator` never takes the value `⊥`. -/
@[simp, grind .]
theorem consensusIndicator_ne_bot {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (z : NetworkVec V E) : consensusIndicator ε z ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot _ z

/-- The real epigraph of `consensusIndicator ε` is convex. -/
theorem convex_epigraph_consensusIndicator {V E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) :
    Convex ℝ {p : NetworkVec V E × ℝ | consensusIndicator ε p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_consensusToleranceSet V E ε)

/-- `consensusIndicator ε` is lower semicontinuous on `NetworkVec V E`. -/
theorem lowerSemicontinuous_consensusIndicator {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) :
    LowerSemicontinuous (consensusIndicator (V := V) (E := E) ε) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    (isClosed_consensusToleranceSet V E ε)

/-- Separable aggregate cost $F(X) = \sum_{i \in V} f_i(x_i)$ on the network vector space. -/
def sumLocalCost {V E : Type*} [Fintype V] (f : V → E → ℝ) (X : NetworkVec V E) : ℝ :=
  ∑ i : V, f i (X i)

/-- Definitional unfolding of `DistributedADMM.sumLocalCost`. -/
theorem sumLocalCost_def {V E : Type*} [Fintype V] (f : V → E → ℝ) (X : NetworkVec V E) :
    sumLocalCost f X = ∑ i : V, f i (X i) := rfl

/-- Evaluation of `sumLocalCost` at a constant network vector `constNetworkVec V x`. -/
@[simp, grind =]
theorem sumLocalCost_constNetworkVec {V E : Type*} [Fintype V] (f : V → E → ℝ) (x : E) :
    sumLocalCost f (constNetworkVec V x) = ∑ i : V, f i x := by
  simp [sumLocalCost]

/-- If every local cost function `f i` is convex on `Set.univ`, then `sumLocalCost f` is convex
on `Set.univ`. -/
theorem convexOn_sumLocalCost {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {f : V → E → ℝ} (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (sumLocalCost (V := V) f) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [sumLocalCost_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change f i ((a • X + b • Y).ofLp i) ≤ a * f i (X.ofLp i) + b * f i (Y.ofLp i)
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply]
  exact (hf i).2 (Set.mem_univ (X i)) (Set.mem_univ (Y i)) ha hb hab

/-- Extended-real distributed Lagrangian
$L(X, z, \lambda) = F(X) + g(z) + \langle \lambda, X - z \rangle$. -/
noncomputable def distLagrangian {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε : ℝ) (X z lam : NetworkVec V E) : EReal :=
  ((sumLocalCost f X : ℝ) : EReal) + consensusIndicator ε z + ((⟪lam, X - z⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `DistributedADMM.distLagrangian`. -/
theorem distLagrangian_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε : ℝ) (X z lam : NetworkVec V E) :
    distLagrangian f ε X z lam =
      ((sumLocalCost f X : ℝ) : EReal) + consensusIndicator ε z +
        ((⟪lam, X - z⟫_ℝ : ℝ) : EReal) := rfl

/-- `distLagrangian` never takes the value `⊥`. -/
@[simp, grind .]
theorem distLagrangian_ne_bot {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε : ℝ) (X z lam : NetworkVec V E) :
    distLagrangian f ε X z lam ≠ ⊥ := by
  rw [distLagrangian_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, consensusIndicator_ne_bot ε z⟩,
      EReal.coe_ne_bot _⟩

/-- On the feasible tolerance set `z ∈ consensusToleranceSet V E ε`, `distLagrangian` simplifies
to the finite real sum `sumLocalCost f X + ⟪lam, X - z⟫_ℝ`. -/
theorem distLagrangian_eq_of_mem {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) {ε : ℝ} (X : NetworkVec V E) {z : NetworkVec V E}
    (lam : NetworkVec V E) (hz : z ∈ consensusToleranceSet V E ε) :
    distLagrangian f ε X z lam = ((sumLocalCost f X + ⟪lam, X - z⟫_ℝ : ℝ) : EReal) := by
  rw [distLagrangian_def, consensusIndicator_of_mem hz, add_zero, EReal.coe_add]

/-- Outside `consensusToleranceSet V E ε`, `distLagrangian` equals `⊤`. -/
theorem distLagrangian_of_notMem {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) {ε : ℝ} (X : NetworkVec V E) {z : NetworkVec V E}
    (lam : NetworkVec V E) (hz : z ∉ consensusToleranceSet V E ε) :
    distLagrangian f ε X z lam = ⊤ := by
  rw [distLagrangian_def, consensusIndicator_of_notMem hz, EReal.coe_add_top, EReal.top_add_coe]

/-- Characterization of the `+∞` locus of `distLagrangian`. -/
theorem distLagrangian_eq_top_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) {ε : ℝ} (X z lam : NetworkVec V E) :
    distLagrangian f ε X z lam = ⊤ ↔ z ∉ consensusToleranceSet V E ε := by
  by_cases hz : z ∈ consensusToleranceSet V E ε
  · simp [distLagrangian_eq_of_mem f X lam hz, hz]
  · simp [distLagrangian_of_notMem f X lam hz, hz]

/-- Characterization of the finite locus of `distLagrangian`. -/
theorem distLagrangian_ne_top_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) {ε : ℝ} (X z lam : NetworkVec V E) :
    distLagrangian f ε X z lam ≠ ⊤ ↔ z ∈ consensusToleranceSet V E ε := by
  rw [ne_eq, distLagrangian_eq_top_iff, not_not]

/-- Saddle-point condition for the distributed Lagrangian `distLagrangian`:
$L(X^*, z^*, \lambda) \le L(X^*, z^*, \lambda^*) \le L(X, z, \lambda^*)$ for all $X, z, \lambda$.
-/
def IsDistSaddlePoint {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E → ℝ) (ε : ℝ) (XStar zStar lamStar : NetworkVec V E) : Prop :=
  ∀ X z lam : NetworkVec V E,
    distLagrangian f ε XStar zStar lam ≤ distLagrangian f ε XStar zStar lamStar ∧
      distLagrangian f ε XStar zStar lamStar ≤ distLagrangian f ε X z lamStar

/-- Definitional unfolding of `DistributedADMM.IsDistSaddlePoint`. -/
theorem isDistSaddlePoint_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : V → E → ℝ) (ε : ℝ) (XStar zStar lamStar : NetworkVec V E) :
    IsDistSaddlePoint f ε XStar zStar lamStar =
      (∀ X z lam : NetworkVec V E,
        distLagrangian f ε XStar zStar lam ≤ distLagrangian f ε XStar zStar lamStar ∧
          distLagrangian f ε XStar zStar lamStar ≤ distLagrangian f ε X z lamStar) := rfl

/-- Split characterization of `IsDistSaddlePoint` into dual maximization and primal minimization.
-/
@[simp, grind =]
theorem isDistSaddlePoint_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : V → E → ℝ} {ε : ℝ} {XStar zStar lamStar : NetworkVec V E} :
    IsDistSaddlePoint f ε XStar zStar lamStar ↔
      (∀ lam : NetworkVec V E,
        distLagrangian f ε XStar zStar lam ≤ distLagrangian f ε XStar zStar lamStar) ∧
        (∀ X z : NetworkVec V E,
          distLagrangian f ε XStar zStar lamStar ≤ distLagrangian f ε X z lamStar) :=
  ⟨fun h ↦ ⟨fun lam ↦ (h 0 0 lam).1, fun X z ↦ (h X z 0).2⟩,
    fun ⟨h1, h2⟩ X z lam ↦ ⟨h1 lam, h2 X z⟩⟩

/-- Every saddle point `(XStar, zStar, lamStar)` with `0 ≤ ε` satisfies primal feasibility
`zStar ∈ consensusToleranceSet V E ε`. -/
theorem mem_consensusToleranceSet_of_isDistSaddlePoint {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : V → E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {XStar zStar lamStar : NetworkVec V E} (hsp : IsDistSaddlePoint f ε XStar zStar lamStar) :
    zStar ∈ consensusToleranceSet V E ε := by
  obtain ⟨z₀, hz₀⟩ := nonempty_consensusToleranceSet V E hε
  have hle := (hsp XStar z₀ lamStar).2
  rw [distLagrangian_eq_of_mem f XStar lamStar hz₀] at hle
  have hne : distLagrangian f ε XStar zStar lamStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  exact (distLagrangian_ne_top_iff f XStar zStar lamStar).mp hne

/-- Every saddle point `(XStar, zStar, lamStar)` with `0 ≤ ε` satisfies consensus coupling
`XStar = zStar`. -/
theorem eq_of_isDistSaddlePoint {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : V → E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {XStar zStar lamStar : NetworkVec V E} (hsp : IsDistSaddlePoint f ε XStar zStar lamStar) :
    XStar = zStar := by
  have hz : zStar ∈ consensusToleranceSet V E ε :=
    mem_consensusToleranceSet_of_isDistSaddlePoint hε hsp
  have hinner : ∀ lam : NetworkVec V E,
      ⟪lam, XStar - zStar⟫_ℝ ≤ ⟪lamStar, XStar - zStar⟫_ℝ := fun lam ↦ by
    have hle := (hsp XStar zStar lam).1
    rw [distLagrangian_eq_of_mem f XStar lam hz, distLagrangian_eq_of_mem f XStar lamStar hz,
      EReal.coe_le_coe_iff] at hle
    linarith
  have htest := hinner (lamStar + (XStar - zStar))
  rw [inner_add_left] at htest
  have hnonpos : ⟪XStar - zStar, XStar - zStar⟫_ℝ ≤ 0 := by linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hnonpos)

/-- At any saddle point `(XStar, zStar, lamStar)` with `0 ≤ ε`, `XStar` minimizes `sumLocalCost f`
over `consensusToleranceSet V E ε`. -/
theorem isMinOn_sumLocalCost_of_isDistSaddlePoint {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : V → E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {XStar zStar lamStar : NetworkVec V E} (hsp : IsDistSaddlePoint f ε XStar zStar lamStar) :
    IsMinOn (sumLocalCost f) (consensusToleranceSet V E ε) XStar := by
  have hz : zStar ∈ consensusToleranceSet V E ε :=
    mem_consensusToleranceSet_of_isDistSaddlePoint hε hsp
  have heq : XStar = zStar := eq_of_isDistSaddlePoint hε hsp
  intro X hX
  have hle := (hsp X X lamStar).2
  rw [distLagrangian_eq_of_mem f XStar lamStar hz, distLagrangian_eq_of_mem f X lamStar hX,
    ← heq, sub_self, inner_zero_right, add_zero, sub_self, inner_zero_right, add_zero,
    EReal.coe_le_coe_iff] at hle
  exact hle

end DistributedLagrangian

/-! ### Benchmark Checks on `Fin 2` and `EuclideanSpace ℝ (Fin 2)` -/

section Benchmarks

/-- Benchmark check for vector asymmetric quantization on `EuclideanSpace ℝ (Fin 2)` with
`Δ = 1 / 2`. -/
theorem benchmark_asymQuantVecApprox_fin_two :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[3 / 4, 5 / 4]
    let Δ : ℚ := 1 / 2
    asymQuantVec Δ x 0 = 1 ∧ asymQuantVec Δ x 1 = 2 ∧
      asymQuantVecApprox Δ x = !₂[1 / 2, 1] ∧
      ‖x - asymQuantVecApprox Δ x‖ < (Δ : ℝ) * Real.sqrt 2 := by
  dsimp only
  have hΔ : (0 : ℚ) < 1 / 2 := by norm_num
  have hq0 : asymQuant (1 / 2 : ℚ) (3 / 4 : ℝ) = 1 := by
    rw [asymQuant_def]
    refine Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq1 : asymQuant (1 / 2 : ℚ) (5 / 4 : ℝ) = 2 := by
    rw [asymQuant_def]
    refine Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, norm_sub_asymQuantVecApprox_lt (by norm_num) hΔ _⟩
  · simpa [asymQuantVec_apply] using hq0
  · simpa [asymQuantVec_apply] using hq1
  · ext i
    fin_cases i
    · simp only [asymQuantVecApprox_apply, asymQuantApprox_def]
      change (asymQuant (1 / 2) (3 / 4 : ℝ) : ℝ) * ((1 / 2 : ℚ) : ℝ) = 1 / 2
      rw [hq0]
      norm_num
    · simp only [asymQuantVecApprox_apply, asymQuantApprox_def]
      change (asymQuant (1 / 2) (5 / 4 : ℝ) : ℝ) * ((1 / 2 : ℚ) : ℝ) = 1
      rw [hq1]
      norm_num

/-- Benchmark check for `nearestPointProj_exactConsensusSet_eq` on a non-consensus configuration
over `V = Fin 2` and `E = EuclideanSpace ℝ (Fin 2)`. -/
theorem benchmark_nearestPointProj_exactConsensusSet_fin_two :
    let u : NetworkVec (Fin 2) (EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 ![!₂[1, 3], !₂[3, -1]]
    u ∉ exactConsensusSet (Fin 2) (EuclideanSpace ℝ (Fin 2)) ∧
      Metric.nearestPointProj (exactConsensusSet (Fin 2) (EuclideanSpace ℝ (Fin 2))) u =
        constNetworkVec (Fin 2) !₂[2, 1] := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hu
    have h01 := hu 0 1
    have hfst := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
    norm_num at hfst
  · rw [nearestPointProj_exactConsensusSet_eq]
    congr 1
    ext j
    fin_cases j <;>
      · simp only [Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        norm_num

private lemma convexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [hab]
  have hpow : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by gcongr
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hshift : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    have h1 : c = (a + b) • c := by rw [hab, one_smul]
    nth_rw 1 [h1]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have h2 := convexOn_half_norm_sq.2 (Set.mem_univ (x - c)) (Set.mem_univ (y - c)) ha hb hab
  simpa [hshift] using h2

/-- Non-degenerate saddle-point benchmark on `V = Fin 2`, `E = EuclideanSpace ℝ (Fin 2)` with
tolerance `ε = 1`, convex quadratic local costs, non-exact optimal states `XStar = zStar`, and
nonzero Lagrange multiplier `lamStar`. -/
theorem benchmark_isDistSaddlePoint_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : Fin 2 → E → ℝ := fun i x ↦
      if i = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 else (1 / 2 : ℝ) * ‖x - !₂[2, 0]‖ ^ 2
    let XStar : NetworkVec (Fin 2) E := WithLp.toLp 2 ![!₂[1 / 2, 0], !₂[3 / 2, 0]]
    let lamStar : NetworkVec (Fin 2) E := WithLp.toLp 2 ![!₂[-1 / 2, 0], !₂[1 / 2, 0]]
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      XStar ∈ consensusToleranceSet (Fin 2) E 1 ∧
      XStar ∉ exactConsensusSet (Fin 2) E ∧
      lamStar ≠ 0 ∧
      IsDistSaddlePoint f 1 XStar XStar lamStar := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set f : Fin 2 → E → ℝ := fun i x ↦
    if i = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 else (1 / 2 : ℝ) * ‖x - !₂[2, 0]‖ ^ 2
  set XStar : NetworkVec (Fin 2) E := WithLp.toLp 2 ![!₂[1 / 2, 0], !₂[3 / 2, 0]]
  set lamStar : NetworkVec (Fin 2) E := WithLp.toLp 2 ![!₂[-1 / 2, 0], !₂[1 / 2, 0]]
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i
    · simpa [f] using convexOn_half_norm_sq (E := E)
    · simpa [f] using convexOn_half_norm_sub_sq (!₂[2, 0] : E)
  have hX_mem : XStar ∈ consensusToleranceSet (Fin 2) E 1 := fun i j ↦ by
    have h01 : ‖XStar 0 - XStar 1‖ = 1 := by
      have hsq : ‖XStar 0 - XStar 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
        simp only [XStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      nlinarith [norm_nonneg (XStar 0 - XStar 1)]
    fin_cases i <;> fin_cases j
    · simp
    · exact h01.le
    · rw [norm_sub_rev]; exact h01.le
    · simp
  have hX_not_exact : XStar ∉ exactConsensusSet (Fin 2) E := by
    intro hex
    have h01 := congrArg (fun v : E ↦ v 0) (hex 0 1)
    simp only [XStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    norm_num at h01
  have hlam_ne : lamStar ≠ 0 := by
    intro h0
    have h00 := congrArg (fun z : NetworkVec (Fin 2) E ↦ (z 0) 0) h0
    simp [lamStar] at h00
  refine ⟨hconv, hX_mem, hX_not_exact, hlam_ne, ?_⟩
  rw [isDistSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun X z ↦ ?_⟩
  · rw [distLagrangian_eq_of_mem f XStar lam hX_mem,
      distLagrangian_eq_of_mem f XStar lamStar hX_mem, sub_self, inner_zero_right, inner_zero_right]
  · by_cases hz : z ∈ consensusToleranceSet (Fin 2) E 1
    · rw [distLagrangian_eq_of_mem f XStar lamStar hX_mem,
        distLagrangian_eq_of_mem f X lamStar hz, EReal.coe_le_coe_iff, sub_self, inner_zero_right,
        add_zero]
      have hterm0 : (1 / 2 : ℝ) * ‖X 0‖ ^ 2 + ⟪lamStar 0, X 0⟫_ℝ ≥
          (1 / 2 : ℝ) * ‖XStar 0‖ ^ 2 + ⟪lamStar 0, XStar 0⟫_ℝ := by
        have hsq0 : ‖X 0‖ ^ 2 = ((X 0) 0) ^ 2 + ((X 0) 1) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hsq0s : ‖XStar 0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [XStar]
        have hin0 : ⟪lamStar 0, X 0⟫_ℝ = (-1 / 2 : ℝ) * (X 0) 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [lamStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.inner_apply, zero_mul, add_zero]
        have hin0s : ⟪lamStar 0, XStar 0⟫_ℝ = (-1 / 2 : ℝ) * (1 / 2 : ℝ) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [lamStar, XStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.inner_apply]
          norm_num
        rw [hsq0, hsq0s, hin0, hin0s]
        nlinarith [sq_nonneg ((X 0) 0 - 1 / 2), sq_nonneg ((X 0) 1)]
      have hterm1 : (1 / 2 : ℝ) * ‖X 1 - !₂[2, 0]‖ ^ 2 + ⟪lamStar 1, X 1⟫_ℝ ≥
          (1 / 2 : ℝ) * ‖XStar 1 - !₂[2, 0]‖ ^ 2 + ⟪lamStar 1, XStar 1⟫_ℝ := by
        have hsq1 : ‖X 1 - !₂[2, 0]‖ ^ 2 = ((X 1) 0 - 2) ^ 2 + ((X 1) 1) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        have hsq1s : ‖XStar 1 - !₂[2, 0]‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
          simp only [XStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
        have hin1 : ⟪lamStar 1, X 1⟫_ℝ = (1 / 2 : ℝ) * (X 1) 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [lamStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.inner_apply, zero_mul, add_zero]
        have hin1s : ⟪lamStar 1, XStar 1⟫_ℝ = (1 / 2 : ℝ) * (3 / 2 : ℝ) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [lamStar, XStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.inner_apply]
          norm_num
        rw [hsq1, hsq1s, hin1, hin1s]
        nlinarith [sq_nonneg ((X 1) 0 - 3 / 2), sq_nonneg ((X 1) 1)]
      have hsumX : sumLocalCost f X + ⟪lamStar, X⟫_ℝ ≥
          sumLocalCost f XStar + ⟪lamStar, XStar⟫_ℝ := by
        rw [sumLocalCost_def, sumLocalCost_def, PiLp.inner_apply, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [f, ↓reduceIte, one_ne_zero]
        linarith
      have htermZ : ⟪lamStar, z - XStar⟫_ℝ ≤ 0 := by
        have hcoord : (z 1) 0 - (z 0) 0 ≤ 1 := by
          have hsq : ((z 1) 0 - (z 0) 0) ^ 2 ≤ ‖z 1 - z 0‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
            linarith [sq_nonneg ((z 1) 1 - (z 0) 1)]
          have hz10 : ‖z 1 - z 0‖ ≤ 1 := hz 1 0
          nlinarith [norm_nonneg (z 1 - z 0)]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        have hin0 : ⟪lamStar 0, (z - XStar) 0⟫_ℝ = (-1 / 2 : ℝ) * ((z 0) 0 - 1 / 2) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [lamStar, XStar, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.inner_apply, sub_zero, zero_mul, add_zero]
        have hin1 : ⟪lamStar 1, (z - XStar) 1⟫_ℝ = (1 / 2 : ℝ) * ((z 1) 0 - 3 / 2) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [lamStar, XStar, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.inner_apply, sub_zero, zero_mul, add_zero]
        rw [hin0, hin1]
        linarith
      have hsplit : ⟪lamStar, X - z⟫_ℝ = ⟪lamStar, X⟫_ℝ - ⟪lamStar, XStar⟫_ℝ -
          ⟪lamStar, z - XStar⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]
        ring
      linarith
    · rw [distLagrangian_of_notMem f X lamStar hz]
      exact le_top

end Benchmarks

end Papers.arxiv_2309_04585
